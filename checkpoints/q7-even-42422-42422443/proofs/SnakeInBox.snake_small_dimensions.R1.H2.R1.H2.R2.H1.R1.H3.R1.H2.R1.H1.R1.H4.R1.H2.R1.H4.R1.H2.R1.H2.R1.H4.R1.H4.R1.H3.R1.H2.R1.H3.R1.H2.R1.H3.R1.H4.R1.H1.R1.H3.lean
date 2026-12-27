import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227987) (lf 7453376411968333201450) (lf 155653)) (node (lf 2214830105) (lf 79172354080784) (lf 2214830105) (lf 2214830105)) (node (lf 6912925767) (lf 136347495825452) (lf 6912925767) (lf 6912925767)) (node (lf 1657395039200723052) (lf 8707745983091911983112) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 7748524331441874059332) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 9150449835259330035736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 981897974504865868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 828739303424589836) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971784712) (lf 13086916652) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101716973625493) (lf 963856087936237596) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 909817291058266148) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3187075) (lf 828743701471100948) (lf 3187075) (lf 3187075))) (node (node (lf 84626873552489231146975240) (lf 1135020368882270286) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120764056) (lf 138546787221544) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 7453367401470543560740) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3490139) (lf 828760194145517618) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 9297861658262689251352) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 180326886834184) (lf 9150404814656219037748) (lf 180326886834184) (lf 180326886834184)) (node (lf 9224480056519836713138) (lf 1098953083654471688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 783715955561054232) (lf 9003056050843736145988) (lf 13624254603)) (node (lf 11745419407) (lf 1134990677303263256) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 1135020364117213262) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 7748542315054057996300) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 5637505064) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 882803389875388466) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 909808494763917332) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 684626310882066448) (lf 3959660571) (lf 3959660571)) (node (lf 12953542837) (lf 1135043453861691432) (lf 12953542837) (lf 12953542837)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 945846087875969060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 8560235103986494619698) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 83568521216024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625469003) (lf 1116991671688134708) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104933028021) (lf 6125057699778824273932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 8707809069770579001418) (lf 81000834017446539126980612)) (node (lf 102816619602099) (lf 963856087935942684) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040023) (lf 945830694914506760) (lf 2040023) (lf 2040023)) (node (lf 14020088513050675347548) (lf 6789140490831622602772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 83418980840616371656237074) (lf 107214598209590) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 98961684070440) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 1044942872669577284) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 9150287701274697891856) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 98963563118636) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 7231871349203642138632) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 9002839861568947552294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 8560181064089500958776) (lf 10134560903)) (node (lf 57727112224777) (lf 9150395792063801491480) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 9298276005921082507318) (lf 16040714443) (lf 16040714443)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 107215269134376) (lf 9003074085033454960744) (lf 9731956875)) (node (lf 31339638464533) (lf 1134992876326191132) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410617757850) (lf 738671709124853780) (lf 120410617757850) (lf 120410617757850)) (node (lf 909407) (lf 7453250299084138692628) (lf 909407) (lf 909407))) (node (node (lf 1237015) (lf 107215269527616) (lf 1237015) (lf 1237015)) (node (lf 94300641436780481642561560) (lf 981886979388424232) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16443547813) (lf 1044950569250971730) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 7231925407792333471780) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 1134986279256424464) (lf 778273) (lf 778273)) (node (lf 614467) (lf 113254932774956) (lf 614467) (lf 614467)) (node (lf 16913375460) (lf 7305712368694143107080) (lf 16913375460) (lf 16913375460)) (node (lf 3195211) (lf 7453286339975785627690) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 7748542331546732412970) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 9298275985030361579536) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575865442498) (lf 810743596075876398) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251))) (node (node (lf 83572078723204) (lf 107212047712272) (lf 9002902928456405270596) (lf 83572078723204)) (node (lf 59926403964941) (lf 963853888912982040) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 136347495596108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130793) (lf 7305793435686459179020) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956873) (lf 138551552344108) (lf 9731956873) (lf 9731956873)) (node (lf 16443154581) (lf 1134992876326453276) (lf 16443154581) (lf 16443154581)) (node (lf 778327) (lf 1062939679261450276) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 136352529055828) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104751532957843482) (lf 1135020364117164072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8121032807) (lf 8707493781512778776584) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 8707745998485074772004) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3277149) (lf 7305793456577180106802) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 864774695634141208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99739700883462732043010058) (lf 864790089602433076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528305913909) (lf 6051198665889813790732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 107212584878104) (lf 8707773038774536716358) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1116976278525575192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 138546787516500) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 945832893736435724) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 1135014320159031342) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 138546786959400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1098983324385181746) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 8560235087493820203028) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 7084234350616960499728) (lf 10537361547) (lf 10537361547)) (node (lf 16980074677) (lf 95663149137964) (lf 16980074677) (lf 16980074677)) (node (lf 7315742763) (lf 6567779555349635563528) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 1062939679261425700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3441009) (lf 8707908135768241799218) (lf 11074117765)) (node (lf 1035927981531652258) (lf 1134990677302935576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 1135006070466281524) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135043461982863540) (lf 7231862344203410636812) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 702640716170477700) (lf 107212853313564) (lf 1098989367538188362) (lf 702640716170477700)) (node (lf 6863008549520194945170) (lf 1134992876326158364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644751512) (lf 1098953083654496264) (lf 16644751512) (lf 16644751512)) (node (lf 16980599021) (lf 7748371182666264117268) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321931657363) (lf 107214866579514) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542185) (lf 1135006070465789992) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693605) (lf 945864778902454335) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 8707610890496253411364) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875818004) (lf 79170474672144) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581247) (lf 100060658843692) (lf 1581247) (lf 1581247)) (node (lf 62129722466349) (lf 8560036922513145774088) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 9002893904764476096550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 8707773031077955321912) (lf 13355835527)) (node (lf 10920940896786378424328) (lf 819738700702728216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16040714383) (lf 105558754033728) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 765688908641288204) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 13086916648) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530132) (lf 9150368772665060474908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398294605) (lf 882786897200971796) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 6789203541226405904404) (lf 2056383) (lf 2056383))) (node (node (lf 10268893331) (lf 5637767203) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 927847081589604392) (lf 106115288719513) (lf 106115288719513)) (node (lf 7449944167) (lf 129749620613212) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 8560090981101837107236) (lf 3260711) (lf 3260711))) (node (node (lf 188431) (lf 9150395787665754980368) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 7516815404) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 7305739408983605051434) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 9002920928561263624234) (lf 1335429)) (node (lf 352291) (lf 6862891440528599253016) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 95663149383726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 8560199052099731406856) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 927848735286345744) (lf 945863680062013508) (lf 1006739467)) (node (lf 1351139264859242508) (lf 1134990677303197720) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 51132995625029) (lf 1117010363385823308) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238713) (lf 8560172032700990390284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187981) (lf 837765199141748782) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 1116978477548830748) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 1044926379995160614) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 1117010368419266646) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550758555) (lf 136347495596072) (lf 12550758555) (lf 12550758555)) (node (lf 7584161833) (lf 6272559592575707807752) (lf 7584161833) (lf 7584161833)) (node (lf 3162419) (lf 8560181053094384680996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8707746006181656166450) (lf 4630585349)) (node (lf 125355399856260) (lf 1116976278524985368) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212802) (lf 98961684267060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676557187077582258228) (lf 7231790286609372577804) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 24740957888523) (lf 963859940656201752) (lf 1044943972181180486) (lf 24740957888523)) (node (lf 1425552) (lf 783712100156768284) (lf 1425552) (lf 1425552)) (node (lf 16577650899) (lf 738665112055087112) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 1044912086343974924) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 107214463991860) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 95663149137960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1044936275599810616) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1062930883168403476) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 16980123805) (lf 819754091852234796) (lf 16980123805) (lf 16980123805)) (node (lf 15906726091) (lf 7453223270889304653832) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 7453367412465659838520) (lf 13221798021)) (node (lf 31338833174565) (lf 783709905562746904) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124496039062568972) (lf 864791191529979958) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 738667310877016076) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 1116999920441557020) (lf 1062964968028864594) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 837755296490553372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 882782499154460684) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 9002749779680795328532) (lf 1056887) (lf 1056887))) (node (node (lf 99516071190661) (lf 981891933633462330) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279119913) (lf 100061195714600) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906709733) (lf 1062958370959122502) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 7231889378995314442276) (lf 3359007) (lf 3359007))) (node (node (lf 86322065875085) (lf 810727101253910544) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1135007169977434156) (lf 1581121) (lf 1581121)) (node (lf 110016824881924623630434348) (lf 7231889363602151653384) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3260743) (lf 8707773021182350671910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 9002956965054864048184) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 837753098675372056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695889) (lf 927847081992372288) (lf 1695889) (lf 1695889)) (node (lf 66528440393785) (lf 7231925394598193938444) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892968591) (lf 136352529055784) (lf 13892968591) (lf 13892968591)) (node (lf 12148170901) (lf 9150395794262824747036) (lf 12148170901) (lf 12148170901)) (node (lf 51133398229021) (lf 81370236551188) (lf 51133398229021) (lf 51133398229021)) (node (lf 137455464202430) (lf 7748434233061047418900) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 12282159239) (lf 13087146060) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184565) (lf 1116998268757737512) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040927463) (lf 1099008059235991647) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 7305739405685070168100) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614215221262) (lf 864770298393133072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 113257214492716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911055) (lf 7748461248061741924360) (lf 16040911055) (lf 16040911055)) (node (lf 3539277) (lf 8560118005998136262698) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 8707908131370195288106) (lf 1335431)) (node (lf 1400995) (lf 702645110390882328) (lf 1400995) (lf 1400995)) (node (lf 7046995977) (lf 1116988373153480750) (lf 7046995977) (lf 7046995977)) (node (lf 16577880243) (lf 8707809033486695284744) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 107212048302096) (lf 1044942872669552708) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 963853888913047576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 1135043453861691468) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 891789698207891468) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 107214061273134) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 100059182366760) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 882798991828877354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8560181044298291658772) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 1135026965952036954) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 1117012562409111592) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638249700) (lf 7305577260705321746440) (lf 15638249700) (lf 15638249700)) (node (lf 3359031) (lf 909817290856939556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 8560181060790966075442) (lf 2483200005)) (node (lf 30239724216359) (lf 819738698689380376) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1135006070465986612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 666609716838957068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42334217707533) (lf 1116999920173121560) (lf 9003056051943247773766) (lf 42334217707533)) (node (lf 1466419) (lf 864776894657396764) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 828737104602660872) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672658419804) (lf 9003056020057410568204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801155093) (lf 1135014320561684532) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 819754091852234792) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 909834883244310596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 9003074038853966594068) (lf 3375385) (lf 3375385))) (node (node (lf 8043618171440365453450) (lf 6641530507245635469328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671697354908) (lf 927840484519739436) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16846250187) (lf 8707601867903835865096) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 7231952430489609371686) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3342709) (lf 8707746009480191049784) (lf 4764803079)) (node (lf 57728185999399) (lf 7084360455804573614104) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339946054) (lf 1116992771199696950) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130803) (lf 6272640659568023879692) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 107214061027368) (lf 9003074072938827055186) (lf 3154255887)) (node (lf 64325255864371) (lf 85767544471580) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 76972190040076) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 8560036929110215540756) (lf 1007727) (lf 1007727))) (node (node (lf 810733705035423890) (lf 927848738507571264) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 66524816023577) (lf 1135007169977434152) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 1044946171204460618) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 765702102780821540) (lf 3178789) (lf 3178789))) (node (node (lf 86321998758028) (lf 79170474704912) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441222253865320480) (lf 105558217064492) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138554371817700) (lf 8707628889501600137224) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424585) (lf 8707908129171172032550) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 8707908139066776682552) (lf 22541666230281)) (node (lf 129204361715851) (lf 9150422813661565763608) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 1116998268758130752) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950943288) (lf 7231952416195958210572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035172900632860393480) (lf 107214866432044) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 9150422815860589019164) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718556701) (lf 747687704472633380) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801))) (node (node (lf 1253401) (lf 963883583041880142) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780468) (lf 117653516156968) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911047) (lf 6272523563778688778248) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 981863889644388368) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 138546787287084) (lf 125357547602052) (lf 125357547602052)) (node (lf 70926084186217) (lf 9002839845076273135624) (lf 70926084186217) (lf 70926084186217)) (node (lf 3457359) (lf 7453367404769078444074) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 8560181056392919564330) (lf 90119)) (node (lf 2214830097) (lf 1134986279256752144) (lf 2214830097) (lf 2214830097)) (node (lf 5839052807) (lf 138546787516460) (lf 5839052807) (lf 5839052807)) (node (lf 1657395039200723048) (lf 9002893888271801679880) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 684626317392527492) (lf 3441023) (lf 891820484533469252) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 9298023787849274884120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 117653516222540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554793) (lf 8560117989505461846028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971768328) (lf 117660831105068) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702591025317) (lf 981870486714155036) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492372788972978204) (lf 90166329573412) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139))) (node (node (lf 10330320810210796666888) (lf 117660831105108) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 113255335444520) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 7748263089678137262088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 7748515306650433257508) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3539291) (lf 8560118010396182773810) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 83565836828696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 9297978767246163886132) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 878300893584719896) (lf 9003074065242245660740) (lf 11476787339)) (node (lf 16040452263) (lf 9150548914451132366872) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 117655261069396) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 909804096717406220) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 95668451278894) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 117653515894824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 891810589130145842) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 8707773011286746021908) (lf 3326221) (lf 3326221))) (node (node (lf 6107144219) (lf 684626311150501904) (lf 6107144219) (lf 6107144219)) (node (lf 12953542813) (lf 810743593928343596) (lf 12953542813) (lf 12953542813)) (node (lf 7449976939) (lf 9002677715489687502856) (lf 7449976939) (lf 7449976939)) (node (lf 3211577) (lf 8707809048879858073636) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 9002956961756329164850) (lf 11074084997)) (node (lf 100617059360903) (lf 963853888912719896) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 1135006070466052148) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641205941) (lf 6272631652368769122316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81000834017453136196747268) (lf 878300893853155356) (lf 9002956974950468698186) (lf 81000834017453136196747268)) (node (lf 133602945179827) (lf 981870486713860124) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761433) (lf 74773166784520) (lf 1761433) (lf 1761433)) (node (lf 14020102025498824900700) (lf 7231862348601457147924) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 83418980840614172431630340) (lf 107214598438966) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 981883680853491752) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 1062957271447494724) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 7748380198661611896868) (lf 3522841) (lf 3522841))) (node (node (lf 51129237020685) (lf 79167790317584) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1116991671687872556) (lf 516155) (lf 516155)) (node (lf 68726792478765) (lf 7305658325498614562824) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227973) (lf 7305793449980110340134) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 8707755016679445807160) (lf 11208302727)) (node (lf 57728185999369) (lf 9297969744653746339864) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197967) (lf 102260219150394) (lf 13893197967) (lf 13893197967)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 10939367464) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 783712102170083356) (lf 64325255864357) (lf 64325255864357)) (node (lf 137453652033690) (lf 747678908379611156) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138689183988937637950) (lf 8560054943508725055508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 102262098051112) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369543845) (lf 1062964968028889170) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 7305712384087305895972) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 810727102864588816) (lf 221207) (lf 221207)) (node (lf 680003) (lf 5637767212) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 7748434226463977652232) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 8560090984400371990570) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 909820589391822890) (lf 1106053)) (node (lf 4362346513) (lf 702645107438092312) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 9150395804158429397038) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679219) (lf 8707754990291166740488) (lf 7852679219) (lf 7852679219))) (node (node (lf 83572548509830) (lf 878300893047848976) (lf 909834883042984004) (lf 83572548509830)) (node (lf 59926403915789) (lf 981868287690899480) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 138546787287116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 7453367388276404027404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187983) (lf 810743601377476654) (lf 1187983) (lf 1187983)) (node (lf 134702322458773) (lf 85769423847452) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 1098968476817285156) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 7748515297854340235284) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345582600) (lf 138551552344148) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550824107) (lf 117653516222504) (lf 12550824107) (lf 12550824107)) (node (lf 66527500754985) (lf 9002641686692668473352) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408175) (lf 9002893903664964468772) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3293533) (lf 7453367409167124955186) (lf 872488965)) (node (lf 125906229436549) (lf 83567984312344) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 864790090139303988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727329169461) (lf 6272559594774731063308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 945864779573641286) (lf 13624500363)) (node (lf 12953444497) (lf 1134990677303492632) (lf 12953444497) (lf 12953444497)) (node (lf 12618104422856248672278) (lf 1135043453861691504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 8560235083095773691916) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 878301994975412276) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 837765192095219752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 882806688410271800) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8707809040083765051412) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 684626313297985552) (lf 12550643867) (lf 12550643867)) (node (lf 16980074653) (lf 963865983540641836) (lf 16980074653) (lf 16980074653)) (node (lf 7181262891) (lf 6789140484234552836104) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 1098968476817260580) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 9003056040948131495986) (lf 13221601413)) (node (lf 1035923583015338118) (lf 783709903146827800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 9298276004821570879540) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117027414004498612) (lf 7305649320498383061004) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 702640716170477700) (lf 107212853379100) (lf 8707908148962381332554) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 783712100156801052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 16980549869) (lf 738671708923527188) (lf 16980549869) (lf 16980549869))) (node (node (lf 99516071190675) (lf 927848738104918074) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 864791188308672552) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 945864779774967878) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 9002758795676143108132) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875817996) (lf 79172353720336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 100061195714604) (lf 1564859) (lf 1564859)) (node (lf 68726792233005) (lf 8707610875103090622472) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 8560181054193896308774) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 9002920936257845018680) (lf 11208417415)) (node (lf 1400875) (lf 819738702581776408) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 105560633081920) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 8560054939110678544396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 117660831105064) (lf 13892706443) (lf 13892706443)) (node (lf 12416622771) (lf 810733699934355484) (lf 12416622771) (lf 12416622771)) (node (lf 68725718605909) (lf 891794096455729172) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663))) (node (node (lf 12282175639) (lf 13086916684) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 105558753935400) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274567) (lf 134148203995228) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8707664933691781955620) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 9297969740255699828752) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 136347495530540) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119)) (node (lf 3391821) (lf 7453313361573549899818) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8560235099588448108586) (lf 1597573)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 7047012421) (lf 95665028431918) (lf 7047012421) (lf 7047012421)) (node (lf 16443662547) (lf 8707773004689676255240) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 107212048072720) (lf 8560235113882099269700) (lf 2885787659)) (node (lf 1433647) (lf 927825091759816728) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1135024762163740748) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 8707745985290935238668) (lf 16712114361) (lf 16712114361))) (node (node (lf 1187977) (lf 878304193596047406) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 9298275991627431346204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 1062940778773078054) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 9002893894868871446548) (lf 3178761) (lf 3178761))) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 16845856939) (lf 138546787287080) (lf 16845856939) (lf 16845856939)) (node (lf 8121032745) (lf 6567707497755597504520) (lf 8121032745) (lf 8121032745)) (node (lf 3309875) (lf 8707755005684329529380) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 1026919682161262724) (lf 1134990677302902808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981897982089117834) (lf 963869282075770932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434528969722038816768052) (lf 7305577262904345001996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42333143932939) (lf 963877532842246168) (lf 1062958370959097926) (lf 42333143932939)) (node (lf 12886327440) (lf 810733698323644444) (lf 12886327440) (lf 12886327440)) (node (lf 14430134423) (lf 747672311309844488) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084845) (lf 1062926485121892364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 963877534721294388) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 95665028186152) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1062950674377728056) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1098959680724238356) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 16980025501) (lf 837768490630152236) (lf 16980025501) (lf 16980025501)) (node (lf 15906726059) (lf 7748371176069194350600) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 7453250308979743342630) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 7748515317645549535288) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9150368770466037219352) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 9150449851752004452406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121147479) (lf 8560027917512914272268) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771571798148) (lf 1135014318951071772) (lf 1098993765584699474) (lf 85771571798148)) (node (lf 1482805) (lf 864776894657429532) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 891789698409218060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 6789149498030877360148) (lf 1056879) (lf 1056879))) (node (node (lf 99516339626117) (lf 107214866874426) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119897) (lf 963870381587218472) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 1098987168514957382) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7305676355290286866468) (lf 3408159) (lf 3408159))) (node (node (lf 10537361557) (lf 819734300642869264) (lf 10537361557) (lf 10537361557)) (node (lf 1441187619047669792) (lf 102259682132012) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 110016824868412175078228012) (lf 7305676339897124077576) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293511) (lf 9002920926362240368678) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1044936275599786040) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 7600896311467144855576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1687696) (lf 963875879145603136) (lf 1687696) (lf 1687696)) (node (lf 70926621122617) (lf 7453286323483111211020) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 7600842263877932630150) (lf 138551552344104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154611) (lf 9297969746852769595420) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642887) (lf 136352529055820) (lf 14429642887) (lf 14429642887)) (node (lf 136901614280857) (lf 1135012667535654952) (lf 136901614280857) (lf 136901614280857)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 7453313358275015016484) (lf 3457321) (lf 3457321))) (node (node (lf 1269911) (lf 864770298930003984) (lf 1269911) (lf 1269911)) (node (lf 15302435010) (lf 1117005965339246636) (lf 15302435010) (lf 15302435010)) (node (lf 16040911023) (lf 828737104401334280) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 8707691958588081111082) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 9003056036550084984874) (lf 1597575)) (node (lf 1466531) (lf 8043483061248158040088) (lf 1466531) (lf 1466531)) (node (lf 180326886850628) (lf 7084369478396991160372) (lf 180326886850628) (lf 180326886850628)) (node (lf 16846315731) (lf 9002956938666584981512) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 1116999919636250640) (lf 1062957271447470148) (lf 9597722763)) (node (lf 11745452199) (lf 981868287690965016) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158293) (lf 963883575726997582) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8560181039900245147660) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 95668451049518) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 105557411594280) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 93464864456746) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 8707754996888236507156) (lf 3178765) (lf 3178765))) (node (node (lf 12416393353) (lf 138551552344176) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109979) (lf 1135026961187029032) (lf 138001260109979) (lf 138001260109979)) (node (lf 136355080093924) (lf 7748299118475156291592) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408183) (lf 8560199067492894195748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 9002902918560800620594) (lf 4630683653)) (node (lf 56628540153895) (lf 864774695634173976) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 9150512901047276126260) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905641320629) (lf 8559955859918876213260) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217805837) (lf 1135014318682636312) (lf 9003074066341757288518) (lf 42334217805837)) (node (lf 32439284441139) (lf 85767007567900) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164759) (lf 882780300131205128) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227619436) (lf 9003074034455920082956) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 46732801187861) (lf 878304194132918326) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 864790088797028392) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 6272640672762163413028) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 138551351525532) (lf 98961684070444) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846250155) (lf 9002749773083725561864) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 828753597075750950) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 9002893914660080746552) (lf 2617368583)) (node (lf 57727112241161) (lf 810731500911099928) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 1135007169977614390) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130791) (lf 6789149493632830849036) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 107214463729704) (lf 1062977062656868444) (lf 5301739535)) (node (lf 29140480991253) (lf 963856087935975452) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 1044912086343999500) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711))) (node (node (lf 810731505810817156) (lf 107215269298240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279021593) (lf 102259682132008) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 8560054952304818077732) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 963849490866208784) (lf 270363) (lf 270363)) (node (lf 1581241) (lf 105558753935404) (lf 1581241) (lf 1581241)) (node (lf 15906717924) (lf 9002776794681489833992) (lf 15906717924) (lf 15906717924)) (node (lf 3457353) (lf 9003056034351061729318) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677860873) (lf 3539325) (lf 9003056044246666379320) (lf 1677860873)) (node (lf 837765199679471754) (lf 864774696439644184) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 9298276011418640646208) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 7305739392490930634764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 107215269134380) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416622757) (lf 864776895462899740) (lf 12416622757) (lf 12416622757)) (node (lf 68725718491165) (lf 765702102982148132) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 7305739396888977145876) (lf 8658034753) (lf 8658034753))) (node (node (lf 13745439023113) (lf 981897981551394894) (lf 13745439023113) (lf 13745439023113)) (node (lf 9150449853405433594008) (lf 119852807847976) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 8707691955289546227748) (lf 3195179) (lf 3195179))) (node (node (lf 1564823) (lf 79172354015248) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 117655261069356) (lf 125357547602052) (lf 125357547602052)) (node (lf 13577380161132323242088) (lf 7748515291257270468616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 8560172049193664806954) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3293523) (lf 8707755008982864412714) (lf 155655)) (node (lf 4362346525) (lf 8043744265628499492880) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1135043453861691436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200706664) (lf 7453376393276635529224) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 684626317392527492) (lf 3506559) (lf 8560181070686570725444) (lf 684626317392527492)) (node (lf 24741897609229) (lf 927825091357147160) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 119852807913548) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130805) (lf 8707691942095406694412) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956877) (lf 119859854393388) (lf 9731956877) (lf 9731956877)) (node (lf 12148056213) (lf 85769423781916) (lf 12148056213) (lf 12148056213)) (node (lf 12839492372788570325020) (lf 1044925280483532836) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598996) (lf 119859854393428) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11584834533905444192282) (lf 113257214492712) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1908841) (lf 630578720796672008) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 882795693092667428) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3178845) (lf 8707691962986127622194) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 810731499300388888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 837768492375031860) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 9003056017858387312648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 7748542346939895201862) (lf 13624270987)) (node (lf 16040452239) (lf 981868289167409176) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509764628) (lf 119854284357716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599003) (lf 8560199054298754662412) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 1116988376039227438) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7516553256) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 97862910967858) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 9002920916466635718676) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 6641512492847125954576) (lf 6107389979) (lf 6107389979)) (node (lf 16980123835) (lf 95662612267052) (lf 16980123835) (lf 16980123835)) (node (lf 8255283307) (lf 6125057697579801018376) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 9002956954059747770404) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 1044932977064902706) (lf 13221568645)) (node (lf 127005875364007) (lf 83570400264216) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 9150548929844295155764) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 6567779557548658819084) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321394720907) (lf 878301993364799516) (lf 1044946171204436042) (lf 86321394720907)) (node (lf 102816619585683) (lf 85769423487004) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868569) (lf 1044909887320743944) (lf 16711868569) (lf 16711868569)) (node (lf 139105067245805) (lf 7305649324896429572116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83418980840616371454885892) (lf 1135014320695902262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 98963563118632) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 747687704271306788) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 810727101253877776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 1135006070465789996) (lf 516151) (lf 516151)) (node (lf 68727060930637) (lf 7748380183268449107976) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 7748515307749944885286) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 9002902921859335503928) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 7084369463003828371480) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040714439) (lf 1116994970222952506) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 13086851112) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 7600842270470639566876) (lf 64325255864341) (lf 64325255864341)) (node (lf 137453651968154) (lf 765693306889125908) (lf 137453651968154) (lf 137453651968154)) (node (lf 2056439) (lf 8707628896098669903892) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 1135014321366990912) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 1116994970222805032) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003074085041038983332) (lf 1098993765584724050) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 7453286336677250744356) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 810727103401459728) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 117653516156972) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 801715506637062152) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 9002812842170206535722) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 8560199070791429079082) (lf 1138821)) (node (lf 303139) (lf 702645107706527768) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 864786791604420654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347))) (node (node (lf 83572548509828) (lf 878301992559493136) (lf 8560199085085080240196) (lf 83572548509828)) (node (lf 1351139264859291684) (lf 83570400526360) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1089990970752647314) (lf 981902372551442508) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 7748515293456293724172) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 878300895061114926) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 1134992876326518812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843877) (lf 882796792805621798) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 882786896999645204) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 981902379597906006) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824091) (lf 119852807913512) (lf 12550824091) (lf 12550824091)) (node (lf 8121098345) (lf 6051198663690790535176) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 7453376408669798318116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3342685) (lf 882803389674061874) (lf 1409359877)) (node (lf 98967120789636) (lf 83568521183256) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233316286277107722) (lf 9150449850652492824628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 112434676557187077582389332) (lf 6567707499954620760076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 89620398899224) (lf 8560235114981610897478) (lf 7453250302387237781643)) (node (lf 12886327440) (lf 9298275989428408090648) (lf 12886327440) (lf 12886327440)) (node (lf 12618104422856248573974) (lf 630578720997998600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 8707809035685718540300) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 107214463926324) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 95662612267048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 891813887665029176) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 684626313834856464) (lf 14698127515) (lf 14698127515)) (node (lf 12953493661) (lf 95665028186156) (lf 12953493661) (lf 12953493661)) (node (lf 16040960235) (lf 7231862342004387381256) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 8707908128071660404772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 9003074055346641010738) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7600842268271616311320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 864791189114060854) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135041812513980596) (lf 7453223273088327909388) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 79174300680324) (lf 963877533110681628) (lf 9003056054142271029322) (lf 79174300680324)) (node (lf 8929043885775664726162) (lf 810733698323677212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 738667311078342668) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000128748) (lf 8560027921910960783380) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 86321931657349) (lf 107214866645050) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023605) (lf 100060658843688) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 108858027245638) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 6567806592340562624548) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1116971880478474256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564855) (lf 100063074762796) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623630630988) (lf 9002758780282980319240) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211591) (lf 8707755006783841157158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 945857082992246840) (lf 13355901063)) (node (lf 32438747504683) (lf 9150404799263056248856) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 1116998268757835840) (lf 131405532717199) (lf 131405532717199)) (node (lf 2039929) (lf 9002776796880513089548) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 119859854393384) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 810733700471226396) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398294557) (lf 909808494965243924) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 7305712375291212873748) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 117660831105100) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 963875879145439272) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 9002812838871671652388) (lf 3326247) (lf 3326247))) (node (node (lf 516111) (lf 819734302656217104) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 138546787221548) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 7305739390291907379208) (lf 16040943823) (lf 16040943823)) (node (lf 3457357) (lf 7748461266753439596586) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 8707809052178392956970) (lf 1138823)) (node (lf 1351843) (lf 702645109854011416) (lf 1351843) (lf 1351843)) (node (lf 4765294601) (lf 1116988373153185838) (lf 4765294601) (lf 4765294601)) (node (lf 16443662515) (lf 945830694713180168) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 8707809066472044118084) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 9150512885654113337368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 136347495825484) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712016057) (lf 9002893890470824935436) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 95660598984744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1098969576328912934) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529))) (node (node (lf 12416393367) (lf 119859854573658) (lf 12416393367) (lf 12416393367)) (node (lf 16845856923) (lf 117655261069352) (lf 16845856923) (lf 16845856923)) (node (lf 136355080093924) (lf 6789068426640514777096) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326259) (lf 9002902910864219226148) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 7748524321546269409330) (lf 2483134469)) (node (lf 1026919682161262724) (lf 783709901133545496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576127045770) (lf 98963563315252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676543674628493180980) (lf 7453151215494289850380) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 24740957921293) (lf 981891931351760920) (lf 1098987168514932806) (lf 24740957921293)) (node (lf 12886327440) (lf 819740897712603164) (lf 12886327440) (lf 12886327440)) (node (lf 16577650887) (lf 801715506838388744) (lf 16577650887) (lf 16577650887)) (node (lf 70926889558125) (lf 1098955282677727244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29139004497941) (lf 981891933230809140) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 1116988373152940072) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 1098979471933562936) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 8707908119275567382548) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 702640709391581200) (lf 14698111115) (lf 14698111115)) (node (lf 105565599989916) (lf 864790088797028396) (lf 105565599989916) (lf 105565599989916)) (node (lf 16040943819) (lf 738665111853760520) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 8560054953404329705510) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3277173) (lf 882806688208945208) (lf 1105927)) (node (lf 57727112241189) (lf 9297942723055982067736) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601103884) (lf 9298023804341949300790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8121147447) (lf 8707601870102859120652) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 13086588968) (lf 8707908153360427843666) (lf 1171471)) (node (lf 31339638579237) (lf 85767007600668) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 909804096918732812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 7231871355800711905300) (lf 1056863) (lf 1056863))) (node (node (lf 6641530511650192507012) (lf 105564055633984) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953443865) (lf 100063074762792) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241477) (lf 945866978798223434) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 7453250307880231714852) (lf 3490079) (lf 3490079))) (node (node (lf 10537361549) (lf 837748699420786704) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320504) (lf 102260219002924) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 110016824881924623227781164) (lf 7453250292487068925960) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3342663) (lf 9002956955159259398182) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1140924423) (lf 3441021) (lf 1062950674377703480) (lf 1140924423)) (node (lf 90068884532267569981440010) (lf 837753099212242968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 105560633147456) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 8560090967907697573900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 95668450738220) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 819740899189112860) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718556749) (lf 1062930883168428052) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 8707664924895688933396) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 138551552344140) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184537) (lf 113254932774952) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 7748461263454904713252) (lf 3506473) (lf 3506473))) (node (node (lf 1269903) (lf 79170474967056) (lf 1269903) (lf 1269903)) (node (lf 13222035588) (lf 7516880940) (lf 13222035588) (lf 13222035588)) (node (lf 16040714415) (lf 8560117987306438590472) (lf 16040714415) (lf 16040714415)) (node (lf 3408207) (lf 9002839863767970807850) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 9003074050948594499626) (lf 1204363)) (node (lf 1351717) (lf 702645112269930520) (lf 1351717) (lf 1351717)) (node (lf 180324605132808) (lf 819754093328646196) (lf 180324605132808) (lf 180324605132808)) (node (lf 16846315699) (lf 1044909887320719368) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 107212584583192) (lf 1098986069003305028) (lf 10403029131)) (node (lf 11745452175) (lf 83570400591896) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 981897974504915022) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 8707754992490189996044) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 107214061338670) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 5100634152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 1062942977796333610) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301))) (node (node (lf 828746454143238280) (lf 1135043458626453624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001260044443) (lf 136347495825448) (lf 138001260044443) (lf 138001260044443)) (node (lf 16644907238) (lf 666607517815701512) (lf 16644907238) (lf 16644907238)) (node (lf 3424567) (lf 8707773020082839044132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 7748542335944778924082) (lf 4630814725)) (node (lf 56628540137479) (lf 83567984345112) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551710789) (lf 981883680853753908) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576181) (lf 8707529812508821061644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 80999653353768227677749252) (lf 89620666974236) (lf 945866978596896842) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 927827290380107804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 891787499385962504) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 6272631656766815633428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83417800140907063963435012) (lf 878307492667850806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558569) (lf 98961147199528) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 107758515617860) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 6789149506826970382372) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 702640711807500304) (lf 15944730714125) (lf 15944730714125)) (node (lf 138550948823196) (lf 963869282075574316) (lf 138550948823196) (lf 138550948823196)) (node (lf 15772246187) (lf 6272640657369000624136) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 8560118003799113007142) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 7748524324844804292664) (lf 4765048839)) (node (lf 31338833158153) (lf 810731501447970840) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339913230) (lf 100063075008566) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130775) (lf 8560036924712169029644) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239495) (lf 107214597963816) (lf 1099005860212703324) (lf 3154239495)) (node (lf 64324987412517) (lf 85769423519772) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 1062926485121916940) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 6567806583544469602324) (lf 974959) (lf 974959))) (node (node (lf 810733704834072708) (lf 963877535526600768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94300641436780481776877608) (lf 927843783054671912) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15906676901) (lf 1098989367538212938) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 9002776810074652622884) (lf 3227941) (lf 3227941))) (node (node (lf 270359) (lf 79172353753104) (lf 270359) (lf 270359)) (node (lf 565315) (lf 105560632983596) (lf 565315) (lf 565315)) (node (lf 16913375466) (lf 6789203534629336137736) (lf 16913375466) (lf 16913375466)) (node (lf 3539273) (lf 9003074048749571244070) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 9003074058645175894072) (lf 2751602697)) (node (lf 1053944579064422562) (lf 864774696976515096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 113255335444556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 7453313345080875483148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224988445433233416) (lf 10939367468) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416622741) (lf 927827290380402716) (lf 12416622741) (lf 12416622741)) (node (lf 12839492372788973043788) (lf 882795693293994020) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 113262784806990) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116994424628740248) (lf 7516815400) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 9002839860469435924516) (lf 3309867) (lf 3309867))) (node (node (lf 1564815) (lf 1116971880478769168) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 1135024762163740716) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 882780299929878536) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 8707746001783609655338) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3342675) (lf 9002902914162754109482) (lf 155659)) (node (lf 2214797329) (lf 1116971880479064080) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 810743595539005486) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990771) (lf 891787499184635912) (lf 1990771) (lf 1990771))) (node (node (lf 79174032212100) (lf 878285499884830736) (lf 8707755023276515573828) (lf 79174032212100)) (node (lf 59926403964965) (lf 83568521478168) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 7516880972) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 9002839847275296391180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956877) (lf 13087146028) (lf 9731956877) (lf 9731956877)) (node (lf 16443154597) (lf 1116978477548535836) (lf 16443154597) (lf 16443154597)) (node (lf 778331) (lf 1062939679261188132) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 9002839851673342902292) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 13087146068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957909018) (lf 1117005965339246632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7584161895) (lf 8559919828922833928200) (lf 7584161895) (lf 7584161895)) (node (lf 3522861) (lf 8560172045895129923620) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 9002839868166017318962) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 819738698689347608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385855918146) (lf 9150422829054728552500) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727597867061) (lf 9003074032256896827400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 89620398833688) (lf 8560199086184591867974) (lf 11476885643)) (node (lf 131403384938639) (lf 9150566928849641881624) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 136347495825492) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 8707773006888699510796) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 136347495268392) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 1044932977064927282) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 945837291782946836) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 6862873421732043227152) (lf 10537361555) (lf 10537361555)) (node (lf 12550840477) (lf 927837185984806956) (lf 12550840477) (lf 12550840477)) (node (lf 7315742795) (lf 6272631650169745866760) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1044925280483508260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 1098976173398655026) (lf 10000375941)) (node (lf 819750800901554310) (lf 1116976278525018136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468997) (lf 1116991671688364084) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135043461982863588) (lf 6789140486433576091660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720901) (lf 878307490923020316) (lf 1062960569982353482) (lf 86321394720901)) (node (lf 133603213631667) (lf 1116978477548240924) (lf 133603213631667) (lf 133603213631667)) (node (lf 2039961) (lf 1062924286098661384) (lf 2039961) (lf 2039961)) (node (lf 16980599029) (lf 7453223277486374420500) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980840616371656237060) (lf 878307492936286266) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 1116991671687872552) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 79169937801232) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 864791188308672556) (lf 516143) (lf 516143)) (node (lf 68727060930605) (lf 747672311108517896) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 8560172046994641551398) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 909828285973217336) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 819738700165857304) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893165199) (lf 102262098264122) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 7453250294686092181516) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 113262784528424) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 783712104586002460) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126020317460381850) (lf 801722103908155412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 9002776801278559600660) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 113262784528460) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 105558217064488) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 127550328922204) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 801730899799851044) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 810727105280507920) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 119852807847980) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 8560090965708674318344) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 7231952432688632627242) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 8707773023381373927466) (lf 1204357)) (node (lf 319523) (lf 6420169582758764707864) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 927837185985052718) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577896691) (lf 7748542312855034740744) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 878307490117713936) (lf 8707773037675025088580) (lf 1138699)) (node (lf 1351139264859291660) (lf 1116976278525280280) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8929206034056095482002) (lf 117655261069388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 882782498953134092) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731940489) (lf 819750800632234030) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 91265841201190) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 8560172037099036901396) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 117660831318102) (lf 10268893333) (lf 10268893333)) (node (lf 16845856947) (lf 7516880936) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642281) (lf 6124985639985762959368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 891802892347424804) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8560172053591711318066) (lf 2483101701)) (node (lf 125356406513826) (lf 83570400231448) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233317385788735498) (lf 9298023803242437673012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582389300) (lf 6789068428839538032652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 107212584943640) (lf 8707809067571555745862) (lf 1155085)) (node (lf 1573038) (lf 85764860084252) (lf 1573038) (lf 1573038)) (node (lf 14430134471) (lf 666607518017028104) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 9002956940865608237068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 98961684070435) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 927837185984806952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 101161445851192) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 1044916484390486036) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 684626315713904656) (lf 12550627475) (lf 12550627475)) (node (lf 16980123829) (lf 1116988373152940076) (lf 16980123829) (lf 16980123829)) (node (lf 16846266603) (lf 7305649318299359805448) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 9003056033251550101540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 783709903683698712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153092) (lf 864791189650931766) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135043461982748852) (lf 7748371178268217606156) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 85771571798154) (lf 981891931620196380) (lf 1044950569250947154) (lf 85771571798154)) (node (lf 8929061900174174208146) (lf 819740897712635932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626206978123) (lf 747674510333100044) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 8707601874500905631764) (lf 1056891) (lf 1056891))) (node (node (lf 99516339658901) (lf 963877535123947578) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638497305) (lf 927841584031383592) (lf 31339638497305) (lf 31339638497305)) (node (lf 6778560549) (lf 1044943972181205062) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 6789167521225479897124) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 1134986279256391696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564847) (lf 1116992771199516716) (lf 1564847) (lf 1564847)) (node (lf 110016382146554406048989228) (lf 6789167505832317108232) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227975) (lf 9002902911963730853926) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 8560235107285029503032) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 9297978751853001097240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071970524325265550) (lf 1135012667535753280) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528440393833) (lf 6789203536828359393292) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 13087146024) (lf 13892706439) (lf 13892706439)) (node (lf 12148170917) (lf 810733702350274588) (lf 12148170917) (lf 12148170917)) (node (lf 68725718605901) (lf 945837291984273428) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 7453286327881157722132) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 119859854393420) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703129) (lf 105560632983592) (lf 106115288703129) (lf 106115288703129)) (node (lf 6912794663) (lf 1099005860212703327) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 7231952429390097743908) (lf 3375401) (lf 3375401))) (node (node (lf 778255) (lf 837748701165731856) (lf 778255) (lf 778255)) (node (lf 5704884293) (lf 113255335444524) (lf 5704884293) (lf 5704884293)) (node (lf 16040943791) (lf 7453313342881852227592) (lf 16040943791) (lf 16040943791)) (node (lf 3490125) (lf 828755796099006506) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1062942977796309034) (lf 1204359)) (node (lf 1368227) (lf 7600761203478323494936) (lf 1368227) (lf 1368227)) (node (lf 7047012361) (lf 1116988373153251374) (lf 7047012361) (lf 7047012361)) (node (lf 16577880275) (lf 8560235080896750436360) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 981891930814890000) (lf 9002956971651933814852) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 9298086838244058185752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 138546787516492) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521933496) (lf 7453376395475658784780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422724115) (lf 95668450983982) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 98959536521256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 828755794152849450) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 891794096254402580) (lf 3260681) (lf 3260681))) (node (node (lf 10268876937) (lf 1117012567442522202) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1135024762163740712) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355080093924) (lf 7231790284410349322248) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424565) (lf 7748542328248197529636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 891810588928819250) (lf 4630618117)) (node (lf 1368103) (lf 810731499300421656) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1116991671688069172) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187076642734132) (lf 7748299120674179547148) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 42333143965709) (lf 107212585173016) (lf 8707908146763358076998) (lf 42333143965709)) (node (lf 1573008) (lf 837755296490520604) (lf 1573008) (lf 1573008)) (node (lf 14430036119) (lf 828737102455177224) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 8707908114877520871436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 107214464221236) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813353) (lf 1135002771930857512) (lf 31339772813353) (lf 31339772813353)) (node (lf 1597603) (lf 891820484734795844) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 9003056024455457079316) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 702640709660016656) (lf 14698373275) (lf 14698373275)) (node (lf 138551351525556) (lf 98961147199532) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 9002812839971183280166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 31338833174537) (lf 6715425574329711493144) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 100061195894838) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 9002749775282748817420) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973579) (lf 95668450738216) (lf 9003056058540317540434) (lf 1140973579)) (node (lf 31339638579221) (lf 927827290380140572) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 945832893937762316) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 7748380189865518874644) (lf 1007735) (lf 1007735))) (node (node (lf 702645114753925252) (lf 107215269232704) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023593) (lf 1116992771199516712) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241445) (lf 111057050501194) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 7748398213060121411620) (lf 3522847) (lf 3522847))) (node (node (lf 10537312397) (lf 79169937834000) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705568800) (lf 102262098051116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554371817700) (lf 8560054936911655288840) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375433) (lf 1044926379995136038) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1677795335) (lf 3473789) (lf 1098979471933538360) (lf 1677795335)) (node (lf 102816082649227) (lf 837753101091291160) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515496) (lf 9002812825677532119052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9346855575561) (lf 107214463729708) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 837755297698627612) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995575837) (lf 1098983322371915796) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521))) (node (node (lf 7896026202252887867526) (lf 113262784577614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 5637767208) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15638257831) (lf 6124949611188743929864) (lf 15638257831) (lf 15638257831)) (node (lf 3522857) (lf 828752497564123172) (lf 3522857) (lf 3522857))) (node (node (lf 1564827) (lf 963849490866470928) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 136347495596076) (lf 125357547602052) (lf 125357547602052)) (node (lf 1076488969238724782) (lf 8707691939896383438856) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3440975) (lf 7305793452179133595690) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 7231952437086679138354) (lf 1335435)) (node (lf 29140078370853) (lf 9150287705672744402968) (lf 29140078370853) (lf 29140078370853)) (node (lf 180326886850568) (lf 819754093865517108) (lf 180326886850568) (lf 180326886850568)) (node (lf 16309182643) (lf 1062924286098636808) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 107212584615960) (lf 8707908145663846449220) (lf 11476770955)) (node (lf 16040452267) (lf 1116976278525345816) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 113257214541902) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 9002902897670079692812) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 963865988708352046) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 113254932512808) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 1098971775352168490) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 7748542319452104507412) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 138546787516456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16644907236) (lf 8559955857719852957704) (lf 16644907236) (lf 16644907236)) (node (lf 3473719) (lf 9002920925262728740900) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9002920932959310135346) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 927825091356885016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 98963563380788) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028069) (lf 9002677717688710758412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000833945388945089052676) (lf 89620667007004) (lf 8560235117180634153034) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 85767544438812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108003719927611542) (lf 909801897895477256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020102025499227553884) (lf 6567779561946705330196) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 83418980732527781374738436) (lf 107214598144054) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 927840484519739432) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 1044942872669356095) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 7231871364596804927524) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069837) (lf 702640712344371216) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551351476380) (lf 981883680853491756) (lf 138551351476380) (lf 138551351476380)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 891813887463702584) (lf 9597689991)) (node (lf 57728185999397) (lf 810731503327019032) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893198023) (lf 1116992771199762486) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 9002758782482003574796) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 107214866432040) (lf 1099008059235991644) (lf 5301985295)) (node (lf 64324987412501) (lf 1116978477548273692) (lf 64324987412501) (lf 64324987412501)) (node (lf 137453652033738) (lf 1098955282677751820) (lf 137453652033738) (lf 137453652033738)) (node (lf 974943) (lf 6789167512429386874900) (lf 974943) (lf 974943))) (node (node (lf 810733705035423876) (lf 981891934036115520) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 94300641405253634983526424) (lf 102260219002920) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16443547845) (lf 115455097012306) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 6789203550022498926628) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 1116971880478507024) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1116998268757737516) (lf 581699) (lf 581699)) (node (lf 138554371817700) (lf 7231925392399170682888) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162443) (lf 6789203553321033809962) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751668233) (lf 3383707) (lf 7453376426261984362564) (lf 2751668233)) (node (lf 1053937981793255562) (lf 864774698855563288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 963883575726948428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 7748461250260765179916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784716) (lf 13086851116) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16443187381) (lf 85767544733724) (lf 16443187381) (lf 16443187381)) (node (lf 12839352759550854397980) (lf 891802892548751396) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3162371) (lf 7748461254658811691028) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188937) (lf 1117005970372755534) (lf 31338296188937) (lf 31338296188937)) (node (lf 1116998273120780440) (lf 136347495530536) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7305793448880598712356) (lf 3326251) (lf 3326251))) (node (node (lf 104463940632718) (lf 1134986279256686608) (lf 104463940632718) (lf 104463940632718)) (node (lf 5839118407) (lf 119854284357676) (lf 5839118407) (lf 5839118407)) (node (lf 1657386792662171752) (lf 8560172030501967134728) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 9002893906963499352106) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p33145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c76a5211842a15dc887800b0499483e0d081c8a41b126c848520b8946126c84940e1836a03840ff52098aa2166a3a7c7bf0e9d481e0d2869f08ee134a902c0b51756071a8f0d1e11f063b0c24a8f8487f301141fc5203879a05ac194486190c62182900d201240628a41a08a26a4070d641a38b4aa4030d6c1a2835714c947fe8ff889d06b223828ffc35b06ae22928fec5770b2d47ee0318041010547e62ae8230a373158c8dc51f79e66427424c90d2a3e31b94366448b8c3e122a629cc5323e13f5676d8fd509323f22245c12d091522e6478896306aa22e28fac529003609328f9c1f303391dfe3d8877e98a7314c1aa833f16ad314e5b8834318a547c65368a31067a2a028f7c123091947b6009801b010547ae8f291e6a3d3005c04151e780c609328f2c57f0af61bc215ec2130579478e1f58123091547868f08ec909223b2a8f0c49f09323e828efc3eb09151c664178718a3bb239c455835512b1476e454835512ad476602081970111475e1f385750819445e10b857704911e2688b8788a3ab146412087111071474e2de80ab0501474637986270d79473e87b91c284df0844049826ea39b17cc2f78538a387084404982729d470a248e14e8b9d163a8c747843d1d653a8e7458ea308763a4a886c289012611148864ea388823a2e7538ea3088e3a2a87bd1150e35308687b91cd239e306c1ac8c20a39f0cfc1a38c2ca39b43dc5308a5706822962886c3e10b5644348e351cb888610fc84d51c9806e47128e3c211013209ca8e2c54707e1470e22585470b520f741088093006e09cc3bc83f08f8f20bc3e342338ac6014411951c1823200e4173849b226644bc0a14735905e1cd2116c049045946fe1ad8632846b012411a51bd85fe1a4c0cc808d0c920ec41c0516f87ba11240e1913922de46ee3e487378f621cda8dcc051046146de70a8e21092e37f28dac447089236228d9d1b30942125470d51b39c2a126c71051b18a4a149c35751af8a3a147c357464f8b02193a8d6c13b039146ae2a8857701a546a62f483c701b20a5a8d3c6f50d36171427786bf234b18048d1c87110e6211a8d0c5e90b8e18028cac6f707ad0c2e10a830b2329467e2a485a90422024c8ab8271233b44543ac519b8f221cc28ccc0d30de11a2e34586f0a32f0264138479190d61e428cac04d0465464e8c9825d04ae3cfa8c9cfb904a63dba8c8d1910a9a152485151919f1215147c54315878a0c528c7c3e700d203c4208424b842e01bc151824aa31b06b40d48432a31721fc3c4474790e61d1a8bcc65522f1034e35186a10a71033e067800d01a5462610b824aa30f028421a464f842e193a5d5c1e501fd276e4ed82ab175546162f482390531460e0508436a30315448bfc5b10bb545f62ab917b809208c28bcc3c5047217a414c81e9062d45de34f81a5070d45d61e586ad0de10fde02783f6a2e7187c09682cca2e3183c29c865b0c9545be16f84a3022e05128b6c355068631328b5c543044d1c564368714a2d3043c0435167807e043c0655165808e075c0ae5163822203328b0c83d0eb9457e13090eaa2bb1adc22685d2a2b7148428d840ca2b31adc2508634a2af083401a828b045145562d385cea28700fc8a151538b520a242e751518192453e0e881fea29b0e440ff514b8f8620f642d883ca29307540ff5143821a03323bcd1430ef11c2638488550c69451e3348175065945160898086a277027489d47df8fbe450e43587c0a2830444239513f802a0034043513d8fbe21ac3ac4225806e0844142854f044944ee00a800d0136043c042818d03fd44e62a5803b09460fc289bc61d0d5a0b3a89ac49b02320512899c54d05ce08a2898c6bd020221c44398726a25f1d7c399c8430e6544b63ef886b0e3544ae0b2865322530624893c67f224b1d044188866a2470f140b18655062e19fc3cc887f10b9057e35284e282b3155c117408d82be003c0ac408b811a002c04551218b2a447e34486f0823f0fa408f45d58aee0c74035824c8ba3175428785d0a23b169c22085d2823f16f40558434823b047c08e81fea2371e44435885287f70f941fd50f58bea11ba3b6c21b05f243d2388c7110ed91f4e41787d2a2331b8c301887d222f21fc42247cb90d61f7a380c7010f951fb63a5884d0fd944564358778a22700740ae43fb8ab60fea1fac3e507e944461ed83808f9b08543e648038e12200a3e6c30504591c1638287cc86030854180822ca21f155c118510d88561c343be510b8ba61f7c435883a8ecf21b43b351098aaa440a883c3e50abe0fea882c21504591f9e090815c8e1b1c343f3477b8ece21b43bd4231842a08c2881c3e507f11cae3958e490aaa394a3b2c86b0ec9440610a8234a1ff048c0ae472b8aae158c74845e1909a1caa2eec5e10a3a177287ec17102da009a87dc6a521f306b4271464f80de09320f6c1ed03ca1a741c486bf0f4e21fc43743d987820f62324c64f0a3e192287bd0f721f20d4c19d8a64a1f343dc6298339150143de1a68335069629b287ac1210c2a0b32879d0f320aa10fc83350f38886112482850f1835206b421b50efa1de41a42259050a1df111421f9058a1db12742489070a1d7083411250e988ee25b2873c06700d607fa872c04702b9438e87190e5005600bc71450e5a1c6363401a8d72a1c700b401980391ae9) (ReplayFast.packedGroup 6 0x6b42724c4b8bce116a623c581081d310634d84d4986f1ec443c4c2d8a920a2c8ab8c27a2c2174a605c69d224617a41368bc3908a462c3d3923f052d2d1e34e86bf03da21bc8c5829695e307a40c04a61836e1ab427249e9826e0722302cc47168e30dc2c88c410c0a2bc41d88c2d178617242ff88510f7a298491d820b13d118165a38c470b2230dc3028c2d24be1ee442585ff0b922f0a302cb47188e164461b8bc30b9202ec2ff884f0e5a18144f4820324a518165e183a5184e2d1c6238c370b9216442ff88470f020a3c1368c0a8bff181436985fe988330dc5a38c470b22312c2e286f50c0a213c3f7884710aa310457892470d7e1a7461383a324b931066238c4b0b8a13ec5e180bb08aa0fbc620525f840a48ea605c2ab181549766168a61056d48ee37e83d8988b1afc36c860098771cb43dd4a618dfa11c461d923b0bce213c42887fb0f7a0f640ef820908ba29841ff84c31889496e4258602a4b306840e552578d4a139292ac5e707fe1172929c07d020549463de8850a49f02ec2e48290a49b0724925c7470e7549263a087baa48f13d46205245832607fa921c18f03fd49061ff841ea47f07941c4523da396021a269c1a30d3611dc269523b88e2311c61d92398b2248de2f38602a46b468408052338fe61c92918c113011548be2f58298a45b15dc8f3522b820246843015229820617843a5520790061f12902c69b09a548068d186bea3ff1dfc3ab51eb809a155c88051cb80be01840ff51c98e161d528e2c1e902012eae5d581caa38307c441c51ab81fe18048d0c72f10a1467e00a8082a32f15448fe519581b604028bcc043220945be096861f059d45ae005801702b90a9e1e782a6a2bb080c9025151808e45428acc21723d544ce1a29178a2471bd48d04c53868e448a45cc54522b122162a2915c9107141c9034881888a472a43fc44b239121f68ff88b890e748046294871842e46aa436c3c1232921ae10691c090c70f748e2485b8516467a426c03b22dd20c62d59196905f00e48994821841a45aa3dfc03f22d108861068220852f0f1c14b4273842209ca13ac21104e909c61088270885f0f842174317878a0c5a120c20f048108fe107823e85330f1c14c442b87c210aa189c3c506250a561e38294844f08341134223841a088a114c20d04510afe10982be87af0f041eb43d587820f521e9c3c107a50fc61ee83f088ff0f8c23f440587be101223dc3e308f5120e1f1848288fb0f8c23e44d58a0e135222dc50b08b51d463df87508f7b1efc3de47878f7e1e1a3bbc7bf0eed1d0e3df87428e5f1efc39741f1906207c2405c83110151d36418874c8fdf20c43f747fb90621fea3d8c83110411cb6418872c8e8320c43a040098f6200223b1c7b10ec51c8e3d887228f2b1ec43ca470b905e1c2a415c82f10551c864178720900b20bc402484b909a212a3fcc84d0ff11f6e42687da8f1b21343c64783909a1e0a3b9c84d0ee51e5e43187969027218c40947d990c61f6242ac87310e12076439881c901321cc40447eb90e61faa3d4c8730f511e064398780906b21fc41a470f90fe1c3a40dc87f1035203e43f880e8fe721fc3f947a790fe1e9a3ccc87f0f31210e42188549053210c41447a590861e92413c85b104d1f8e42d87e28e3b216c38e47a390da1e8a419c86b10651bfe43586fe8fff21ac3ff46e391021b8a41cc8850dc520de44186e2906b21f43714519906a1462419c8330a311d5e41c85188eab20dc28c41f18eaa07c23a8c75703e11c3e3a881f080131c3c004470b8e160022383c70700111c0e38180088dff1bfc004438587860e121c3c3c3070d0e261e1838889a7141c26944ab8a1212aa254c509095112b628484ac88b3142c22c445d8a161172214c3e1085110b61f0842c884f0f84213448187c6120290dc21924350fe61f283f8a3cf085c8f351ef87d647ba11ac215046908b610a822ca38f16ac8e3518d87d246328c1c3e9230544e61ee9138a2af15248ab522780ca456a89bc21b226d45de1e1917682b308540ac518787d2461a1fbc3e507ed48960259102860301341805223809e0fd2154c3cf055108be10a822e84f7086413d427f843209fa13ec21904f90fce1f283f288730fa421c443387d210ca218c3e908610cae1e6832a865f0f341974331879a0cc2243c3eb090d0e7e1e5839e849b085c1264249842e0922127c217049d0a0610c82808593086c16442cd84360b32247c3eb091d12261f58488848f085c123440f87ce103a194c3cd06510cb61e6832c85a3086c16842cb84360b2a167c21b059d0a0e10c828288230f9c208440d87ce1032204c3e70811102e1f3840a886b0fa421a443787d210da246c3eb091943c61f490f0a42b0f9c90a51f58aba45ea8e9c21923a514de29b91f4861715841854233842a08ca8b9c21b22e5451e1e69146a443012c88445d5842e175290fc04f220d466e08b82bd2336051239ec8630e79092e2c0824a8ea71d4c0f8521d83a607fa3b8c8630ee1205e41888168f3b218c3ce4fd58f8e215a76aced51fa9486e14e80a304fd1dbe8c5876ea4331cd442b52178afe15dc34b41b5836a057a153c6f1054e07fa90ac06f0b021042909c21b0d4e1a8416840ed81da03a40134fc5802614841184ed78a52006c8c4448b87d6122a76aced51dae128c7e24ed58936)) (q (ReplayFast.packedGroup 6 0x210c31a86b71e5d509e17582cca84b0b4c16e82cd1de5508e16982db059a412a98dc6692635508628e851b08be1034a0fc0150869507601e8228a21702542d38445221610aaa0dc035005e35f295dc2f92575506690383f0a82f1d9c3ad5415a80619eaa09c01d0199504634982ff0c91503e0868084a81b0814966540b8222033aa02c6cb2809502608d860d0901501e21e85a70ba50d7e188835ea80b15649bb54038f7a21a2a00c6fb0cf621a49ffc7bd07ad4ff637d83d6812f111c431405b841e025c02d8008a7f714742968646a7f30c2432453f78d624f0a9fac45f08e54fce3b2823ea7e316a42e753ef802a03329f6c5270a3e166a9f5c00f27d3007406553e787e2452c2e753e580ae05f404053c38a3e4f0a9f1c4970c654f8603293bea7bf19d431953dd801e007408880caa7b70a2c87548858b5222129ecc4cd085945868b085cea7af002c28d9102a7ab158c8bd53d380c64ef29e8c61323bd4f3e0eb80d0a79b1a3c2ca53cb85c6089a8e3c5ab23fe471a9e4c00b04610ab61e783c905594f1e29285d6a78b156432393c38a5a175a9e0c51b0a4a176a9dfc10f277b01040cb8084a24b44940c253bb867a317a9dcc5b1230d4ede4218632a6934d2459c470b81261c2a9dac00b002e056a9d9c6cb0c994ec604980c0a75f4e8423f53ad805e0b7441053aba6a622e29d4c5ab08554e9e2928434a74b115c07a8472a7471d643b086ff0e6a02cc0a253a1900a1d82385c70b0ec14d8601c82e102fa4d829cfc5b123054e762ad83f6a737005406553998aa616629cbc0950ec21c84061539588be047a9c9c11301094e46257938f80ca103a9c6c0990b5610b29c5c55f07e54e2604a80c2a70f1b2c2ee538587be15ac41947a18f421d040c253838ebe210c317538187662b4a9bfc6130c8d4df62a9868f0c8e149c2cd537b8aaa0fca9bcc12d0c3e0b429bbc5b10bad4dd636683baa6e70f3c1e482aea213013c88453718e3a03029b7c8450c054db62b08230a6d709f413d851d001a08c29b4c3cf07920444156521987960f3c95151bf8c16045c90c82bd0f261e4439a8853237e050a90cc343068a050c90c8632a6cf185416553658126030a38ec71d0eb94d8e04f827aa6c3050c8978820a6bf00e40a1912f044d4d7625791e2a6b712bc9acc575081d4d5e091815aa6ab08a4319935390861d7a9a8c55f07f14d3e3058632a69b15541fc534b8c2647ba9a4d349067a0d0c52c5349944a0cfc59d5347879a0f3c9a2c063048d4d0e2f48600906b0f0c34e8834a4fb1bf4105927ca6834a3c875533f87d6255c4ac895d12be256c99ec477084a13a485e52af8c3a4aba99dc69d0d7d4ce62af9224a66f194c33b52b181be4ac299ac1b70d5a138a61dcc3b07ad4cce0d093318d3a0e1a997c66706614cb632b8167062d4cae13692a4a653059432984aaa64f1e743d5532589f649d253ccaad24ea29e2991c5e70c014c861a381630caa0c5a98fc58d174148de2c79236a63b171c361531b82ea12fa98cc6530cf54c5e74588812116112c86341278256049c0ff53158b92171460253139492171452253118b922aaa987c2090dee0d2c1eb530d879606ac0ff530b80f64b1a979c16725e54aee30a864aa35b068c27691aca3531a7c8d452a984061bd405b92a88b3f20d495d459d8b3a146c2cf4bab84061cb43a68baaa61300fc0645229a452071297dd2fb03620b22983c05704814c1603d8188a5f745cc97d82caa60703c423953018b760a0297fc1350402072297ec69b0d7d44de16791370c3e138a97dc61d09c54be60b68328a5ef000c0615177857645da97ac12105912d1e1368b46a5cf0fac1f484e0a35309b48d492e707114bce32b8314a5e318ac09d8f32a5df492c0e252ed8dea080c2e380b523554a6694c87f6a5d71d443fe5233a4660402974d27303954b9e3d4878aa4eb068434e927503954b9602b856d23911c3e1e187a70e1e0e1c0b082b906594b8e06092e18e461f2296fc70b0ef9020e8e58082a5bb01141fa52db8e7a1edc1eb52d98afa103a96bc51d0a5a192a96ac561045d4b4e882822f001a147413f52d18aa6192a967c20700f20402966c3d903961d343dd52a98b8a4aa2965c5570b354b260d381a9004d4b1e0b18188a58b184c8f152c38b2201f42ff91a102054b060ff832305514afe40e87f4a57b059495c52bb908a1802915c59100fa48aa95cc189256f4a4c08052b58ba6210639188408cc3198437852b3884a4ac62f5845aa55f186437842978bd60a5a956c04d22014aae01b80c2a55303642f491aaa54f1bac15452a583421a741c452a38b6609f2950c6f707b21afc94fc8550f694a7610580b924f94a6e0a68149004d4a6640984aca52f01ec080529580960fd293dc6fd24f54a4e39e8728a523079493e528f8ec61f22946c1f90339135634f842509a94a2e87e832ea513037c22e52878d5a139a942c13703094a0e32b816709594a060b5832ca4ff011c065527d87b230ec07f527ba4be49e69288600986f171437a84fb03461a6c21286bf186e135293bc81b0e891d4e3a38752a4eb1afc939c74f10f549c60d2869f071149be0d284d4a4db079407c526b82d60cba934c57724cf018c8c452658aee4622931c55b07e549860cd808aa4bb30ec1ec525382ca0622923c6f707b148fe2ae822ea247) (ReplayFast.packedGroup 6 0x14ec28d87570012016c1738f9a80b7182408c851d0a76146c02d814305be037439a8805226a070c20b80768287147428d817b10021f8c0f684451eca10d422f814283db146c20b8f63081a508422b8f65012a169c215417b88fe129c2078143882e3d8a06ec85701ba1cc43ff876681bb215c30486330cde19d4336805b0c6a1acc45c811907c644d40a181bd02f205ec0f688031ece1e4c10982bd01ba0afa0f6c47f094e132206ec59307061dac06e856d00ae08fc28c82930b520a0c7ac40dd8efa0c5c3cd879f0f521e341c485a90512024c28c82710e0e15a406e829880b7182408c83e31a12341c7b582df0e220af415f872b10ae18d431986f30d3a19bc3b388070e6e44d40a181c1037a070c0bd86bf10ea21e43ce81f103da016c33a83168e571cd489a81c31f511c463c98791100a214c3b340098a76146c395800904c6096c3888f7b1f9e3d22388c25b04c6182408c851f0a3a14ec28d8e97082e1c44167892f063246247b882930536103ca108f4f094e3dcc1088289106211fc402877c9d2f147c28d82cd049a24be1758f3c8e23096c131841707c61c443be880508fe120425384cb081e10dc74b4711870602cc497831923120a6c7a740098a3614ec39586090232147c28e83e300120b4c17282cd059e1c44403847f0902129c265840f086e105c74bc3831ee23e4c7c68319071611147a08f5312d215b414491c68e230e0c187877f0e22390c49783191ef602cc1c58f4e925f0e0c7a480b307163cea059c5a90512470a03bc47f094e103c7c740098a3614ec395860902320f8c059885310ae21643ff873508fe44d40a184a702fa103c20b80771ee20bac00440b38a3614ec395860902320f8c31986750ece201c39b91350286070c03b800905d63dda004cc31125e02cc00447678c12046423f84a7081e1d9c20b8f928ecf22e420b8f8e8e5704641f1820d05ce098439547578c1204641f187570ece3a5c7cdc261044e1d643b0875f0ffe1cd44218f9a9d2f3a5c7cf826304b6391c7208fcf8632093274bc6090232201c74b847e9f3f0f8c304876702321cdc388814302fa391ca13830f06323904721c56d260d1d9e16982e705ca0b341678e551c8e0c3c18c838b1c82390c107856d04b6015c2d491d48eaf1d5c16f82e71c891d5e304811907c61d9c12d82611c82391472a824d2312084c187829b057a390c3c887950b52214c3ab858b0c653a5e253840f082e392a3b3c6090232105c3b3847f0902129c265840f086e3a5c2668e988ecf201c3ff876310a6208431a8e550d6e3942381c1190a3e14ec28d8029001e002c3818e571b1609843b38e770c1a0b6c11387590ffe11fc253840f082e3a7a3b3c1191cae09849b08e871d761d9c1758b409cbf11c4206476784c20b4c16682cf061e0c641c58e5f1cda15b402b82870482505c87547038232147c29d8029001e0f8c7cf8fb11c4e0834130936120fa3f3c8268fd305a60b34167830f06320e2c7ee901d0ada015c04982410ece1c0a7e9cfb1041a389c395c72b044d3f3e130811900520b6c11387610e6a05140e190de9f3f046428f853b0052003c7cf8dbb1f9e455c3b08735028a070c7104fcf85160b4c16d8de91f9e0b3c6e6838307160954a158dda9f9f0b4c17082cd063237e203ac095088a1bfc03a80c09f3f147c28e853b0a3600a4007800b1f9e3f4c2228f9f2842105c7ca4fd382320f8c4b484171f2a1034207845f08ae129c7cf80950b4e10ac3f487e50e6e0024401807708fe050c3068f6d05a6115c167838307163d74886845f1f3d3f3e08c8029001e003400583e3041a0a2c13090eb26c21d643e587ff0e560b4c16d90070006015c02c8fcf081a103c22b84a708fe11f428b84cb086e3f4c835c44508553f3e832903b27463f3a7e9d06b207e3f4c9d1c3190599401e3ff87650052003c006800b07c61bfc049809527460b34167830f082e401c20784a708fe11f428a84cb048210dc7e9831920d5401e1c59006a7470034005903f086e132c23e84a7081e3b6620b903a8e571d8439a814300ee4e8c5bb44018a3e14ec014800f07c63b6408c840121c23ebc75c8e2505161cac385c20d0052003c16982db05c2508c825907b06320b3c7ed838b04a6015c80d870b21d51cae08c802922ae1d8439a814503864372200c1190a3a14ec28d8029001e003400584011f5a388c75b82e7284a182408c8029001a002c23f8481094e132c2078437216e432c02c809525bd100630481190a3e147429d851b08021cac6c394290902132c21b8ea5099a3ac2a14c2e7284b201c39b8763028601fc11352df85ce0834304811907c61bfc004873110a6201c7cdc1430c6611fc0bc9428880304641f1942d1b6e100416982df05ca3da47bc82cd059e0c641c1838b1e8e3d6c10780570b520a2404992df23851006a168db70c120464200847f0ffe214c45c8fa6880350b4304811907c6129c2078f9100b250c44b48401284a120426584371f3602542d391c8a84b201c3ff873710a6050c3198179284950c62268fa6a85f1cdc0a1542d8c120464106828b05ce21ac41781790eb21d7c3ff884308fe18cca14c4a7284b19b42644ed99e6a3cdc7668d9f1c7650a414582d305ba0b8ca128ef31e060b3c18c838307163b647718253285716a4875919d238550a630491570ebe))) (q (q (ReplayFast.packedGroup 6 0x47f22b9c5710ae61bc21afc25105aa0d7a215c5770855512632a8314a88f0b841728dbaa88b14a42908594a88701b4205544183e60762a1fc5ad0aa214e2a1ec579081950ee03481fea87312742518f2ea86f50dc16e82db1e3950de77682e7207550d6a1a904b05ce3bcaa1ac2dd05b63cda7e5c419082a3f2aa19c1f728634abc16748b384120612458c8b1116614e2a17c205041608244cf4801904e2002174c2bb05d150ae2f68538a853171c37a8600a84f036c2f3845ca84b18543234f41807a3d02a11c09f0501507637386cca82f182c15e540f85c22c5a181c561060608ba9f3c561060e08ba9ecc5590b664eb29d9c2e1044d4ebe01f93aea2230bfc88853af80c6503a8b4c03f00c645a22e1c4cd0b861c0a8cec20d105e467441847d38fa61d829d6c6cb0bb14e960eb927e8e17010c11842138f22084c41982bf0b421c2a9d1c1d701194d8600b82cca683098411345cd907a1732983c12105f24592975c2d322c94b86023815aa5bf15649d9447f892210ec23f52cd8ac201241839100a55b0c14116529186964b6c0c2462d8d6e18b28a5c3dd093a22148a5887ea4b718a465451ff87b60ad28fdc7cb01b915b62b6805704b608fa8afc54322bd47562a190ea8f9b01343e651c98b660a028e3c1972461470e975845aa26b0034140512b822647ea886c121059d41ae2d985d8a00f150c01a82289fa71334a044fcf8c2a048417c82ce9f3f4d949708862906f218441b43fb80960fea7cdc28926c93e3e1ad912a9f1b147414047098e121f127b3c43f07e13d9629382cc9e830fc4947941c910b0a244424f23a85e1f22790c615059d3c6e01e934107e124be497830b0d993b1e22483f09d2f04840ad4e3585fe1b3214bc0df052d38ce6ec83d69c5b0f6c15b4dd9a4b61ee26d8d29f0d79364e03180889b23048c2474d8f824612226c0c55d1a0f0bec1174c47808647e24b4c2e7044d24be2ae92ac900b15743bfc30525591dae2d884308ecf0194205475789f602dc10186f525224b323aac65302ca1bec1ac83d70f6e1cf44098861031212b420b867e8e57151c9f3471180de311a386c12723bd1c2e1c182808e0f017411f4703812a110c9ec466f851620ba319c2851bb1173e2e782dd05be36322e7cd9305ce36a22e1c5170901162e29682808b1320143c9458780a20fca2b4c38b0501146635284de88ff133464244798b66176a200c5b10869016e2de843680a3012c0228051009e00a400683ed08ea157c2ad85550012016c8d98077801a00a402d8077080110ae14d91888803126c24a8eb480ef0034014805b092a126c7d5800d0052016c03b849b092a437a03bc00d0052016c24a849b00ee14ec200826100520a2c87587610e421d643e590c9080703749d2817a8803105c24d8495284242d21f1c45701b901de08c851f0a3a14ec28d83e321c23ebc75c8e2505161c2c03b417b812a11140604077801605ec8ab87590ffe1d941068119005200341f180771fb6015c37f8093012a406c866843709961004149823f0a2a15bc24190b9094e103a200c00d04fd01de005807682f7094c7ed8077a3120a4c14d885b2035016e02d8f3709263cba02dc05b1b46124c6ce4075832a07fa02dc51d0a76016c03a817b0a3a01dc2498f20850706b42734077886a105c249845f1e2d01d603a8f3909263cc203ac0751da2124c7654075888a0254130828b21d61d643b087cb0e4203749d280c080b738fc2498e388013147429d851b0052003c006800b07c61004004805b00ea38f47148e3f041a182403b87590ffe0a0c71a85a7106615ac719840f094e11ec2668e38850710dc265847b082e129c2078e3283db015c11f407784c2147c29d93ad21d62084716828705a6050c71540758a3e147429d851b00ea3ce47678077082e3c6a03bc2610c1210342078457094e100c77a81ed05061d6479187ff00ee10da201c2610c12046c9d793ac8507025413081ed0eb21f2c14184431e610a0e21484cd1e6107b68758821050a0b4c772814387160b3a03ac51d0a76146c1f180751da2182420b8ec5081a103ca1084571d8e169c22280dd12d21c343aa85890982322203ac14300ea05ee792843508be105c78e407584c20a2c875875d107a1d8439087590f9608341f180950b4e111403a81ed08f210b20a1c261051643ac3ae883d0eb208341f18609028605ec0f6c5a7088a20cc2c385ce82f709845bb844d1e41050e3048261051643ac3b0882b0eb21ffc21b84cb08f6129c20784171e2e1adc22684fc81bb02542d3906a80ef132c23d405b8a760f8c6d08d8d1b4635cc304805b22ae1d7c42186350d6e367202dc20d0a3e14ec16982dd05c6364c6ca82cd059e0c641c1838b1b1e36442b685a923fe02ca004c51f0a3a14ec28d8029001e003400581190e061824004805b1b7235d403b88070ffe1dfc42980dd05a60b7c6d482cf07060e2c0598da681bb36e430488b91b6901de1f1847f0902129c265840f086e36bc6d8856b012a169c22289690806472202dc60902320f8c02d8d8900ee120426584371b0213346c2407785ce083440388030ffe1d8c4298821105e18d4319858b0b86146202dc2e70c12016c40387ff0ec6214c41085930c65016ea168609023211fc24084a70996103c21b8e0b1c26025420192de8013182408c851f0a3a) (ReplayFast.packedGroup 6 0x55b602580c8aa671bbcaac9533229955ae094838d059155a6034840ca9e7194c1ff94f30959559e2db827eaacb029c0ff5563a3ca093aab0c3070d99557e00e8156a24b0d1c892555d86b25552aadd4690cf955662db827caa2f02eca8b51258de6449261cc5c70b9230e2892c201026e18948925557826e2d02310c63d0c41552e103807b08394cb611c932c883b0ffc0b292890fee1cf43ec88130306107424c84a8aa8b15c42cc541586ca55128e8c5270a5a17da436c2090df621b427a94150f6a1b5c42a91d089ab142c26a869f2a95530e10094c307ad555609b820909f221b4a61c7b70f761cf43a694c2a24b058c32a9124aaa70d2c3025551865a0cac0b89188a82b0d649878627282954ae27c952aa8cf1be431385c528ce19e23c9c7190f25553e2d685d8aa9b085c10d832aa987530c0c2554b903a1b8aaa4c5ad0bb550ae2f8942a8cf71bcc312867aaa8305d4aa4931a81a3004c01080d0a9f75504a7d55498c3e0cc2aa3c04702ad51be1a0946eaa8b0b0c94055439f2210547c355418ca6203c42e867eaa7f1524875418b8272062aa9ec58d0b262c920c5c6290315429ea388a37148204ec50646818c26192a33ec6810da219f2702ce05214e106483f553b835a0762a9cc69d2a6f189435e55358c52189c5c95533814609faa98cc990c5230e295fc4d5257e4acaa97c139157d4a6606f8167253154b6312862714b954ae35e9273a4e60722a94c62b0c09549e31386251681202e27a83ef027218ac36084a5101621e2a92c4f50c561b0a94cc3ff0cae4a62404c4f507de04e4315880903093f1e7e58fc6aa47548c1ac834d146d548e51d8353176954862c98420aa3f158c2b090a2a9d71bcc31294eaaa3b13d422ac3ef08a9202625288090e75546e09b81cca497492c0c05125a24a19eaa8cc38b04f9545e37986272a2b172c27d81cd24e61b0aa89c2c1228d54460ba8330aa1f50d4762841703b5542e0b384aaa94b542ca528aeeaa1704d409b8c3ea94b04e45855471a94a51c456654a5826a04dc5dd543786d61a5aa1ad435286e542c7d741db83b65292a86c3a105a20c32a36c58d28d9542e16f82e71ed154261d283af059d4a6694c845caa0f13a4212908aaa0b1b44a3e550387de1082a35c6f928d51fe60b183ff0cae12b440a88190ff21d0c92a81df03113a3e1f784f71d1d53ee0b294faaa0304dc45954ff89ca137c0d891dea9fb0fbc27b8454a5df04d497754fb87fe194c25654f990aa217aa1bd4351d993b16a1b8ec4a5df08049778184a9ef0ffc78454f587de13dc09b8f0ca9e707a422e4f7f8832105c7bf54f1807a0fc2a77c11d02ed53b632a83470cfd53ae27a86c2a9d304a40ff51298caa058c89450efa1de3a1473c843d1cf9539e7118e11088a361aa72c56f0809538e21e8862a9c306dc0d7848ca9bf05d419754dd807a089a9f9d3f30eb1536e75b8e9308263a72a6cc02f006a3622a6bc6250d01535675b8d89082e3a7285bce23213e105485b47078ade1c1aa69ce8b1102432ca68d08d088e4312a4ec1292939533e102886ca99b20743da54cb824e1232a64c03527621c7487554978d2a525aa63c1a325d24bf22e7c6950b39076e10e85cf1b460b6c6f441cfa27a10b20e6c1cd03b6073aa62c03921d5062e34088670e82061e0c581dd030d530e0f181c8a9830b9c2518f40a97f0e2c1dd54bd96de0d045aa54bb86b629faa5cc06b049952de5178b6f067e2d520a1c2f3028552d67d68db908323e22a59c59d06ea022a7b1c2df1d793b167ca8ec505be3d8aa58cc870b8e322aa57c5c718dd52b63c38850a95706dc1cf54a980de4622a53c2ff0d260e02a48c06b29214c2e2e385c91701449e32a9127261552962e78dbaa9470f5ca01867ea4b7189c92d4e0d9c1a38942098e02a94306dc0d683bca93f01b425b840ea93b0e34167549b9e1e50e479b50a987fe10942e490a8a9331bcc313867aa92f1a4c2b2539b80164e6aa4ac34b163552267b794891b55524e1a98b16a7d3011c9f4477b8ef608faa48c31d0499523e04e81d501a152362618408a33f00348cf548b87fe4904256880f0fad522620a8f70a907520c58f546d8df251b2a43c02d1b5952161c88280a9070ffc5915481868e0d6c58c4bc5978a17145db547f8cae51f61ff84aca8f73ae471d82df1ce951e609082cca8ef2c645938347144551d608e8154a8cf519c4325087882e106484353e983ae4fa40aa5473824e123aa38c13915b151be32a867ea8db1954a35c5fb0cfe51a64308848a8cf212c2fd5465813e0332a31cb2516fa172c5cf546188c2461aa2fc06508190afe3058117057d030e0a280070185517608b9416a8b7005413f51bf85ca46fa9efc53f27bd18b62a2862ca7cb095c9f253478612023298ec6f526394c2e103930aa5e313e49785159a68e4562a1fc571287d50ce09494329e83153c7a053418a864d029edc03527b54ece01c93b2a75b15649d64f67806e3d9a337c20d0cdd3b1e01b8ec6a80f151ca035381875e4e02959c0df256513560d284d489a713b42695185878e4612a2ac28928a9457e017915e9c87096c721541b807a506aa2cc205248d21fe1ee887e90630844418482f841a20baa2bc043221d515604985a904e1514e182815ca8a304740ae544f8082065c0ad544d80ca4762a25c5530d1e)) (q (ReplayFast.packedGroup 6 0x7b4ab080188e2b15c40bfc5570b3100660f6817f0b3a396400c417f8dce190436640199c6a0ebc2f183b32b3e006458d8b25164e2abc2c68dd8803338d4acf83af022207b47b495c30dd600646bc8ff329460fccad9841901033de41438ff0803338d4acf83af02220abc0f685f50be617bc7b495c305a61bac3198f3d0e2a528c1f994b529b2577411387610e320fcc1d983af01ea1b9c2f186cd16d20bcc426801902fe56fc04054a38dce19143664e599c6a1674ae18da49c6b07b471a4de39af239646f18fb49aef361c12c8d76a8db28ac5b3833f1699494609b94c29fe71c547f9926b2476172458d8b2706822c6291dcb7f16ce0d045a64ff39f9217247a34fc99636288c1ac8b269f2b3e5471182591b953e5613182571fb13da614f82ae9e873da47bd8f431b713da67b48f4304a2372a7b4cdf704a63efa7a1c25d04ae3d2279ecf7b1d0a0a147f94e59851639626f1c2892bb135e66f18d789cb3094c72c4de385120a2c6d34d7f9afe3f647d682531c4535fe6bf8db904aa372a6bfc2611e791c5e92895a083db572c0f6959f075e570c2e081110bc61bac1d984712a9257942ae8da50e2e1c545b4927b109a2b1c1048341141649ac55a4b6995722c6c5b380bb1d1e2daa426d5a924751c5e2f18717109a2da41028b71169651b45b74b69956a2b1ca368ac4909b178c37594df24d62da4505820915711c5e2f18717109a2e745b78ac516fa2c945aa80bb29462db66bd84191cf121363aa8b7128da2d2a3aad5a907a51c5e2f186eb29be49ac5b48a0b15722b1c3aa8ac08e2b2e745b794bd06b249ac5174713aaee5522310c07f031115b624e83f080330f9ca1e8409003212bc310853886e735fc2098d86847f106420a90b883db044417d82fd21c60bac1d786cb0766570cae585c10d620b4c07a85e32a9214ec28f855b055e0a4c2fa80e5053e07b40bc84c306e655e4af6823f109a15b4ae7862f8b261644653423f847e575c55f8b6b24f62e3a11fc62f01021c4c38b87150eca210c3ad822723c23d0c7ca823e8c5f016402b8fcb1f8507b616982fb05d60bf429d851f21c607b431784c12af257b45b6884d9c1a57bcaeb8de3109a2164af1876304512db603f856d2b9e164454e462f8dd6571c264456dabd63f1c1298f691e8907b628f853b05f60bf487182d30bc62db433684c12b8a57b4abc81ed2bae2afc93d8b6a83db07b411391e12b7a2ddc55f80bb164107b63ac81ed0eca15b47e58fc88adb1c1c2b690b883db1d643af8765108618dc3178ed50a2a07b25b6c3330bc61bacae38b6914162ae45638ac104121d525b4cb69173a2dbc5178b95040a1d525b4d27b14522dc45b48b6d0b1a1be4a7d55a9a4a256a29d4c099275106d60da8400abe312742488e1aabdf371c6da82551c3921366dd8dad1aea36344268da8abdb1bbc3864f699f5e3e1c766884d1ed157ae72982531cb957a612e82531f81579e12b8f4aabcb156caa455e3abc20a146de55e19aee09546c355d99ca6096c7204f459f4e096c7a24ecb9f423b2c24d8faaab9f3b5412995ce9e8f28ac5bf835916cd3cf67a4825b1f593bfe77c8f07092e3bfa6d2cf3d1b9236dc6d282591b5537267a3825f04a237227a3d5d91be93cf679e826304ae09747a34f3d9f7a3cf412d8f789f7b09841298fbcabbf151c2a08facabbb150c2a4854f213d576e2bd82a32311576612a8dbea0e35764251849920e1576682d849b20a5378e31a86090c16378a7cac5150ade18d47ca4f439e8657447a555d7abae365c6cd84971b45575eaeb84a30932386aaebce03093637eaaeac4991f49574e30586349e7f3e1c79f825b1b5936f66eb82551b7957463048634ab9f3b5412d8faf24163b32ae6cf831d86126c7c554038b1e500aae5c5712b9315442cc54bda97a2e72ae3c37f05d65442ae2cb7d145e2e3ca7a8ac4ab870a8c1d782aeab83164c2c88c949f6b3ed412d82611e753ed67ad82531f6935e66bc82871ae939661438e58a0330a1480c46339b1218cc6dc55bf80b2015c7e64c278516309aadece49082a392aacbc61f2b2d56ee2c38e18ab7300e46cb52b58b520a2404992b5018156de2a39190ab6b373c1438daaab673f9c1438f6eaac31b9cab04e358dce38d26ecc6fd1bb2497aad8c137151556be83c828b1ef156b62e495a8a8071beca0183d6824f049c24455ab8b1a180a793cf27092e3c32310c6e70dd61882ad4c6fd0c01569e0908156ab4b09b414a55a3882a3a6aad0c6fd0bf9567e37594c98c821a5aa24c6fd0bfa494491d5273850a53223cbd2730d7d0ba63cb82e881e711a407953178b6a1184218508fa892078c1c34e8b8a3e0b42440ce8b262e22042268449211d500ea01867cab3b45bc98d424180ba09024f4c4f913d1566e2e2933a8f3f1e343cf5319a8064c624ddc209040226eaacccc2f06763152acbc12d091956566fc841520b5564e0a7819ca94719541a094a2a9cb0174a725591807e0212ac7c721018156362098ec4aa7f00d4a9f558b88761124752558982ea1322ac3c6fd07ad56160918156ab07171486f55819d9e0b7c7b5557f8c2a0b32abec2dd1de9528e37d94a281c7038c038557b803a0b3aabcc579081155de28d851d0bed558e37786e72ac555d62da8434aae7427486e8413216955c68588415213155be04e809b03fd) (q (ReplayFast.packedGroup 6 0x229c013569d8b1e099ab4dd14709915a66b4c9553151d5a661a6835914b54b6e10492da857b046c15e56978b6210daa77d4ef03fd4336290853311ca25cc4b5897112ea25bc2c786250c8e4332b4ac62521b95a4e10e8f6120660b6c78955c18a8e15042a590e08e3b57045bf858d16f902f601a82290e3a02f2a5dc357297531e6554835518f15a462e485cb19514c5698a8c010b9632aa2cbc52b0a46165ab47c52f0a42175ab46c5250a3a1652b0bc2192c2d3ff61e6816d29d23a4e32f832c9cc7398c7fe8f89050a3a4a94cc5eb2531174e2d485d2ad1702848a1484190824d92ae8c04d221d526610880930dfd4fce24b8f671faa5742821c5510bb1120608c849b0c121202778d0431dee125c778504389461264821477b81264fcc287850d0ef609c29f9d0eb27e61d64289911504e14fce9f990eaa11f0cec15d86550d3a423c42e9498a11f1e643d3908e85d30ba43d5527789d6220a40ec4ed235a49dc4414811903a2042b44c3cf0be61bc2b43c2f3228d5a162ba8408acaf00fcb2b52e9a5d21af2b41c55f0c8d4a7e35e929f27f95a062ac85d6acff163433b567d8a122c02b3dc6110c2643e29c7c575271d59e62a98646acd70fa42ac966aa24f0d1c8935287836e4a1ab3bc6a90d5614e2b3ac76327b559ce2858507193959c6008802302ad557e006955eacdf0a6ca54566d905213fab35c5b10a71597666b965d19a632b42939390acd3142c28380990b5610bab24d6532c925952b33c01702ad44f689e842ea797097c9e556659062598e14982b0acc306ec067565f85ce4d02b27c50b0a0e593ab2eccd719964d74669565b89460b9c00056558a0e5952b2cc5070a12182423d48018a0e142430484932cb2200423d56598a0e1adc24984fcacaf028401352078a0e142424b8609240e218ab2ac6b709f9481e903847aaca7142c28385a7084d594612f93b2ac9f0254214564d838613fa23ec5070a12046423e564b885259263e58824ac8f048c01342bd8c1a0af2b22c5a70859590e0218063010d50ae31c863f285559061e6865f0de158f610f85c71ef53e3e10380791f1d016e055805aac7701bcb1e55438cba1a5aa09c00f28253d867b082e705ba3baa7fbd22303b137467fb8ffb082e374207dc1e901f53dfeb1d8f7f2a8558fe4e2807b144958f62c0840cac7736dc6d684131b5d58e603f807d13494c061c993009ec33b0c16f8f60a6ab15349aa5637ac6e262c4ce8629127158dea9489890c4e24c2a94c6252a51185e30d86170de13e0e2498f82ac6b125c7d05633991630c43138c88ac6315dc126460f8c22183c378531984161bec98c83d6ac5f080c05a81caa45f037c917562d8e8e1ed41e9562b8cb6196429c562987ae07a43db873d260930ee1058c3aa8d351a4ad5512d8b8e41e21b6c36d24d505ee0bd912d01b930ee61d8100a60b081c9825249a492561ab13c6d107ad58960269104ac471b7430156219c520b7c7224f639ec63d32273c21f0521121624284e69f3f112c7cf561f881255e4b0dc57d0de156562b98594aa6b54d4b0d5065ab2a4192b0ed0fb0d4a4b14366520b8922127486b4ff39fe6482ca4d561b8c0a2e443158ba0ac3316345a25617842e0aa2b0ad1d30551584e105884caab71634aad95aaa54f4a9c198561180d2102ab07c5e92b55583610583d8abe716342f495f3266d1e262f482990f1256aa866d0cd21ba133486b55ab8df256aa3c7c26d0f1d434e275847721a549762f386f90b1a180c424884f10264972a7cd4f90d75582e0b5819ca25f1c44154413d8072089c897813cac133c54855849f2101581e84c8495212549763fd94f281f3082c92e80f8ac0b184c24356038b1a19fab00c8270a093fce7f990a0abff0aa415955fd8bce2132afdd25d020557e62f38146abef0eb415b53c78a364f1aae7d5cf0c0557d610f858f06a20f6c7bc55f3a8d2180aaf7c065010d57b65c8858d171d500e1ab9402a98f080c05a94c6abcb16e42184c538b26314a93cc5af0bb11e3e14b92b10ff61e3a0a3c6fd24f20f520a0c54f093204649af4001828e00040a054b3a9660adaaf1c5750b31577e2a885250b5e1a2c2cb445b83ca116a9e6c571279957562c885feab9f51a433b53e5805a4f92ae2c54f2bbd56de2e095b69377081c4dd55418cd25502a8fc55d2a3d4a262f59288a68300bc9a053db8a924f6aa0ac6632829570e3529122a9bf19a4a6f54a98b0252a2a30c5b528c150b624d942ca387142c8e1533f87d24cfa960c3cf258156fe7418e7b082639e2adec5f5055d48ee1aa8bd8989b48ecade8c4d18d956f619e835718b131361a28c4ca87b1194a1e55a186aa0d5c54f4f479e8e56f4ad08c6cab7b0d5c1ad8a7aab530a2c7a74fc19f8209547be55a186aa2a3a7a8c5710aaa1662731ce6305160a247a84e639cc60a1c724556184ce1dc43db54d9931e265423b8986a0333eb480c8eb68bef15c42fb54c38ee61cfa38bc2090e2d52f62ad83f8a96b062492483d2a9470fc4a35c4fd104f209c3e153ff815213640dc401982260062746c49b1d193fce86b84991e6d3da67b495d51da13da624b84a31d91001e0e18145000e02fa7a2cde31afd39661a08b509c6b163ca354c51abde3d1413082531fad15ee2bd82488e2f1c5cac34b6998a20d0c53f41ed8dfa08249ff88508033) (ReplayFast.packedGroup 6 0x259437a83e507d25a3c4ab85c51c02384c991843f267f213c39680fc989701f444748a587d20fac452851912bd2296447807d09962584b68895901b65b5462587fd0e5e040410388a509864cfab6ac02500360084009842512a95b4e00d8013010d5b462fa83e707d203c423756cd87ca0facb66909109363c32b66c3e707d6582420990ab09323c5ab04d0cf09323cbaa83c4950922365a4bdc3e507d6366c70a849f1bf525e61f283eb2c120fbcb66950712f625e427496cf88ee4242a83c3ef07ca0fa41ff950713195b361f283e707d6420c84084951e1158261f283e707d625bc4b3896d08ee0ffcb0456cb8d1e4b42973c1ad25cd5b261f796c4ad8f13d42748998ad8b0f941f396c3a1325b066fe96bf882e420ab5ec3e507d222044b556b787ce0fa406c80db2d6d5aee1f383eb02c60594b5c50f581e243d29f9c54b27e55ae64a0931b13055ade4bb90f512395ad6790916f0252057aaedc36b0cbe0f34196832b02e2576c37856b38cbe0cac90b9550ad63424493190d08c37186c2434ff7a52a3fdaa89c6d70d7d40de1b3951289af1bc426b9036a0df3c0c82b849920dd5abe22f8400ad5b52841ca91b0abbb0b041c0532786d2480a7b0cf61264d2d2e1a58339169557162d685af0de12cee1a98b3a9f13529450e813b14bd3e1eaee95c51f1214f47c356ab8c7218fc29c52e390fe00dc97156a7812a0302b52c54b0a8241eab50c6132cd529f61328a7cad27161c1fa56478aee580ab11c5b32845580e0b594b8abf757ec4e1807f134557ee03e807b144554463349510a64f5a4c7c552f3a0fa5a947435041857645dc99392f28013112c004844d2059377e20b8ddea07b117cb1d50378c2e1232777c0a508c610ca004d22300123bbc9bd8ef29ddf1134afd841700121114777807724463bb2777d2231ddd01dea10845f2206002c00693a70819014622f840c8013002400783f48013588cb018073237204c4222844b089a1704057807726f640dc1f9938b07ea0024028903ca06b157c3264077ac46580c22690372c0604c422285c1015e4dec03b83f300a350841fa80512082105c81a407780e646e481e83f3271601dc1fa5037a3be12bc81b937b208940de20b9036ac47147c1f95603889a57ee96e8de4aa6b0b4ca9a436d8cbe0db2acec20b016a57eaacdc6532c05505e31386c2a58f56748a348338a3a14b432646ff867e4b1a11ec49d1d8d083e3c8820f0c16045c41986ff047a505aa13c52d091949f695782d0a46702eca06521d955a13ec50f4a9b8542462253ac11d02b605740c7921c94d30e3416841038082591a07ec0fd03be040a456c6f90f6e1ee4430884b0f3f588c33f479b81b649f23c5c20b01b648cca1342c38cc60cbc19882c307011dbe3c0878a84cb099454e43858dae0e1a132c265135a2904b538a19016a080c54385c9258628b214ac25704b619fa132ca4105560994527826d14ea0a5454f83a507422a8452e86492a5a0f6c5508295153e2a7451685c70b1e0d4483e907b278e482214ac265052a0aac5278a4104da0e8453a429585560a545508a4104ca293c13696b0852b0a5452043138dea566a14ac29515390b1e05d85cb05210a561ed8a2d0b8e1bd452e821f2d4e2864b5586b104ca09ac1de82ab149e0a54534833704720b1c35f92fd0dae1a6454d94a1073e0ae4189879b0f02493c54342c78bd221dc4259428852b0aac52785e90d625a9c1de8a2d0b8e1bd4b55808d04ca09ac14a8877109616442fe42958cbe171c37a8a2d14ba087c35888ad115e4c7435f92fd0c461a6454d8697294245d40ac839f058e50fc76782e52c790996132838515425aac1558a4f14821dbc1b5865f145a2a7437a85e90b8e2d1c53a83a114ba087c14a828d0b0a1e0c34b88770c464c723b7ca41070a2a84b5596a714322a7c379876f074229d495287a710de4cec2e38a9c8edf0e145508a9f0de629041558a4f14ba2a7451685e90b8e087c2c78294870b0aac1328a2d14825a9c3b783af06d6197c0468a5d043e2a741d2838528561e7ca56c15927ce1a5aa15c27b04fa0074b50479f9d7a3d3cb2082e50d8e3d721c2d6a714320e9453a81a1145a290452e821f011a197c1b58a4f115a22bcaac879f295a15c40ac95511d7a3d3c15c82e5070a3d743d6942b0f1a0a5c54954ad8d2e4f9c7ad479f8b2228b23b7ca9f153a28b42c786f9149e17a452083af14ba087c14a85c9150d0a5614694ad0bf9099654e96ad1542290453483af14ba28b419b821f2d661e7c36e85912d5e08e414a876f04c95ace1d78a5d05765ac61d28a748f3f5ab45508a2d14d20ebc52e83370f3e5abe1558a4e8f3f17a411c879f05295ab6b568a40ad575a9cb558a18ad5b2a742e396a7143229a451682ab149e08e42f482950f161e043d4828d254a087c53a83a114b95aae27d8a86ad4f5a9c54e56a98a36149c326545b8492091c292945aad4f0ec455083a3148229d4b538c0b149d5a9e1d88aa11482171c1d68a5d055626b4516821f150e02e41488781108e5752b52c2891fe95a8e07894cb8c2e532a07fc1dd01fd559613d80a3814655923cfc79f062541c61b194de9dff41c477f4c538472314ab50c5250a5a0b3caa8569faa4e2d22b19d6330c0a0d6c59e5633869e0d4c5bf5531ac6654a4a98495592ae255401348a99152))))) (q (q (q (ReplayFast.packedGroup 6 0x204493b4283910e25d444383e707d60a0c98d89930d7a234c452898b09aa1fd44cc888308ee207c4099329113622ea3fac8870d7a4b9c46944d5a5ce5b1a141c8870d7a234c9738887128a1af4469898b114a266414184e912e90a0e4cc82830df2266a141c4d512520a0c2f4899a8507141c14187f5078620e440b89891326130c45d8c5311e513563fa83c32da226044cd84d512e90a0e1f483eb0d321a7c141899891373c6c4c546bd910e1af434e889b12e91af6443887b0d7926460dd896490f721ec27d84f7131521ee4ba84f912d51af644388a5113625d44b586f30c4a1af4437887b0f4e1ef4a2c80c912324cac47f489b83762594443d6bd078622944c885070d3e38144438837804a006c010801307ce0fac4b886f91136265c2c688170ff653cc4b6931b098624fc4548655106e53b2845c6f90b1a449a443ce0513221a7c28383c3114a0f9c1f589672da224644b885e90df216344439118a10b130c0424ff5914a0f94238944512fa25dc2c683ef2131381629080210a5e0f9400983e90bb638127e9c085288a5b227e8c2092b0d3c6e2618edd914a0f941f583ef21225364a22858d2131267637d835924a125fe45283e707d625fa4cbc6f907ce0fac44d8839110f194c32a888712d913562f384d4932325bc9768991132a261445283e507d251141f7858d211a110484c4991932a261445283e5288a0fbc2c6909e931311dca85497f8ca61954b5c497387d20fac99e48d1a1a2426c24b90de914b26242998521288a3b74323899d12e6265c97388d109f200941f2801307ce0facab996cd02ae065c8db96c5083210544524973931226444b9897e9dbb5af44cb899112fe5af44cb898912e725cc753c3e507d213a421283ef2115384e6fe8e07082638724c8d4451312006c1f2801307d611c44b984e907de5b2404284c32d9e2642073c3e707d2039a702d1631101312e37c95f28feb0f9c1f586530fe9310675e8edd05ba3b9a3cbc5c70f2d1ec61a7835b0c09116e3fd87b1084a116c620498d8a12141c4c64c3787ca0f9c1f48e0492cb148429783e507d2177c068888092c7105c20c90808feb19543fa496187ce0fac475931b11b9039e073846e92bf0c1c32640d581aa5ada4aec3ff2511256e37e860292b3009400d8021002622a24abcf7d1fea0a1474349558dee0f521e0c3c1078e0324486494784120f4a49ec03d0a9e10eca0c8fd290fb0ccc901892d10f921662a794dc8f2b152c30582bd0f2a21649f1492d8cbe0caa48ac11323d9120e284850709050d7e336835e91f7153c78d477b806a1dea470c8eb07fe239a463c54f21d5226e2f485e712325b444b34891a3b62392447c4cd271909062b78240906b0f4415b47f5928a4c6c4c9444f91c220d44b296bd12be223c4ab80c9122a11c44ac842525661fd43f5889b118e13c444885c11896113a44dc83512ca5af44af8957019224541d5894711364afa470c111111d226e274895a911f032415a4453a56610943fa87eb08a520d64ab86b112c25a3c2e28891015e20d446392e712be13bc064891507d2431c212895908e2258444786f526864c8c99f483592ae258406489152552223c41a847112b120d606489150bd21bd427d83e907d6142c06f8c3712be4a1c4a3831310f221bc3fd8835127a258c92a84c112b90326b6880c9113623841558959118e25944b085e70dea23ec4a3895709f617148d2831291f72384064889b055625944b083eb07d24a1c4af88c70036004c01280212da2256461b895491c30324155889b118e5b444ac83e507d25af44ab895f084a13c4b69489b81920aac44d96d112b225944b085e712ae469c973895e9137032415583e92b86257c47d96d112b225844708fc525da226c4ab829b0b9210947ce900f02220a14753489b87d2570c4af811312ae17242128fd11f3a094c709489187ca0fa44408956911b576413095ea910f4c6c49f45378b8e4cea064c0c92da214dc44d9445112622642c688910bce0f9c1f588a507fe225498d84c3111a163437c888728d253b2483c84b2b5522961f283e707d642c48428491215914de44c96d11122148429483e70982131c44a91ed110e22242cc83ff00fe164470440c9914a14dc06448f19f8a0f941f388ef120e24dc10f8f7e8a6f4b9c29980250a4214bc2948fc507b60ec42ec83a3075a1abc16788f12bb614dcb1e85990a66148432692e72a8657d4496563d8a4214bc2ec8fc5120223a449889871282262c19b963cabeb00941f283e903ae513c44090cd9b4a2392496c3e507d6478477f8ff3219a0b8c12f88da91e314cc1d88521075a193429783a30bb23f1497383e507ce0faca229637125a075cafa91e11dfe3fcc866825f2636236c47988f111ba423c46f55f5a88a3f1448088e91262261cafa8988a19b0f941f591e11dfe3fcc12f88f311da434c475492d87ca0fa41f58881288a4332064c8a50042004c064892cadaf1be42c78f8eadab1c9c3c084e6ad7b0fa41f58518925b24b4976c5210a5e176a496d6d107ca0fa41f5888111ca259c46480db12e2179c7e288ff016a4bb44ba83af125a087c7288e4f1c921244b5e56d39896422a92cc0b724b124f61f383eb0caa194c49e931b12b94c8e1f283e72166105484d48a5914a2382625c3ef12b52296b688959111e5b4c4528c4b12c2) (ReplayFast.packedGroup 6 0xf9c1f588af116222d423b83c112f61a5434989631fe51d6e2c8807f1b3d1d4e20b904e8caf3d84ac694348c67104c73d459f847236fa227c0e70ea6226431989430cae0324068801b0026022445b859f02c61d6c2278209031213042388739131e25f4407947e8eb71484294859901a20dc447847538026006c07a808711de195c3198529049a03441f283e70ea61a4c34a8e0d0f161d6c7048dc304aa3f146d7478b81a21a541f28dff1b8209547e28dac8eb7195c1f584131c2e125c4c347538cae004c00d80f5010e14a4064852107ca0f9c6f58ded082616646fa465781a2131c32b46bd9f8e3f2c20b8fc28caf22dc03f88ee8c670344319836b089e0f9c1f5931b0192195c104898f11de059403f94b48caf18cc068801301ce006c04486950a420d9c88083e507ce22744518f7f043e227a319c0e70b3f23bc45b80c9003614841f2852900260f9c044859900fe37ac26acded082637d2269c41508324182268d5b51bed0f0606483e507ce0fac82e9053082a37c2127c6571311032626885210a52166406483d1049e0344299852f098211c41e096bd098e22d445788b1115625cc44844d1906a03221e0c0c907a2093c068801b0026131c448808909a222ba073c4c701a10326064824f0666006c290852900263b5c2cc80e7011222747e28da481cf006c009914501a23f140648ed706da131429085290b320ccc010852f07ca369446c88eb11d2237494c88e704fe0ac446a811101ce552447283ef1cc5093e12784d301a205e419985210a5216641e0865f0c66167ca64889106aa23a4268c4d12d910f0626985210a521664199801b049a3f1470290cc849f093c1998533004a0b3c26a83c101a2197c29480c92aa118ce290852907a216642cfc0d10cbe14a4064869705e65542269c11309a5135626a88db0672237226ac34f068624aa269c2b102f25b4406483d1067e0d548ee896111120ffc03d878b11dd133e6bc8632884b1e8c3ad43c38832400a127c24f067e0d5446e824f06960d5446d824f06aa05e40688333058224b41f383eb26360f441f492870706167c47683c32da2148429480131b2616644708c37084a22421e1d6d111cd0f061aa834b11b50a0e32f832e849f113c1d1824f11960fac1f49287089e0ccc35e83a3049e0e84141820107820d3c09a88f311da23bc46a84f30d36068c37a8796878308041f583e9250e0f9c98d898d0a42004c22783a122021af4064852f127224d448683c111ee24cc27981a302ca0f0c4458ed711b624dc2ec85c702263d0a1e1c0d90ea658ba141c94106860ce446d424f889e0e8401281790026055c35e83eb07d24a1c299852107ce1934127931b050604e41a783c311a6233c466862b08ee3cb21e1c0250026055c29985210c9a4bc447942839272230c49a89330402068c26988230e9e27a2127c5330d7a1484326802502f2004c0ab80c900360f9429483eb059a093c76a828306720c444618ef1026e3baa141c533004a0b3435e85210c9a05e40098157128a2314495862b026e3bdc16a91011da10616314834d2631034606880250036008400984cf098622a41f383eb099e4c6c1e180d1050622944a4896b09aa24fc1d58163068e2324100813709da068c9268184903f3c5420a8f0a899f034445283e507d6133c40f896b12ce25b4b68891912e2511437c858d2be6424c24e90ce899f133c40fc0d112d643a426a44cf81a2133c1ff896c899f0f0cb5e898d01a222941f383e907d642946a490ab09aa133c41b459f9dae237c160887c89ab034414183e907d62524943896e87870f0c29985210c8e034414188a507ca0f9c1f483eb129225d4943862512de51142759572878725ac068c3eb07d20a0c0688953250e13541e1899509d23b7226ac0d10b3e25f426a83c307d60fa41418953250e2654274801b0026130c7e9459f81a20fac1f4828312a64a1c4ca8ea70785135622b83c301a20fac1f4828312a64a1c4ca84e91fe903461e188a50a66148406886472d1e134440f88390b922422268c87b09ea135446940d18a4214bc2ed80d0878b43cc74040d1878a0f941f48881075603421e2d6bd07860a0c4a884e925da13441e288390b9223e2268c3e507d20fac85e9091087a43421e2c5210a66192c16983c305065af44a884e9114a1be423b8887078a195426885c910bd13461f490c70a0e1344212894b2da2167c489488787ce0fac4a7931b1275217e47c83a911ed20e61f283eb11a1207e31295828feb4264748844321190f0e48088a50fea1bec1e1898b07d60fa4141894d250e261440d83ab1195206e0d184f124651fd61e1898b0506253435ec3a5089d0f0e1e186b113210f0e29985210d62191c1f583e905062534943898509de232c40f83a72c6d0a0e14187f510720f0c2e5890087871fd414188390d7a25fc45286f311964b9c4c284ef0d3a0f0c937881b10de4bf21e1c8cb25ce2614283869d078610944bb96d1123a261c2cfc5e90b3d207e290852f07ca0fa4864881f213920e63fa828309ea229431285330a42221c32383e507de427240fc43d0bbe437a3fac8a5050614cc29088870c8e0f9c1f5881f25ce25ac4b786250fea4c6c869896c8feb25ac141881f114a4b9c4b7893f0caa1fd44b684c309d61bcc4ac83470cf6217c42a9538903f1af446447f59312)) (q (ReplayFast.packedGroup 6 0x5aaa081c013020523460099656919f004cb3b48cd80264b22465c0132c552326009928a918f004ca1f48c580264a6a461c013239921c600988708d73004c8cc469b802645c2069c01301a514e600990fc804f004c01344ef802614e222dc4ef0bce171437a869b08b621e435c4089ac42395a011c0390c160222008c0230022056a460c21b042e0d9c49648bb9e06095476048b785260aba291c01f052622bc00f82930562044c10a8523042e14ac2cc8da4916b39041448f3a91633ed46de8da6915f0f6c15748ab841252d2454c3db06ed229672d82551d05228e0fb86f09143124449e489f8df2566a44ec5432795226e2a993cc90fb21f46e44889853e222244cc03d118d225e0948a68847b152c11e489586d2582a242c5432ca106c60d884849127027c98040ed80260a4c00f80ec800f00cc003441d8bd61072448c54d2859062e1a9818a911b02eca8a488b840227a2444c5b72a6521b61a9886c910f1bcca6b48838c261c3243ec25d1f7921ee10291ac90bf1beca374839834a46a241bd031001239c2411c5230a62176a40fd663003d20462c786028f5b3b3c16b8f6a8f471bdcb06479795e24b3a3a2cfbf20f209547bd46c184120d5401045978416561a1b6d5110991009610d8217043207cc0fa92a6803f009400f836c870b2234af08d7486fb396c72382531af50c560fc82a88577082cafe401f862a14c415d801f086a044429885230bb60044881888086db08542918531042e14ac10c836d0bb623f44718111022616647a2436d804a0c5623982bb81e217d4b0b41c99022220a012c025055d055603c8186804b23d446b836d1142055448781c9004a2444011821504320d0c1be83db0576242c1d688c1062a208caa38956862b0554487836d11420d0c18a83ad11820ebc4938163004a244410b8309123604dc27c8ed304a61e5a18ac3ad11820db445081c9042a3df418483151d810df61c28155121e0db4012891112160df415d4385924a0554487836d11420ebc1d689270d8223020aac3db06da228410d82172a22247c0b280251222008c10a8219002224b419589250ca20e1449383b1075e23040aa890b11ea068409a83531d824bbc1428ede870b24940e4802512221a743798923070a0dd447a4385839221d4430967e86db086c10b836d264e243a1b6c4c706d90dd637a85c70d750db61ed88d7124a072410a853104320d1449185970b1e3de47f8907b275a41e414388f485770aec1b64315826e246a0c0c20700f206020e4c3db062a242c0e489270c4e249401289110436085c496890f057623d446b836d8436085419b821f1ebd07260e483b111810c560e483ad118107263d1892703920ebc48541c9862a22840e489250376008c00882d306a604d40aa83db0436085477482dd1d810c560e489250f46249c01289110436085410b83af12160f6c901890f11ea0cec15d8f5f043e235a0e4c7a3124e086c10a83af1216072417382df026a0b947af8375114107263d18927075e242c0dd80251222086c0118215042e00440ae81c906ea0db448782bb1d7e0b8c77441c9923600440dd80230c461e8c49383af02ba242c01289110342086c10a852311420c5410081c9093a440c7b043158e8a1e9c3a4879d1216009448881a10376008c00888a102aa208c199836b121e058c15d838506291e8e0dd87a30f5a207c48d48238436085410b892d061a243c4858339057604d4774481f8c46086c10a862b2ce2242c1b8830c8f5b1e8c01289110c46086c10a8375123613e4315890b061a23d409887ad0e9a21e449185378dea14da3d6c1cd0176245a3d1c9250c4a246a3cbc2012496483a012c3a100491b06892891a804b242c1d188c1004a24840d1802300220e9449388f509e61a6c3cb88a102aa4bfc09a874d10f2249c4858535043608542918219123619343158c411da20a1c3604797874a249c48583a3118214d401185230022246c326815d027618ac1ed821b1dee085c76d9203121e0c447834025836e0092367c5ef05511b0e36186cf0d8117f613685e9178617f222ec3ff0fe6203c22e86dd28f91e2e09b813915d514ce2fa95748713069434f8389051e14be3c187ac8a5312bc38845218bce0082227c29b055d0fae52f85c714c50fa634286f087cf028493f43e5a77e043c89d806100be4542073c49f093241b206ac65b0b050346022808681931bdc6d883d481130b749aa402584360864356839e80431bf4719401b84124924459401387ce1484294844f0b320f9401081790026006c0448fc51efe381406480250b222392064c0211c0a01fc472402581aa03240688533004a0f941f483eb1bea385c7088dff1c3a1244266893d126226146f38367250e0b42010c0250036008400980e71c0a22a20f6c1ed12b50f0608982b681ab039c06884c105a60324012801b0026056c29780850f460f043cb88932d7601ec98280d5040e4ada297c4710026009416980d10f16056c260844f0a4214bc1f383e90bb61e8c4bc898512d625dc85489828f470b4c1f483eb250e4b9cb5e83bc8f171e2c06884c712291e2e00980d1004a0b4c263815b0982240c480889f02721e2c23b89052d7a4b9c4b288fe8f2f0f9409c878b0f2e01ec44a8477112d1e5ea838d9c8f170f941f383eb103e25ea1e0c0d10a66148429783e50a52) (q (ReplayFast.packedGroup 6 0xa2c6fb51ed84c6097480c8f5b9ca60a247ad51dd84f63c2cab24da791d6369c0ff51db9c0a550cb0f51cf8812102c28d93c8a39b0dcc1e182891ba1470e1e681750cd207fc1ce86f0a3572894514834d146146a65a48a3306a62e8279ecf3d23520a24ad451a99c8e0a1c73051a78486009a8d2c65d02ed4666aaf93a4a2ef198c94047a182c61e849905171814e52128adc07b1369454603d89cca29b12846fe513b8cc60cc2491c4a3124507ee0fd819ca18f0efc86383baa24f15cc2cc50b18aa242c288dc5510bb5440637c867e9ec3152c2a795b71f613b162a986c72b29076e7628f61082a076a87ec17d028143a688d88b88b7f1b942df50d3a0b237dc20a9062a19b4534ab250c9a48a467a863c2eb073d42de3658559216357142ec50a98b7642a22dfc5bf0cc51ab635694aa9e17005478550a9872609f2852c61723bd3e26a528f8915394246475840ea11b183c325851b0cd5421e87382469ecb421c880800b001e3d9420650878a36147c9b0840ca1031a94af28880a0c3256c440505da9fe121a827c6630de140c6372838f065940961b3863b0d2d40761dd801907693a267be8f5f05be3b021b9ce8906e61064ad15005865e0cc417583809e4f3dec7938f04a007197c1b394c89ccb4414117800b1cc93fd61b292809fe70cfc5ac4fd3a3ca0932725ce4b1c913a267448e91082e35f27e5c31f0de13f1e24f89649f8b259425191f68cc3198433284ee9c97392c2098e529f87106420b90812112124c8414fbd899212e40ff4e9f9d3e3a5420a8d8a9f6b149478d4fa99d2a19d47484f9f8932128c7574f938c2e1c327b8ce311c7e125c71b4f6b8b964c427accf59093e128482d4f59a0aa128c83b4f09893a3c026ccc24f0819199e3338f0f1b3e105478c46678cce10642098d988ccf365c20b8f088cc7199c33184ee9ea70a047a2c52d05a13cee2dc86f09e4f0b6c8124f238c760c3278dc52d0cd53c567b78f7908263dc2785c01d02ed36f608e81d31b793bc61c883b49dbb0e4405391c89db71b243784ed78d1a1bc273dc4b50de1382e90491210b5e38ca6e9cd7b1cf2105473d418d8032553a036c06d0319374685b90871c02104c70543c39ba23b5c1e18dd29daf104c20a8dd68bbf177c35084ee9dab232c34b4b6d96da3a0a753c0a908013a7632f86969ccb146c1264e339b621762704d07d20ea12847824e058dca1a5a6e4c9fd13ea18944ff4dc3809651926dec17703fd36c646586b89b5f156c2ed4da7896e102a0c8c1912add364eab780cc9af304840134d49820a07fa636cc6d1a92269409d899e9a9304dc09c89b898db26b44f28135137d30de8e793b0825f07d40fc812e9787034c3664af1947228d451f9299148529a61df94bf0619030e0e180c30ec127a646784de818700cc39a87210185266e37484e492d3153401c8968933300d4b5349438516250a0e7c5a7039d265e9d894990e35265678f82e71f2d240e4818eba93274abc166443989ba10e2462c8c513263a74142900493270a1c1458e64887316e421c499189b6228a4c7c39d05012636ab083d69317233c27247318d4a06e22e1c119038600cc2e187310289262604a8942930f391c7bb81c31d8123167258f9305123d4a25ecf591ca20a247d441d1a042045c780418d897a4b62065c047031a55bc46280cb03a2472a4c2c3cd02d607fa4c1c5e92b49260622e936e92ff0d94ac9497d8aa2578a4bdc38b22dd231640f956f008e231406549798de223aca1e497789f2254a4bac62509f21b0a4b9c54f29e103b607682a892e30a6c472496f822652ca4b6d4df091525ae16f945c92cf00740ad488f8876223a4b2c96512ce3cb424e8f0a92cf12442498f1292cb3c9c79949638cbe50da4b0c58f06b619f24adc435086616e427148718aa221c493c49598ab220cc2ec49538de654da4a8c1a10d3a4ba243dc2052c5a21ea4a7c61728e525360e89474929723ac2064949806a00cc76041438c2a050a4a2c1792461250e8ab803526e12506293851f0b3124fe293864a927b0074140493b85123e7a0aec04102b9170e3e587ff0b8524e689c87c10f22045c305945d0a9644e449187c5068e4eda49bc2870ba524d6005824c92670ec415b493185360ac2495c54d05ba574a494c60b0e11249e2c68591158d24962a0803b07e1248e89c803b1e45248608882b0923f21642a7928f29e124761ab93ba9237036c2f385c7235523d610488f492330b4c96f4917ad3231b453d83531851245696b86cc821b043401f93ef010d244e296851f0bb5244600593ee921f0f2c353824e921b0fd41f9800b22b5242e2fa83cf2d45242617f9686920b5604173957c920738f41738e548c873aec142901c8c77190c31d84ee8e13152c24e84470d6e1c2443149019c8e3a1c16e8e6e91ff0b9c77448fd8dea17149a148f99e9a0a247b548f785123ec247ac165252123ce1d182b28eab17143aa41a389e6068a478c20309f64962477c42302c6470a476c5530c9923ae036943a91d313cca6348e7816e2eaa466c8cd03b1239605585bd04fd238e23882b691c3179c2e4884c85d30ba48bb40ef81de009a0d1c1a3240a5334a6748df872a0ee246ed2c72c76537a46dc6eb0d2d2366103807b11af48d4ad548d5809e4d5a469c5770b31093e2bc961a8393072412740138026) (ReplayFast.packedGroup 6 0x2ec05c89beaaa72bfc05a89f4aa9b0d14533554ba6d60e849695311a3ca4c42aa3d5af1d0554e683c84191bed12ee25d870c865f58ec1975537a8ba0b32897c5f5225e43d2a99c6c7211a1bc2a91cb2716320cec58b5515a1521bc2a85c33b1699541ea838d7a9eaf3d5c72782891f4509e613c82a8aa0f3a0c1308e46979f0d4419b8bcea9e717d487a80f12c2953c64c881fea8d351a4523834514710cbea6f8409288615f419754e988f2552415454dd817602e44da4e5b8bea396aa6cc65d081d01b6195806d0651535e1a38b4c9cb703c41544d779cb635dc13182571cb931661a18c58a99f0a6c15783a1265b09f4996827aa3db47b479e545b8536516aa66c6f1049e19aaa64c0150372439aa63c00b2ccd198e331832a9ebb155c46948f79cae23dc7ae54bf8222370aa5dc5410a8e41e2a5aca8d0b8e2a42a59cf051dbe0a2471754af8b8e2ab24b6c96d26f1396e7418d7b04b6396aa55c1d7294b4dcc8cc549ba95e31aa498c11112614666023919902ae041408e4631856e18c415746378d964f12318c10b0551144631b85110c61306e2e386f511d12d5e2ac89130c952d2e15c9146944f2d2c518833b144d2d2e1a98b5694532d2c5144a65813e296614f956694af299460d8a59067a295a60dc3550686306aa4cced304a63652a4ad5e91ef947b68f684ce91db1a0c35c860f11d95216a429428a927171c2ff54858db20dd2a40c5c706ea468c2ff54639462163451753bba7761ec45238351146d50b66f986b71bed2ed65da834f066e28e25daca2306722c6259dd45d059d0d265da834916754c2e98594629ec71ec41a8942c88db3cec21a84d908da07fa3c6c78d0e7d31066208f6305b60b9c7f254178cbe230ca0b5475a8ea103aa3fd4e103fd3da67b495cc84470954111502da05a3e1284ed69d0b1e1dcc4329100a05b427416e902ca82f505c35c547d827604e450a5475a362093aa39c0bb051d51be3638572a7970f34a2e92f88b7f1bac2df4b398c0a4f2c3028b39068e2892a36c2cf23a250c2a34d48106862f3aa2ec12529d13f1e1a18c609f8b04740ad49659f8a25942508fc6a88b320c6088c7d2532315aa1fd633145528a6513833514514f2637686969ec73d8c7ae43c5a1e60f149e4843b1cf94f2e1ad93caa8773c0c7bc82db20452d2e1a78b4a8d8b1564ae286c50bb1505e12280d49853505c614526f9e7610c24c8c99129952ed65da8a3706aa2c5a614ca5b06aa30a2094d57f0c2a04a4092926f059550e630285932c3150de79d8436a85b0cdc5364b578f620ce45ab54198b1e2a3a1a4c34f069228ea532c34f06920cdc53253bb964e524c51151e9a9364eec8f44a5d985629741aa8b40a82f0d3c1a48a7aa81347443074f3b8b6a3cea97bc1c325ed46ae09a8186986f16a461b4b3ba92a288a332c66523562cec1ac955296772cec5b853efac823f4a9f1cbb7163a0d3c51e53cfac820dda9e6c349069e29f29e5c34514ad4f268798e78a777526ca1c849f21b94ede36c92a0a74f4bfc88d537188be4e9ca2f504f879a413a9b7c355067a29ba96cd1f7223537066e08c549273128c49c523b947a48ec58e4bc7978e4b6299fca4506aa2c9263ccc79145e4cfc5b74c79a97631e297fc5250a3a16625e3d2ff178e0d0c51d53618dce00648635357841214829aacfb50de145b68b6946ca687249c588859315894cfe1ac8b9ca3d3428425090989f332c142c78b069f03003c8f44e5180323b6a726ce4d1ca23e142218e489ca310ec21f8e509c9b39347c084491f3124e616f8938987317acaa5477b850a1dea5e2cc39178924de2a48936a4731bf491c493b806e24ea4bfc16b12fd06c635481b0a67b0bbc1c5851f0a3a55ec140533b8afe1bc2948c209252148de37c9236a5cf1bcca0b51f78b5a577a7e4d2e71f91247648e8c4f068a31da44bc897061945b68b691f68b130ce45a642bda812162415e5097865a553429c4fc7892a3f1c84b532d8a4a00548c4532997222dac1ac8a2ca53f1bcc94f48c9aa9a2322993d05520be10546f950b5a13a42d420a8e209cb32e4472c8b6aa41b10f483351f794f60cf45334ff39bd6112c6fb4c5598aa2a0a6e0cff314651af635e8dc08cf31bcc313867893d3185c4f44989888a26227e2d1f71f8a48344b25323aa46291caa98bde821304240ff46618cc21bc2990c047279d0b4618683a905a14c660548432a623439c8c443b7877e4c341db46578cae2eea97fc355067a28e297ec60f25a14bc635286f0a5df4cb4567528584024a12976c09312854ba63148b20930b2614a4e9202a327464c6f552e7a5ce2f7c1aa8a46a5cf0d5c1ad8a3aa5b32c6c511833f16314b2612491e5a6e6479295bc1d51a914aa61279090a53728ec03f8b1aa51f4634440528bab1207fa4cdc1f71335170e24a85c2815b07cc0568538a50f15645405281803a100262acb730686315293ccdf320e609847bb48ab82c622aa540c60f0c8d19963d8866506920d445404665a4f218122c1c6650b053f6e1288fdaa4f30d6c1ab8a58914b229472352779fce39e41428f6ea4df0f2c0ff5259865e57741984e6b850e0a2c73552518a36149c323524dab8e0e02925c3bf07760bac35652498b7609f291ad0591cf20a247f348b59e7a133c12e8257116a3d0a919ce8105163dda902cd7b1b56)))) (q (q (ReplayFast.packedGroup 6 0x2ef65de909f0892436a5dec44d089642625d8cdd1047e15145d84bb9a39a0f0c1b98c371ba12ec66e88373256a0f0a0d9c66b1ca106be1da8391035e06cc1c691a7254d1b1637286c497472ee45de8bb125322e8a822c243265e411299dce6b099e105c4624f4587163d14a8c524ba0e637cc20b905e92070a141438902a08b1024071412f80de1024abc8525050204ba4c4c9891d611aae99a91d305021aac26f4fa78d6e4ad24c4cfa721b626248624f5b9f4e437416e904490d73d6ca41886a915b163445650198a32492a7add53d164d39ae80c8e6b1eb542e62c99314a15b156c23c508f8b9651ca735ce6b20313e460e185049e332f945f58be924ba2f82435d0b9215a3c644358f90a0ff08144704fab835243c47da94369cdb0a1c73641a397da2b545ec81a317cd0c562928245265e0a0418a4993a592136c84343cb8796264a5fbc95b09c12f2e5e58bf717f22eec8478bd4962702d458946178c2e5332038c0532882076403888cc87bf0f741ef907e9c4350bc5094de5892a414a6dacdb51c420b746f248cb8026232cb44457b849215ec8d8933a9c073eac7014e8d9d1a387412f8db4825f0aa409780eca5e30974aeb5025a78a5a0434295c491832304812494d83ee253248dc6f5123523469cd88d08447150c11149898516262213cc3c925e103a60748278887302a421c4d79843635e24c0c5e71301083e16f820ea3b74f248ed528f83aa4a3a840c6c92101409632f902491570cfc45553f3a0da419c83b905527e63a024c5c98b0a3e478a0aac35b02a94d9671c8eb509363aa287bc09326ca43dc13855b394b21bc2a78d0ed20b54c7e7c1931f2b663eaa90ac0b713b146de05b8b1c927b24f437840ef8bea03c4077518f816a2eda5dfc0b913712ece8e495fe854b0a9415941c997662ef45db8bbb177e07245d84f6fa4f23dbc224950689af118426b4dfb9bf646da74ccdf91bd6125c6f84e179d323ac420b8d849b8b0134a284db3808a161c70b8db304aa37124f4d18f242a0aa24cdc527133627a2068c06301a1262e6c781ad131552360e991ca91bf12cc25894f087970f2c16443b987720f2c46f48d1903e4fac468502b88e252326f0c4131bc1237e0ff88df0de139c673884432055549e018803b1b194e0e09184d69317478c6c7852713154d4e17e808c880307cc1c683308737029420040ef8736228c0ff40eb81d603ba114d41b0a9a08a49a9892a8ed7517493e41b5836a1daa940c48723be4a04a7f4b2f8bd2179c5974f9fa07e10fc73b4f858982130c1c04967801a259a1b6c54d270608a2176c2ed06da0dfa5a1c57324110e6e0ff839b1675186e352861a967f22b47e841c989d2072222dc60516922d1459f8b3d1686549c22d4f839f0a3e7c7c155b384c237ea05ec3731efe08fc1e180930a9a02f298fd1b71f0a0984701530382164c0a905c61723c5424e98f8b9e9f57482c7d54ac9959213e427b8b8095932b2427a8aba9f1711243fa4f839f063e2a7d5d093092642827c2cfab2c6a3e12701d0dd2132125c8674dfbabe237ec2498e02ab5f163c2ff5599a1323ac421f90c4a7ff06b427051b582564ffa844cdbb1f5e096c7a54f9f893a12447d24f8d816e03f2330c6e50dd61bb43304f718e22396a74ace5b0c9e43d22dcc5b9230d1cc612491e50d4e1cc2700c51b0a4a149c88691768e634dcc1248247210e479400a80170e6135f68da8e01089a35f2746c25d04c63e9a706c2e5047f383411f9089082e42824c7c0a7131d24f62dd8399127a49f26e3c25904c6371a62fc00f003a3e341184c4faa6a5a7c3024c1f989e307c1a6833518bd31eeacc8c7a9cb339647b84c4f983e313c19d8c769cb33e7c7468e94923b247472c41fd83ea07f49544c2ba6e6490a60fc60518560d0460f546fa8de4e62a91c8eb03fe252c075802693af15d49cc4185976e2fac4eb8be517b206145f145cd8b9a1d725e7d523179e18141a28bb0a4ff063cab7927eab530484a1854d796fe535c51555a59ba20dcc226844b2d85568e1e5933524dd51de204840b0a4a507aa34d46928ed3156260840a8ea755e419784c110e513561d98c5489a71d4c26984d489af12c426b54d99ba20f0c1438f7e8cb7196ca6c559ba3062ce277fd1df1dfd564e36383e8ab13377420c9022a9bb537455d80b5138d560e79d9182a87f12bcabc51618b5245827acc44b1bf91cae225872a9e133d6477c8f091e0d3fce7f98d7a8ea7415c3a98dea8e5700dc395520d8b521caa834cff10832373a040c08120f102b60fc80ac9d0b560c7428449089641d2742ce85088e3a0282cc6cd0d4e0ed27b1d633287e296c1a88a8e96732ce4ac4844724192ce682c9075087641a2513ca271ec62ce2ac6d5b320b1033605080cc80e307d40384f6fa0ae37ac1308f6e9f7f37dc7df825b20f1562682a844120a1560e82c9055089a39e28b0c54922c208a2ac0cdf91b2a126c6f8557f9bf20b9c6ca5329a652568453e835b18ed55f630b84869b5355f417182d91b5155f66f482d51b7555ee80f8f6f05ba416a513ca27167155ce005840ea693295c5149348a993005ca64536faa7a2c9c2c88c009b832c9459485c5163920764eb8be515aa2f9c5f18bb717a6080c40e442597d62c741a28bc886c30d84212822698ab31549b78dc0aacf43d42395553aaa6) (ReplayFast.packedGroup 6 0x160a1dbc5dd063b0ebc15b42eb9bf63f0c70141c7840602dc0e342c3a6163702038c31d021622bc1d682fb004a0dfc08882eb08e20c3c1d983ad05a6009407a944103b2069c0d6918d00e24a3c1c8936f0a42533c8b8951105864cbc28e90450822123c88185c326160edc22d45c3a17235fa1dbd0e32616372cadd8e430eca1d6441083b68a434a9cb1d933a80e307648c681ad034e5104149801f004a1c7429094cf2a220b0c997904508223c647d3848f1afe384403f88cd1b6601c2290ce6b0b860c7e58e807f14790c760858111004a0c741d7837f00320bac17d82d308e20c7ca6795111b3d0e467388988863f22bc012837f06660aa4330963b0d4a579499d80f526de26242908e711de10c761ed83bb004a0dfc08588af063a0a7c1c8839303fe0c84378431d804a0f6c1bf810b115e0bac18e8bdf03e64a9a18ec3db077600941bf810b115e0c7418f82a303fe0e544514e719ce2110c22690ca9ce33a942208eb691eb1bf447a49539ce2112421d8e728cf7254c36b867a9ed75a44a584dcb9b963f6420b8fcc9de300945ec8a3d17d2385610488ad07a5162ea8881750b1607fa64cd3151932171c64a4e11804a3dac01294b49bc72b7427b8bf49b3f009426445c39bae36dc7088d9f233a38921dbd4d51d9e3e742e18fa286632cec198437989661c32012d3730049053e3479012804b0b4401240a787620aba012c1130222029c012814d029e042c53a40e9978a30fa012c4c7014e00948f981d8804b00941b780a707660bec87182ff074e25fc2ee953b03b206a40d382af01d20fccb49853b0a3a147c14090f1091a3bc474a8f45121a4cec9b740e9814e07642ee847109863852012c3db055e065408581ff06f2009405381ad03520edc98684c308e2049c8c680e9271609fc96a86c72056198403840e99bc646e41f992632d263e2c871853b0a3a147c1408b3b1de203a47a2936f287218bc8168c409bc7378c4b2862f0fe938569478de281d342ac70a8417219d0356149801f01aa03a431d4c278a92309c9ed4bdfa6c218c2290cbdf18022b7c5f982050a414066127840ea0274fb49684fd79bf609747c147f5ab32562c3fa4fcb88de3d4e0548f5311453e9e5bf8b7d16f249745ba4f69a5e23da27c5c40b27ae10227b0c0952c893d167a290ce9bc7167438e91e91bc53d16755844d21a93bc62ce80f50e3a3aac80990cf21ae3e9c86a4dc7a146389c20a90ba9763199c1b98033176119f62c6867c97a3122c1864bbd8ed60c32317c62f2bd9029e0898111014d29a67b091908d572f441a28c048c6f3fbc7bb828720e9116e70f90b3082e436a053c0a705a3131c2ce41a3aaee5512053c6370216068c2618471098e047c053921910d611e493185dd122615640fd8bbd0366121cb05819d12ca05a46f182d1183e0f120fdc2ab074a4a8a053c63708e2047c26384c3021607ec911888108b64b149b9811d2486029c35583910371116e6f193730e3a04749218e03014e296485241fb8c6e11c408f84c70346130c085960b033a47cc0fd8169288629a41558dc728b6552c8548f4509c2369422d938b110231365968b75169a4a645bc445b8d9a0c34a87845a94d3068c0ce816903f6582c31b8471023e131c26182af053e4294534938b1102378c38e8c4d20dd29a608f8a69237222044b28de294d329a436686a107260b441da4de398fa321c641925d19112ef676e9242926b41540738f0090d7157423c4637898e16740d1886b27ce4e2c2638471098618dc7e58bbc90d7131c23881a30986042c9b9886b24c6177448993c10e1a40ac0da8ef1100a48fc8fc960b126a378a778c373285e3c649b78f8b2b3121ae9b984c708e2068c261886b2372473c5dec373239a2ef478c486b81ea21ac9118ef11f971c44a3b8da51102387458e486b81ea0674a218ef1033a510cb05817907e6146c28f94b90e1a36944354e8d9d1a49e27a9c4dd086d3bc69768dd106e654dc225844d2d812ef69b78bbc9c3b133c73184191cd5378e1d780190c61371e38691d1214926160ed8b4084af371c70e82571fad24fe6d2933b073b543c58b427f8a3624fa0d9c6a529fd068e26384c326e6065408580750346029c52c81b306d20aacab2827f073a4d520d9d373021601d40d184c7098606640ca82af014e3bc40d9839126020bfc9ba41a387b64dcc08585cf098e130c23881a3055d06be21a8880834701d40ca81990366068c17f92d52716014c0d741b39b02244c2ee93c124c6014c0d78365036506be149801f035d068e95a82931ea60b4c17d8fcb130a0bec1b2833307e65a4c1fa851b0a3a147c005800d0e1a093421a82a918a20e146bf90190032378c22681a29f9726140bc83f30a3e1c34435d33b10d53d4e1df83b5072a1b321cbc0a728ba0e5c7a9466185463f2a2c5c0a7072e162c59d44bf8cc212fa850d45d2a3140b64818f57092623da4c2c3731efe0f0c42d8dd08c330da4901926b0c3226127add5c11eb642842a2909e9eb714f429f90a29b6b3d6c81684191b6954f622388faaa6f0dcc5de92ecaa3354dc8e883caa937133c73184151189520e10f8f78a5db3dfc1e183731ba24f14976542f9efe0f0c1428372a78b134c7bf82e3047d08a616e8228835f06bc1bc52b58e220aa472d9578a34f526c5ec4c37977a3a4475b84471d61)) (q (ReplayFast.packedGroup 6 0x36d416e895285d350bc174470f8d2a1a4ca4b86cd0dd21a84157941706ed1ae671681a4839350e43fa41a5834a0ec42cf41a58766069448983ab221a0724b4d83ab034a4f040e4859d07620ecc9118c210d724ed40e986c90d3e12d472f82ad12f11ae661093c10d3e103c2048711002a01a4238846517651a7e91884d2839306949d381a50f9a0ecc36486cb03a6075c26383ab12ce47249da84c12446570c34b93c90cbe53bc80c81f9115a50bc9e281c8834b0ecc0d284c70022259c1d5870f11b21a1431f869f050209ec29285b7079e1ae234fc1a52446075c44083b3098e13041d887cd02621a7a46cce050d991c3e0d284c70766259c26083b10f9a488c098868f0cee075c440869f98523cf4174cbe5147a2edc5ec88f517d106961d987cd2446570c0eb888103ae0eac1d8859f0262259c48b81a51e7a4c0448a8280834b245c5f58a3d176e2f645f38bd317c61bec31482090a0e069434f82e907ae4a44a008bc90f6607a4328870e917f0cbc98d48ada89e065c0848f8090cb00d49cb858290bf58041f847f9801a29d23eed21517c512ee25d81fe8fb7080c05a922883730e840dc478d850a3fc23adc2fd03b11d56012837682a7054c02946ef8226010caf746d3a2e64cd497d4677a6021b32198d30d0661180e05a84e68bdb59048d240dba6e61bc2009cadd0026283406d859f804a0ada06dcad515b2167c36986d901b62b8427a85c524022b5406d8ae10b8a575455740db95b22b540098a0d0b3e1b7436980db075e2b342638adf0b1a540c31487db10ca19da2cfc013141a167c2638ade8b3f39cc37c8ad915aa036c30188490fb2540a20ec8ad0b2d036e0098a0d004a036c4db402186aa0f5a009c41d136e008456a8ad90eaa004c0bc938b07de0ebc5579471011a01fc0898d9680432b7457086f50dde2b2c0108adb02ca167c56b80df155e16444c0459f883a11c44db441d95ba01ec0108adb0eaa1bbc56580d9040e059408087290e5a1cf44278183083a2b841d79470883b23f456a436b82ca4c120f6d5330c91004e557802115b6004c56f86ef159607b44db80d9040e01e41ad92bc83db004c56f875b155d004e3ee89b715ba008456d801306d607b420e8e052c822b3c42f87f90bd910763ee89b7022607b41b58ad90dde0084557841d2d66122c2cf834f159a0bc49bd95d68b3f56048848e98883b2abc5658acf222e0d0c2cf436b83da1bbc565841d06662b740ef820915a60dc41b58aaf28e22b3c0c3878d230910763ee89b700422b6c56c86ef159610742f647dd8fba1a5419986ef1596081c0108adb155e01e492987390f320abc4b192ee8fbb1bbc56580d9040e008456d816500f64ae43778acb00f60364103801302021ca43ec87dd08421614702964110bf2b3c1a18aae8fbb2b641f78ad48eb72b742c8802115b60d6c37c94fb0bd91bbe377875595a608240108adb15ba2abc1aa8fd10f6e1cf4310c1650c411bbe56e83d100422b6c0b28aaf055626dc103807915aa164456c83ef08421f743ec87431092060caea94710b8a4e0457040218042130456f458b8bce1d52010c0210dde26dc2f88ad315ba0f244db807b0dba19b40bc858d211617a42f38acf15962b5c0788aaf011616741ad909d1bea08dc1b1858b1cb51bbe56e858d0bd22b2c36882ab15a51b461ac8b3e80432b74ad5858d10921cf43b8886100422b7437c858d29da2b3c557807f06b65a741348961030e08dc36845f1840e01ec37d83592c5230ea009cadd00262b7c2f889b70dde283442f925d09862b6a377c5f1136e004c56f85e32b56213c396807b040e23648ca80d91de117c60098adf0b1a178c0128a0d0be20086569820906b200822f8c5f100262b7c2f195ab109221842c686f9004a2834a768acf0ee21cf4557807f06b609a4b4e889f030e08dc56d86d185ce41c456645f180262b7c2f195ab109221840128ad11419004e009802508e6004c2fa80250561036e03e8aae8027036c00985ed88e22b5a009ca0d09822b6c009858515ba178c0f681652482522c3ec86d11092180a06dca0d09822b6c0b289b700f6081c2f68ad701b6465422e87248bdb17d415841ed80fe2aba009ca0d002617bc56585ed15ae07b437786e709822b6cb0f875a83db037c56e85e303d9004e5068add0bc6004c2f985f115962b5c06f88bf03db07b4260959f15b62b840b2845d0dea211430085c515a922fe00985f115ae17cc56586ef0dce093c50684c115b61d6e56c9471011a30e44db81130eb64e2c3334013941a22fc56c875b002618ec5709471011a39c427a8ad49ce32b747388f2e8eb7283456e86eb0d2e07b4a38808d155e48c43ad41ed86662b742f18371155e2b4c2c881ec95a32584557485f95ae17d456580d9141a17d456583c715ba1be42f186eb09862b6cad5858d0f1214243298849223208dc430889f066649ac567885f06762b4c56683a1075e2b4434e8ae09de32b2c2fa8ad69ce7163c5574e718b222aba719cb27164a4ba4aad4e2ba3ee38ca6e5d3012b6537060128be117d228f49ab8bd8985330a45b38a2b06962cf2139c5a904e536ce6058c429b6338ac71e82871c512f7e2a88db1241101462ba8050931312444b945c385e21f9a2c1c03521d50afe16f82be8a430a6ca6792d2891f066c9184087801e005c043445b895e) (q (ReplayFast.packedGroup 6 0x32c82587f91eda209c73b93db209a1544047847308f2396c15848278196412c3fc8f6d02224884819854f11321ba482682871fca027c9d28ef7276638b481346e9a816160e00885dc8197032c11190330ff23db42098419207637a4032848f0d36121481342238ff23db41118e77050a0a2c7f290ad2099088e3fc8f6d0222370c7f2828707f64132065c7f91eda150c0478fb71a52457c11191d50b0653146f482d3005239dc77b810f01961ba49c942718082065cac240c19cee1fe47b6903f1f3e2662047c8312096023c060896f1bd103064138d29042e0a8c418904b0aee023c138904d018239dc457c1111c5909c62a88e2b2411023e418904b0aee209c14d8fe505460a4c69488af1cee23d46f4808f209a4824438911e811f1fe47b6902704ba00bc2a482870b5243ac3ac911504e2023c9908ef7061a503a47ac8af22d239da457d027104e0a6c7f2829311ea37a403188fd115e413247ec831209648b4089857724120adc43895da91eb20c48258827054634a42ce911f018221c482640c19062412c00480c09063209c14d8fe50ff23db447e8de910620a1447a8e7690631fe47b688fd1bd2209c14d8fe50526457c3ac9115106240fc20c8417206601dc81d48fd80c61fe47b6882705363f94247902704be451481387f91eda00fc0208e771dee0c34142940e915f45143fc8f6d007e010473b8ef705c2216a413c827209622bc91888272096085ca54903b082e37a493393450a3614940cd917691eb106494a9032919b00940a493ea915f37a4a548ed8915b009493f4827904e248473b4827a4ca01ac9348de90aee092469480c10012413490492d91d251c6e1b38e92818315dc060824924ca1c6c0358e930b3903063fc8f6d10724134145802f0536209c7f2877d222a024c3908759018201f49ed471ba3fe1fe47b68839209a00bc07a87f91eda0a2c45680c10e364454457882785260a6c41348ad812a024c81f89711fc920e62bb95c88ff320e4456903b0ff210546f448ad8ff237a48dc90330832412c42fc5572bc520e68dc90328ff31fe4a2b904a8ff3010c8dc87f92065209ea2a8fe48ff3044caf78413207506460c8919e8dd3017c005894d23951a6e8ec8ef68b6b02a486444318de20fa496b869a873b537ca5492c687230ea41c0433180f6271a18ac81f001e005ca0988cc825f0fcc1fa851b2ae500460088471126500468a083b1055e04bc23980f5121a02f42da941d07660eac00881d9286607d436686a306621ba48f886a5086208cc1548113062a1c3c99d839d2a1e0e442c88bc08e1f15544694315817a50741d586cd0d460cc400881d903ea044c1548025121a0ecca1981a904660ec461487f9062a15dc1bb8f3d0e1d1fe605e941d07561b3435183310766004411981d903ea585c089890d28662f0c2aa933b0e1f543c5db45b5a71604ba198c01128460cc21cdc5090a0e3232097c0bd00221ac41d8812f126603d401285b50b9e58eca5386cd07361a8c0ec908122e2044c5d845b59266009409783b1294e0ec405e8011283a1b34351839b03b245c431844318872560c0ec439b822224ca097c3b100220e6c09781d926e610c42ce850509a6369c08382b68a0b00fc087923c8863004409781d926e60e6c1d983ab017a1ac40dd84c7098216d4116923121a6134c99394890d1e1a2497f86cd1e12508c35295831672141441487c5107e25cc49b8fe6825f0e6c1d983b1075602f400881a9035a0754947812f086116d6b42961f0d8e476a097c1f7098207d409384c724620adc157812f09a616140ac868f1b8219dca4d412f865e3154ab5800b025d10c605e928f03aa0e6c1d880110d6206ec2ce82b702261c745b690571e0641cc01994bb093e217a1cdc933004a0ecc1d880bd07364a3c614439b802204440ec40bd876648fc9b986c9017a15448934331a2e2076205ed2630d9600449b986c907660ec4218839b0d6216d4b1d824f2c3e527ca2f95691296130426184af096a45244b28913293a0cc41bd8c21017a18bca1a45b58022498c36586c907660ec4218839b2b8616d234fc8c3056516d648984730b6a13049408965022211cc48981d91dba527432b8113285d16d623980251b3e04440ec81a7091a259498d8c1f06f61a7a218c471073600441d583b10d9210c40fb8edd056610ce87a8e5b0bea39ec388443188e20764b119373056643d44bc84b51ee10f365dd89e5181230f461f883918490e6e00885b121e207649cf918721f6118c48982ada6e610ca008c011079a16c4878843107560ec436491d3055a0acc489839b08c6118472d9243023a07fc37890e70bda3ef21cdc39b036a10ce1bc81fe886300441e685b1004a11c421a83b312cd0f3600883cd004a11c41d98967086610d4352961d0a3a14b436684c10c950f3600881d326e60f341d884610b6a0a9421881ff21f612ccb0e43cd80220f3487d93832c391ae6a2781971f010f360e983b300220f348f8959325ae10c423192431f790f3637895e508c61fe4a1b42e9a69647bc35086cc834b209c1f840bd878a4fcc6188b3d21da464a008c3b3034a066435c80110762074c1bd83cd02164a2a008c6b908e213041d981a503324ed420583ab12ce00443e69223026206ec1d881d70e1e4724489910d0d2a1a4c07a923105d23934a17823f017a) (ReplayFast.packedGroup 6 0x1f2c41e940712ca13ac257842708ae1022565c47f1e72158c6d184031e26151c2e78f0704ba073c79949b78ac6368c2018f13082a4fd478e4563936e38fc087803f04463cdc20185631e2526de5658ed108063c4c23f8f390a8e3ccc0898ad1039e26dc7924ad195963b441118f3704be498478349b788fe3ce45658ed10516088c79b84031e2623ec20989651e3a12bc22f876681a7034c890486588be517a279c891075e1b241d983a9056e407488f8b4288ff11fc5658da3080613cc789447f88fe100c78981131b4613ce56a8cf70aa2208c9e095491c1511fe23f86e91c7d11fe23f8da31da226dc12e84031e26153c01e88650aa211e456b8ee721d61d643e584031e2611cc2798a29882a3c72432c47f1b463cdc2018a2888ff219478e84031e26177423993c108be3c949c88f331e5a146423f486588062b42279c4031e26115c22f8f25087e4ea2201d37b08064b746d141cf888a02549ed81cf0b4e1114145886509e6309a56cc5430fd21f2c3b1883b23aa16448aa44038806498c79c4ad7850a11e4773440395ae38fc79b91b91da20a2c015915f0eb21d843e58721082e100c78e4ad79e6e4f54768804b022203346e183fb1e4a3b9c79c828722be1d6488a966495ab106479b4ad3a72a3c92568cf130446104c79b4acf822238fa566c06322892b2e8dc8f1304463cdc02181130ac757bc2098f1c87f3158c1fc4aafacea1fa2537c03f0199100e03b84031e4928a620c8f12941b0b5400449c788be4ee24dbce2d1e0d260e2578ea892df1c4472d96112569254e84d8e1f082a42ca194c171065125364a694f120ed25364a6906d092e41524a6d0ed0926414a4a5c94b14662d641a38ba09297252c7e38aac92970d6c1a28a6e838b06840e249218c0a308c1a08c2e922b127c47ec03b028a46ec1f848918aa24f1c448859491eb32146318c572082320a44cc5cb16ed224634490b0906339ac46284131cc5209e2c88b6a8bef0a7c2fb47f983e607dc8664793804a0e023bdcdf905ba3772051c5b301460a0238cc54b0c691c1e01a828527611a6e17791788cc70f2446d896317790e4e32f942b07260e2caed45fd92c6197c7fe854c8bbf177ca978ab28bbf04d4aab45818dea171c34e826d0bfa097c12c828d0ede260a189c4f506251536b548f212aa1114e37586e50016003c2f642ff9e16028a13bc07f04121bf42c895610041089e425847124722bf2110c8ad233104be2ac812f07d107ee2788452825f16bc2ef40af803a003413b80ec80df04bc0578fb300de3d5407a81fb05f60c1c17783051fd640447f08ee106224f943c9896a83f701bc7aa81fb02b240320fdc06f1eaa08cc0fd40af80de3d540578f5d201902be05781fb88323fe2057c06f23723d52037c06f03f64032037c06f1ff202bc7d982251baa0884b499008844b018c022c0452289088620b8529200107ee0378ff9015e1c3c7d9406f80de400420a812e80df02bc7d9858100de397a065c25d05c243f2057c113046e03d46ea80af1fd6032c80881fb1ff2105420c900113ae40320fdc1fb0ec21c649f2921f1dc107ee1298220815f07ec05742218abe489473393db044902be05785cf201902be8088dd508323fe49118ee12cbe1d643b28e43061e08840578225a4c6403a110c025115107ee6ea81fb201a10649c58ff883f71a442ce412f82263752065c02501ea3fac06087610e321d643b28fb327ca3b84065900d1c86106418783111ff23f8402781212b4e3a5c88183a71d15032e7f580f501821d8438c8fb327ca3b843e391091ff20444733823d201503062a6802f05c6097411340af882e400405782fd1dc102be94a8e6705fe40444489009011f12bc097405784a24eca004c7f91eda023c7db800904aa412c1298de904a225bc81340518aea048c9ae84af0912147c354968508ca4482004c0af20661fe47b68057209a152406587610e42014407a8113022237a473b84150516002481d80c124e64e547f240518ff23db40579033007a015c82680cb0ec21c843ac87cb00a239dc1458403207e07ec6f482212076104c825822385a248c2110c0cb0eb21f2c0288e770ff23db40579033007a1d843908057209a0a2c20193f5207d07ee20a93f5207501463fc8f6d015e40cc01e8057209a032c3b087c703f6002c01f80471bd23bdc028903f29c6127c8234051815e40cc20c84152096014481d41fb815e40cc02b904d01961d643e594651fca033481f843d2752115c23940af815e4a5473b40af815e4b746f440af8ff23db411180cb0eb21f2c01a87610e42015c8268403207e01dc057903a80af498c02b40af882e4dec825405780ae1ba473b4057a06602bc07a8056815f088482582251bd21fe47b681fb1fca0a1405780cb0ec21c8420a80c120765abc00a805080af023c7db903303f63f943fc8f6d0442412c1128de900ae598c3bd422581961d643b2808f1f6e044c4be903b2cc61c1a110c0cb0ec21f1c11041fb81961d843e381fb2096088682387f91eda153c7638419093e37a4209869b00ca40ea0fdc5b32235032e04787f91eda032c82588271cee4f6c82685511062009444c902704423f9410c85b320d6198c6d781fb206628a442c42219132409c3fc8f6d104e39dc9ed904d006a0894142903304424e741708ef69133032c2e7904a9063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x361ca73843f24c637fa189c95d2562037c91b87891092211411b823923160a5c1898a39167e290a189c7d900fe25846c3843f2a410a3e0fd878f08e20aac01280f5165e0a3c593893d163e2c5437c95ab24ba037c4248b230f12218411b94ed163241c458b93bb1c650a3e15584710f1e2cbc0fd828f2b56213c42288470ff6462c42a876f06262ac414b88d504da2aec1d18b5a95632af400883a31712302c5ae48d582224ac414b92b3084609b45588ab711aa2d82558c3a314c22b0a189c2ab15622cb400883a3166e2cac1898b308edf1e3c1558471165e07ec14795ab109e1fbc3b78b2d0b9202eca7e8b308edf1e3c1558471165e07ec14795ab108a462c42787fb1092218437c810b004a0f243b78a2b16ea3e9ca769289052e48bc5a683fd04da08dc0ba931b16b65504a3f476f8f1e0aac2388b2f03f60a3cad5884f0fde1fec08881130b3a172405d8eb729fa2e0c94483fd24c60dca147c2ab166a2dfc59c85c9158e17fc05d884f0fde53f45c841fb8f1e0444089810b0b3a11c415583c926de1c742c8858d0b922e1c59a8b39124e02ec0fd8b99051e09b45b281b7074a369c2ee94d4851f0a5c3b7828e967300441d18ba118162d92599c3db1d0523560128011035a4ffc1d685dd110223540ec499187b637da3c7c2ab022604442ce80250f1e30045548c95173a01fc4c88b33268602ec31784f71b092cce1558113022216743c7802515522e7403f8991192a00442ee9315195618bc27a8e1e932332546008b391b0e177405d801116211e3e088859d004a1e3c5178593004a2a345228b330176287400885dd15562644132862509ea0fbc86f938b213d2cce0128a8d14a2004450e826515cf13dc7584a518bba264475b478f8556044c088859d14a211c45738b25170a2df42f5878f16662ecc9a183a300222d8c84982c30c5e1bcc27a8b4697670444238859d02262ccc5be862f09ee385c4868e8e96672df47588b3300222b1427b8b8e966717741618eb68f1f17ac5be8b2501762b141d1801116c62e7c161878f0de6110c5a34ae782262eca528c02516662eb46098a511832164c03f8d87167202ec2ee801115cd2ece2c98afc94e70e8c5394afd80fe0d6c57e496190c21dc43ec873d0b1a01fc1ad89611b0e10841348187050a53025d8d1b923992d66144828b1bae552c6db4b43846e2cfe1ed94de9673388ca738d8711ca0a246eb4afd87b637d2570c5910b92388a2f6d4cf1b4905ceaed86c72d6505be1e492492aca0e4caac91dd02de05cc2f689c290231be44084adf8a4e50541264add802e003c8a24ad795ae2b7452c80771d3608742e092dd1b0e01649c5969307ea0fcc75c8eab001a003c28e851f05ce10d48ef8eb108ae129c5708969105e2b7c1c24ae18eb21d7c3808843080a145445c4adf92e239aa56ed2231c752b6e1798f2094b3296421e84412132111494a8eb095af46e47294a5994b23a9422690c494b34a54a6849919c22009498941f783ee2642376c6eb0dd91fe624f8a58839f15240e745f783ea1fe22dbc5b70bed22b69b488ac804308240104a9b81e244ba1f2d36907c9019e0338a9a95ab16cc90d43df87c20f7a568d369229d1d4e199875288db1bac23648ed8aa623b24e1c3c92a291bb6376908c8f430d1c3d0452b8a56380249eca23004a270a208c6a50d990f3e02790fe872f537400991b713850e461008203040a26a2194d3650652100c24a8eae8653124c2508e368643124c6cd41099d96042476884951f49042624984a11d91028e5688391004a0aac084837f246216cc88d93c1215a0c8414f80e5079e160c238811f0dd20ca40ba91c301450ca62048fa706e61fd49a180bb26dd04261c8802509922b4414f810907220a6c07283cf004a537c1cb8fbd12790426568829b02120ca4a6f85b322364f04856839106420aac2c18471023e104401286e902263e9c26983730fea3f2405d93428213009456882ab072221cc48985b322364f0485685dd053e0f3c8b88edb0cd612e425a810909a50e461c885dd15a20aac1e793d90b6642b488d95431c0a3a7456a80250b66044c8b892a909a60ea49a44ad5a7b20e442d9911b1d3a550c56883cf004a0bfc8e443918bba2b4414f83cf0d923b5a190c5dd15a20a6c14f83cf27b2044c19086c915a90c865688391239200348fc85b30226177414d82ab079e0094051911b1b4a0dfc1c083211ca10e4608985dd15a20a6c155829f079e4f6401286a715aa2d0c43583911b492b562d98219223e3b5c6d2855d1da92b4e88f919695a3177495183a5055d2b3e9b992d8959742dc34b478d8f1a3de20dcc3ad0371296621d8924945330446438c8b17c6302c63145638ac61bf437b8c968ac731ac37a8c6e88ff46e4186440388063c4c23f8f390ac6111c79949b7809204440664563936e3b442b18da308063c4c20c8f370aae16642ba8a28936f26dc56789b701ea158c6d18a5908063c4c23f8f390a8e106493984151e6e3b9c78e8acb15a5296612e82611e0e173c79b49b7936e3c9410e84031e26158c6d1803108fe3ce420c84151e6e3c742ba8acb1c7e3ccc52c8ad104ba16742cc94971e0d29667998575293e11fc79c84031e2633dc1438ee7013e224c52c91210a3a486ca11914907164e6c004935b11423cb2568c5a70a8e43ac47d87590eba) (ReplayFast.packedGroup 6 0x4d72147c4af27a107c645d8ed2837b01f403f89aa82e700945174091894600ec1ee860b022e112c0b9887f124623f435a86b30f821f1410081bd0f22210c4b582bf269e058c95286550f561ebc3d4879d03e21b8c18b80910b46083a038c59d00e109f610293fc834f069c26c942721e1053e0a7914284af15748bf4249814e18c20fdc113032344fc9b841738a8a18d47ea887e82df003c887414f82260642099cb490b8e2c5a053c10b0222044c155802501ea0f240fd80a7075e0dc41d0816f0982177412b814f04ca092434283070612220c0b991e11c3a24f451e813304be3a1213cc5ed23d9053e08581fb014e044c1d0816f0222095c1d785dd055609240a78685060e05cc70e425786e246e49c592230cc5053e05383ad00260924184814f163a53d4590414f814e07ec1b88249060e0ebc08881130bba05bc1558da5026601fca548591029e2fa2124c1fb014e0ebc08881130bba0dc4260816f074211c415580250792258c70291db047e47749648dd10786134c1b982c30266096412b914b0d7905ceaac89c282df029c0fd837102260eb4238811105560f24279868f02de1f3417896b322124bfc3478941004a557c260843523c62204a22894d1bf63e0c12e8c4c82df029c0fd83a125fe25041d783c908e20aac089827d0d1e13cc0858111004a13049bd96850e1a25941328a29110210d4006814f221e01fca4d8b20829f35f44a98dfd08963612044cc41120623dc04482891209029e14a81fb07b6044c238810b02220aac1e481732142053c053873102de564c124868904f23b6ca6584c126f649bc14742498d2e550c70291db0cb21c34366923f24c636944b2898482df009415583db03f6053c1d2816f021611c4089817302220f2437581a3295a1a5c56584c1271655e4a4d8ba3176a134a0a7c3db03f611c4155814f0492068c46d4249829e0aac1e481fb08e2042c1ed811302e6428414a8111049217dca5094cb052e0ef42bd84c10bba463414791b91f164dec49f42978792042c0fd83db04925284a6582ab0bee053c238811302e6428414a8111072a447c96491db2a86177498c828f237224fa147c96511025112124c14f021611c40fd83db022605cc14a8111055600941e481ff210e092426085dd1e160a3c32c86890976114c4ad910507ea22046d28c4c851f07fc785869722ea4deca65896520c25112124c295022207641de414f852a07ec238811105560f24a04864d106655dc1f4814f077a54ec357414f87b6044c0a781fb27ce042c238817305565aa41248da507925024326957707d21a144e1855f25be428408880250d5a0e54a6581ff09823134785906082e70aac1e4865f1ffa0a3ca04814f02e617f432696a92aee55441c79640852b07ec1ed847102160aac01283c9023a3f1404683a30762074ca3681ff08a60a542a696b2852b042c1e481fb004a02340e993b5098253ba147c3c912c6197cb5981a30de20e3ca364173aa1205ca099c295051e148c0fd84710222044c1558025075a0dc400982971b4a52a4099896306124e2c74683730386199a099d4cf055652a40fd83710742044c1d68013075e11c4088802501ea0f2412492c90af6091c84389930a36149490b800b00aa01ac21c84bf0612440c1ef8af121c6199c4408373078604cc4cb429786e20eb400991b90f9a4f9c1778f5b12c6476c11f954315e20dcc33384d300fe04dc01991bf1bcd0a5614a923f075e177214ac1fb02260aac1e48295075e0dc49e38acb1b4a197c124429588e2044c0fd828f004a4f042ee8011011a498c14a90a70ccd0a3e0fd84710222044c14780a3278217741d79263247e50bc14ac4c108110a3e23881fb0222044c1558295052e0dc41d0828e852f46e496991cd0982473a14ac11102260aac73583db1b4a533c1c9945a851f46e49b593e723b647320fdc4710222044c15580250b3a1e3c0fd828f06261dbc14a83fd0b9217fc42788450ff6462c3c4807f152a037c959895d052e46145538aa30bba1c4c536866904f11e266c38ae10176028c2ee8dd7002209b41d28af887fb044408982ab004a2a3c03f8d8716b2388c05185dd1bae09b41d28c64852b1e3c238859d03f60a3c189876f0bd2044c0128811109221143ce918b15fa44cc14a8a8514ce49749178b4315110a56147878f08e216740fd83130ede17a4408884523162124089811115fa211c42a884f0ff6218437c80250b921e242ee8a5115c20a5414b8a97181629ca14bc8452316213c3fd92b125120a5c21183fd04d6534c8dc933a852b02ec50b8a21256248bc221951305291e263c783130b92044c2ce81fb051e11c43b785e910222bf4422918b109e1fbc3fd80250f1202eca7e82648f13004450b92b125660a5c2118a1b04da2984508476f8222044c15580250f121dbc6078a4d00fe361c57080bb0bba00445724789804a294c60a807f1b0e2b8405d85dd00222ba23b7c1130556009491b884f108e1fbc42a8afd149617243b78a0f017653f4527476f80222954a75826486270a3c0fd878f08e20aac0128313174a2ebc51a8ba7246e01fc42487d92a062ea2189c28f03f616742388113004a0c4c5f98afd147d0c4e14781fb0f1e0444089859d004a0c4c3fb87f30fb22114aea923717d6291c03f8d8708961082189d2b108460c4c5f58a4700fe)) (q (ReplayFast.packedGroup 6 0x6a40f9931700b62ba421b9433112a5a348bc87890cad07ce2ee90f5110228a20edd1831e362a5a0d5c02508e5049e0938aa308d211ca0cac0eb098600940d6953b03b606ac0ca8075110607cc18a8a5483e713842318bf6835703aca9d81db035a3fdc0a484c300220094282941314aa57dc99a960b0355076e3739461224506ae263864909c613844b28893136e2f2c2ee859d29b10536324841f03b630946d98c3e8293130c0a481f508ce203a0a4c4c30bee03ac0088025029207fc0ec89f111d6283c0b484651126295454d84e111e629b20a4c4c3002206ac0d68149081246c4422414981d607cc2618011035606b45368065033a0ccc00583f5024e17dc263814d27f625942038149112a23d2203c01100160fd42ee8a43110105362618011035606b4536840708ca03ac0f98065033a0ccc00583f5024e17dc38884c7004a207c0a684ef0bae28443fb89652276290c440814911eb0eb447a414d88ca03ac0f984c3002206ac0d68a6d00ca0674199800b07ea049c2fb84c7004a147c8d78a6712fe225432485cf12ca052431789110fe905262638025127903ae0e98025103e05240a68c2b01d611ca49ecc691912321c20e89f4901f23ac205445d82ca1172148c5c701fa1c9c3c0885505220b8c1ba441f8562077620f81dd101e2d0a470c5e724f5203e0128a2d04122e3c5bb88e10de311c45c142058b9252c20eecb43083e00941028355153a077437887b9109611c440746f1a48e497c5508011143107760128355153a164437e95a103be077423884c11526260454c4205804a11c4378893d041208144078a1910a200443de8955154124f6ac387b9109648e42c8893d18f9203e91c8a928de3009454e820907a61edc39e86f10c42328a378c025153a08241e987b70ee21cf403f83d10de2062462e8161098219a431782670e7308dc80244ad8412059431087390e7a203c3db962709592d0e20f8b2117ea1bf40128a4100421ee4425923908e22fba47ac8f5186124f62e485fe86370c6c49e4b3f8dea4c9259dc94f12c12ce661f925b194d2cde313907a95c3087c134482780fe0d3c8d5441f95c22cdc0538bdb18ea31a42e4847118ea31c42608c73104e0ffc63a802514fa17fc42487d9083e01fc5b54ae1814e19b46068c750b1a009453e8b6b00fe167499480e518ea11c40898df518d20dfc264817503fe2f6c5708ea724c61ba43fa4b3798ee0aac60b4b358d8e036a598d04f07952cbe6d8828905163af2596cf731eea13347bb4b2b9f42070c76448ff9d1223fc20182db001123fe16e88fe864346cc20183211b392b960848329050a0a2c7729017092a4052452c6cb15c9027604e88a4963f2cb4128825f1fb10276595825104be397204dc09b013a2c7a596cfad04b23d22595ce5304b23902041c1f30326020a569d37315a501c69b9807096474dcc7e242ffa6e60bfa58fd373219122469b9889081a74dcc0694051a6e6014258cd373291908869b982208b6b4dcc2da41eda6e607b2218d373086104be9b9812e8a0b4dcc2824433a6e610ca58ad3731b952bf69b98bde95f34dcc80c4379a6e60de2578d3731b8919869b9866095d34dcc7d54617a6e6185a572d373250d2b2e9b9902481df4dcc07748dfa6e6237a26bd37309ad2ade9b9920a8ed74dcc3b54ab1a6e656a2553d3732b252a8e9b9957c952f4dccac14a95a6e651ba540d3731b2529d69b9952288db4dcc2364a73a6e64c42536d37328e9299e9b994cc91db4dcc4764a55a6e64292529d373167529469b994c8949f4dcca1b4a4da6e65172362d3730d891c369b9870c94874dcc8a44a3fa6e63cea51cd37324dd28d69b993ee94374dcc85b4a17a6e63b6a508d3731501283e9b992a893e34dcc6d349c3a6e64ada4ddd3731d89265e9b9909093274dcc6de4985a6e649124bcd3731b3125869b98fd292b74dcc76b494fa6e6439a49fd37312f124f69b98d48920b4dcc4a748eba6e623aa041d3730105093e9b9824e87d34dcc1f44903a6e6571246ad37314e901d69b98074918f4dcc93e4127a6e6049a45dd3732861228e9b9959491074dccab7460fa6e6183a422d3732c3d20469b994508ae74dcc2b9480da6e6220a3fbd373255d03869b980e08d174dcc345411da6e604720ffd37303fd1f9e9b98f928fbb01943df47ab85f21f9a3d4d2310c011e7616a82e11de63bac2098eec8f1f104c46247899cd60224a1c476f85c6100a300d5fb26de4eec6fa445d8bce495422e87f7108a204ca8286008e9f081c94b4713801a444a37fc2cf221a0c52378c2090dfd1b8e440916c8d7b4dcc88f46458406081453d802513e118f631e864509dd1ad674996308d6704dc3334635837618d4543947d14b518d609a813718610b1600782c5212d0ba636686a505d117f62238f408b734dcca30845f0bee16e46d384b5114517de22f94768bdb4dcc25788828af74dcc012923c8a9b4dcc97e44f380fe2c9225fd3731c15053e9b9814e89770a8c9324453a6e60a6c85485f7262110e615780a7056103ee03d87410e5a03ec98243fd840607343a4874b0e7a178407d818287bf070c17387370e461d8c003800100f225a21e4cac5016a2c921e1c35b1c690e4e46388da8723554c3ee8012862f1d3c406431384ca282c09d8a24857f4b6c4594297872226ec71042958c26) (ReplayFast.packedGroup 6 0x15c2a5833d04f2125c24e80a91abe208c06989131ace4d74168433d862a05ec374805719960cf424e8cd8867b0cf466c4393822632b219ec50b0a0e142421d83930f821f1438087cb0ffe20a421484272cb213f4001851319ae1ac4202833d19a50e4e21d8973100a333218ac17b24c60ab4374805719aa34e467683151aad034e2a885dd2782552406943158a0e08f4224849d0f821f143ff88292cb213fc6aa81bb062a351c20a8271197d0c5618a849d047a1f043ff96591aaa1ac419ed3c326b905ee93182ad0dd2015c283817b067a34e42518d57047a1124203433d80ae1ba4156926302f60e4c29f833d083e0e4c29f817b067a10f43f2964f088634f221ec17b072614fc19e88291a7a10be28384432c9905ee1c98cd119aa05ec3e287f919b105ee41484a30bba1ac40bd8cd887270e4c9d38cda872710bc1c9843d1a71101e20387c4887b177435883151aad10be251841f894234f21c9c3930a9609e21c9c09507263502203c1c32cd90e4e2a8850b0a0e177488d95490d6216842d7968d085e19b434587e51a56210c1728510867b128c13c42ad8b621ba402b911b22fe156c2ee86b1055a336c6a08d67062b141c11e8449093a51aa156c0570dd245fc2ae855b2842147c18a8cd119fa34dc19e8d3b082e32ec08982c908e65a5c23184d905590cf601a833d2cb2105c4038cbb0ec622741a4c48f1a550cf62498d3c862b0c542098cd2862b17743588507062a104c6a6823d089251aa18ac49d05a3104c6a64279887e593c3ef8f6684c7596430487ff10a64f7a12ac4af0bed09263b1882c8323064465882631a09064612f825d198905ee283843b09f902a624e84a319e1015e02b8d710152498c6a240a98152332402b8d71082a10641248d528153095466f811302f6064438880571ae225f46b780a91aba52f46a2843f0116131438e419180ae35c40548d5d297a35142848d150322095466f843f0226022c2618b7884ab1f740bd41918322342c0bd80571ae20954124c97d1add02a60bd80571ae20296b57845f014a02a44f8419180ae311c6b8417b8492354c02b8d71297a104c6a2405782f6015c685885f1ade015c6858279199210640c8427982f6015c3778d0a82f7015c6858d5302f635bc209819082f7354c02b8d0b02f6332420a8191a37235120bdd34d022606446a240d180862b3202bc0d104f2351402b84151aa5015e02b8cdf05160344017850b05a2357406e817b0fd201f4b3a42d181a209e46a284191ade15d402b8cdf0516117c81e84091a2a35ac25782532a7a12446b2405784f2351406880570eb21f2c11a8d5d022210549fa8d52846b10f4b29405781a200bc2a4811100ae43ac12e831480af0b446b781110a920a1c11a8d1f0016011c21584031a2a015c18ace2d1a690b4613c8d450832034213cc279252a337a13cc27926f635ba13cc28b01a2142c8af87590f96105c06e8d5300ee3572068ccc9022633240688249844635ba0c8c2791aa50346664824919be03446a2844b03224f6c12f848f1a6906463ac87cb2c9e357420981911aa50b2605285b481a3092466f8035051615249a68d6f0592357403b8d5300ba034468a405d8ad6142c284825500ba43ac3e9840485934d346b7824919be142c06e87e90ec603449ed82551a29092612492dd1a890926124968b1ab909e6209808b05a235ba124c03f021e142c28385090b4e10f421387e10e0a57bc3df8d5300aa018c202856f1a2908d614394651a3d06ae03d874f2526060a0cac19506b655320cacc59151d063608981ab004a0ccc11a82791b4a06347ca80a714ae065418a8bc6831b028c91f855d031a092213cc1ab014e09e40128a570766177213cc1ab28b6193c11a83330222009452b8bc7176209e211ac1ab022200940538bc7046a113c469864f24221c3c2a8949a846b0ccc0538941004a06ac439868f0a4608d405183930c6108d61998111014e4bfc01281ab178e065452b823505923d0c18ac5c709a90b2688783a7226908d63188715116906ae05381aa83e73fec144909e80df024c04a806e835706ac157824505460a4c088810b089e0ccc291802503ba00442ee823503e61c3c1f991ed0a3a3f24460834883e70094164859d03e50b26199865f1ffa130452a82c90d1e3f5a164c33323da4c7c1a4923b110228fc31d42358bba0abc12182a3066646e47ae81f30cbe28d434b86110ac2257a0f9c02518f23d1c2c88c3683b350bc9d3949a83570ccc157810b035653a42ae85511b4906ae0128333035607646d281f318f23d1c2e48fc883e724b49f382ef11b608bc99e863083b30ccc2ce8283125a04441998941021600940ec81f314a60d241c588b483e70bc4a2041d985de05620d5c3331e863e540ac859d05de24b20d4cbc5178230d42e58c48832b00945b4802506aa0cf4535414d822615442d8937708e6118c23085b515fa5a5c35285728293156421840eb804a03ac0a481950356053494a92dd07ea0fcca20819d001a147421b90f523fd05360d5802509860654093814901d6131c00883150bba167c1d6864912ca06a40f981d907460b245e581db21ea28a40a69691046a155c6e841dba30614940ed41d9832607620f9c16b112a07664419142835303ac01284c3032a049c00884c70b3e0eb43248965035617740a481d90746))) (q (q (ReplayFast.packedGroup 6 0x15c0d384150f961ffc0429659055a015402b850b0a0e0b440d28d6304aa12bc6ad843b2cd2109c1cd8d1d0b422984a1142d180aa35a46af80b304e309546ab41a780b2018401880570a96041c02a87c107e2105404281a71ad202cc9fa8d56834f018402c8031020e015402b81a508764fd46ad408580aa015c6a681a51aa10166083805100aa015c2838cd11a8634f435b8059104a021202cc05119a2015c02a8d431a7a1adc083850700b20216b30850080b3015c02a8d431a7a069c69c805119a2041c415885704c6015c38080551a8634f40d38d390d6e0184285850719d2016469b845f193a104465040598a16142402c8417080a35042b38515117218b4173866d259633f2030c10700a2015402b808519a2350c69e8cbb00c2069c5378d38834f1104b244061810a32ec69e805119a2041c02b84a1092633a40308d3a810b041c02b82d1010a127424b80a91986357c030d3bd04e2018402f8ad0810b0b440838055010a35a466181a719e24ab4681803d0166355c131c1d707cd069e02a8d69020e00ec0598a6f1aad0216168805500ae0cf401d81a5198e015402b803b034a041c0428d6d22d2344c01f850704c6354408187d10e02200c3e084812272358c21d8d5b246215ec0d388d084c7041c0329085271d021601f80570076069440f805508263544032808502f2064c0cd88831a66009c1728263022a358c491825507250cf6168810700aa015c1f2833d085e00f420f92ad19ea111c1e78801104a33bc3e58413046a33ac12a8cec885f015402b81a5082633d466393e11aa10cf602a80571ada0cf401e81a487cb041c16883e522fa107e02a80571a12338465883cf277a4f4c412806519f21c040818cfe87cb015402b803d034a33d41f28cc6872710ec6ad433d99e64ab468242d180ae041c028805519ba33646568447093a2004b2a82ad104a00ec01e8701199a590c66781032cb9041e083811100a20e4a083c05105a2014402b833d020e12740888cd8820f00c402b82ad0166041c0d28d570b7210546a641a58a9606921e7c4472ca90cf6028805502223372168c11119a10ab602b854b00a2015466e8cd9034b111c0d2965484f3330c2238cc682f7028404f817a84931c1408140b3846a1f7ca71405180ae0b442a28051049200dc225920707e21f1441482ad1abe0144124805705a200dc2a2844b07e21f1441482ad0f921d8c3e08701222a09e46ab833d22ae0b4c16e8d2522de25ec1c180b31a350cf612a8d4d1a0610540818cc301a2343a124c41f097e014416880572372488c1248ce119e21adc156882d105220ac3b1883f10ae455c442892b05a633944bd8ce68493015c1688051067a12fc8dc922304920f3c68182e7085d0f3e02882d100aa015c35b844d055a20b44148763107e19bc44283cf19f509266808d5719da0ab4124866e883f12fc19e805105a2015c20f8d552cb2201c3b19223237233b43378d00883f12fc03b937b25ba5a4c6b0841f198112fe19e8d3900a20b4402a80571a7a1adc2269655105220fc4428d19079f016c2088c8a867b014402b82d1088a142c06e87e51052595469e84450a1603743f288292caa200cb2c8d5f067a46e4681433d8a1603743f487630e46111401a828b0cde455c9c48cf105a606ec1e741038a161424a724051897e0cf402b82d11a7a02a401b844b240e357c08180511985040e089810280a3105420c8d4d00a2359a081c81f04e2065c8cf8b1902051316222844b1a7112fe19e82d100ae46e425f862b085f142c68191570eb21f2c06e842e897f46e419e805705a215142858d030516442c217cd5700ee4dec96e8d4d1ace105c661441f882e352a19ec057093a124c250833d1a76488c677433d85a2113402b86b70a8a142c19e842f2372488c6758ce100ee107a217c0550a1234dc67484af1b1e1044649433d889a1adc283842f19d2048c19e8cfd098a140c4128701097e471c65d44c5809a06eca2944bf80b2142c2848417080a35042b78f5d1a190cf622686b7051600d4370850b03c207bc284833d1a82173c69582e322ae30b43ac875d0a26145c380883d06da10142e8800300b2235c4a1433d851600d42a2805d1a1a105c19e8cba885f488c9bd92dd19e6105c657441f99da0a2c885433d82264f4a168c05505a2350c02a83f326f60fd496e96930a3e35b40078cc71ac6477c25784171aa10c5604a850b0a0e110cb25842e85a3015c2a5805505a2354418a8d6304aa356c13c849d1ad10c5602a831500ad0b4602b805505a2358c18ac4972cb2200c3e2823d1ad10b4602a8415198e35a402a80570a0e08f4224849d0f8a20a427f81bb038609c467a42ad889a595210cc28b22bd05ee68c96691a71015693182d100ae0ab418a86e919a205ec6748d3d0886593c3f487e50fc21c8c3b1880310521c1410c80551a76124cb2c405582460cf469b84c500a9086610c8215103e346467e80f50e0d015619e8d371a7a107c02a84be898b15442ae8d4119fa105c01a889d197634ac17e944e897f048c246833d1a6e13bc46785ad224612fc138843d9a82105c65d40558a1614242b3840500aa01648ec8cba883f141c20f8cbb04e206ec9fb8502883f147c2858509082e01646a084050ade101e4698d0c867b048c9ae84af0a4e147c29a8409091211944cd42d1862a) (ReplayFast.packedGroup 6 0x15409f40058006056c087810100aa00146a08d390a7a030408180591a1a066c6959643013633f2060c7cf0fc60304b29409b84be000c087809b103e00fc03193d32b22009c6748179022a0b8409e81bb27d50016001815b0202104c52c8d592ca61f8438281030009040608082ad02b7056c20984151989056e02a843c829b01540a680a91a85053620a80a9198d04fe1688d4282035a2c00140c1888234f2042c051259a000a02cc1031a1a000c6a08417275e32ea02bc7ab01d6000c0288057008e056c17c921f1a41015e0018051267233a201ad44b00a100168b48d10800707ec0428057006a0144283814d0892000c00281c309fe209441487ff0f8a0e4c43f89250182029402c8d4e818302146a882551ac50016060803500a233ac19e8caf0832275c679400380ae00d404280c100a2069c0018cf300b233d443f83490f81000e02b8035089200dc37086db0a16141c0f381e103d607bc28481c309fe20944168829222a1c0439b87230f8a1054081887f12e63b1c287850d080a000c00292ab017e051409f81010e521c94393873d23161e9c3c0930505320b5c1c38275051905360fd8085006a015c131833d1a9a104c6b38113079e207c380814d0f8221fc6b4433d810a014422f8065287a489c62a89790c1e59cc352864684c7330c01a82ad0832359a0fdc0350736127c24c8d5f067a353413180350736127c24c8d5f067a3534028861300ae154c347937d0c961b2c16981fb079e1f543b19157060e340a1e7c0510206512c687439b818200d4678849119de0cf467581a7055a33ca1a4c7010206512c671433d84aa0212156c05103572a549be4085855a030402b803500a2141c0428d5719da070c24f84ff10521f1443f93871ab502160608057006a00dc02881ab01664e1c04241ab818200d4028839b19e2124467781ab19e610646578413069233aa0d5c2ad00a20cf4b0284c303550e6e156803500a2141c24f84991abe0e6c6b3937d067a0044b0284c32b622c0a1cdc03500a2106466184131a9a0d26257876708ce17b219ec55326fa1a3c35288a2862b126423e42d1882635b2131c1a71acd07ee060803519ea127c6b440c183f6098c07580c100a20b4426192c50a3204c402886230db6079c0f086d50a12320cb3e952b19250b4606082ac83f7098c075802500ae130c0fd42ad806a0ab402b4263818200d402b8263055b10fc2248d5684c704c40d580c100a20c549ff967b23c6570c18484c10c9106ae285850703c207ac0f78c81151611c40d589f88183030413182ad05a211c4098805103c207ac0f78509067a0044184864909822a240d589f6867b030413182d1062b4d1c02842d180a2188c37086df0daa142426184c7191e32442c695ce855b014418480c104c6142c28482ad011a130c63f42ad80a20044075883312ce10d2138d16b01d64ed2131c03500ae112c2248d6884b701442ac85531ada106466341a7882600d2042ccf51ad20c546ad403580aa00d202ed2ff275900d602b80511a7a00d46a0855311a6343402e8d39034e1f8438281031a6e15d40bf859519fa1a0c1318d43010a240c821405d80a20174a028d4280bb01442a9859900a2154c4698d0d0b3a15d469b81030faa1d8c02886911a564f9c67e828b04a254fa01ac2ad1a7202a46a1805700a200d43af805d197609c49ed825f069101763b4875f00a2105c10c8d3719fa117c81e8561060e3434721830f1a0e3d941688d2a806b200c1568d390152350c69e805700a2096c65d8113067a34dc9f38cfd006a498469540358ad614f4226850b0a1200d4145825f23aa01743ac87611a1a1c0439093d3080a4bdc674433d81520cf212dc0510a16105c69b845f207a09546868d3b04b60e4c67491bd1a560cbc3b682d1169d0ab6054842305590e4e24a847c867b01441568865067a1b1c12742ad80ae0ab46a1433d80a2117c432876709824942168c3111a410ab6028826304e34f9c67e42639a72131428580dd0f9620ec3f487630e461b840f081ef0daa152414593db133248ac8aa41fb8a0e1424587839b016e28120d3c4432c9d0306a02805080af014402b8ccb0182487c66841a58aea4e6402840c181523374060844719b1046e306811b0905030606081a51959030602880c126fa106466d41a580ae471c665410782261ae2060c05100ae332c1f680c1020e33642488cd70c26048c9ae96cb289e0dca083c05719960c2402840c180a2142464184c300224d1a054c0510d962b2c02840858d96014202cc5b10d96410a02bc05119b2016466d937d0d621b2c66e805700c3141c24f803b0a8e111ca51405980b2334c030841319a101860289351082e32b202cc059195a014420c805680b33364028850926a2334424f8059124a1f043ff847d19ae12bc641405980a24d44668843b03f6335202bd38b19a101569c580518a0e015c028805500c2016466591b926f64b746668cdb195a597c3ac87ff082e334c1fa83f30016146c2078481095e335a030d29500a90166911805580a2015402b810700c201640548cd11a8634f42508ce9255a33f40d287590182021469541a58f96098c69c84412ca502a602c806100a2015402b849d092e02a46b48cd91abe4ab468181a50eb21f2c20a823504e235320d2c0c11a5e02160cc81d726a5016602c80610062)) (q (ReplayFast.packedGroup 6 0x2b820d7c5c70dea0dd435f849d15fd069e2c6867d034e2c244438afe834f2bfc31483af15d506960c88a14834728541ad8aba832305ec582858d0cda0644582858d004a26f41b4836f15ea2bac55d865500fa068c434877704d2087c00941a38b1a44020c8c025137a2c142ce8abb002601f46fa819115d645e4a414191802600941d783b7225a2c220bdcb050b1a2aec009835115d60e841d78af716121a74a49884710aa0dd43128afe82b70d5c55d414f9f8241ea0a6c2591e95020e05182b70b6636bc2ee85b322e22b540ff80a3074a4724006808305620a7c8e986c909ca285c25c8905075e0ec49ec829b04d6170446a896508f215446d28391171a2d7c1c48b20821f11c408981110ae257242db817f021e16747a884c12af2526a087c1a30b3a053414981dd0dce043c7a889410ae2572408880a702161bac01285cf09821c3487c894d1472220491d414d8dce068c0878f510ae257242f78293029a25042ce8111014e042c01285cf09820774386894d12ca48ecaaf81ae829b3d442b895c90b6e029c088817f022600940a687532935053608885cf1e79050e59e8b170b922d1209fc05f08dd04f62a489690d6e1732096c0db119e293a017c02f2b7104ae2498495080504a6170876e824b112c47d411b8a9615b2054c0a9117600740818a4c823353cc15840f3968a00445a480a7138a171458b80b901e61c9c3f5951d168103ce05389c501d6289405c807b01f902b67868f11089a38c202cc0f300b21854179949d0d961b1c10d8113023604440858f21028607fc0ba832727a22cd444d893f070603d423895a327162204056802917710456615898500a503ce15b83db0c2a54240928017003a003c17983a52d6a04ac3658119022a004402c949d149a3bbc081888102520c9415080f3166904a69b683a50d961b1ca6f881d02523cf2095c0590c2a0bcca4e82b7074a54241b48fcf001e15ecb05412986663d8c32f80750505016630a82f3059a016408dc10b1499016630a82f3059a4d9c00e83a507561b4c8b9949d0d96045408c811b20c204a40098bd917ce2edc5f1805910f504a630a82f30d9604541668119001e4d9c9b683a507161b1c731812907d204aa094c2a5025104ae36592d11cd61b1c59a878f096a299a08dc61505e60b3400e9367074a0e2c36986c70436046c21982b2823710dc98b851d0861046630a82f30232046c16741198232046e007910682330e942af861504361a7c30a82f3059a0e941c5855f293a1b1c10d9641166a413c34083250b7e057c77786cf0565045600880ce821f154c2b9859882070a7413d4101864a15fc1268017118d032e232840880ab18c402a82ae81670a4c00f88c281530a7caac409186ee091431840038006024204dc0032381025e0018750810b35e484b4075854e29ca030c94f049901665ec83351791015e83b8f7705ba408202ac66106fd01461308d94800b154c30784ee8007000c0d2805480070144002800300ae4b3467f4057800a3534002800300aa488469b80a91aa20144347855300ae352c30996790c961ac4030830919d5015e00280550152354400192211a6e111c028868f0aa626243e087ff062a046c67592bb1a450156002800300a20154081800500aa026c6a7405580ae015403a805900e6021428580970202359c6988d61032212440598d5908be2e0a059c00300b234c40658cf3008e1244018807300a222840598d2704b60be474b84c72575040604d8054812f015402c8085012d015e02a8059010a015c04bc4191a09015e02c807300ea015c294887c80af015403a805900ae1064698405780a20a3c02a8059024604b402b88590ebe10643d28cf31a4e14a404b817d06be344202bc2e105aa339a02ac07500b20214028850900aa350467e8d2b1a7a098402b8d3b095e0a3c294848b1a1a4be4690831116a5015e02a8d4100b2021467e82610a8601d4695810119d2015c0908d2105aa046c9d0934080af0154674800325d6014402a8ce90006011c6a08059010a33f49a087590ffe046c02b8d2082030b840be8119092a4d7a03ac059010a000c02880750d2601546a08cfd237a34f467480971a760e4c40387632682457c16d8d21022202a4a098d4302860a1c68c409780a2184c257828f04aa121c00b812b24ae4944207407580a2142c2848693237a026c6b38cf3093e025c6b084af051e326c264812b08ce01d204bc49f010a341402c803100060c5440187c51312025c21d8d6d138e356204dc41900b30214028850700b2026c0808cb1022a46f46618caf093e25cc3e2882909fa1ac4a084101829e000a04dc0050006026c65c87dd1a59026e02c81010a8202140028051013632f465881911986043c3b087c7022a25cc4c4849f19820a546574115800a32f4661800304f210ec4e38cbe821f000c028885927660b5465793071969040600280031a9e1f746624059810a00140018051022a4d4469b8cfd021e019402c8101277e066c3f48ce91a561d8c2428d40822b000c02893391975040e99c8d368203000c087805902f603ac98440c1804a033a02cc0652b2100d6017825321d50016080800500b2105404d814d197e08d401a87e1049232ca04dc10d0005016608080551a7200140548d4300a2154c69e84412ca61f843828103080d001600180050dd2) (q (ReplayFast.packedGroup 6 0xa2468b80031fbd09668dc8f3c84ab1bec37c8bdc827b163409e42538b8a1bd4313825528ce17ec36b825284ab189c36e86d929f219e2129d1a30d7504fe032813e84930bcc30a80590c9904961458124846b02dc05c8012843317fc8d08f8c842f00845df8012842b006404641fba14e023401840cd811a0332073c69320b103368539323006101ae32f8a1b1d39015e49a80e71bc9008e011887100d649941518ad28047591c9188577293e1754066803100ae01ac7ae939924ca09342ce870f12820a4c0ba816d064619b477f830d08565224832802303ba07aa011c4d100463772066c59d2c8e01ac93282a30aee09340ba912b0baa512ca4f95d106460c3c149842b00ae19b435e887111a6147c8f181fb008e0444066956683f74424a4490651ba6434c42d8fe71fbe1e547f641818ef636aa02bc57700d60934191926505a61754151821500ae056447f405785a601ac93282a3042a07ec2bb824d064605b4b0185d503f247ac59192e11efa013cabd8057093a06020fdc57700d60934191816d02ea580c93282d30baa07e410e82a3042a23fc591804f03f629544a642158aee085c476854c83f715dcb01806b049a05b416992e10303175410a806b24ca0a4c0ee829b05a602348f582370b0a07ec15b826504322c8403c8180844f25340bf8f828437074c0ff421585a64ed4932829303ba27244d6834f053615dc033808d23d6085408e89d925c20f6c10cc3b111223cf210ac2d3276a499414981dd139226b41a7823713e609dc0fd41818526077409882670eea1dcc3a0872d0f7206040c389ac830304c42cb8a7d0302081c8e241fb85a64ed4932829303ba08dc0988585171e2a7450093cd040e01e413387750e821cb43cb41f189f60b1c4738784807700f4a934039807600e4a4341bd837a0cc4515412d8d1204b20f7cb2f1b623b3c1428ee483d758e4b1f41cfa75625a2062c0c50a72290a09eca5921b504ae06d838f1175030e09590d709423ca2047c12b21b212847954077a15e435420b8e18800f270c5404001a52a498c9bd9223011e030c9c5813d2d26436486a800125ba3862000d1b91f4609848dc8fa31d5a3cac25081c305ce25a43b087350e42000403b90c1088601ec003413d811e030cb4990d081874b749c591b9252a5a4c9bd890d08ae0fcc28d83f50016103c25781eb001a147429d92230b82030c72780771f2e11140848b2b1f42008435b910b19163d5c1d5828081874e2c8dc92952d264dec486845707e6146c1fa800b081e12bc0f5922321c601dc0e7813d051607bc85f8e0f1e3e265485e82190942030a09ec1cf1d56260c194813c83df0a2c06e84450fd21d8c56c866f1e5107ae7d290d71d5e386c10c80770eb247ec861413da372393c7578e371b0601dc35b82e704c2597c750875f0b4e210c09e858d0a21073e0e78441089a01dc75041cf9d52111403b90bc834f0a1c8b041a585e251e20d1d3cf070105fe1718a0c81a72af455c95f915890146528824c807f21049f84035842a034a018c03f1df200c401a803f1df200c40bf85751df61054a2b8d94807f46e4018c03f0062088c6ca4031807e01440188ec0807f014477c8f03007e10646ca403f82263c0c780803f1c5e014477c84490116131c38e4051a4c63c14760803f1c5e3c0402881cf1dfa01dc77d937b1e064b7420b8d9480a3068c78192dd00a1068e2aa88d3269a5262081d66328a900fe374810302224a5477c81ab1e0600fc0d38d94807f3c0c01f95ef08263bea081d2951df2068c760803d1e023c1422384031e121adc08d87c90f8a1f0c3b18843107a24ac49b8ee91dbe0e2c081936310b2144414d866d0b3a07c20d1d2951df245f401acf030832104c6ca86ef1df500c677c84151df615d401895c91e0900c60d58ef9082a3bec784854f043a00c40d288630f921d8c0f5803503463b4cb378ede83d70a1c76f8ef9082a3bec0d7c57525fe486c8b8949f03fd069e20c8ef8834b111c78041a39e123b041438be2820723fc169838b2846027c296810314a506463438b350c7218fc46140058d0628fc002417b806e00c401e8d7482b7056c094957e82b736aca238d8c804300843368abb1f322c140ad817b1602194c88088690f7a064457d81a3137a5b5c0d241a3960a056c010817b1602194c3368abb1f32440443487bd0322029c57d419182b6165c7e881eb1379056e01081a3160a056c57d802115760d4457583af03222c220adc15b004105ee2618021160a05ec57d8a1506b206bc57a866902ea19b455d873904ed05ee0d78af5004207bc4de8025160a05ec50a858d034e21a43bb8abb00fe09a4133823720e2004c10f8aea83df00840f784c3034507be01084c3142a2c140d388670e821cb455d930503d24b3a0d7c1af098628520d7c0210caa0d1c582858d211644044de88690f7a3f4457d81af00420d1c58286550b1a440442e8799231644cc55d41eb804a28520d7c2ab15c500865838b05035e2aec15b81af15f61bf42638a150042089c3dc41e78226134a0d7cabb098e28540d78b09075e2bac1a78aff0f16004c10f859100fe09a4a61818683c3171c9504191835e064458341af9576004c0d780a7137906be07a82b108e6171caea884710aa21243b887d90bea164403e8421035e1a6434e964115ee2bd41d08aeb066e) (ReplayFast.packedGroup 6 0x2ae517807b139502260bc864901ea01ec2ce808b1c4901be543806f15222a3451e85dd0b8e28ac2c88089151e167431290e10c921324055884910c2221c484819481132a34515859100de2a4451e85c7150e022401084f9015e29ec32294490db20782057c06f15222a1c044802109f228f454685c70156211c42a86c30a6e18ac53883a114b502ae5468a2b0b2201bca498a9081132a34515859100de2a4451e8a87011229ec1d68a5b0c5602ac4239492815701bc5488a8d10aa0dd434e83a314e1022651e8089135611c4542806f15222a342e385e72852213442781df0ff649542608a88811301bc5488a3d151a171c2ee8a870dea082c3d182bb2c261ed454286d90bc617a442a81e10d76292c275849d092603c454584c1035a1f9c7fb909480df2a1c044806f14f62a340088021015613b454584110b8223845428471151a28f40378a7b00421bf44d581bd2b3902ae51e806f14f62a34008802124be1eec05589ab016a2eaa055c06f14f62a34008802124be1ee44258471150a48e45154089802200840378a7b151a19140558641151e188c04440ab80de29ec5468a5b0022008492f87bb0e9a191431188a7150e46b45458059076a298435688e5015616f42998145166a2a3c48b865128010246010808d046101be1d7806e8113500c515406f84b230a4044822d247e4414006806f07020044073406fa7ce28f433b806e8113096415b811104b230a41578a5b147a28ac10f88a7035e48c41c088a90322022493186c9159e198479f908904c63142044ca5b147a28ac10f8259185206bc05788a7055e0e040c88a8d14f61bf41ea87b9109602242fa92391509022645482af056e0394318809129220c6405f821b011102be12c83811152197c5468a7b0dfa30a41ea87b30f4e0abc135844f053e2c540d180af0d4a29c49388a8a835f0adc5158a3d04ce3cf422781131b4a4dec0d7948884cf28f493180a30d9649dc7bb8f7d04c712745434259947a0ec40108259016a029c4d5425987620e941ed8a5b147a28ac54684390556033c12c93e702b245e4b1291051aee003c1518e6511763a74a0c947a84b3008452d8a2b043e18d40468e28849b09ac3564249899e3cf40be81ee846318d401842118b122cf2107c5c5167d074617282e31d9d0696105820714fd05ee7598285202d052616c8e44828b1b1c091c63f1195046e3729031065a0bc4558402b82f6506c6d6802b1c91041e309905c817f41641df40b19bd637cc22384491bee1ba46bd40998cbe232204ac16500350176037825900ba02544ab86c5275a0c2429885ad02910256037825900ba4e7493b809901620a147f7823d0f821f2c9d3878d012a168429685b11fd61c0c0838fec812b08f43e288430f821ffc24e8285017e0254293851f0a6a4f0c350917f0d623fac49587191fbe0b4c090861f16623fb420984cd1fd211ec25380ca812b1f2c2248285020e3fb42098fe9014a3fac04a84cd114210a47ef8457065e0692083d35d08263fa205fc6070c12182c7f68fdf26ba0bc47f48107082e373a058c06f1eee026412c805d273a49dc2248f4f0bba244c3658957047a1f043e580b1017e3dcc9c684cb23de2cb205fc2590aa201bc9ce94211e2902c62ee891322fe55247b98a17271a132c59684b11b21017602e926304b10176018806f04b2026493b80b10a9e0a147f781c30892127c76387c90e6e01744ab83df2cb625146e7405d80620a147f781c30ab209247ef811705b60172058c06f04b20264058855904924eb429689871eee49dc0188f5f022e246402ec449122a150402e878c816301bc93b80991eee11247a78093130e252412c895702361f2439180bf01ea1774499802080df096403793ad060e14b496f406f84b246e404c825721e61574623877f006200cc03781c3016241547f78df320ce41dc2d591390f821f2c9d4845704ce152c1ee803120421054107905f2c763eea037c2590aba1dfc8dc8257013205141178031006643cc16982ef075e048c15b80f500de02fa0a2c09904b215743bf803123723c2412b90f3188e4f1c2ec85a1045e08c444882d305de002c0a280331bd6415c82d90511fce407c29f83e1012a0844305811723364b94187824d1f71051601896a511fa045cac44123806200cc784871f0e461ccc3e48145022e0744004823d203d026612c92631cf2098c04c917f2302146c74184191af6219431940999d023a1c73c8e611cfa0f1413a80310132201472340998b56026424e89730f821f143e58843085a223c2658e7f0246565c2468e6f27861ac449542759cc239f42d58099078a3a047438e7922721f043e5842d111e132c73f8275022648c404384c3091109d673c8e87078a44e43e4876304ea391c4b4950710720df213ac03516d9099e177822e84c7098c9f38e4684c715648bf8e7d24c63a043628e790d96553c1f4942526fe39bc4508e7e84b3098c13382591cf1099e1318f3d04ce09d46bd86ef0c6509d620c826787da098c79e8e8328ae155caf18dd284c73cf413193e725e5098e13182592469098e13a8f3d04ce0bbc0ac8263051241a2133cf3d04ea099c12dc2891fbe152c16f825a84eb0fb41318f3d2a72155caf190d284cf1f34a5942638c463cf4a2b91790dde1a6c1fc8f5b0f9a0b4c91a803104b6418c209907884b7))))) (q (q (q (ReplayFast.packedGroup 6 0xebc5ee8255133a0f6427687b717fe1cf46008013026e058c0708bc10d4a036c00c815513b9058e00986690cba2f346008163068e06cc5ee827d0f6e1cf49428bf4836719a45e6865d18020d1c0b1801304022fa45fa8b251bc604dc94287a10e761cfc11c87470bc22eb415589dd00f2053c93681c683630d3c59240e1802604d41698179011a03845e6833903f606bc260837a81c305e4169808d002604d407081af814e06ba070c2d302f205d4334808d17ea004c09a8bdd076a0d2c353887b01b62ffc0db9257266a03840d7c9dd00262fa4067814f1bc638e2070c0e108d9062e15c82c126662f5a0aac1551649053e11a80b517d1051610b8145035d052647f827505c6053a083caa9295e291a069cf6b01a5039e98a80e681a72fd4068cf6b17f217145f140bf8f9a009423980d1251a225407580cf2372131c26182b127ce16742fa87e712ca0e4431780bf1aee193c1b940d1a2f2034437783a1023102de2ef8312815b02d403d83fc810f021c00880b7015a0ada05bc08701d602b41d183ad016e13d451689c916422d7c5a085cb01721a7406984c1171601ec07e87290e7a2e3c148836a81a7081c5a080af189e0d4c37986bb01f621e205bc087075a03ac0568b93139e28cc5948b49017204e41ed80b70c92313c8d4840327d23a1a05bc20709822e5c03d8165055a060a056c025014e02dc056909309ea2e3c5168b6b265208242c586f0815b02dc2c28087004a02b491884c1172611c42748b9b035a3fdc40782c30bba374205bc0a7016e02bc2608471015a2e4c5cf8b73172e2e2437e83ef07fe179c20d87d70fb21fcc4248459088217ea056c4710982009427a81dd171e28b45c58b830b8a02b205bc0a7004a19b405b84f503ba2e3c5168b6b265217a42e28716816f029c0128b9f14661b445b94087810e2b2455f84fb172502b606f845c810f02b40538471010e13dc5b58b8f164241fc5c140ad815a021c27b84f1171a1a944e482c5016e034c26383af011628b42ef808d00f6033c6b940d3939211cc2ce862f01a6022c516807b019e361a069c0bf075e0da45a082b1019e03c42fa80c10fea186406d88a504ae0c940a440ad810e13dc27889c916d62e3c05b80ad015e18bc2f88a2d09862e2c20e865306820d345a083a916be068492f8dd90f761ecc36c80ff0f4e0af41c340ad96d62e3c37e84c7145a01ecace8b20810f2afc2748ac3010e131c056808d1416177c3528abf07de48c4069915b08e213041628abd108a53dc56040d3858a365a056c4c71416190420885c1075e2ae49d39003156a0cfc455915b08e2034a043c0af157e13a456188bd07de062c5058025058a0b345598629020e066c043913f04f6513c98484111d0a02b402c82d7106d041e16284c30d4a06d428c81b30362041c52a93ed007a08fa0dac2c5098600942fb81b508222a5416341b5836a098e2ce823e836b09fcb50826308c206d2166c18b1416009418e42c7819e5692162d38b24c610420c5cabf058a26d48ad8ac5015e1be449385f103162ae41d78ab2858b02bc5629343014e1b4455c42bb86a250ea159d6d501f903fe40b872d095607a407f42879afa0a1a156d29301f90a9e2338472850f36147ac8e1e82ff05fc0a488f705b223e20bdc4bd02f60a1c1458e68854b248463d8335069a318213bc35504ed07de14d932c83eb28fc7a940cb83ea07da01ec579019500be01e802e803b007416242998aae47f20fcc1f906f10a561b88662851f07d47e5428d963e1d12142c8df0fcd09ee13d83c0850725940ee427b84f648c2105c3cb064a04aa0a7c2d905ca3afa0a6c14f0416097c0a6427b804a021c0cb8c47270e17049d384c7098652f448991df12ca18bc2ee80eb004a0ebca849435072227945768b41187e09e610192c284eb100c00482d711fd099e1338f2f1e1e12447944267ac0e127cb0442638c1e59aa12cc3db1e7908c61ed8149920205fc0a48e5684173f6c7d741e1816a27ec2e389fe83bf2f2419d8bea835f463c4f14145828a085a0d1c23513be02ec4e04145846a02ec4e840e799322faa060ceb715ae30da05fc0c1004a02fc1d783971d620edc5648eb7164222645c940bf898e0f6c0608025015e0e5c74180bf01820f6c01283971d06039c5598ae71681039e057833b156a2b9c5a840bfaa162cf2057cb91028a28c45bf8b27173a17240578ac7017602fc27b84550fe21cbc05380e6828b2dfc5938b9d0b9202bc56380bb017e068c5d083af1722051427b84550fda07320d1c0af158e00944e6820316fe2c9c5ce85c9017602fc27d86f5041e2eac5b28b9110f20e84a928604815f2e7407580bf246202bc05389cc815f00442ee859d164e2dfc5d085cb01d628c405f80af00f6388a0a2c60500222b1c09d8b90817f2dc45ce8b91028a2e8405f80eb146208245bf85c509ea06469db884c828b2dc45ce8011158e497c3dd874d16fe13dc47389cd004a28c4a8d80bb164d039e4e691511f1902fe5d08b71158e2e740738025146202fca2c87b91096524c59340e7973a2dc44e6875716fd02fe5638b7117422e74104871d09f617149db927a815f518c03d858d015e1c9c3968855109e02fc1d683b128722c9c8499535290902fea31858d00f602bc394873d040e4d0c31781370306078c3ed8b26815f03f459380b90e39) (ReplayFast.packedGroup 6 0x29c63a81790362029c63a80111616009454e820903ba0f1c2388c9f01be0064651816512ba1ff40c380968033077406f85eb0032009454e8209078e060c65286a501b612c4334815f0a3231740cf88ee830707740aa84f1257e060a0d8c0a718ea00445858c3f004a2a7410483d30f6e1cf441380aa835f4f34055418b80f203f20c3c1a103070ea4633417d87a222dc0ee417986aa02aa0a3c96d12c90416373846b283e25e2063c0eb0b8503168f4823f0cce128c25096bf047e453433340559c5a029c06280a3004a17743648a170d1a0152062c5ad018a029c15782a30526160c80e83830dd6286cae585e31b02009491880a3066617046d780c70112051c58d929b0b2222c462883851bfe389413787790479031e2d68daf018a029c15782a32b7a1bacae586e71b02009491880a3285e2114260924c818b029c0bc80c70bba208c08280c507661d520bcc3fb0dd6286c053901d02f20abc14982a308021d5400c82fd278653841414179814e407437380a3004a431c1cf801906360dda0b9c10905160ca20b1c08d18da00c20aec35301910556643815d02aa31a45f18b7702c601bc9e68c31075a0e841d7802118c6322c7b582010b0207744fa83912585058e5bb8c870b220574199815518d22f8c01280eb017e27d401080cf072201f410192c31ed60ebc618821f1ca6088c6ba415d82aa31a41ed815d00de2ddc01289f500fa05546348c870b2203ac06783911666088c6bd415d82aa31a40ae80a713e905765bb807f01ea05e4045815d0b0605546348be300223dac4c8415d82f2022c5bb807f02aa31a4067839107b635ea0aac3d1055e0a4c0ee82b6829f053c03f807d1359053e4e4807b145904e609c8de11bcd04e620a8419207103ce075815c815b03cc59e40ab829e2e3c0b18a2f02e605545a280ad16de4c3c3db873d069604e40558186815b05cc0568ac507462d8c34e8155168a1ac40b18a2f171e2df4161880a82ab05541d6817c82e705545cf817302fb02b45624173829e24ca0b1c16301d62b120b1c0ad02ab053c15b40ad971e02b405781bb029e272c1e48089040605545cf86f309f218944a88b6307422d1409d951716f905565c780ad015e06ec0a789cb07922df404383ef075e2d14314813b039a0c5c25240ad829e272c0448b7d171e021c05684c7145d02b609b80ac829f053c0538b6e829f2e3c0b9814f015e05540088b9f02c62d144368b7c82c705540b183a716c5058e0a780af02aa00445cf862502e600941e88c7904121a7494f808716f905560b9814f015e2b145be80871339053e1e8814f0982044c5ca8b8f02e600942388b8516fa0ffc04383ef02aa52dc1978e07210605f49118f1682ab417c7c59054829f053c2608b94829f0ccc0b9816502aa053c3db88190e7a058c459928316aa0d9c5a28139171d058e1ff8471170905564a38172829f05cc10487bd0e860f5c37b8b9f00222e3ca808ac481af497c3dc884b0f6a1e043dd87ef0e5a02d43cd86fd0b92206cad6929d249e3e342ff85e501ae10649a0913d08a1008e01186b4802b002c00a8243119105062dd898e815324b417b8399015103b69e88bd080cb23dc1458e6c80bf0a04076404380be3ec40a090e10086451403290bb029e104ca8f414f80be1c2c7d8414180be515c7d8405f80be0114851923102f2065c0cd840320fa04a40a7814121b2088c870841321764e4425785270ece119c386414fa462066c83e825f0446438202fd1c700c63f7403290bb00be48c40bc819b130a4b7483e812904a2100c10e8a6921464ecc0a0875921b21d94120830f0622002430f889722e5049e56b8eb68113007404482b6803b00745fd8127148a02245ee8b2506aa053c256408997d202245fa84f7024e291409b801d17f608040b2815507422f5c90787490e7a13cc0c141558112049c5228bf5026e06ec04681ae81930f6c0184089802603245ee8089002603245ee83ad1782049c52281b1024e291400980c917ba0eb45e08bf517d200745fd81651012081c0aa40c9824e4cfc0938a4500262fa400e8bfb02ca06cc60186f702c62fd427a82bf02722f040c5869d019106ce008801282c71bdc0b1418b874e2f5a0b1c127148a08241eb87b710261cf400e8bfb02ca2fd415f849b06d612a44ee814f87fe11c45f84127824e03ac0094127824e300c0dd8be91bc6009406789dd029e2fd42638c010c4a3a3c9c58eb4824f00740dd802513ba053c0678be91bc6058c5fa8bfb17fe11dc01281271d51058e0dd8025019e27740a78be917ea0b1474740e189f6239a00ec01d09862912044c3b11805007600e80e1002213040448155814e2772044cbf51806300431283ad26de0222070cbdd17ea038400e801118061bdc10483d90f6a21543db8861098230041ac867a81c300740088c0309ea2fa200ec01301c2300c00e8bdd02aa2f3419f955517e905560aa8c0101c200741dd9037077d05560708c03002600745ee955d17e900761ed8155178203840bc83bd003a2f3419c81fa803b19a40ba94df228e0074818812b071a0a8c539415581c2300c009818b07422f5c0d08163179a05543d7874d11162fd20b1c163098230020b1c0e11806058c009418b81c2300c009836306e22f346008163a24a2fd20aac18b228d03862608bf5180203845e080130402)) (q (ReplayFast.packedGroup 6 0x44c087847101963d1c3a995a482c30bb41c0413d8156021c09e80ae80e301c41c0410b8156021c2e289528197029c0a980cb0216488c08880a7004a0074742806f17b238545f5410b82220174238811e819704440538153244643bc01280cb02aa1324259894c819704440538153244643bc08581ff2446029c0a9802502aa13244a684af0962032c08781e682a70bf43c940e3882211c4af286cc804f11c40c68631004e16743448b14804f488c0c686310146047c44080690022158c08980eb00de04741578293003e04c40a9802701c605c40b0916d057e469c6e84153a44603ac02681531852077414281e7237a0baa0c6c2af0526007c03480eb2b7a0a8c14f82b7023a488caba8113021e00442c188810ac606340268153185207740f391bd1f0a262c175418d81d601bc098802701c605c43e6816122da0afca6c8bd880d301a40c683a3032a527c10d41958022149c127935d23624ffc0d6845f13e101a60c681d7289a01a4233943d23ae58ec62a840d081625e422d85252436146c1fb810b0f9a004407583a323620f6c1d693ff0f5245fc70e418d83a60634471880e831b074c25b81ff055e039415b418b83ae08820c4c2f1018f031c74b4187a2ca23349d1400385be000a0c1c3f502fb25940bcc88102a9058e22592e282bb0f147429181078a057c742847308be095c0ae8f6f010e492a0afc3c51d0a02941e28e852302079a0aec27b1d0904d63d68f7a81fb0b8416a8ef481f74dec83940f9861a0e849bc40df94ba4f34516834b16d50346af39494819f0654a6b40c980de08441a783431839015e02b8030807300e476140979276373a045d22327160c82039c3d1098e29f400c809700e60eb40458c4314062fe45c9821f279a01e42c882690ee2212406895d48117032400c8073012e131c2ee80d1019e0eb45dd83d114fa01ec590808b279a16446fb86951c45033e0aa83d114fa081c1d680b90116053c6c480fd0e4e1cb49f4822d10aa213c9618da11b7202b41739484819301cc4ec83ad13ca025c26380190bba171c4e493cd029e022c4c84073812e0f442638a7d003201cc1d080c90402033c50180df13dd033e00c83d1098e29f4064820100e60e8404b80cf17f202d45c982052585033e03d8201019e2f5406fc1550722083a067c0b50b8e4b0c07e87270e8e2d7c47881548193025c1e884c714fa00644df8b0d0026081c2e38abf2aa64b0a039c3d1098e29f40648c6d00e6006404b80cf040e2afc0aa85c5046a4b0a039c01907a2131c53e80970192033c6368207026a2eec0398b40819f2c3409a8c428193131c046809707b600c40648c43279a2e4a064c3db098e023401880c915da4f3455f40c9898e023404b80c9177600642e380ce81930f442638a7d07b602340188097279a0ce406440cf8bba033c1c88e3c81930f442638a7d040200644e48b510cbe2c841de82b1183602d45c6891b22ea17d45c1409787b6055400884c7075e02341e88a7d0032033c1c8809718da058c4ec89e5067217244f68e3d274e01aa04bc15507a229f400883af074a0e4404b8201029e3e343938747019251c40e28bd4819305547c687270f020ebc2e480c9184a180c5af40c9834205542e48201075e00443ed92c30bbd025e4df8aed0026172455f8079056501ce2e380b52585006600c84c702f202ac0398c3f012e032200cc073003205f4653815d02f100660398c3f015605e404b8b0b0032280404480df043e32a40f8815481933e2404693cd019101ce00c8073106a31d2039c0fb1946060c65380ab030e32a400c8a0100e603e454e40738306329c0558073068a025c585801914020dbc04480b50b3a18bc03e8df5021a2cca07dc0fb09862a7207dc0ab0032280403c8183194e01cc1a2818719521bcc04b8b0b040618bc8944073830e32a40c18ca7015600645008c5d00e62a7441a835b18ea0d8c07c8ca3228e537c177845301121674317878d030e32a462e8019015601cc54e883518ea0e84633869d012e2c2c0d083631402060c65380f91946451c15c83870f5e0d6c10180fa81f31bcc2c98f8e80e7061c65480191402025c585807317ea02d40c4809716160e8463381a102bd01ce62e83650306329c0c38ca90de6025c5858019140231d4a2c87bb0e9a062c0c6940d039a079409880f900e6582a0c6c0971616006450080b517e9062e04b8b0b031313ec0aa418780320c720c1c0ab012e2c2c00c8a0100fa131c045883518ea0ebc04480b5019e17747b58d8881bf037c0aa415d82aa037c04b8c3f153a02347c4815c82fb025c59c8649011a3e24201409782f2025c044417998ea006441a415f8032280410181cb0e96178407e807d0155037e1d78c3f0156006450080eb098e2c2c3178ca700fa0d447c687290ee209a410f8bf4812f0ec405583ad187e0064500815501723dac27380eb0f0a1cb400c8a0103162a7200cc0191952029c63a86f7004a2a74104809703ba02ac1eb807f0f6e1ecc39e88610f4e188465180df194e18bc6298189131a19fc62e816103c608dc32892592a22319c15c933081bf00646548097014e31d40558025153a082437b83d70f6e1cf431084c11945025e0128097035e30fa04bc019195205540ee817d18ea02247b580ab031a2c2c04b83a118cd025e136932b0a5e51ca00cc025153a) (q (ReplayFast.packedGroup 6 0x7ee7488e751d0624e475c41f182ba25340aa4137834600845f580b5026d02f605e940a80e717d4ab1403b94b2247a01ccf4d05123912017c03b005e00e200dc01b00e5078600d82a68347006c0d1412d80360782084c109025907ae00d81ea828b006c0a241038036040a002c1090009046600d811883cf006c1e6414f8036053a0f2c01b0721078e00d839683bb042479141d980360a5a0ebc01b0c01073600d956c8397006c16441c780361bfa0e2c01b1b9106f60848a74830b006c0c241b7803606f20dac01b227d06ce00d95fa8363042446741af8036504a0d6c01b2735068600d8e2c833f006c4d6419b803626ba0cac01b13c9063600d89ea8307006c4d24177803627120b8c01b13b1059600d89e082c3006c4e8415f8036268a0a9c01b13bd050e00d89d28283006c4ea413d8036269a09cc01b136504de00d89fc826b006c4f3413180362682097c01b13c5049e00d89b88247006c4d8411780362822089c01b133d044600d8a06821f006c4d4410b803611ca084c01b103d034630590e912d501de6d281ab01a237e403b8dba81a357a406840fd9e4e03f409a4105a462066c05f80fb80360ada07ac791022e25ac305823b0425019647b80650c8503968b5852b2311038e09c902f1bbe40a206ad2951af50336a6f8a26819741241448fe281873b8c71d82891e6902a69a88830814f015c0aa40a38d3a25da04cc711081e15f493540979c2655c420c96be81070154041409580360ad2045c4b114a901de1288dcc80e30b0c1d7814280bb055403781370041014e33a80ae804f37dc6f580971af500962fb8880803f0bfc58a401b803610e200ec58d0b2202ba00dc11101ca006c2ce801d01860a4c0538471004a077400f8285099222fc439805d0146009c4a691b9244605cc7044027a716057c02b871d0616551a00fc02500364444053801b02a601c200dc01d01860394149811109821f9c0ee801b07da46e4911938b24c65a4c0b9808f2d61006e14981dd01ca030c26087e7003e044c238801b01464f049d389e9025e0baa00dc0270526077407280c309821f9c08880a708e2009400d91cf00ee2204029808b129a0c2c02b408b8a4245b4614865f2c820cac05482f50582051a029c01d0186044c08880a700a501de00e80c3022604440538471023e014e3188f5d2399006e01380c3098200740898111014e11c400d811f0bee076200dc0e509821f9c14981dd00ee0094440806f0036014c02b8283049245b461481ab089e0cbc06a809880ef00d40d591ed089e369201acfd71299006e098802500de02ac5b38b7902ca006c8b68c29065e197c0ec844f05e20caa013c29303ba039406184c10fce00740898111014e11c4012833300aa1a4c34a82831bf6380c0988301263e02ac20b8027110201bc5b3809516f1009e08f85f711890076061811101ca11c400e91b9004e0154180830305f601c4882822f0982003428e87e7086a05f2013c01d2372044c08880a7004a009c2ce8fc926de057c18f8df4804f044400e91b9014e11c401284c1004e01dc0ae803500d62f1a03bc02508e2029c08884c1004e00748dc80c311023a1408f8bc70c62197c7ae80f50d2d009e0378bd917c248ec58e8be507fe12b200ec1130222039400e80c3014e18c40518471023e009c04580cb052600940ee828500ee4dec440923b129901de6d291db11b201dcb4982ea811716746d2813d1639009e23880c30222029c072801d0c62047c05180cb050a022c260895b0d1a05040138183001a2c52013c1ff004a047401383670eb6531c0bb408b814e00940b08070803b009405381110226007411b80cd08e258ec07180550b9e5694089811101ca038c2e78055004a029c00e8237019a11c4b1d80cb01860a4c911807109821f9c0ee9693011604247a2841704c2021c85540e3804a029c088801d046e033406580c3020a038c9bd810b1f924dbc83c8127089a03ea085ce0507ea002c51a40e3814e044408980cb004a007411b80cd020a11c4b1d80c301ca0a4c440815f050e038c7e484c10fce07747c1825d02162ca2082c02524c64e9c0af8fc91d3a2f1a065c111003a030c149801f014e00940d580cb014650149e08631025e4e2c11b936f0fea0332065d38b08e2030c0888113014e0414318811f035622040658da5163904169c580f5804a029c0888113003a08dc06684712c7606acad240cd80de2f6413b8b1c81970094a5340c38226044405386eb0bc6043c2f7829f0186286c9c593e71c3a032c4b78105003a0094260888126de01bc5ec86c11639032e01280a70222044c37385f30bde030c06680cb21c6487c01540cd8526007c008863d02460e0406640cb8222044c37580c31436043c06582c327163742065c6eb14360a7c151829301ea0e144588d7f012651549c5877d2b4a563a061c1130bde0a8c0878293019646e491180011b5e50740b884c107ea0fcc0ee9693001e147c8ef808b021201dc6288261018501de161807682e3044408985ef019636bca0e8001244646e414f82a3021e029c01280711b4a0b0c0b8805d26de41e20b8d33b1f91032e089810f052611c40658283287e03140ee4071814e044c012805500e1032e08880e50546043c05380cb11b60bf4013c025011a259c01340cb804a032c2ee85830429032e01280a70222) (ReplayFast.packedGroup 6 0x54a6f896f23a601b4179940b0bba00040a381788047008c98184388047005430c93cb29be132421c80150cbe24b409585f50215005601a801500460e34a1982a30871008e00a832303fe0a8421c4015806a114c002843904860054a05806b237201149c5870f24c6225403940158872090c01a801508a6001407583b10bba008c03891b927164a54039ce9d0426075a038c005002a00d421c824300460ec42ee80eb09920ec421c82a30542006c10487e725aa478402b826704be0b0c07e80ac804703ac918843905460a84387859d0356008c0ac8071003602b43f38f6880d710e415182a1002a0014a05806b00e616740d5801b0fce3962039c06b281610e415182a1006a0054388800500e60dcc91884c728721f9c13d80c100eb099c0aa40738e220dccadf81050f3a392a035d40b006a00543888005028a078c038806b026e164c15d923f00e901ae263923100d6022a038c1ab02b2052201ac0150e2200141d783ad08721774122803502d60c8c91880730116167497f8f5d03b900d621c82a1075a502c1d785dd07420b4c00a871108a600140ff8035064a197c2ce810b153646d4039809500e2078ca6d40958b3a502c2ee80952b7e01d4725825f04ce026a04ac59d026e164c13381e48117502c1074075820a083a039d38b08fd00d621c82a103fe0a8c00a871103ea43d40854015800a19a40ba8015075e0eb421c89090bba502c15082a3040e0a140ff800103ea05f200ad14702ea19a400a838f0c3a2374077839c802b451c0ba866901b601d4125838d258d0016002866902ea451ca6f812102360bc403a8201071a0e72002c02b0316488c3e680350cbe006c21c8015000a0ebc1d682f106121774aaf892d0e363a7458a84bb02da2954026d231011606cc6fd40058f9a00d432f802b0872005400d9223031602344b3810b076201a41d181d3162a02142fa80f10bba53cc87a81ff2582003c52a803d0356001411380ac807b48c401281b7099e4f8c2694035899200ae0cc8021a446085401084c70056065c01e8073006900f6010802b04e20854911819709864d6457c80250d92177201ac0350056488c263819701d600f405f81bc807b488c085803d009a06f201ec095102100d610a8021005609c426384c3007a00d2039d0130c921b2cad2403da4464d642fb81c8806b085491184c70056065c07581450b3a0dca010c02b098e130c075802102aa01cc0978c35186618143298035180e583c625884f0e5a03fc5db403581d6065c015810b098e085403984c3031e00f413880990296055491180f10bea2bc455b80351679052e9119013025b05141b9403d8c0a30cc61a8271021600f4311827f25ae1bb4625840f180e03c42fa828f03fd00f661a8c330c0a30740b3812d0b1a05541389223007a1674175412d8ca611d455b84ab0bc6241c40a403da6b200f455b8e0280e705540158271042a488c0c784c7032e130c075814b025a4bd4039840f007a078413f8ab715e2089a039c0eb032e130c01584c704e2052c0aa80212446042c0a892c5202619240f686c7012e118403984ed0616137c6d28b7a82a303ac0cb84c30056131c0a5818f042a04b497a815524460ed405f93c5044e4fb48f1412d804209c4911812d02a205ec3538185125e06f480981ed16ae2224a6c41bd8b3a4f120bdc1550c9254c483290b509f20a920a8c40f007a0784487857d077104b691183a50bba1924a98812d081e078457c96ad03fd04b683282111d3e04b40ef414b82aa03ac010802b04e2085491184c7032e130c04c814b01f60e942ee86492a62084485a8e9f025a13e45f6414b8056065c26182710132488c263814b0c9254c4131414b81d60ed405f859d278a3dfc269805905aa038a07bca4f1f6a10da045c06502f61274731402b898e16740158215098e488c0cb84c301160c249e080f70e3a009601295a481ef380c04dcc3702a9022e045802b042a063c0a581512446065c26180eb060a0c242b2809b037a3b74102408b805608542639223032e03ac18283090116026e1b982eb03c9022e26187111b4a02bc055858d1c06055461b917f0fe900ae10d8215031e131c0a581512446065c26180eb0116122c7fa91e30a4e147c2cd852d0c0e4f4424482d3060a176c0158411043e08dc11f8dd106e6025c7bf95a50ce219cc33a86b7038a1c2461680211926316c1018d3f1bfe168c2d281bf02ce03dc04d4237891206f438884d91b4a220438e8b810042055427c9694843f087c3888da5015d087e015823f1ba20dcc04b8f7f0d6e0a2c1b6421b898e052c91181970986086c244808b23c6122c7fa85270a3e1aa42cd84d3007a185a10dc215244605740aa83091299001691885771eba1754002803481ff02d43a680ff0936124c8ae41e98b1a1be40f4885110d21e7a0f4c72f0e861d3c0f49304841f569433383730042070c04b40a782ba029a0b9c20f1cc5023e0b9808f1e62434424d90de81672a9c31f8639016610e210bc0eb1325034616f80d0800f001ca05408b8dd6022a080c6eb0201085607588ac8087010c71342138b3a1e220ebd23103ad000e2a28002807f0a2401f412d817604b208dc6e70235073e17381ce830336a40c042118086371a107c1ef0946019204ac0f1012908264b180fa840f0a1498d420592de10e2100c2a30415)))) (q (q (ReplayFast.packedGroup 6 0x4621c84c7011a4ed42609303042d001e00085dd098e48c400d83db0982001c00880151282121c9bd8964802b236c551832112ca08cc94a808f0365004600384c72462006c1ed84c100021a140d588332d524f9cb0280110c1e036c81a86af01160e8c1ca80b7132e199a008c0270215001e1ed800500021774263923100360f6c260810b000e0044342938b27ce007c00a880d01e210e200ac08b00ae03240438205012d00461ed84c1098e006c00085dd000e042c36992311c0a1a5c46d865929fe118c142832112ca07ac8dc8148800f042c0d5937b12823c244b280c923be1c340fc800f08c6001c440400d803229040cf8a1901ae29f2000c011000201543659263281603ec1d783a5006a042c48993a7005209ec91f800508723a5416580a5029204b2000c1a1002e008c000920324d601648f840018022003401181930162042c01580010986131c00b801500b617dc23181cb0fce03dc99a811880b704fc4408155016a1b1c0f68af9075e43d41574015832602c4111810b283a11a4230880d1102055438e8266801b008c085800d002a009e2fa8438802b130c00a84c7015a07b2006c023005606740b480150002130c00b80110d9a507420880b50d4e186c9098155001a502c440400d80564a3400a84c3098e076c02d80a7055224741d780bf0292079a000c4c3098e4b74911938b00020fd4162810b002a4a34a0e800d01ee11ba011c023004e4dec02e80ad0cca0014513405d81662362013c027004602b402e80b3098202d400d80de80bb02b40118017019a1322013c023002e0044a52808d2abe0ebc18482f123e21b34208832b0d4610dc91186e28047005c008805d281605749bd92dd2372008c6d281b3010e009a02ec15501220174018830905d2488c4a64035802200d200bc0bd018202cc36389bb12c2002c883801722b24b248f280b30c9e004408581ad0bea183c06d866b0986055c10740c1817a004436684110d461a9c35080fb075e07dc398805105963994085940b1d2a146c90b890b086e0fcc38981f104262f3a05ec00501f500762c9801c816b1b3430d89648163220c8b340ad875e03ea04dc6492a52437a04ccecd05ca3eba04ac58f166d024e58880b50221022e8f0826704be015a041cf3d05c207ba03fc1390b8e066a00ec01d015501de6028b13022d01ce09481d11f6101ae2bb910f0aae0034084404fa0360a24870404b80fe01f409140458c1e5a0a01fce1d00024cea01bcdb70516361a019c62521c100a64358082804f48cc83a4023a5ba000e0018deb0046498c6fb4023800637ac01191b91b55008e01b803f1af6170410e80291bf2008c018882f0eba20f40138dcf110a37ca013c5c1043a00a401380450065008e0018deb009e37e401f8d7b0b82087401480270a92083488480231bea21f48038759031200cc6ee8dcf0c1616a442d829329524e146f6403f80064a546f54029800637ac90294bf09a1009e0018deb01aa00fc9ed87610e4200a46e780031bd6013c0188df3089a009a022c00326f637aa014c029007f000c1fa8dea8053152410e80031bd6003c014804f009643ac0188d7b0eb21f2c01b8df90b0e37c401f897b1bba182c0e78df2807f0c340769597099601146f7803f023d01162228f60807f115c06e84d71bdd00de001938b1bd500ce229887c804f070c0198f9a80470b4c06381808007008c00185dd1bed008e0118df91be612740018df707da1ac400880271af6057411e87c5108620a47c88031100a36ac4958ddd05e200d6015808c804f000c05e8df68047000c9c38df68007000c3e683ed006e009c6bd8df30a8e17046d59205004600d4a16849d047a08a43e18ddd107a44741c591d31bdd00de0c58002806b0fb46bd8dab1bf201dc0d593db0eb2134c3e5803f0215000e1f6803700064f9c6fc4003806e00c46f58cb7006a35ec013826b00063774177933d045d00d601b917d006900de2e0803709a2114c2e08037240a13446d5889314ca027c05880311bd6151c1ee8dbf006a06ac35e8df902b601ac89c891f0f8203d4b4685691bb900de6d580310b8237ac0228d7b1fe600dc0118125298201da038ca4d040101ae6f58df9093a37ca022cdab006a06ac6fc8deb0062056c25185fd1be500d66f580451bea00d41108069082637b2022cdf501f6006c3174035806a00c201fc45708be03746f74037806a37aa013cdeb006e009c01ac49f1be5009e01b8deb1af6373c14485a9006a37e40d58df50126151c2e08ff310fe1cac751802702c61f043e185f90382070c88a883d28aa174c06c869d226100de01a8df90356373c6bd82891bd617047f98031006e0c2c6d5802310fa23ea01bcdeb1af6373c14485a9006e151c2e08ff3008a515487b91151076174c27c8df2806b35ec6e78deb229637ca011cdeb0b823fcc6bd8023006a06ac6fc84531b9e00fc022c293087100fea2a885b0efa44543e3883b12e618ac49b40359bea164455784d3207a58ec1f18dee804717047f98d7b004648146f580231b5600d42298dce806b00dc2a3809322a600fc90681a7107606ec169813b222a00c4a2a8273011a45ac149838301ca091a011cdeb0a8e14846e7915310764454a2a829329523d74269401582d600ac0ce400580460e8400a80050232042a002c005004610e41d683a1075e) (ReplayFast.packedGroup 6 0x6e8f680531cd5003e024801b252a062c07d801f07b607dc37481af28162b6c1d883ad001e0054018958d0c6e03f424f80d28037012407d84391262008c00f82a3054222bc026810101b6293410088c706464b040ea8245110607340dc81b109b6259400d859d0dd21592026c30d02920052024c049291e4ab4082843905420a8c8bd851b23ea4b348be91b90a4207fc0308175061e4b041028035812e08fc6e880e301a2199a017c2a105de01c2014c1f303f5003e199800e801b03ec1ed800d2816003e1d68028801b03ec007801708720a841518971005e003400093f8801b4f9c07d83db007a10e41518249001a22540ce91f32c062cec28d86c7142100be1ed93e700c64d4400291452462258408a86e503e9003e0078439054600bc0358298805f003c07d83db000a04144db91b9007a25c432791cc801f00bc07d8971006a003c01e8065008e39ac33a833308720a8c150811d009a0eb41d7805712c6485c0284057807a04dc07380af04be3952028c03d0c9e479c99d404d808e0ccc0264035801e25c401e8047066615dc21c80670546047401a804d802a082c0bf403588720a8c4b8803d01f615dc0238333075a0e842ce80050d7a018426e8050801f25c401e8047066601940f782e5002a0c34007857701f610e403383a105462934463810103ea4b02007c971007a01940f7804705ca00541998035159a48c4031800f15be03ec002950c806b00f401a404784b203ea01ec0010bb900d64b8803e805f02840d791632816518402388af01f60eb400a820b02910036006806e805300a41d8802b800e1922014c023002a0ec41169295003e05248b7896500521774069807280534a54011801f002a08b40a4916f12ca07541d881af0bba071c0aa91370a5a566a013ce0d0ccd008e01193a301d623348728023875a088200fc3a328150036013800d011202e400085dd1556172c00b8aa90de6007c50e940b040613ec93a88e914ee2a9400c89750c4a21dc4468ebb0f063e24179824d211d007e0068017155202240008aab0b9600ac0068017155202240008aab0b96009c0d28a7f248e1ed442a94eb0031003601380290046007c0068a13005e0004541402f8dea13ec070884f10f23112006c00d003e00d40118029004e08d40008007143e487401782030dea038453c887907424c74a948a9e806b28ec0038a46801b008c00f800c804717142e48001149100360068001004e00a411a80231442080c9618a328047099400085dd004e00a411a940b09ea3aca006c029004e284c0008a8309f60384011887912ea0032014c0fb006a00a42e48027017200f40008a332b5e21443c384e7075a005201ec03500521724015c6b10bba19b41d686b10056099201ac02901f600d400b80af0dea0f442e4802701720eb400a84e70f0621dca928a7c806b001c017c001155900a60148017148d00a60008a490cda03ec511858f075a00549dd8252804f00bc0008139004e044c03784fb02be01fc014819a805f000409c8027022601bca05815f00fe177405d819f0336001c09186251d7604c40d5858f1d6d00a608781d90321009e07d80070002009c00a81390246189c014819b0b1a52040af4029800204e434e813d074603ea013c3ad01f5008e47385c510f24b9a00ac023003203ec00386050046163400a8001168201f401380eb15da05540748218804f008c00f802714f9008e011803501f6001c30280290b1a54a401780010c922acc2ce84f921b900d607d80070c0a00a42c695290002192400a807d0b3a3894082848f24622b7407991e9044a0532011c02f005200540008af30406008c0a281a9258500be00085dd005e03ac01480fb000e1924302858d006a298c1f5952d0b3a438201ac02901f6001c302801503d201ec1ad802901f6001c0008649189e04cc021402f81d600a407d80070c0a005451b93bb03d100a600a802901d6297c07d800700023124a94864924621674055807928723892015c4f5013500a607d800700023124a94864915de13e407d80070b3a50e486e402781f6001c3028015003207a41ad8b40804700045a4401f87a203ea00ac015002f001c07d40158c0a00040c6813502ee163c07d859d002a049c075818302c21ec42e383db0bba41e200ac0150002063427c8194802b181409a81770b1e00040c686f502c200542e394930306211c42a86bf0dae1b641e140158002063409a81610b8e03ac093858d2926211c42a89750329004632a83450b1e4402003c01b098e0f6c2608001000e0eb421c83a10022005418294c72956557c00b86971c0a236c32d8a3529e6042a00bc5dd2212250497f91e30502013200ac011000e006c1ed84c1002a25049bd89650916477c0b7830c802b00441ed8007074210e426392310036130434b8e050cb200548dc89650e1a07f4062401592c60eb4918950d052a03e49ee829d064225940d9926315c900461ed800708720eb4263801b098219b41e880010d0a4e2c0d5830706122b2c169923100224c0c4064011805e3e1c13391e10116015c41083610ebe1e941ae830f003e25bca6c86b30025001e26383db098200042ee800712ce02340c387cd00d2004434281ab243e2c5401e401187b6131c00387cd030e259c9da80010bba006c26080110cbe02144b19109162a003c4a091df0099)) (q (ReplayFast.packedGroup 5 0x537c4a585c70065002e000800d0cda002c324800b00060004006801d0cda16741d083ad0032502c01e8e6b053a0a7c8e98285110201d200cc03d252a39ac14f80448017000c006801d0cda167400580190252026200cc003009a00541d083ad2816000c006801d0cda167401e8e6b053a0a7c002876a8017000c006801d0cda167401e80092a8e020483c8f79006241ec086801f252a474c43e82e71e1200ec82b4003801a0074336859d020a46e49f387cd23d202fc0018015045a08bc00d851b0016006425781f080071f349f391b9020a003400e866d0b3a00f416982ef004a000c83c803120ae41ec8119073005a24a2012c2ef074202fc9f391b9001a00743e6866d0b3a47a4082803d001200640158e5b0232009c0368025019d00ae8dc800d003a19b42ce91e9020a000401e8019239e374404b823f006a1adc187894a8033000401e800929be053c00c894b0b8e388a00ec66d0039009e14f917b013e007c62f8026801b03ec003800c804f002428e822b00bd002e0828015220a002c207801b804e134a006c00d01f5003e01e80371c4500361ed800f076202bc2ce80eb075a012c9188015000600341a78106801f02bc2ce8001001e3264006400f815e167401e8009020a06d41469167013a024c2e38076801b00f40048f951f7d002600085dd08a600240078047005e003401580fb000e167400d402f801a188c004800f01f6114c0038225159a088c0208e6b02e618ba006c00f001200ac006802f007a01940d58039044a00fa01cc00f001200ac006802f007a01940d58e1d246202a42618710805f0024000800f053600bc1578007299e0054324823080570024007833300aa10e414d8046801b0024007800d007a114c03280fb002f0c24000802a801b00e4006802f002e06ac0048001001e2b2c17980292462387201cc00d001200040078038802f0024000800f002e00e62ee8065005f0e2c0fb40178002157c00b9424801b00240268001001a0b4c4ac800d0012003c229803903de0b5c02340298002131c324400d8012013400a80fb075a001ca6781ab0012003c01e81e3026e164c73540098002177407d87cd000e0a6421c91b90a420004007800d27ce0684017888100524bcc004840305ae00541d68043026e039c75d4029a372003400781a1110203ec003829927ce10e401787cd0a420124061802903f6013c12d9078809f44e43e09115127241240818fe2809346e4006800f110203ec003871c80870bbc0218675018600a40fd89390195010e0828049009e010c6c584191f51010e14480430832428a027cfff0832376a024c04f1d7100e6041803901f9) (q (ReplayFast.packedGroup 3 0x3ac000859d00060dbc0048bed2816001411a86ab1665002600680fb0016003c03e801d00120dbc2ce8003000a055421284f920e5002e00786f901f6007400680010b3a000c21c81650526002c1d0836f028205c431280a310ea21bc43080110f4e4cdc0a193331696276a005c00102ca00541a883db0015003e006801d01d600042ce82c32816078c2ee8eb6801b0034918859d000603ec00781a11bea0014a34400f80064dba006c0030365002e32480948013171410c4003887203ec1ed800b238e002c006801d007a19b42ce80030046551c00b80010012369400780ab0042003400e866d0b3a00f400484c9029e) (ReplayFast.packedGroup 2 0x7d8007000a000c5f58005001a03ac0d18005015e00340758001000600240a9801301ce09e2004c003011100160018089001a03ac00180130016003c03e80fb001a16740018005002a0d4400884c30011004600a835107b600a404a400980022ff444f88670e5a3e345f640058016003c07d801d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33145 : (runProg 6 (evenMask 217) (s33145,get4 s33145 0) p33145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h84 h86 h88 h94 h100 h102 h104 h106 h108 h112 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,Z7453,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4886 u106 106) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1773 36),(R (R Z5415 u86 86) u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6846,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z162,Z3882,Z7735,Z162⟩,⟨(R Z1074 u86 86),Z5010,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R Z5791 u102 102),Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z6978 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4288 u86 86) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1328,(R Z5159 u102 102),Z1328,Z1328⟩,⟨(R Z2371 u48 48),Z6203,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3318,(R Z7114 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z586,Z4648,Z586,Z586⟩,⟨(R Z1446 u84 84),(R (R Z5284 u84 84) u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2636 113),Z6723,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,Z7249,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7574 u110 110),(R u65 Z30 65)⟩,⟨Z885,Z4920,Z885,Z885⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5519,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2961,(R Z6880 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4062,Z7767,(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),(R Z5041 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,(R Z5822 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3151 127),Z7010,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1377,Z1377⟩,⟨(R u113 Z2528 113),Z6411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7148 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),(R Z4734 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1527 94),(R Z5312 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2700,Z6746,Z2700,Z2700⟩,⟨Z3578,(R Z7279 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,Z7620,(R u65 Z63 65)⟩,⟨Z941,(R (R Z4945 u86 86) u106 106),Z941,Z941⟩,⟨Z1932,(R Z5570 u106 106),Z1932,Z1932⟩,⟨Z3004,Z6901,Z3004,Z3004⟩⟩,⟨⟨Z270,Z4130,Z7806,Z270⟩,⟨Z1262,(R Z5067 u84 84),Z1262,Z1262⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6007,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R Z3202 u30 30),Z7041,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z482,(R Z4444 u106 106),Z482,Z482⟩,⟨Z1401,(R (R Z5228 u84 84) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2544 49),Z6559,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩,⟨⟨Z682,Z4766,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5337 u86 86) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,Z6769,Z2753,Z2753⟩,⟨Z3632,Z7342,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7657,(R u65 Z116 65)⟩,⟨Z986,Z4977,Z986,Z986⟩,⟨(R u104 Z2006 104),Z5652,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4212 u84 84),Z7852,(R u79 Z328 79)⟩,⟨Z1302,(R Z5087 u86 86),Z1302,Z1302⟩,⟨(R (R Z2343 u110 110) u111 111),Z6103,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3244 63),Z7074,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z512,(R Z4544 u120 120),Z512,Z512⟩,⟨Z1420,(R Z5253 u84 84),Z1420,Z1420⟩,⟨(R u113 Z2576 113),Z6663,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,Z7217,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R Z4798 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5382 u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6809,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3663,Z7415,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7462,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4903,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),(R Z5424 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2920 49),Z6853,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z3984 u84 84),Z7740,(R (R Z191 u84 84) u100 100)⟩,⟨Z1086,(R Z5023 u102 102),Z1086,Z1086⟩,⟨(R Z2131 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3105 108),Z6992,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4312 u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1333 94),(R Z5164 u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6227,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z7128,Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),(R Z4668 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1471 u30 30),(R Z5291 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u36 Z2655 36),Z6729,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3536,Z7255,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3746,Z7588,Z35⟩,⟨Z889,(R Z4926 u84 84),Z889,Z889⟩,⟨Z1893,(R Z5533 u102 102),Z1893,Z1893⟩,⟨Z2981,Z6884,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R Z4088 u102 102),Z7774,(R u65 Z238 65)⟩,⟨Z1181,(R Z5054 u120 120),Z1181,Z1181⟩,⟨(R Z2211 u44 44),(R (R Z5851 u106 106) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7023 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4368,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5207 u84 84) u86 86),Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z6446,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,Z7160,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),Z4740,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1533 94),(R (R Z5320 u86 86) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2707 49),Z6751,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7288 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,Z7630,(R u65 Z67 65)⟩,⟨(R Z965 u84 84),(R Z4951 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1942,(R Z5585 u120 120),Z1942,Z1942⟩,⟨(R Z3014 u106 106),Z6907,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4156 u102 102),(R Z7814 u110 110),(R Z294 u86 86)⟩,⟨Z1282,(R Z5072 u84 84),Z1282,Z1282⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6027,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u94 Z3212 94),Z7047,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z486,(R Z4480 u102 102),Z486,Z486⟩,⟨Z1405,(R Z5234 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2548 49),Z6577,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,Z7186,Z3454,Z3454⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4777 u84 84) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5343 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2769,Z6776,Z2769,Z2769⟩,⟨Z3641,Z7361,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,Z7665,(R u65 Z127 65)⟩,⟨(R Z996 u24 24),(R Z4984 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 Z2013 104),(R (R Z5718 u102 102) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3063 127),(R Z6942 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4228 u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1311 u30 30),Z5100,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2353,Z6131,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z7095,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4593 u102 102) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,(R Z5260 u84 84),Z1426,Z1426⟩,⟨(R u49 Z2595 49),(R Z6695 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z735 15),Z4824,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7425,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7467,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4909,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z5474 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2943 113),Z6860,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4020,(R Z7755 u110 110),(R u1 Z195 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5028 u102 102),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2141,(R Z5805 u102 102),Z2141,Z2141⟩,⟨Z3112,Z6998,Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4322,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R Z5190 u120 120),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6283,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨(R u94 Z1481 94),(R (R Z5296 u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u36 Z2666 36),Z6733,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3553,Z7262,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7595,(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4935 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R (R Z5552 u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2988,Z6891,Z2988,Z2988⟩⟩,⟨⟨Z255,Z4098,(R Z7791 u110 110),Z255⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z5058 u84 84),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u108 Z2218 108),Z5963,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R Z7031 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4396 u106 106),Z459,Z459⟩,⟨Z1393,(R (R Z5215 u84 84) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z6483,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7168 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1542 94),(R Z5327 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2732 113),Z6756,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,Z7292,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,Z7644,(R u65 Z71 65)⟩,⟨Z972,(R Z4963 u120 120),Z972,Z972⟩,⟨(R Z1947 u40 40),(R Z5605 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3018,(R Z6913 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4184,(R Z7838 u110 110),(R (R Z298 u86 86) u102 102)⟩,⟨Z1287,(R Z5076 u86 86),Z1287,Z1287⟩,⟨Z2312,Z6063,Z2312,Z2312⟩,⟨(R u63 Z3233 63),Z7052,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z499,Z4496,Z499,Z499⟩,⟨Z1409,(R (R Z5240 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2568 113),Z6595,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z7192,Z3460,Z3460⟩⟩,⟨⟨Z702,(R Z4785 u86 86),Z702,Z702⟩,⟨Z1606,(R Z5351 u86 86),Z1606,Z1606⟩,⟨Z2777,Z6783,Z2777,Z2777⟩,⟨Z3647,Z7375,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z7677,Z139⟩,⟨Z1046,(R Z4993 u102 102),Z1046,Z1046⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5725 u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3075,Z6961,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z346 79),(R Z4248 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1320 94),Z5113,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2357,(R Z6155 u110 110),Z2357,Z2357⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7101,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4612 u102 102) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1433,(R Z5266 u84 84),Z1433,Z1433⟩,⟨(R u113 Z2621 113),Z6711,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,Z7229,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z741 15),(R Z4850 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R (R Z5394 u86 86) u120 120),Z1737,Z1737⟩,⟨(R u127 Z2849 127),Z6823,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3679,Z7431,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,Z7486,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4914 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1834 36),(R Z5506 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2953 113),Z6872,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4040 u120 120),(R Z7763 u110 110),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z5036 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5816 u102 102),Z2145,Z2145⟩,⟨Z3124,(R Z7005 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4336 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5195 u84 84) u86 86),Z1369,Z1369⟩,⟨(R u49 Z2524 49),Z6311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7142,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z607 108),Z4708,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1491,(R Z5305 u84 84),Z1491,Z1491⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6739,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3572,(R Z7268 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7602,(R u1 Z43 1)⟩,⟨Z922,(R Z4939 u86 86),Z922,Z922⟩,⟨Z1923,(R Z5558 u102 102),Z1923,Z1923⟩,⟨Z2992,(R Z6897 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z263,Z4116,Z7795,Z263⟩,⟨Z1235,(R Z5062 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z5983,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3198,Z7035,Z3198,Z3198⟩⟩,⟨⟨Z475,Z4420,Z475,Z475⟩,⟨Z1397,(R Z5222 u84 84),Z1397,Z1397⟩,⟨(R u113 Z2540 113),Z6539,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z7172,Z3432,Z3432⟩⟩,⟨⟨Z669,Z4754,Z669,Z669⟩,⟨(R u94 Z1549 94),(R Z5332 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2743 113),Z6762,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7333,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,Z7650,(R u1 Z92 1)⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨(R Z1998 u40 40),(R Z5623 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3045 127),Z6917,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4196 u84 84),Z7842,(R u15 Z308 15)⟩,⟨Z1292,(R (R Z5081 u86 86) u106 106),Z1292,Z1292⟩,⟨Z2339,(R Z6087 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7065,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4524,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,(R Z5246 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2572 113),Z6619,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R Z7198 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4792 u86 86) u106 106),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5364 u86 86) u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6791,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3654,Z7395,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,Z3878,Z7685,Z158⟩,⟨Z1065,Z5000,Z1065,Z1065⟩,⟨Z2102,(R Z5750 u120 120),Z2102,Z2102⟩,⟨Z3093,Z6972,Z3093,Z3093⟩⟩,⟨⟨(R Z374 u24 24),(R Z4268 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨Z2367,Z6171,Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z565,Z4628,Z565,Z565⟩,⟨(R Z1442 u84 84),(R (R Z5279 u84 84) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2632 113),Z6716,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7235,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R Z4871 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5402 u86 86) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2870,Z6828,Z2870,Z2870⟩,⟨Z3684,Z7445,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7458,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4888 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1774 36),(R (R Z5416 u86 86) u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6847,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z188 u84 84),Z3883,(R Z7737 u110 110),(R Z188 u84 84)⟩,⟨Z1075,Z5011,Z1075,Z1075⟩,⟨Z2109,(R (R Z5796 u102 102) u106 106),Z2109,Z2109⟩,⟨Z3099,Z6979,Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4292 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1329,(R Z5160 u102 102),Z1329,Z1329⟩,⟨(R Z2372 u48 48),(R Z6219 u110 110),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3319,Z7115,Z3319,Z3319⟩⟩,⟨⟨(R Z587 u44 44),(R Z4652 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z5285 u84 84) u106 106),Z1447,Z1447⟩,⟨Z2645,Z6725,Z2645,Z2645⟩,⟨Z3531,Z7251,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7575,(R u65 Z31 65)⟩,⟨Z886,(R (R Z4921 u84 84) u86 86),Z886,Z886⟩,⟨Z1871,Z5520,Z1871,Z1871⟩,⟨Z2965,Z6881,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4068,Z7768,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),Z5045,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,(R (R Z5840 u106 106) u120 120),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z7012 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4358 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5202 u84 84) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6415,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7150,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z622 15),(R Z4735 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1529 94),(R Z5313 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2701 49),Z6747,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3582,Z7281,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7622,(R u65 Z64 65)⟩,⟨Z960,(R Z4946 u86 86),Z960,Z960⟩,⟨Z1933,(R Z5571 u106 106),Z1933,Z1933⟩,⟨Z3006,Z6902,Z3006,Z3006⟩⟩,⟨⟨Z272,Z4136,Z7807,Z272⟩,⟨Z1265,(R Z5068 u84 84),Z1265,Z1265⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z6015 u110 110),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R Z3203 u30 30),Z7043,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z483,(R Z4460 u120 120),Z483,Z483⟩,⟨Z1402,(R Z5230 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2545 49),Z6563,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z7182,Z3439,Z3439⟩⟩,⟨⟨Z689,(R (R Z4768 u84 84) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2762,Z6770,Z2762,Z2762⟩,⟨Z3635,Z7353,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z7658,(R u65 Z117 65)⟩,⟨Z990,Z4978,Z990,Z990⟩,⟨(R u104 Z2007 104),(R (R Z5673 u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4218 u84 84) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,(R Z5093 u102 102),Z1303,Z1303⟩,⟨(R (R Z2344 u110 110) u111 111),Z6107,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),Z7079,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4548,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1421,(R (R Z5255 u84 84) u120 120),Z1421,Z1421⟩,⟨(R u113 Z2577 113),Z6667,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z7218,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),(R Z4817 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z6812,Z2806,Z2806⟩,⟨Z3665,Z7420,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7464 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4904 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),Z5429,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2921 49),Z6854,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3996,(R Z7744 u110 110),(R (R Z192 u84 84) u100 100)⟩,⟨Z1095,(R Z5024 u102 102),Z1095,Z1095⟩,⟨(R Z2133 u106 106),(R (R Z5801 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,Z6993,Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4314,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1334,(R (R Z5175 u106 106) u120 120),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6231,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7131,Z3325,Z3325⟩⟩,⟨⟨(R Z591 u44 44),(R Z4672 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z5292 u84 84) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2656,Z6730,Z2656,Z2656⟩,⟨Z3538,Z7256,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,Z7589,(R u1 Z36 1)⟩,⟨Z910,(R (R Z4928 u84 84) u102 102),Z910,Z910⟩,⟨Z1894,(R Z5535 u106 106),Z1894,Z1894⟩,⟨Z2984,Z6886,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),Z4092,(R Z7783 u110 110),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R Z5055 u120 120),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2212 u44 44),(R Z5872 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z7024,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4372,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5210 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z6455,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7161,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R Z4742 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1536 94),(R Z5321 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2719 49),Z6752,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R Z7289 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z7631,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4957 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨(R Z3015 u106 106),Z6908,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4164 u106 106),Z7815,(R Z295 u102 102)⟩,⟨Z1283,(R Z5073 u86 86),Z1283,Z1283⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨(R u94 Z3221 94),(R Z7049 u110 110),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z488,Z4484,Z488,Z488⟩,⟨Z1406,(R Z5236 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2549 49),Z6579,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,Z7187,Z3455,Z3455⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4781 u84 84) u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5345 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2773,Z6777,Z2773,Z2773⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7666,(R u65 Z128 65)⟩,⟨Z1023,(R Z4988 u120 120),Z1023,Z1023⟩,⟨Z2015,(R (R Z5722 u102 102) u120 120),Z2015,Z2015⟩,⟨Z3068,Z6943,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),(R Z4232 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1315 94),(R Z5106 u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2354,Z6135,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4596 u102 102) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,(R (R Z5261 u84 84) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2597 49),(R Z6699 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7225,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),Z4825,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5388 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3672,Z7426,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7476,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4910,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),(R (R Z5478 u102 102) u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2946 113),Z6861,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u106 106),Z7756,(R u1 Z200 1)⟩,⟨Z1129,(R Z5029 u106 106),Z1129,Z1129⟩,⟨Z2142,(R Z5806 u102 102),Z2142,Z2142⟩,⟨(R u108 Z3113 108),Z6999,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4324,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨(R u49 Z2514 49),Z6287,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z7136,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z600 108),Z4692,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1482 94),(R (R Z5297 u84 84) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u36 Z2667 36),Z6735,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3560,Z7263,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7596,(R u1 Z40 1)⟩,⟨(R Z914 u84 84),(R Z4936 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5553 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2989,Z6892,Z2989,Z2989⟩⟩,⟨⟨Z256,Z4100,(R Z7792 u110 110),Z256⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z5059 u84 84),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u108 Z2219 108),Z5967,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3182,(R Z7032 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z460,Z4400,Z460,Z460⟩,⟨Z1394,(R (R Z5219 u84 84) u120 120),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z6487,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7169 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1545 94),(R Z5328 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2733 113),Z6758,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,Z7299,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3842,Z7646,Z87⟩,⟨Z973,Z4964,Z973,Z973⟩,⟨(R Z1948 u40 40),Z5606,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z3024 63),Z6914,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4188,(R Z7839 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨Z1288,(R Z5077 u86 86),Z1288,Z1288⟩,⟨Z2318,Z6067,Z2318,Z2318⟩,⟨(R u63 Z3234 63),Z7056,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z502,(R Z4504 u120 120),Z502,Z502⟩,⟨Z1410,(R Z5241 u84 84),Z1410,Z1410⟩,⟨(R u113 Z2569 113),Z6599,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z7193,Z3462,Z3462⟩⟩,⟨⟨(R u94 Z703 94),(R Z4786 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5354 u86 86) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2778,Z6784,Z2778,Z2778⟩,⟨Z3649,Z7376,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7682 u110 110),Z141⟩,⟨Z1048,Z4994,Z1048,Z1048⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z5732 u106 106),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨Z3084,Z6963,Z3084,Z3084⟩⟩,⟨⟨Z349,(R Z4252 u84 84),Z349,Z349⟩,⟨(R u94 Z1321 94),Z5114,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4616 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1436,(R Z5267 u84 84),Z1436,Z1436⟩,⟨(R u113 Z2622 113),Z6713,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3512,Z7230,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z747 79),(R Z4852 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5395 u86 86),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2850 127),(R Z6825 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,Z7432,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,Z7487,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4916,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5510,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u113 Z2955 113),Z6873,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4044,(R Z7764 u110 110),(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R Z5037 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2146,(R Z5817 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7006,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4342 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5197 u84 84) u86 86),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R Z6335 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z611 108),(R Z4728 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1492,(R Z5306 u84 84),Z1492,Z1492⟩,⟨(R (R Z2697 u84 84) u100 100),Z6742,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3574,Z7269,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7604,(R u1 Z44 1)⟩,⟨Z926,(R Z4941 u86 86),Z926,Z926⟩,⟨Z1929,Z5564,Z1929,Z1929⟩,⟨Z2995,Z6898,Z2995,Z2995⟩⟩,⟨⟨Z267,Z4120,Z7796,Z267⟩,⟨Z1236,(R (R Z5064 u84 84) u102 102),Z1236,Z1236⟩,⟨Z2231,Z5991,Z2231,Z2231⟩,⟨(R Z3199 u30 30),Z7036,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨Z1398,(R Z5224 u84 84),Z1398,Z1398⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨Z3433,Z7173,Z3433,Z3433⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5333 u86 86) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2744 113),Z6763,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7339 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,Z7651,(R u1 Z100 1)⟩,⟨Z980,(R Z4970 u102 102),Z980,Z980⟩,⟨(R Z2001 u40 40),(R Z5624 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3049 127),Z6920,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4200 u84 84),(R Z7849 u110 110),(R u15 Z309 15)⟩,⟨Z1296,(R Z5082 u86 86),Z1296,Z1296⟩,⟨Z2340,Z6091,Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4528 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,(R (R Z5249 u84 84) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R Z4793 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5366 u86 86) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6792,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3656,Z7396,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3879,Z7686,(R u36 Z159 36)⟩,⟨(R Z1070 u86 86),(R Z5003 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,Z5752,Z2104,Z2104⟩,⟨(R Z3094 u44 44),Z6973,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4272 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1325 94),(R Z5139 u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2368,Z6175,Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z7109,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z567,Z4632,Z567,Z567⟩,⟨Z1443,(R (R Z5280 u84 84) u102 102),Z1443,Z1443⟩,⟨(R u113 Z2633 113),Z6719,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,Z7236,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4873 u102 102) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5405 u86 86) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2880 u40 40),Z6842,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,Z7450,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3704,Z7459,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4889,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5417 u86 86),Z1791,Z1791⟩,⟨(R (R Z2885 u24 24) u40 40),Z6848,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z189 u100 100),Z3885,Z7738,(R Z189 u100 100)⟩,⟨Z1082,(R Z5021 u102 102),Z1082,Z1082⟩,⟨Z2128,(R (R Z5797 u102 102) u106 106),Z2128,Z2128⟩,⟨(R u108 Z3100 108),Z6980,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4296 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1331 94),(R (R Z5162 u102 102) u120 120),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2374 u48 48),Z6223,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3320,Z7116,Z3320,Z3320⟩⟩,⟨⟨(R Z588 u44 44),(R Z4656 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1468 u30 30),(R (R Z5289 u84 84) u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2647,(R Z6727 u110 110),Z2647,Z2647⟩,⟨Z3533,(R Z7253 u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,Z7576,(R u65 Z32 65)⟩,⟨Z887,(R Z4923 u84 84),Z887,Z887⟩,⟨Z1873,(R Z5525 u106 106),Z1873,Z1873⟩,⟨Z2977,Z6882,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),Z4080,Z7770,(R u65 Z233 65)⟩,⟨(R u88 Z1165 88),(R Z5048 u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2162 u44 44),(R (R Z5844 u106 106) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3153 127),Z7013,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R (R Z5205 u84 84) u86 86) u120 120),Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R Z6435 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7151,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),Z4737,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1530 94),(R (R Z5318 u86 86) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2705 49),Z6748,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,Z7282,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R Z7627 u110 110),(R u65 Z65 65)⟩,⟨Z961,(R (R Z4949 u86 86) u120 120),Z961,Z961⟩,⟨Z1934,Z5575,Z1934,Z1934⟩,⟨Z3009,Z6904,Z3009,Z3009⟩⟩,⟨⟨Z275,Z4140,(R Z7812 u110 110),Z275⟩,⟨Z1273,(R (R Z5070 u84 84) u120 120),Z1273,Z1273⟩,⟨(R u108 Z2278 108),Z6019,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3208,Z7044,Z3208,Z3208⟩⟩,⟨⟨Z484,Z4468,Z484,Z484⟩,⟨Z1403,(R (R Z5232 u84 84) u120 120),Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R Z7184 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R Z692 u30 30),(R Z4770 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2767,Z6773,Z2767,Z2767⟩,⟨Z3637,Z7356,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,Z7659,(R u65 Z118 65)⟩,⟨(R Z992 u24 24),Z4980,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5678 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),Z6937,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4220 u84 84) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,Z5094,Z1304,Z1304⟩,⟨(R (R Z2345 u110 110) u111 111),Z6111,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3253 127),Z7080,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4552,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,(R Z5256 u84 84),Z1423,Z1423⟩,⟨Z2593,Z6671,Z2593,Z2593⟩,⟨Z3498,Z7219,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R Z4819 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5384 u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),(R Z6814 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,Z7422,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7465,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5457 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4000,Z7745,(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5026 u102 102) u120 120),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2134 u106 106),(R Z5802 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),Z6995,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u88 Z391 88),Z4316,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1338,(R Z5177 u106 106),Z1338,Z1338⟩,⟨(R u49 Z2509 49),Z6255,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z7133 u110 110),Z3326,Z3326⟩⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R u94 Z1479 94),(R (R Z5293 u84 84) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u36 Z2664 36),Z6731,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3540,Z7257,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,(R Z7593 u110 110),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4930 u84 84) u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1896,Z5540,Z1896,Z1896⟩,⟨Z2986,Z6888,Z2986,Z2986⟩⟩,⟨⟨Z244,(R Z4094 u106 106),Z7784,Z244⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5056,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2214 u44 44),Z5955,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z7025,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4388 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5213 u84 84) u102 102),Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6459,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7162,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z4744 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1538 94),(R (R Z5324 u86 86) u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2727 113),Z6754,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3594,Z7290,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7632,(R u65 Z69 65)⟩,⟨(R Z967 u84 84),Z4958,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1944,(R Z5599 u102 102),Z1944,Z1944⟩,⟨(R Z3016 u106 106),Z6909,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4168,Z7816,(R (R Z296 u86 86) u102 102)⟩,⟨Z1285,(R Z5074 u86 86),Z1285,Z1285⟩,⟨Z2300,Z6035,Z2300,Z2300⟩,⟨(R (R Z3224 u110 110) u128 128),Z7050,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z496,(R Z4488 u106 106),Z496,Z496⟩,⟨Z1407,(R (R Z5238 u84 84) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2550 49),(R Z6587 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7189,Z3456,Z3456⟩⟩,⟨⟨(R Z696 u30 30),(R Z4782 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5349 u86 86) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2774,Z6778,Z2774,Z2774⟩,⟨Z3644,Z7368,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7674 u110 110),(R u65 Z129 65)⟩,⟨Z1025,Z4989,Z1025,Z1025⟩,⟨Z2019,(R Z5723 u102 102),Z2019,Z2019⟩,⟨Z3071,Z6945,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R Z4236 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,(R Z5108 u106 106),Z1317,Z1317⟩,⟨Z2355,Z6139,Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z7098,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4600 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,(R Z5262 u84 84),Z1430,Z1430⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7226,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z738 15),(R Z4831 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1712,(R (R Z5389 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u127 Z2846 127),Z6820,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3675,Z7428,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,Z7477,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5479 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2947 113),(R Z6870 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4028,Z7757,(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z5034,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R (R Z5814 u102 102) u120 120),Z2143,Z2143⟩,⟨(R u108 Z3117 108),Z7000,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨Z1364,(R (R Z5193 u84 84) u86 86),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z6291,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7139,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z601 108),(R Z4700 u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1483 94),(R (R Z5300 u84 84) u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6736,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3561,Z7264,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,Z7599,(R u1 Z41 1)⟩,⟨(R Z915 u86 86),(R Z4937 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1920 u102 102),(R (R Z5556 u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2990,Z6893,Z2990,Z2990⟩⟩,⟨⟨Z261,Z4104,(R Z7793 u110 110),Z261⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5060 u84 84),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u108 Z2223 108),Z5979,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3188,(R Z7033 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z471,Z4404,Z471,Z471⟩,⟨Z1395,(R Z5220 u84 84),Z1395,Z1395⟩,⟨(R u113 Z2538 113),Z6491,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z7170,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5329 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2738 113),(R Z6760 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,Z7304,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3847,(R Z7648 u110 110),Z88⟩,⟨Z974,Z4965,Z974,Z974⟩,⟨(R Z1950 u40 40),Z5607,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3025 63),Z6915,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R (R Z4192 u84 84) u86 86),Z7840,Z300⟩,⟨Z1290,(R (R Z5079 u86 86) u102 102),Z1290,Z1290⟩,⟨Z2319,Z6071,Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z7058,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z506,(R Z4518 u102 102),Z506,Z506⟩,⟨Z1411,(R (R Z5244 u84 84) u120 120),Z1411,Z1411⟩,⟨(R u113 Z2570 113),Z6607,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7194,Z3465,Z3465⟩⟩,⟨⟨(R u94 Z705 94),(R Z4787 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5356 u86 86) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2779,Z6785,Z2779,Z2779⟩,⟨Z3651,Z7387,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3876,(R Z7683 u110 110),(R u36 Z148 36)⟩,⟨Z1049,(R Z4995 u106 106),Z1049,Z1049⟩,⟨Z2083,(R (R Z5735 u106 106) u120 120),Z2083,Z2083⟩,⟨Z3086,Z6968,Z3086,Z3086⟩⟩,⟨⟨Z353,(R Z4254 u86 86),Z353,Z353⟩,⟨Z1322,(R Z5118 u102 102),Z1322,Z1322⟩,⟨Z2365,Z6163,Z2365,Z2365⟩,⟨(R u63 Z3266 63),Z7105,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4620 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1439,(R (R Z5277 u84 84) u102 102),Z1439,Z1439⟩,⟨(R u113 Z2623 113),Z6714,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3514,Z7232,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4869 u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5400 u86 86) u106 106) u120 120),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2852 127),Z6826,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3682,Z7433,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7488,(R u65 Z28 65)⟩,⟨Z864,(R Z4918 u120 120),Z864,Z864⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5512 u102 102),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R Z6878 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4056 u84 84),(R Z7765 u110 110),(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),(R (R Z5039 u106 106) u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,(R Z5818 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7007,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4344 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z6343,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨(R Z612 u80 80),Z4732,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,(R (R Z5310 u84 84) u120 120),Z1493,Z1493⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z6744 u110 110),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3575,Z7270,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7606,(R u1 Z45 1)⟩,⟨Z937,(R (R Z4943 u86 86) u102 102),Z937,Z937⟩,⟨Z1930,(R Z5567 u106 106),Z1930,Z1930⟩,⟨Z2998,Z6899,Z2998,Z2998⟩⟩,⟨⟨Z268,(R Z4122 u84 84),(R Z7804 u110 110),Z268⟩,⟨Z1259,(R Z5065 u84 84),Z1259,Z1259⟩,⟨Z2235,Z5995,Z2235,Z2235⟩,⟨(R Z3200 u30 30),Z7038,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z480,Z4428,Z480,Z480⟩,⟨Z1399,(R (R Z5226 u84 84) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2542 49),(R Z6555 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7176,Z3434,Z3434⟩⟩,⟨⟨Z676,(R Z4759 u102 102),Z676,Z676⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5334 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2745 113),Z6764,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7340,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7654,(R u1 Z104 1)⟩,⟨Z984,(R Z4972 u106 106),Z984,Z984⟩,⟨(R Z2002 u40 40),(R (R Z5635 u106 106) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3050 127),Z6929,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4204 u84 84),(R Z7850 u110 110),(R u15 Z317 15)⟩,⟨Z1297,(R (R Z5085 u86 86) u120 120),Z1297,Z1297⟩,⟨Z2341,Z6095,Z2341,Z2341⟩,⟨(R u63 Z3241 63),Z7069,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4532,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1416,(R Z5250 u84 84),Z1416,Z1416⟩,⟨(R u113 Z2574 113),Z6627,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,Z7201,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4796 u86 86) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5370 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6806,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3660,Z7397,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3880,Z7687,(R u36 Z160 36)⟩,⟨(R Z1071 u86 86),(R Z5005 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2105,(R (R Z5789 u102 102) u106 106),Z2105,Z2105⟩,⟨(R Z3095 u44 44),Z6974,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4278 u86 86) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1326 94),(R Z5157 u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2369 u48 48),Z6195,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R Z4640 u120 120),Z579,Z579⟩,⟨(R Z1444 u84 84),(R (R (R Z5282 u84 84) u102 102) u120 120),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2634 113),Z6721,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7237,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z754 79),(R Z4874 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z5407 u86 86),Z1765,Z1765⟩,⟨(R Z2881 u24 24),(R Z6844 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3688,Z7451,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3706,Z7460,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4901 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,(R Z5422 u102 102),Z1810,Z1810⟩,⟨Z2912,(R Z6852 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3976,Z7739,(R (R Z190 u84 84) u100 100)⟩,⟨Z1083,(R (R Z5022 u102 102) u106 106),Z1083,Z1083⟩,⟨(R Z2130 u106 106),(R (R (R Z5799 u102 102) u106 106) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,Z6981,Z3101,Z3101⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4304 u86 86) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 Z1332 94),(R Z5163 u102 102),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6225,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,Z7117,Z3323,Z3323⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4664 u106 106) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1470 u30 30),(R Z5290 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2653 36),Z6728,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3534,Z7254,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,Z7577,(R u65 Z34 65)⟩,⟨Z888,(R Z4924 u84 84),Z888,Z888⟩,⟨Z1892,Z5530,Z1892,Z1892⟩,⟨Z2978,Z6883,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R Z4086 u102 102),Z7773,(R u65 Z237 65)⟩,⟨Z1174,Z5049,Z1174,Z1174⟩,⟨Z2189,(R (R Z5850 u106 106) u120 120),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z7014,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4366,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5206 u84 84) u86 86),Z1383,Z1383⟩,⟨(R u113 Z2531 113),Z6439,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z7159 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),Z4739,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1532 94),(R Z5319 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2706 49),Z6749,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7287 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R Z7629 u110 110),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z4950 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1941,(R Z5584 u120 120),Z1941,Z1941⟩,⟨(R Z3012 u106 106),Z6905,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z284,Z4148,(R Z7813 u110 110),Z284⟩,⟨Z1274,(R Z5071 u84 84),Z1274,Z1274⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6023,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u94 Z3210 94),Z7045,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z485,Z4472,Z485,Z485⟩,⟨Z1404,(R Z5233 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7185,Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z4775 u84 84) u102 102),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2768,(R Z6775 u110 110),Z2768,Z2768⟩,⟨Z3639,Z7359,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7663 u110 110),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R Z4982 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2010 104),(R (R Z5690 u106 106) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),Z6938,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4224 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1308,(R Z5099 u120 120),Z1308,Z1308⟩,⟨(R Z2347 u111 111),Z6119,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),Z7081,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4592 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,(R (R Z5259 u84 84) u102 102),Z1424,Z1424⟩,⟨Z2594,(R Z6691 u110 110),Z2594,Z2594⟩,⟨Z3500,(R Z7223 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R Z4823 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5385 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),Z6815,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,Z7424,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7466,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4906,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5473 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2940 113),Z6857,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,Z4008,Z7746,Z194⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5027 u102 102),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2135,(R (R Z5804 u102 102) u120 120),Z2135,Z2135⟩,⟨(R u108 Z3111 108),(R Z6997 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u104 Z392 104),Z4318,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R Z6279 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z595 108),(R Z4684 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1480 94),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2665,Z6732,Z2665,Z2665⟩,⟨Z3542,(R Z7261 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7594,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4934 u84 84) u120 120),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1897,Z5541,Z1897,Z1897⟩,⟨Z2987,Z6889,Z2987,Z2987⟩⟩,⟨⟨Z247,(R Z4096 u106 106),Z7785,Z247⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R Z5057 u84 84) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u108 Z2217 108),Z5959,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3175,Z7026,Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4393 u106 106),Z455,Z455⟩,⟨Z1392,(R Z5214 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R Z6479 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,(R Z7167 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R Z4748 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1539 94),(R Z5325 u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2731 113),Z6755,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,Z7291,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,Z7643,(R u65 Z70 65)⟩,⟨Z969,(R Z4959 u106 106),Z969,Z969⟩,⟨(R Z1945 u40 40),(R Z5601 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3017 u106 106),Z6911,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4172,(R Z7837 u110 110),(R (R Z297 u86 86) u102 102)⟩,⟨Z1286,(R Z5075 u86 86),Z1286,Z1286⟩,⟨Z2303,Z6039,Z2303,Z2303⟩,⟨(R u63 Z3232 63),Z7051,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z497,Z4492,Z497,Z497⟩,⟨Z1408,(R Z5239 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2551 49),Z6591,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7190,Z3458,Z3458⟩⟩,⟨⟨(R Z697 u30 30),(R Z4783 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2776,Z6781,Z2776,Z2776⟩,⟨Z3645,Z7369,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,Z7675,(R u65 Z130 65)⟩,⟨Z1044,Z4990,Z1044,Z1044⟩,⟨(R Z2029 u111 111),(R Z5724 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3073,Z6959,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4244 u84 84) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1319 94),(R Z5112 u120 120),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2356,Z6147,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z7099,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4604 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1432,(R (R Z5265 u84 84) u120 120),Z1432,Z1432⟩,⟨(R u49 Z2610 49),Z6707,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,Z7228,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z739 15),(R Z4842 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1723 36),(R (R Z5390 u86 86) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 Z2847 127),Z6821,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3677,(R Z7430 u110 110),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7484 u110 110),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4913,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1828 36),(R Z5492 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2952 113),Z6871,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4032,Z7758,(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),Z5035,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R (R Z5815 u102 102) u120 120),Z2144,Z2144⟩,⟨(R Z3119 u128 128),Z7001,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4334 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5194 u84 84) u86 86),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6301,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z7141 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z606 108),Z4704,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1490,(R Z5302 u84 84),Z1490,Z1490⟩,⟨(R (R Z2695 u84 84) u120 120),Z6738,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3566,Z7266,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z7601 u110 110),(R u1 Z42 1)⟩,⟨Z917,(R Z4938 u86 86),Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5557 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2991,Z6895,Z2991,Z2991⟩⟩,⟨⟨Z262,(R Z4112 u120 120),Z7794,Z262⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R Z5061 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u108 Z2224 108),Z5981,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3194,Z7034,Z3194,Z3194⟩⟩,⟨⟨Z472,(R Z4412 u120 120),Z472,Z472⟩,⟨Z1396,(R Z5221 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2539 113),Z6535,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,Z7171,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R Z4752 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5331 u86 86) u102 102),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2739 113),Z6761,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,Z7331,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,Z7649,(R u1 Z91 1)⟩,⟨Z978,Z4966,Z978,Z978⟩,⟨Z1977,(R (R Z5618 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z6916,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4194 u84 84),Z7841,(R u15 Z302 15)⟩,⟨Z1291,(R Z5080 u86 86),Z1291,Z1291⟩,⟨Z2338,Z6079,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7062,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4520 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1412,(R Z5245 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2571 113),(R Z6615 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4790 u86 86) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1629 u30 30),(R (R Z5360 u86 86) u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6790,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3652,(R Z7392 u110 110),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3877,(R Z7684 u110 110),(R u36 Z150 36)⟩,⟨Z1063,(R Z4999 u120 120),Z1063,Z1063⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R Z3092 u44 44),Z6970,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z354,(R Z4260 u86 86),Z354,Z354⟩,⟨Z1323,(R Z5129 u102 102),Z1323,Z1323⟩,⟨Z2366,Z6166,Z2366,Z2366⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z562,(R Z4624 u106 106),Z562,Z562⟩,⟨(R Z1441 u84 84),(R (R (R Z5278 u84 84) u102 102) u106 106),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2624 113),Z6715,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3515,(R Z7234 u110 110),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z749 79),(R Z4870 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5401 u86 86) u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2855 u120 120),Z6827,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3683,Z7444,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,Z7568,(R u65 Z29 65)⟩,⟨Z875,Z4919,Z875,Z875⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5514 u106 106),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2958 113),(R Z6879 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4060 u86 86),Z7766,(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R Z5040 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,(R (R Z5820 u106 106) u120 120),Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7008,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5200 u84 84) u86 86),Z1376,Z1376⟩,⟨(R u113 Z2527 113),Z6347,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨Z618,Z4733,Z618,Z618⟩,⟨Z1499,(R (R Z5311 u84 84) u120 120),Z1499,Z1499⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6745,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3577,Z7271,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,Z7611,(R u65 Z62 65)⟩,⟨Z940,(R Z4944 u86 86),Z940,Z940⟩,⟨Z1931,(R (R Z5569 u106 106) u120 120),Z1931,Z1931⟩,⟨Z3002,Z6900,Z3002,Z3002⟩⟩,⟨⟨Z269,(R Z4126 u86 86),Z7805,Z269⟩,⟨Z1260,(R (R Z5066 u84 84) u106 106),Z1260,Z1260⟩,⟨(R Z2241 u111 111),Z5999,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3201 u30 30),Z7040,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z481,(R Z4436 u102 102),Z481,Z481⟩,⟨Z1400,(R Z5227 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2543 49),Z6557,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,Z7178,Z3436,Z3436⟩⟩,⟨⟨Z680,(R Z4761 u106 106),Z680,Z680⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5335 u86 86),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2750,Z6767,Z2750,Z2750⟩,⟨Z3620,Z7341,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R Z7656 u110 110),(R u65 Z115 65)⟩,⟨Z985,(R Z4976 u120 120),Z985,Z985⟩,⟨(R u104 Z2004 104),(R Z5636 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3051 127),Z6931,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4208 u84 84),(R Z7851 u110 110),(R u15 Z320 15)⟩,⟨Z1298,(R Z5086 u86 86),Z1298,Z1298⟩,⟨(R (R Z2342 u110 110) u111 111),Z6099,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),Z7070,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4536,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1418,(R (R Z5251 u84 84) u106 106),Z1418,Z1418⟩,⟨(R u113 Z2575 113),(R Z6659 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7215,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6808,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3661,Z7411,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3881,Z7733,(R u36 Z161 36)⟩,⟨(R Z1072 u86 86),(R Z5009 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R Z5790 u102 102),Z2107,Z2107⟩,⟨(R Z3096 u44 44),Z6976,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4280 u86 86) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1327 94),(R (R Z5158 u102 102) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2370 u48 48),Z6199,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨Z582,Z4644,Z582,Z582⟩,⟨(R Z1445 u84 84),(R (R Z5283 u84 84) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2635 113),Z6722,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7248,Z3525,Z3525⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4875 u102 102),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u36 Z1770 36),(R (R Z5409 u86 86) u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6845,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,Z7452,Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33145 ok33145)
