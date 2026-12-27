import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s29363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 1062970465587003448) (lf 57349)) (node (lf 10805813401) (lf 9150449853951027707962) (lf 10805813401) (lf 10805813401)) (node (lf 102157552558725185994768402) (lf 118758665084970) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775554777) (lf 765688906225369100) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5167521805) (lf 83572547584016) (lf 8707809067571555745862) (lf 5167521805)) (node (lf 1548467) (lf 14630469708) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029675162) (lf 1098983325056270396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 882786895388786708) (lf 1007711) (lf 1007711))) (node (node (lf 10182728842672787832836) (lf 9150449835259330035736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1135012671898730652) (lf 108858027065352) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642343) (lf 120960775348316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 846770192460890150) (lf 3522841) (lf 3522841))) (node (node (lf 51129237020685) (lf 981870486714220572) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512069) (lf 81368088772628) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 1062942977795899400) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 945849387216158762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 9663963152) (lf 7748542341442337062972) (lf 4630585349)) (node (lf 3154468875) (lf 9150485886046581620800) (lf 3154468875) (lf 3154468875)) (node (lf 64327672045637) (lf 1004413779524010034) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266875) (lf 909804095509299212) (lf 8255266875) (lf 8255266875))) (node (node (lf 5301723147) (lf 9297996761853464100880) (lf 1062960569982451786) (lf 5301723147)) (node (lf 104465887019158) (lf 14630469716) (lf 104465887019158) (lf 104465887019158)) (node (lf 12839492372788973043740) (lf 1062957271447494724) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023615) (lf 8707664924895688933396) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 963853888913047576) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620231151776) (lf 134153237331976) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 1062972122370768988) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 118759872757798) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 100067235512366) (lf 103914654638221) (lf 103914654638221)) (node (lf 129206509461643) (lf 118757188689940) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 882808885621522440) (lf 8255332403) (lf 8255332403)) (node (lf 3424599) (lf 9002857882564526833714) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852209159) (lf 837769590745808950) (lf 9003002003250161090620) (lf 40133852209159)) (node (lf 164930771042316) (lf 131954281152576) (lf 164930771042316) (lf 164930771042316)) (node (lf 135804116066455) (lf 111057050353720) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 7453367388276404027404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224988445433233416) (lf 9298275985030361579536) (lf 1062970465587101788) (lf 1224988445433233416)) (node (lf 103916399648939) (lf 9298276025712291807322) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1062958370959122502) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8707709960891962720276) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598996) (lf 7084369465202851627036) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 860290892316508172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 846753699786227720) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 1099008059235991590) (lf 3309875) (lf 3309875))) (node (node (lf 516129) (lf 7379535399074901999670) (lf 516129) (lf 516129)) (node (lf 59929625468941) (lf 14965735462) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936103172250681444) (lf 1098987168514752520) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195235) (lf 9003074055346641010738) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597722763) (lf 13825064995) (lf 945863680867319876) (lf 9597722763)) (node (lf 1581201) (lf 117661166649416) (lf 1581201) (lf 1581201)) (node (lf 1794139) (lf 134155384815672) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 8117513225325939146764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3422773267) (lf 819738700165857304) (lf 3422773267) (lf 3422773267)) (node (lf 8389107771) (lf 12818104328) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 1098989367538212938) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 9002920916466635718676) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 864776895999770652) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 1004423672578670604) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 990873288056143880) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 7748479281151949111338) (lf 3473729) (lf 3473729))) (node (node (lf 1269903) (lf 113261912113206) (lf 1269903) (lf 1269903)) (node (lf 16174882961) (lf 129755190755366) (lf 16174882961) (lf 16174882961)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791)) (node (lf 3506545) (lf 1098986069003108408) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548869) (lf 3506557) (lf 1099008059235991608) (lf 548869)) (node (lf 12953329817) (lf 12482871354) (lf 12953329817) (lf 12953329817)) (node (lf 120410953375891) (lf 1062954526829281322) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284696) (lf 8707628891700623392780) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 81000833945388945089052676) (lf 6715317483540607893520) (lf 1098987168515031110) (lf 81000833945388945089052676)) (node (lf 1548437) (lf 1117024657037197388) (lf 1548437) (lf 1548437)) (node (lf 51133398294605) (lf 909834883244310596) (lf 51133398294605) (lf 51133398294605)) (node (lf 115457138689183988937637950) (lf 1098959680723795988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 9150485864056349065240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516151) (lf 122609640030216) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 14967046248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 1098971775351734310) (lf 3473693) (lf 3473693))) (node (node (lf 85837127537679366701088780) (lf 1134992876326518812) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118760746303684) (lf 1004406080929234964) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657395039200723048) (lf 882803388063301640) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342667) (lf 9003074050948594499626) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10201096216) (lf 8707773033276978577468) (lf 1105927)) (node (lf 129205167055019) (lf 1080969471202000960) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 1004423675128807474) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 76972793724940) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 109960827043856) (lf 1062968273408983122) (lf 9731956871)) (node (lf 35737953558553) (lf 16643981396) (lf 35737953558553) (lf 35737953558553)) (node (lf 16913244378) (lf 1099000917779185732) (lf 16913244378) (lf 16913244378)) (node (lf 8658067577) (lf 909808493555810324) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 8043744270026546003992) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 666609717040283660) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 129757338239080) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1098981670956531750) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 105564793733166) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576127045770) (lf 105013293416468) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 118759872757768) (lf 16443662547) (lf 16443662547)) (node (lf 3359067) (lf 972885283597484082) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 1080971125167358006) (lf 7748524331441874059332) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9298239982621621616704) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 14496030776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 882782499758440460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956877) (lf 702645110390882328) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109995) (lf 9298276037806919712880) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1004418179181199434) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 7748515297854340235284) (lf 3227907) (lf 3227907))) (node (node (lf 87971199107220) (lf 8855256896282189807644) (lf 87971199107220) (lf 87971199107220)) (node (lf 13423386818) (lf 1004410478438940684) (lf 13423386818) (lf 13423386818)) (node (lf 8389501005) (lf 945832893064773640) (lf 8389501005) (lf 8389501005)) (node (lf 3178809) (lf 8707664936990316838954) (lf 3178809) (lf 3178809))) (node (node (lf 778267) (lf 9297996782744185028662) (lf 778267) (lf 778267)) (node (lf 12322920488879339945998) (lf 122608700391462) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 1062964968028782600) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3211625) (lf 118759872757816) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11476787339) (lf 138551552344148) (lf 118760409989188) (lf 11476787339)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 945860937725395004) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 118756651892748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403094675) (lf 9297978751853001097240) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 122606955347976) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 122610043732050) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 8707809040083765051412) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 8855301932278463594524) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 122604942589964) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 93461307244552) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 7305793452179133595690) (lf 3178821) (lf 3178821))) (node (node (lf 1564823) (lf 117659958689846) (lf 1564823) (lf 1564823)) (node (lf 16107815056) (lf 93462716678186) (lf 16107815056) (lf 16107815056)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247)) (node (lf 3277173) (lf 990902974870536248) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 972885284268572732) (lf 1138823)) (node (lf 352291) (lf 1116994970223018042) (lf 352291) (lf 352291)) (node (lf 1089990970752647314) (lf 97860763189298) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 7231925394598193938444) (lf 2056315) (lf 2056315))) (node (node (lf 9664831626) (lf 9150287701274697891856) (lf 9002956974950468698186) (lf 9664831626)) (node (lf 134153036513428) (lf 13825114190) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398229021) (lf 1004418178778546244) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105567) (lf 7453250299084138692628) (lf 2105567) (lf 2105567))) (node (node (lf 10537345173) (lf 10201169944) (lf 10537345173) (lf 10537345173)) (node (lf 1564855) (lf 120952655151112) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044872) (lf 134154915668084) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408159) (lf 103358120001574) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979639883) (lf 891794096455729172) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 108856349229064) (lf 1974511) (lf 1974511)) (node (lf 3408207) (lf 990889780730855474) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 8707809062073997606972) (lf 4764803079)) (node (lf 128655344124075) (lf 113262583201856) (lf 128655344124075) (lf 128655344124075)) (node (lf 119311441748167) (lf 1062972119552196658) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 7453331359479384997900) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222791) (lf 9664364560) (lf 9003002015344788996178) (lf 11745222791)) (node (lf 1405158271937331224) (lf 1135043453861691476) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138553297944732) (lf 1004418178912763974) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 81370840236052) (lf 8658034753) (lf 8658034753))) (node (node (lf 7896026202252887867526) (lf 131951596797976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 122604942049292) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1099008064269221996) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 1062957271447273510) (lf 3408175) (lf 3408175))) (node (node (lf 8117288054694580748428) (lf 113261375242286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551710789) (lf 1062930883168428052) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 1098981670956531720) (lf 16846315731) (lf 16846315731)) (node (lf 3539291) (lf 9002893911361545863218) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205143287027277830) (lf 1135014320964337722) (lf 7748542345840383574084) (lf 9740205143287027277830)) (node (lf 11142328850567594819598) (lf 13422395464) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903762043033) (lf 120959097602104) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067245789) (lf 891789699013197836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187981) (lf 9297861658262689251352) (lf 1187981) (lf 1187981)) (node (lf 9224227824150620029082) (lf 14497079391) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 990902975072010314) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 8707745989688981749780) (lf 3318163) (lf 3318163))) (node (node (lf 118757994471572) (lf 837755297698627612) (lf 118757994471572) (lf 118757994471572)) (node (lf 47834057990151) (lf 945860934504169484) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573168874) (lf 1062926485121237000) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440955) (lf 909820588183715882) (lf 3440955) (lf 3440955))) (node (node (lf 778255) (lf 105565330604086) (lf 778255) (lf 778255)) (node (lf 13893197967) (lf 122609103093798) (lf 13893197967) (lf 13893197967)) (node (lf 16980582645) (lf 1062970465587003400) (lf 16980582645) (lf 16980582645)) (node (lf 3244397) (lf 1098981670956531768) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 8707854102468317904964) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 13825065036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439179) (lf 1004423675799896124) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 8707854071681992327180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013756563) (lf 9150422813661565763608) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 4228317192) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 115455701016658) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 1098997066267262996) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 109961632350236) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 1098983321835044876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 93462246801416) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 8117450191423830261802) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140627507527822) (lf 136351656640566) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 846753699786440716) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3408249) (lf 990907372917112888) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597587) (lf 878297594512916496) (lf 9002893916859104002108) (lf 1597587)) (node (lf 10847144907794593103878) (lf 136351925076026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995624981) (lf 882803388063408178) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973579) (lf 100065222246416) (lf 1098997069891141706) (lf 1140973579)) (node (lf 30239992635415) (lf 136353267253326) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1004423676336767044) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 8707628896098669903892) (lf 2056415) (lf 2056415))) (node (node (lf 5838675991) (lf 7896134288639582126104) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601592) (lf 14966128648) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 120953259155548) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 129749620293670) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230797) (lf 9298275991627431346204) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 945860935041040404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105585) (lf 120952453529608) (lf 2105585) (lf 2105585)) (node (lf 3195219) (lf 7231970451485188653106) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 1062968271932588092) (lf 13355835527)) (node (lf 4093992973) (lf 1135012667535818816) (lf 4093992973) (lf 4093992973)) (node (lf 119311441649815) (lf 107758515421240) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 846753702739410956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187857) (lf 131951059927056) (lf 1062970472834891868) (lf 1187857)) (node (lf 67623924949035) (lf 138552827412566) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 990900776048754758) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7453331363877431509012) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143619751945) (lf 9298275989428408090648) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 76970042261516) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129722712141) (lf 76968364179464) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522863) (lf 1098993765584617510) (lf 3522863) (lf 3522863))) (node (node (lf 8117414157133615890572) (lf 136351119769646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710733) (lf 105014769303590) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1062957271447273480) (lf 2007157) (lf 2007157)) (node (lf 3293533) (lf 9002956961756329164850) (lf 3293533) (lf 3293533)))) (node (node (node (lf 5033271307) (lf 13086916684) (lf 8707773037675025088580) (lf 5033271307)) (node (lf 1581231) (lf 113263120072776) (lf 1581231) (lf 1581231)) (node (lf 136354006220952) (lf 14966128696) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224719085) (lf 909804097522712588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1812111379) (lf 95667712540696) (lf 1812111379) (lf 1812111379)) (node (lf 4362575931) (lf 122604941836296) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 122609103339594) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 7748542319452104507412) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 9297996768450533867548) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 118756651819020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 846758097832804360) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 93465468141610) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 109963377180726) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 14967046182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 1099008059235991560) (lf 8121147479) (lf 8121147479)) (node (lf 3408241) (lf 118760409694264) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42332338626571) (lf 16912449603) (lf 9003074065242245660740) (lf 42332338626571)) (node (lf 16308953267) (lf 688204) (lf 16308953267) (lf 16308953267)) (node (lf 121510733373595) (lf 122608163815484) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 9003074034455920082956) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 7600923333064909127704) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 122608163454984) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 1062972121699680338) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 1062930883168501780) (lf 3326229) (lf 3326229))) (node (node (lf 51129237069837) (lf 1080949679992700956) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259987013) (lf 122605478920212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040714415) (lf 909820588183601160) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 891806191687614506) (lf 3227975) (lf 3227975))) (node (node (lf 4362346525) (lf 7379562422871689527354) (lf 4362346525) (lf 4362346525)) (node (lf 50033483997203) (lf 909820589593149482) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077753) (lf 990868890009780236) (lf 66528306077753) (lf 66528306077753)) (node (lf 3539321) (lf 14496366648) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1098999263142838328) (lf 90117)) (node (lf 10805813393) (lf 9298023806540972556346) (lf 10805813393) (lf 10805813393)) (node (lf 102158438002440724053245970) (lf 1004423674591936554) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956283609) (lf 7231889365801174908940) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946263557) (lf 8855121781696298680336) (lf 118760544206918) (lf 1946263557)) (node (lf 1466517) (lf 16107044940) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029609626) (lf 1099000917242314812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 945837291111497748) (lf 974959) (lf 974959))) (node (node (lf 83418980732527781374738436) (lf 9298023787849274884120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 111057050353672) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 122610312216668) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375389) (lf 882798990016725030) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569877) (lf 10469670940) (lf 51131384569877) (lf 51131384569877)) (node (lf 119310502125765) (lf 105013293023252) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323242088) (lf 1098971775351734280) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 118758665158698) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 9664225296) (lf 972888582803505212) (lf 1409392645)) (node (lf 7181033515) (lf 9298059838636526469184) (lf 7181033515) (lf 7181033515)) (node (lf 51132995510293) (lf 118760075051058) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 945832893065134092) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723143) (lf 105562780467216) (lf 1098989367538286666) (lf 5301723143)) (node (lf 135252682399922) (lf 1117012562409111636) (lf 135252682399922) (lf 135252682399922)) (node (lf 12839492372788972978204) (lf 1062972120760156228) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 981868287690965016) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 134148203995144) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 1099000919389798492) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 990895278289027110) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 7084387489496965791790) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314768011) (lf 122610043224084) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 891816085010481160) (lf 7718199347) (lf 7718199347)) (node (lf 3473751) (lf 7305793456577180106802) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13745036271621) (lf 878304194132918326) (lf 1062952873401057340) (lf 13745036271621)) (node (lf 164933992415274) (lf 136352327729216) (lf 164933992415274) (lf 164933992415274)) (node (lf 9076798002144061571270) (lf 122609103093816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 7748515293456293724172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1224996691971784716) (lf 6715317487938654404632) (lf 1098999263142936668) (lf 1224996691971784716)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 1062972120894373958) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 9002857866071852417044) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598984) (lf 7379517370382741323804) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681115941660810297348) (lf 846753702135431180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533805) (lf 882782497342062600) (lf 8389533805) (lf 8389533805)) (node (lf 3326259) (lf 801734195918815274) (lf 3326259) (lf 3326259))) (node (node (lf 778273) (lf 837769591886659638) (lf 778273) (lf 778273)) (node (lf 12249052438445024641036) (lf 105015977410598) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13724936103172250681428) (lf 111057654333448) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3309923) (lf 882808885621522488) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10403029131) (lf 13825065027) (lf 8707809066472044118084) (lf 10403029131)) (node (lf 1974465) (lf 119860189937736) (lf 1974465) (lf 1974465)) (node (lf 51133398278219) (lf 882810542942093372) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 945832894541742092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570256915) (lf 7600878297068635340824) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860061) (lf 6375653384) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 972892978165727252) (lf 3260685) (lf 3260685))) (node (node (lf 10537361547) (lf 7896071240443822080028) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 76972793782284) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960527) (lf 81370839941128) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 972880885014036522) (lf 3506497) (lf 3506497))) (node (node (lf 1564827) (lf 9150512902146787754038) (lf 1564827) (lf 1564827)) (node (lf 16107815112) (lf 129757338239014) (lf 16107815112) (lf 16107815112)) (node (lf 16712130775) (lf 7748299120674179547148) (lf 16712130775) (lf 16712130775)) (node (lf 3539313) (lf 990900775847247928) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 7305793462074738245692) (lf 155655)) (node (lf 12953329809) (lf 1135009369000869946) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970954113218) (lf 1062942977796333610) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905708437720) (lf 9002776796880513089548) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86321394720907) (lf 7084252365015470014480) (lf 8117513259410799607882) (lf 86321394720907)) (node (lf 2007229) (lf 1135039055815114828) (lf 2007229) (lf 2007229)) (node (lf 68725718605909) (lf 1004413780731969604) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 765693304271880212) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046451145187332) (lf 83568521478168) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516143) (lf 14497079304) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 129756869156972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 97860293378086) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 1098976173398310920) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3391821) (lf 846774590507515954) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 9002920938456868274236) (lf 1006706695)) (node (lf 129204361715851) (lf 1116998268757835840) (lf 129204361715851) (lf 129204361715851)) (node (lf 12618104422856248672326) (lf 105015306682418) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 1062926485121597452) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892722831) (lf 79170474967056) (lf 1098997070428012626) (lf 13892722831)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832844956) (lf 909835982755938374) (lf 14832844956) (lf 14832844956)) (node (lf 8658067569) (lf 945837291111645204) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 117657945423896) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 1004384090159480844) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 134153237332072) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 945863679390810150) (lf 3506477) (lf 3506477))) (node (node (lf 121508719730837) (lf 109962840309806) (lf 121508719730837) (lf 121508719730837)) (node (lf 1053962173196812426) (lf 81370840555540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 990895278289027080) (lf 16443662515) (lf 16443662515)) (node (lf 3391835) (lf 8117450195821876772914) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 1135014320695902262) (lf 972886384317087812) (lf 79791760533807327459983364)) (node (lf 61026049777679) (lf 9298276011418640646208) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 14497079352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 8707745985290935238668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1187983) (lf 85772107743256) (lf 1187983) (lf 1187983)) (node (lf 138001260044443) (lf 122605479125012) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 118760813355082) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 972885281584218132) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711134356) (lf 9150404801462079504412) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614018) (lf 891789698409218060) (lf 1614018) (lf 1614018)) (node (lf 110016824881924623630630988) (lf 118756651139080) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277113) (lf 9002812842170206535722) (lf 3277113) (lf 3277113))) (node (node (lf 188431) (lf 7379562420672666271798) (lf 188431) (lf 188431)) (node (lf 12322920488879339913230) (lf 108864469516326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 1098993765584617480) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260777) (lf 990895278289027128) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13624270987) (lf 14362894422) (lf 1062968272469459012) (lf 13624270987)) (node (lf 63225878437907) (lf 9150666034429723279432) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 945859282216828988) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 1062968268711362572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 7084387477402337886232) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 105015306240008) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 9002956945263654748180) (lf 3440913) (lf 3440913))) (node (node (lf 14698111123) (lf 9150449837458353291292) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 1062954524816015372) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 3758407688) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 7453367404769078444074) (lf 3195205) (lf 3195205))) (node (node (lf 1826967) (lf 119858981978166) (lf 1826967) (lf 1826967)) (node (lf 131955221397648) (lf 105014769418282) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577781975) (lf 9002677717688710758412) (lf 16577781975) (lf 16577781975)) (node (lf 3309941) (lf 111057654333496) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 8117450201319434911804) (lf 1204359)) (node (lf 417827) (lf 1135009369000935482) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 105015306289202) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 8117369110137863028748) (lf 8389615731) (lf 8389615731))) (node (node (lf 10470137994) (lf 9297861653864642740240) (lf 990910678834053194) (lf 10470137994)) (node (lf 1499191) (lf 117661569302606) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 118760409915460) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 972870987932844052) (lf 2105535) (lf 2105535))) (node (node (lf 85772108734610) (lf 1116976278525280280) (lf 85772108734610) (lf 85772108734610)) (node (lf 1564847) (lf 122610311200776) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028488) (lf 134154915053663) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440927) (lf 107756703383590) (lf 3440927) (lf 3440927))) (node (node (lf 86322065875085) (lf 138548935098396) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 1004411578487455764) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17248952557) (lf 111055640920072) (lf 17248952557) (lf 17248952557)) (node (lf 3490127) (lf 97863514652722) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617368583) (lf 900827138327379996) (lf 9002956967253887303740) (lf 2617368583)) (node (lf 128654538793098) (lf 9150512907644345892928) (lf 128654538793098) (lf 128654538793098)) (node (lf 135804250415315) (lf 1099000916571226162) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 7748479264659274694668) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706439) (lf 1134986279256752144) (lf 1062964968028962898) (lf 13892706439)) (node (lf 1405189058262908952) (lf 119861129461846) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16913244316) (lf 118760544919622) (lf 16913244316) (lf 16913244316)) (node (lf 8657969217) (lf 1062930883168108564) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 765688908842614796) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1099008059235991647) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 1098986069003108390) (lf 3440943) (lf 3440943))) (node (node (lf 8117414157133615939732) (lf 11677630510) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 42336231399437) (lf 1062972117538930708) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 945863679390810120) (lf 16846315699) (lf 16846315699)) (node (lf 3178845) (lf 909824988243640370) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143287027277828) (lf 12885450816) (lf 972888583340376132) (lf 9740205143287027277828)) (node (lf 11745452175) (lf 1117002666804346952) (lf 11745452175) (lf 11745452175)) (node (lf 136903761928345) (lf 122610311200824) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067180253) (lf 7748542315054057996300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319057) (lf 6715398552731947221016) (lf 1319057) (lf 1319057)) (node (lf 9224227824150619963546) (lf 122610311200831) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 837755298235498524) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 945832893937762316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16108069098) (lf 1098955282677071880) (lf 16108069098) (lf 16108069098)) (node (lf 3473723) (lf 945849385739550762) (lf 3473723) (lf 3473723))) (node (node (lf 86441664369572614215221262) (lf 8855301946572114755638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714439) (lf 122609640030246) (lf 16040714439) (lf 16040714439)) (node (lf 138555110105330) (lf 1098999263142838280) (lf 138555110105330) (lf 138555110105330)) (node (lf 3211631) (lf 891820483057057848) (lf 3211631) (lf 3211631)))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 9003002007648207601732) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 1080977167783411788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139091) (lf 103361072848956) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 9003001976861882023948) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161240211) (lf 9297996766251510611992) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 12818251784) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 122609640210514) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 990873288862040084) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 9298059818845317169180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 1098955282677751820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 846770192460890120) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 882798992432857130) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (node (lf 63227757764691) (lf 882798991828877354) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 882782497342275596) (lf 2039929) (lf 2039929)) (node (lf 3424633) (lf 1062964968028782648) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 106662426919046) (lf 878301992559493136) (lf 891816087292264508) (lf 106662426919046)) (node (lf 10847144912192639614982) (lf 138550948364346) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158341) (lf 882810542271004722) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332443) (lf 846753699786588172) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973575) (lf 9150404794865009737744) (lf 990902975675990090) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 9298276019115222040654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 107764958167108) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 5838659603) (lf 113259898847256) (lf 5838659603) (lf 5838659603)) (node (lf 96718788228421268288241696) (lf 129755190755336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 122610311299164) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 882808885621522470) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730843) (lf 6863008546213539004462) (lf 121508719730843) (lf 121508719730843)) (node (lf 99740291233317385788735498) (lf 945837291984273428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 6979780616) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 7305757427780161077298) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 878301994572759086) (lf 1098997068951617596) (lf 13355901063)) (node (lf 7315365931) (lf 117660629778496) (lf 7315365931) (lf 7315365931)) (node (lf 135804250415255) (lf 122608700391480) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558125) (lf 8707709956493916209164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9346855575561) (lf 136349106503696) (lf 1098999269853921372) (lf 9346855575561)) (node (lf 94902964506261946789871642) (lf 131956025983066) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 1004423676470984774) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 972880883537641492) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759285257) (lf 783712102706954268) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412128261) (lf 105012756152332) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584194667) (lf 765688905285599240) (lf 7584194667) (lf 7584194667)) (node (lf 3162419) (lf 129756868476966) (lf 3162419) (lf 3162419))) (node (node (lf 270363) (lf 138550143057966) (lf 270363) (lf 270363)) (node (lf 59929625468997) (lf 105015306240038) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867093) (lf 1098986069003108360) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 9003001997752602951730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885804043) (lf 622627) (lf 9002920942854914785348) (lf 2885804043)) (node (lf 1433745) (lf 981894675970031688) (lf 1433745) (lf 1433745)) (node (lf 1117012018962432152) (lf 129755190755384) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224719069) (lf 8707773006888699510796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 9150368770466037219352) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 105013292728328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1062960575552520266) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 8117477200926966628372) (lf 3260681) (lf 3260681))) (node (node (lf 6107144219) (lf 7379562406379015110684) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 122610043158540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 882786895388639240) (lf 7584211051) (lf 7584211051)) (node (lf 3375425) (lf 1062942977796014122) (lf 3375425) (lf 3375425))) (node (node (lf 1564833) (lf 9150485880549023481910) (lf 1564833) (lf 1564833)) (node (lf 16174932169) (lf 122610311200806) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 666609714423037964) (lf 8121147447) (lf 8121147447)) (node (lf 3441009) (lf 990899676335603768) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1946263563) (lf 16913031292) (lf 909835983359918150) (lf 1946263563)) (node (lf 12550824083) (lf 138546787287116) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 1062954528037240892) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 765693303332323348) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496403) (lf 8043645190834743672856) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980123837) (lf 107764957872136) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 1098993770618060882) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 1098959680724336660) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 1116978477548535836) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 860280997248581652) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 118758664650760) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 7748542331546732412970) (lf 3293511) (lf 3293511))) (node (node (lf 2214797329) (lf 864793388137316410) (lf 2214797329) (lf 2214797329)) (node (lf 50033618214931) (lf 945860936517435434) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515496) (lf 76972793577484) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3187075) (lf 129756868476984) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 129749620686904) (lf 155653)) (node (lf 12953329821) (lf 109963645616186) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020455122562727954) (lf 105014769811498) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315284696) (lf 972870987395973132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5167489029) (lf 9150269686876188377104) (lf 9003002008747719229510) (lf 5167489029)) (node (lf 2007219) (lf 16643981388) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 891820484734795844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 990873288056291348) (lf 974943) (lf 974943))) (node (node (lf 10182981046451145187346) (lf 900803493458673688) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 532543) (lf 122609103093768) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 14497079400) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 891806189405683750) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569869) (lf 1080949679992766492) (lf 51131384569869) (lf 51131384569869)) (node (lf 14564270279) (lf 122605479067668) (lf 14564270279) (lf 14564270279)) (node (lf 1657386792662171752) (lf 97860293378056) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260747) (lf 1062968270724628522) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 8117477222917199183932) (lf 4630618117)) (node (lf 7181131819) (lf 105558754033728) (lf 7181131819) (lf 7181131819)) (node (lf 64327672045589) (lf 118759201955890) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 118756651499532) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 9150449830861283524624) (lf 9003074068540780544074) (lf 5301985295)) (node (lf 1107989974220161174) (lf 1135026961187029076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492372788570325020) (lf 1098986074036666436) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1958079) (lf 846758097833099284) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 10201235480) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 134155384815624) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 129755190755432) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 103361072824358) (lf 3391789) (lf 3391789))) (node (node (lf 121508719763613) (lf 102266258800686) (lf 121508719763613) (lf 121508719763613)) (node (lf 1053962173398212802) (lf 990873288258060308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 909830483788398600) (lf 16577896691) (lf 16577896691)) (node (lf 3490135) (lf 7453367409167124955186) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133315338245) (lf 900827140072210486) (lf 1098981670956892220) (lf 40133315338245)) (node (lf 1351139265865924620) (lf 138551351017536) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8191327264458147414166) (lf 115461539381304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 972885281047347212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1224996691971784712) (lf 7084252369413516525592) (lf 9003074078436385194076) (lf 1224996691971784712)) (node (lf 138001394393259) (lf 138554572243056) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1098987168514957382) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 7305793440084505690132) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 819740899725983772) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926681115943859833552900) (lf 882810539720867852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194637) (lf 891789696731021320) (lf 7584194637) (lf 7584194637)) (node (lf 3424567) (lf 7231925411090868355114) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 102266795671606) (lf 221207) (lf 221207)) (node (lf 12249124504285601103884) (lf 107764957872166) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724918087124272316500) (lf 1062960569982205960) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342691) (lf 909830483788398648) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476770955) (lf 13826023502) (lf 9002956971651933814852) (lf 11476770955)) (node (lf 1974417) (lf 131954818023496) (lf 1974417) (lf 1974417)) (node (lf 51133398278171) (lf 882808887433527356) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527037) (lf 9002956940865608237068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5570453523) (lf 100065759117336) (lf 5570453523) (lf 5570453523)) (node (lf 4362575901) (lf 14965587976) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 118761350226002) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8117513229723985657876) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 8043645193033766928412) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 105012756545548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 1062930883167813640) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 846770195413827626) (lf 3522881) (lf 3522881))) (node (node (lf 1826971) (lf 981884780365381686) (lf 1826971) (lf 1826971)) (node (lf 13826064528) (lf 134153237332006) (lf 13826064528) (lf 13826064528)) (node (lf 16712130743) (lf 972858892767887372) (lf 16712130743) (lf 16712130743)) (node (lf 3178869) (lf 108858631045176) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7453367414664683094076) (lf 155659)) (node (lf 864779649611399312) (lf 113262180548666) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 981902380672499858) (lf 1062972119015325738) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200477912) (lf 801717703244398604) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85771571798154) (lf 702640712344371216) (lf 945866979402203210) (lf 85771571798154)) (node (lf 16443220117) (lf 1135043453861691468) (lf 16443220117) (lf 16443220117)) (node (lf 51133398294557) (lf 945863686705791044) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 6936741465019331723284) (lf 2105591) (lf 2105591))) (node (node (lf 10268876947) (lf 963853888912982040) (lf 10268876947) (lf 10268876947)) (node (lf 1581247) (lf 14496292872) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040712) (lf 129756868477023) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522845) (lf 882803388063301670) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280076) (lf 119857237147676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 882786897200971796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 103358120001544) (lf 16175194349) (lf 16175194349)) (node (lf 3490125) (lf 882803388063350834) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 878297595318222876) (lf 8117513251714218213436) (lf 1543577607)) (node (lf 129205167022219) (lf 1135012667535753280) (lf 129205167022219) (lf 129205167022219)) (node (lf 12618104422856248672278) (lf 122607492726834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 1098955282677432332) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222795) (lf 9664299024) (lf 990907373722501202) (lf 11745222795)) (node (lf 66524279136281) (lf 1117024657037197396) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944732) (lf 1004413780866187334) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 118757188370452) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 119856968712216) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 105012756004876) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 134148204068959) (lf 16040943787) (lf 16040943787)) (node (lf 3522861) (lf 118760409694246) (lf 3522861) (lf 3522861))) (node (node (lf 121508719730829) (lf 11677564974) (lf 121508719730829) (lf 121508719730829)) (node (lf 8634058124478159274122) (lf 122605479460884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 103361072824328) (lf 16577880275) (lf 16577880275)) (node (lf 3440987) (lf 882803390479368242) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 900827140340645946) (lf 8707755023276515573828) (lf 9740205138888510980100)) (node (lf 11142328850567594852390) (lf 927851479636213832) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136903762043081) (lf 14496292920) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792886373586534460) (lf 9002893890470824935436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805715085) (lf 8855139800492854706200) (lf 10805715085) (lf 10805715085)) (node (lf 7010609527555859234970) (lf 122609103093823) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 118760812568650) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 118757524684948) (lf 7084387479601361141788) (lf 118757524684948) (lf 118757524684948)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 990868890009567240) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 846770192461004842) (lf 3359035) (lf 3359035))) (node (node (lf 778263) (lf 864791189114060854) (lf 778263) (lf 778263)) (node (lf 13893198023) (lf 108858027065382) (lf 13893198023) (lf 13893198023)) (node (lf 16712114419) (lf 14496366600) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 103361072824376) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 1098997069488488516) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 113255335444556) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 118760075132988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 1098997065730392076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 8043618169236979400728) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 97862910623752) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 990910675210174484) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 9298023790048298139676) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 1062926485121916940) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194319) (lf 103358119854088) (lf 16175194319) (lf 16175194319)) (node (lf 3227973) (lf 7748515309948968140842) (lf 3227973) (lf 3227973))) (node (node (lf 1564815) (lf 9298140897932261146678) (lf 1564815) (lf 1564815)) (node (lf 16107765904) (lf 122606955462698) (lf 16107765904) (lf 16107765904)) (node (lf 16577781943) (lf 765688905285812236) (lf 16577781943) (lf 16577781943)) (node (lf 3342709) (lf 1062960569982206008) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 882808888037507132) (lf 1204363)) (node (lf 56628540137479) (lf 119859250413626) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995625029) (lf 122607492333618) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 801717706465624076) (lf 8389615723) (lf 8389615723))) (node (node (lf 10470162573) (lf 95667175669776) (lf 118760812642378) (lf 10470162573)) (node (lf 31339772796967) (lf 119860592590926) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 122610043617348) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 8117333085738890510356) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1134990677303197720) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 12818645000) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 134155385634932) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 14495973414) (lf 3473695) (lf 3473695))) (node (node (lf 121506572230805) (lf 9150666010240467468316) (lf 121506572230805) (lf 121506572230805)) (node (lf 99739700883462732043010058) (lf 909808494965243924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952557) (lf 115454224302088) (lf 17248952557) (lf 17248952557)) (node (lf 3539279) (lf 1062947375842525234) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 107212853379100) (lf 990910677894529084) (lf 4764917767)) (node (lf 128655344099466) (lf 981890277923520576) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311441748119) (lf 105015977410616) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 972880883000770572) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 117657408552976) (lf 1098993765584797778) (lf 13892968591)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 118760544133190) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 1098959680723943444) (lf 17249050873) (lf 17249050873))) (node (node (lf 13745439023113) (lf 138548666662936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 801717705861644300) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1099008066416705644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 1062958370958917670) (lf 3457327) (lf 3457327))) (node (node (lf 8117414157133615939724) (lf 1116988373153251374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59929625469003) (lf 1098983322371915796) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 118760409694216) (lf 16309182643) (lf 16309182643)) (node (lf 3244381) (lf 9002920932959310135346) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1138699) (lf 13087801408) (lf 8117477227315245695044) (lf 1138699)) (node (lf 16040452267) (lf 927851480038883400) (lf 16040452267) (lf 16040452267)) (node (lf 136354006221000) (lf 12818645048) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180221) (lf 972888579582279692) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1204243) (lf 6862972505321892069400) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 105012755791880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 111063493050442) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8117459186528457113620) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 102265050841116) (lf 1946378259) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 1004418175020449804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16913375466) (lf 765693303332175880) (lf 16913375466) (lf 16913375466)) (node (lf 3506491) (lf 118758664765482) (lf 3506491) (lf 3506491))) (node (node (lf 1319067) (lf 9298023804341949300790) (lf 1319067) (lf 1319067)) (node (lf 13893165199) (lf 14497079334) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 129749620686856) (lf 2023543) (lf 2023543)) (node (lf 3285391) (lf 909834881834975288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1062957271447568452) (lf 1155085)) (node (lf 12550856883) (lf 117653516222540) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439131) (lf 105015977771068) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 1062926485121990668) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161436819) (lf 7379562404179991855128) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 14965735432) (lf 16980091067) (lf 16980091067)) (node (lf 7449927719) (lf 1062964973599031378) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 85767544733724) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 1099000914021089292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 882798990016725000) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 8707746001783609655338) (lf 3162439) (lf 3162439))) (node (node (lf 2214830105) (lf 9150666024534118629430) (lf 2214830105) (lf 2214830105)) (node (lf 47834460741651) (lf 1004410480452206634) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528440393833) (lf 891789696731234316) (lf 66528440393833) (lf 66528440393833)) (node (lf 3449251) (lf 1098993765584617528) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 872488965) (lf 878304191582781456) (lf 8707755018878469062716) (lf 872488965)) (node (lf 1400875) (lf 900825483691229248) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 882803389875388466) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332411) (lf 882782497342423052) (lf 8255332411) (lf 8255332411))) (node (node (lf 3154255887) (lf 7084387473004291375120) (lf 8707854105766852788298) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 981902372551442516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043788) (lf 107759119622212) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2023663) (lf 8117369114535909539860) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 9150512885654113337368) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 129749620613128) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960523) (lf 1062970471157170268) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 891816085010481190) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 7084369475098456277038) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314800843) (lf 1004418175557320724) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 129749620293640) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 8117414167024857743410) (lf 3277139) (lf 3277139)))) (node (node (node (lf 108861718642823) (lf 900827139535339566) (lf 990895279094595644) (lf 108861718642823)) (node (lf 7315218445) (lf 119859653066816) (lf 7315218445) (lf 7315218445)) (node (lf 135804116164807) (lf 108864469516344) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143082815497) (lf 138548129792016) (lf 129756868477032) (lf 18143082815497)) (node (lf 94905178124558541550665754) (lf 136354072559706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 108858631249990) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8117414150532183326740) (lf 17249018049) (lf 17249018049))) (node (node (lf 31338296188937) (lf 95667980976156) (lf 31338296188937) (lf 31338296188937)) (node (lf 97926681115943860034904130) (lf 76972189745164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315742797) (lf 801717702841434120) (lf 7315742797) (lf 7315742797)) (node (lf 3195187) (lf 1062970465587003430) (lf 3195187) (lf 3195187))) (node (node (lf 270359) (lf 9298239972726016966702) (lf 270359) (lf 270359)) (node (lf 51132458639373) (lf 122607492284454) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329300565) (lf 118760543928328) (lf 68727329300565) (lf 68727329300565)) (node (lf 3514795) (lf 1062947375842918450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033385995) (lf 1597516) (lf 972892981386952772) (lf 5033385995)) (node (lf 1974447) (lf 13422461000) (lf 1974447) (lf 1974447)) (node (lf 1117012018962432152) (lf 129749620613176) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224653533) (lf 9002920912068589207564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570207763) (lf 6863008534118911098904) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 81370235961352) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1062960569982378058) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 909808495569223700) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 864776895462899740) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 990896930777956364) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 891794094777597960) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 1098971775351849002) (lf 3408193) (lf 3408193))) (node (node (lf 1826977) (lf 12214435894) (lf 1826977) (lf 1826977)) (node (lf 13893181585) (lf 12818645030) (lf 13893181585) (lf 13893181585)) (node (lf 7986667575) (lf 6936642381429482881036) (lf 7986667575) (lf 7986667575)) (node (lf 3457393) (lf 107759119401016) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1946296333) (lf 6715299469142098378768) (lf 8707773038774536716358) (lf 1946296333)) (node (lf 16308986035) (lf 981902372551442508) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 1062952873400983612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 81367618863124) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509587) (lf 105563317338136) (lf 46731190509587) (lf 46731190509587)) (node (lf 139101174472861) (lf 107758515421192) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 1099000918718709842) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 9003074038853966594068) (lf 3473689) (lf 3473689))) (node (node (lf 51129505521677) (lf 927827290783072284) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259986953) (lf 1004396185324437524) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 990885382684229640) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 909820590197129258) (lf 3342663) (lf 3342663))) (node (node (lf 4362346521) (lf 864793388674187322) (lf 4362346521) (lf 4362346521)) (node (lf 63227757748243) (lf 1004418177033715754) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515448) (lf 1062926485121449996) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3219847) (lf 134154915053624) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 134148204068920) (lf 286725)) (node (lf 10805780625) (lf 9298059835337991585850) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020456222074355730) (lf 122606955855914) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140754200477940) (lf 765688909446594572) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5167620109) (lf 9297843639466133225488) (lf 1062958370959196230) (lf 5167620109)) (node (lf 16443138197) (lf 16912449612) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 909834889686761540) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 1062930883167961108) (lf 909407) (lf 909407))) (node (node (lf 10182981044251920580612) (lf 109961363914776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516155) (lf 115455096930312) (lf 516155) (lf 516155)) (node (lf 62129454227529) (lf 14496366687) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440925) (lf 118758664650790) (lf 3440925) (lf 3440925))) (node (node (lf 85835946946058649289785356) (lf 1116978477548601372) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14564270277) (lf 860290892853379092) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723052) (lf 846774590507466760) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 9003001993354556440618) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 909830485801779260) (lf 4630683653)) (node (lf 102816082649227) (lf 12885524544) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 990889780932476978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 990868890009927692) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 9298023783451228373008) (lf 990910679370924114) (lf 9731956875)) (node (lf 135252682399894) (lf 16107044948) (lf 135252682399894) (lf 135252682399894)) (node (lf 139103053766813) (lf 1098986069003329604) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 882786895388934164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 1116976278525345816) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 860268902083624972) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 129749620686943) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 1062952873400696870) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 864786791604420654) (lf 103914386137229) (lf 103914386137229)) (node (lf 981897982089117834) (lf 1004423673115541524) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 945859281344233480) (lf 16846332147) (lf 16846332147)) (node (lf 3539287) (lf 7748515314347014651954) (lf 3539287) (lf 3539287)))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 9003074060844199149628) (lf 40133852274697)) (node (lf 164933992415244) (lf 9150666030031676768320) (lf 164933992415244) (lf 164933992415244)) (node (lf 9076798002144061571222) (lf 122609640030264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 8117450174931155845132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1224996691971768328) (lf 702645109854011416) (lf 1099008059235991656) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 945866978798223434) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394325) (lf 100066027552796) (lf 119307817394325) (lf 119307817394325)) (node (lf 13423386818) (lf 882782499154460684) (lf 13423386818) (lf 13423386818)) (node (lf 7315693645) (lf 909804095508938760) (lf 7315693645) (lf 7315693645)) (node (lf 3506487) (lf 7305712387385840779306) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 9150422830154240180278) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 107758515421222) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 990907372917112840) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178857) (lf 945859281344233528) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13624254603) (lf 1597524) (lf 990910678431400004) (lf 13624254603)) (node (lf 131954281660560) (lf 136352864600136) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 909830485197799484) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 990910674673303564) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659219) (lf 8855256894083166552088) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 105014769303560) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 118761349439570) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 945837292588253204) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 105563585773596) (lf 14698127515) (lf 14698127515)) (node (lf 127007083520135) (lf 76972794044428) (lf 127007083520135) (lf 127007083520135)) (node (lf 110620845065368920025317422) (lf 1098959680723648520) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3547567) (lf 9002857878166480322602) (lf 3547567) (lf 3547567))) (node (node (lf 1237135) (lf 12214501430) (lf 1237135) (lf 1237135)) (node (lf 131955221397648) (lf 134155384815654) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880279) (lf 666609717644263436) (lf 16577880279) (lf 16577880279)) (node (lf 3195253) (lf 118760812396600) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7748515319844572790844) (lf 77978150488493595035746308)) (node (lf 319523) (lf 12482936890) (lf 319523) (lf 319523)) (node (lf 1089988771729391762) (lf 1099000916034355242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200461528) (lf 6936777489418304241676) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 85771571798154) (lf 85771570872336) (lf 8707809069770579001418) (lf 85771571798154)) (node (lf 2007189) (lf 963883575726997582) (lf 2007189) (lf 2007189)) (node (lf 68725718605901) (lf 945863680263340100) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 7231889370199221420052) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 981868287690899480) (lf 10537312403) (lf 10537312403)) (node (lf 1564859) (lf 14967046152) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004680) (lf 129757339123820) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359007) (lf 1098976173398310950) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663780156267462668) (lf 131951865233436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 58829174317131) (lf 1004410478975811604) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194349) (lf 107756703383560) (lf 16175194349) (lf 16175194349)) (node (lf 3359055) (lf 909824986230226994) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 878301993364799516) (lf 945859282820808764) (lf 2617319431)) (node (lf 102266259726474) (lf 927847081992372288) (lf 102266259726474) (lf 102266259726474)) (node (lf 12618104422856248573974) (lf 1062954527366152242) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 7231970430594467725324) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706443) (lf 113259361976336) (lf 8707854110164899299410) (lf 13892706443)) (node (lf 66524816023577) (lf 1135039055815114836) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 945864779774967878) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 990873288056438804) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 9298140881439586730008) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 76972189597708) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 134155384815720) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 107759119400998) (lf 3359023) (lf 3359023))) (node (node (lf 6936696433977169445004) (lf 1080959575597350958) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 51132458688581) (lf 1062954525352886292) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 1062952873400696840) (lf 16577880243) (lf 16577880243)) (node (lf 3490139) (lf 8707746006181656166450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205143286557491204) (lf 13087752250) (lf 9002902928456405270596) (lf 9740205143286557491204)) (node (lf 11142328850567594852366) (lf 109956800544840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441666201) (lf 14967046200) (lf 119311441666201) (lf 119311441666201)) (node (lf 139105067245805) (lf 8117459182130410602508) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805715085) (lf 9150287705672744402968) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 122609640030271) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942115) (lf 122610043666506) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 882786897804951572) (lf 3293443) (lf 3293443))) (node (node (lf 118757994471574) (lf 7379535384781250838556) (lf 118757994471574) (lf 118757994471574)) (node (lf 47834058006599) (lf 1004413776973873164) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573168874) (lf 76972793364488) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391803) (lf 882798990016839722) (lf 3391803) (lf 3391803))) (node (node (lf 516111) (lf 7600923349557583544374) (lf 516111) (lf 516111)) (node (lf 16040714443) (lf 122608834625574) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 129756868476936) (lf 16980549875) (lf 16980549875)) (node (lf 3342697) (lf 1062952873400696888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624369291) (lf 1135026965952036954) (lf 990899677141106756) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 981897974504865868) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357895706) (lf 118759873044540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 990868890815528972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187741) (lf 122607492284424) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 115461539561554) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 1062968269248233492) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 900805692481929244) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 1062972117002059788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194287) (lf 801734195516096520) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 972885283060613162) (lf 3260741) (lf 3260741))) (node (node (lf 1826959) (lf 131953610063926) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1004406082405629994) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 76969572352012) (lf 16577650871) (lf 16577650871)) (node (lf 3252619) (lf 118761349333048) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 8707746011679214305340) (lf 1597579)) (node (lf 10846928735012479320070) (lf 131953878499386) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045651) (lf 860290894866645042) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 8707664920497642422284) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 7084369458605781860368) (lf 1062968272872112202) (lf 1171471)) (node (lf 65424767508519) (lf 131955220676686) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995575837) (lf 990899676537126980) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 765693307493105684) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 927825091759816728) (lf 3691192343) (lf 3691192343)) (node (lf 11806208975238779568160) (lf 6980100104) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 120959097700444) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 120952453529638) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 9298239962830412316700) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291179273090748661770) (lf 1004413777510744084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 14495973384) (lf 1974509) (lf 1974509)) (node (lf 3162451) (lf 1098976173398360114) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 118759873118268) (lf 4765048839)) (node (lf 1053944579064422538) (lf 12885590080) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804250415303) (lf 107764957872184) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 8117414146134136815628) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 9003074072938827055186) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 122610043633734) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 7231970434992514236436) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759301641) (lf 9150666008041444212760) (lf 31337759301641) (lf 31337759301641)) (node (lf 46734412161093) (lf 1004400582834143244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 666609712007053320) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1062964968028782630) (lf 3506479) (lf 3506479))) (node (node (lf 8117414155484147122316) (lf 131953073193006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458688525) (lf 1099000914557960212) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224480056519836713138) (lf 990899676335603720) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277149) (lf 8707809056576439468082) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2885787659) (lf 13423370312) (lf 909834883848290372) (lf 2885787659)) (node (lf 1071961176664260750) (lf 8043708267617806041160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311374549144) (lf 6980100152) (lf 119311374549144) (lf 119311374549144)) (node (lf 139105067049149) (lf 8117477196528920117260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1543675923) (lf 7084333434206809341976) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 76972189384712) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 111057654505546) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 891794097059708948) (lf 3178761) (lf 3178761))) (node (node (lf 1946378251) (lf 9150422815860589019164) (lf 1946378251) (lf 1946378251)) (node (lf 98531217785703672605851654) (lf 118760074739724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16913400045) (lf 81367618715656) (lf 16913400045) (lf 16913400045)) (node (lf 3522875) (lf 990885382684344362) (lf 3522875) (lf 3522875))) (node (node (lf 1319063) (lf 900819986133090358) (lf 1319063) (lf 1319063)) (node (lf 16040714383) (lf 14496292902) (lf 16040714383) (lf 16040714383)) (node (lf 8121147507) (lf 134148204068872) (lf 8121147507) (lf 8121147507)) (node (lf 3375473) (lf 945863679390810168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1140957195) (lf 16644595832) (lf 1098986069003403332) (lf 1140957195)) (node (lf 12282388627) (lf 119852807913548) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139083) (lf 103361073111100) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 1098955282677825548) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 864774696439644184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021021) (lf 105015977410568) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 1062964968028889170) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 9003001981259928535060) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 10469605404) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 105013292875796) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 891806189405683720) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 9002893906963499352106) (lf 3211591) (lf 3211591))) (node (node (lf 2214830097) (lf 9298276005921082507318) (lf 2214830097) (lf 2214830097)) (node (lf 63228026200147) (lf 1004411579963850794) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926621122665) (lf 118756651352076) (lf 70926621122665) (lf 70926621122665)) (node (lf 3506553) (lf 120960775323704) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1409359877) (lf 900827137522073616) (lf 9002902924058358759484) (lf 1409359877)) (node (lf 3959808043) (lf 109964048269376) (lf 3959808043) (lf 3959808043)) (node (lf 64327135158293) (lf 1004410480989077554) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255266907) (lf 891789696731381772) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301739535) (lf 102264245534736) (lf 9003002010946742485066) (lf 5301739535)) (node (lf 135801968418967) (lf 14362001492) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839352759550854397980) (lf 122608700686404) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2023647) (lf 801722104512135188) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 9298086838244058185752) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705568800) (lf 129757338238984) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 1062970465587028060) (lf 8255266891) (lf 8255266891)) (node (lf 3260711) (lf 909830483788398630) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682645) (lf 819750795330633774) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416439435) (lf 118760074805268) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 134148203675656) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 846774593460338738) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13745036271623) (lf 13087653934) (lf 8707854098070271393852) (lf 13745036271623)) (node (lf 7315365901) (lf 9298140903429819285568) (lf 7315365901) (lf 7315365901)) (node (lf 118211661586583) (lf 111063492804664) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035172900632860393480) (lf 9298239956233342550032) (lf 1099008065946943596) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 122608834904134) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281792) (lf 846758100785922068) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10330320810210796666888) (lf 6863008536317934354460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926090784102505085681668) (lf 122604942196748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 76969572139016) (lf 7584194661) (lf 7584194661)) (node (lf 3277107) (lf 1098999263142838310) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 7084387493895012302902) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 12818251814) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187077582389332) (lf 1062958370958917640) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3162467) (lf 1098976173398753330) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033517067) (lf 138551552344140) (lf 8117513256112264724548) (lf 5033517067)) (node (lf 16174669969) (lf 1117002666804412488) (lf 16174669969) (lf 16174669969)) (node (lf 136354006106264) (lf 134153237332024) (lf 136354006106264) (lf 136354006106264)) (node (lf 141304224653501) (lf 972892977628856332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570224147) (lf 7379517368183718068248) (lf 5570224147) (lf 5570224147)) (node (lf 4094124061) (lf 122605478772744) (lf 4094124061) (lf 4094124061)) (node (lf 133056612319426) (lf 1062972121162809418) (lf 133056612319426) (lf 133056612319426)) (node (lf 3326217) (lf 8707773011286746021908) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 7600923335263932383260) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 990868890211549196) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 945837291111350280) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 7231970447087142141994) (lf 3440961) (lf 3440961))) (node (node (lf 1269911) (lf 1116992771199696950) (lf 1269911) (lf 1269911)) (node (lf 16174932113) (lf 14966128678) (lf 16174932113) (lf 16174932113)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803)) (node (lf 3482023) (lf 1062957271447273528) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 7084234350616960499728) (lf 8117513257211776352326) (lf 42333143965709)) (node (lf 1089973376620322962) (lf 14362001484) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191345281055680184474) (lf 1062972120223285308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 846758097832951828) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 8855301930079440338968) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 122608700391432) (lf 16980091037) (lf 16980091037)) (node (lf 135255904018630) (lf 120960776134748) (lf 135255904018630) (lf 135255904018630)) (node (lf 3490073) (lf 93462246801446) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 113260167282716) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 1004400583371014164) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 93465468026888) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162443) (lf 8707773023381373927466) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 105565599039546) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 118760074985514) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259417144) (lf 6567806579146423091212) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3375485) (lf 120953259130936) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p29363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4248d5cdc706851e963de87a48e8b1fd43a251a98b8a469e1a191a58ee21faa799c0db1e713a067408f329e033c9c780823d1be1468e129806904653cae37b87ea8a9b153426f473d82de1cf2058c0b1015a006a1a1c32506853b8e771841f08363b2a771cee3084e4172741c629094e19ba207c333081d3a067408e83084e3caa740c41f08363a028d0c1f905b605640c5519f883e417a8cec427083e41828cdc16f014e07c2386c7670e1946660af862307e211b28cbc2070291465631582cea32708a41675191897e11528c7c56b0ad2137a8c6c31102460a823f9c7f50fe535868c68d610306061469b4d619ac205fc6a6518d9ab235040c08daa9cbb0ec41df8e5ca3173bdc839841d216140ce34686950cd53ce61928027020e371c1a1440f8b6a103a4abd16f12d60b644ab4f339d123ce420e8f329d873b0c819841d2031103e07a840ea313264424b8a84a30f240416c88f0a30b0e241e68374a30738cc6ee841d1c5d4606198853309bd0b4618782d0a2ff07540ef8148a2fb07740f58148a2f745c410081df036545e60758410a2ef12fc22c517584fe006c113816d05a545ce25e84bf081509c61098270a2e308040a4516f85be0b94500516d866603ac207516b8c560b428b4c6b90641459e199840ea2cb13c401891638a1e4586027915f8f9a1b763dd86dca2bb081c0a7515b861a082417d832085a70c3c1695159861e18ac169515782ca06d28aac53300e208d28a9c4e50a1d45462bb857309bd0cfe192833ea29f0e241e98374a107420c834837d2095420e1bf837b2105453645d807d13214526712813b1bc9396e72d91491c8e0ec473851499cb645241d78e4aa2970dfc2728342a2930ed472dce5b1cae0eec72051478d2a1a2c3065145876e0ecc8385143804a450627483448ee31eec3b8513f83aa077c0a746f78f761bda6e3c7730df31d6437c4db79b8e374c20d8db6a27b0eec1de8d50a2771584185809d049d44e640088030fb144de2b085430b0d44d689086b50d4d44ce19784c1097e0dd239dc7fb0e7505462a18545150d05360a681d702a144c607a841285370c2414d404b80420d04025912f8db21daa896c021068144ae1978039016a0dd2894c067074d449e25f8129003605840f851258eb61cbe407872e8e0b200c3825123824a053a87bd0f70f1d4486313862509bd447e29783a50c5a137a88ec1c70185446e31484a70ce1446603383aaa22f149c2a951158012006a889c1230412053a888c62302be0af2887c30f0c6615a435341b9897a0c3c31a86a6836f06dc0ea81b8a21b109c06d8108a21713e401b83588db31ff436c510981a20242307c62b0d4d182e307868d0c15441e35b866aa20b1dd43b451038b2e44063348556a1ff18f421285c6a1fb05d408450fb8eda1f463f787d0a1f318fc2e346cd8d9a1fa42e350f18bde04bc152477f8efe1fec3b450df89d6009c21383449be7107c06e81088deb1f5437a47f78dfe1ef43fb47878a52137c00b82348e7b18a4240472380ca023238ec3310a6601c41d4471b9d4a0a2c75a467585160a0475140978c660b3a004c0e901ce07c2003c0970172010c04e80090e7a0d2c00380210122019404a801f0cea2e2c76885970aae154c17f852304ae099c35c8205064119d60488065012a06a40d386748d8f1cec3fd87e48ceb0a3c141867520f23f7c7d78f310bf2437a33ac5970aae154c29285230cde1a4c35c825704cd01166f9871a800f008400f8ecf000e1c8a004c09d008a027c05c800921e119ce260857907b1085e339868b0ce9002610b834b21f2008400f809100ca019c7638f6b00123a02361c123029100262708009000613cc3c3871b0e3a1b0c36387c70f0214342a28396a1f30084144828f012243ec03290f91e0608ec78d50fb812a02440d38065203208ec7bb50f989c213cc3c3871b0d861f1c28785f91e5f3f0c11d8f4e842f085c1a58021003e3b3c0108723851e41da10bc34b042d1b5636a87228ef71eec3bd42178042007c767800785063f74003800500023eb410b8f2e868f0cb41a350f1813a43c287bc80f0fad43d638e87fd0f0143ce3fd877ea1e3010c39e47758d861dd23c3c007000213cc10c473d8e7a0d2c3c350e98eea37ce3fd87c68f0f008400e87871be51cf639e90e8868f0e1c1a350ef824a07c27b5c51b0a323daa876c74905651e76366879ca1d713c41ab47c98d8e1f22874c01d1bf51cfe366873e8eef1b1c3bb47878042007400f8ddf1c3a43a414790df0bf239321a4c32d06911cf600e801f000e001400087871bce0a3c7148e77042f0a542cf821704e21c743fe873ca1d3377c1418e10a1cf1ff438e434b865a0d2a3c3ce150506379a368c6d10f0d439639487df0e11438e19683850691437e0038001052a0acc86f8216a1c31fec38d50df8e361fec3a450dd89e6143a376c7df0dd904a6094812d0035436e095812700354366090811f0035435e31481670901073e0e781c70c320afc324874d101e1ffa18ec305063943560eb81df0369434e8698fdb07663fa2869c3b7077a3f52868d0d11fda0efc7ea50d187720ecc7ef50cf877e4032866c4e30bf216fa865c421082a3fd271bce371c760ef481f4e37877e0eec71b4dbd86f20dfc6de50c98d261a2c0b282d0a173432473583bd217143261df83bb1ccd) (ReplayFast.packedGroup 6 0x3cc07781f0a12f425c73583b320d549761ec83e2a17342e4833525b82ca0bcc0d75259861e05940f8525782ca0b4a92ac20522d1494e16c821f23a5494615f831d0e9e1d72926c0652499493e9148340a49b14a4119520585ee4812925c16522d54926397875b063d483e3e0920ea23b07dc377870b2239484e90980c2a48f00bc10d5245808e050a921c6170c9149064c8849b1509073e10f81cea47f0ccc198847ea47b087c89d9235057d48ee10f913aa4731aac0fb854300fa44323cac7130f2948de386818ca46b1d3c398480b82b21864405818ca4671bec3875231805e13cc896522f8e1a191a916c7c909a11b463688398857b057415e522b8dca1dca914c50f244f1f243b55209861e4822912c6fb0ebe0c7a911c4fd06e54886382818ca43f05c4168521d84ca155a313c6270469062607f8188a4370c740c692198e161d8a0b1c16102c6006a90bc5450b0d485608b8142a4271bb438a52118f561e42907c7d70b0d48160b291588f1f158404e87950f1e1bc439c87d722764814061520d8d1a1a5433851f38d5a0b9c8f945e78bce1a9a905c38d0acb15941e452098c5e0b442d7c5af0d4d481e2b2824ea40b08f42c346d18da21c5a901c09d0ac24432900c15905b606328c2d185018547fe04e80c2a3fb087489d51fb82b2186415f51f98a5208c2877c4bf21dd47de356831d0c921fa43ae51f58eb211b28f9c1ff0102475a8f8c21f057d47be02380c4a3d701f48f551ed8df61baa8f5c09d043e030c373d13b0e5e1b9a8f4c1e7029111be311838d08dd479e86d82a6a3cb07dc03e809d0ac21aac2a1910ca3c718d424251e18966120a8efc5dd23bb047421751bb8abe46ea8edc09f07960df42c451d9813a475e18e91bf01854756382871090171924386c70d1015474e0af8623057d45960c69165018547460af846ea39f048c15351cd843a093a88ed11d0319472e8df831ca393059c24151c78eb220228ccc619101e158410f87d70e5e1d348cc824e839f186432481cf0ffe1cbc127467982e218d4241458b81fe062a2c2c58b0cf216128e2c1f923871acc18e51c18c9219fc2c351bf8dde1d8a8dec31d048e1ca43b051bb813e0f228dcc7dd0b1146de0338092a36b1d943f151a9810e1514123519b8dfe1d8a8ccc1c7057d464e0ad861707e211b28c2c78f0dcd45963768708a2971e743b751458c2e11b28a1d1390c9145060f3814ea26f1dc438b512d8d9e1c5a88fc1d30f85443606185870de21f8a87fc725048d43ae27591a8902f0d7422448158e4a090a409c331230920461be916480970c94025480f8d5644da406c4e721fd200e25e919a900312dc8cc47fd8626464a3fdc3b922891fd61df91428fdf00848a547df864a45023dec32522591eee19390ea8f5f0cc488f4767804e443233ac2890ce909b6109826c863f0c1418f424f8616093a1cdc32907350d4e193835286b30c9c1ac429d86120a7210dc20f04350866107821884a30c2c128439786520e5a126c30b049909ce109827284df084c137431b860a0c6a18cc30506310c5e182831686830c941a0433d864a0cf21a2c3250689100e195840286ab0c9c1aa4357864e0d5a1adc32706b50ffe19583fe880f0cac203440186561002237c4b708dd0f2625d83c88e271d9c38947658ece1d923abc7670ead1ce63b387388e5b1d9c39647018ece1c02378c7670de1074e3de81d28e171ef4385478d8f7a1e323c9c7bd0f251d663de87ae8ddf1ef437746ff8f7a1bfa007c759001d1b963ac86e48dbf1d6436f47438eb21d0a367c7bb0d9d1ee63dd87b88fbb1f7c3ee47358fbe1cd2394c7df0e511e863fa87a08fd3200c40047ab90061eaa3c5c8030f151d3e401874e8e4b200c39247c1901e1f02369c80f0da51ea640787a88f1f203c3c7474d901e1d323eac7d50fd11ede3ea87b68e971f543a547b58fde1ed23c1c7ef0f051b863f786e08acf1ff42b347bf8ff61efa360c7fb0d811e5e3fd87968d13204c34447d3902e1a223e2c8110d111f0e40a86888f83203434445678fa6159a268c7c109a11efe3df84d08e331f1426847178f8613420e9c71703a51c5638a81d28e271c640e9470f8e26074a369c70f03a5003e369800e8d9f1b3c00746cb8d96003a364c6c9001d1b16362800e8d831b0400742bb860e0aea15ec30705790afe18382be88db12dc236442b897210aa216c4b9085910be25c842e879712ec1e5439586520e521ccc32907310e4e1948392880b0cac202473d897a1cf28cac30f232945a61869168a2d70c3c8b55179866645e2894c331225144c62da9130a2330cc488c50df864a437a888c3072221442e193910a812f0c3c04b50d7894e435a12bc31304ad0f6626083d888fb12f423e43ad86620eb21d3c331074d0e9619883a485470c4415142a786220a9a205c33308150b5618782d4859f0c3c16742cd861e0b32209c33308251036199840c86e70cbc1b9444b897e112a224c4bf0891111e25f844685430c4415042a586220a921bac32f06e90dbe197836e86e30cbc1b843a986620ea21d5c331075510461998410888712fc2214445897e1112190c30d0641121625e8484890312f4240447f897a11fa241c4bd090545ce1999172a1e30c4487846fb8fea1bea8d9cdef1e3208f477f51b188ea07c2388c71103a546be0138342a35b)) (q (ReplayFast.packedGroup 6 0x2d52986c427083a2dd45aa930b8b5245ca984c0eb081933be2cf80db06861da43b9876f0e761be46775307866644c2982c4bd09824c0e29383a4a60312f433484a89663139459884f30a1e4bfe1bf8ad8a5fb176408c86b1055e0c7c3af86fb0f421fcc0a1842f06fa17fa97dc63502e20b4a2d0c5a10c3209ca97cc2f522d54bde35d860c8c1f1adc30752f5a44e1432979c0ef22cd4bbe01b8218a57701641db92ba87df0fbc24392eea5e318a423e52ef88fa118c1db8a76a5db118c53b52eb8a52154a974c5970aa54b9e29383a8a5cb14cc1d552e388be4b6c35d86a6a5c312a40b384b2a5bf12a425992dd82ce121296dc45f0bc6115a96cc4f3005e08628c3c0590a32461a96ac4f106fa00c41ab52d38c5619b2968c4f3248d4b1e278837d0a1d497e06981f0a437439c362518787720e5a8b7c6f9020d34c61df834099f717bc92f4cf580220ea2677c7d518d309cc3b382e30b8d2f0e358831b178617f24cfc295133d31160d689c2987f07e490d49c381a202524cfc30f06220c4c4e1821f133d30f614a8c5a97f703942d1840497871d943fc4bb584e61d0c38c4b998d6227262fe87f90eca0c7a019c20f00b600cc00749bf861e0c4418689bf13920ba449f4b878daa1dca5bdc4cb04e12dc617189fc96a305d40494b418d821bca593c1a9012516ae5b8828325a6240446b820f050216ac5938c371706311459d8c35064a009c213859d01ba2cb49638beb0fca1fac28d87970f7e1dc420184ed09f2437c1a18429187a0ec41bb836f079a30fa593c5ab05022dc4142828325a6240446b820f164e2d146468b8b18c62cb4195859d258e2fc43f2851b0f7e13cc64d4b2791ae083c1928b4117322c9c5c3859d08362cb431f8b7b0b8e146c3f287bf09e62ea25a0c6930a6e1a6c3368b5119de2d045968c05047631d25a0c0dd0b3a109c01381db03c62d040d792c70fca1fac3cb86f7080a37cc2308183095e2d725a8c8d7041e13cc2fc8bb50b3a2d446348b2d04762fea5dac427064a17143f287eb0fce1efc3b887c921be14e428545ab850a0a0c969890125a22ed467d8c5f0b5610746958b21175f04ec96a4b71850a2ebc6988b70975f0a0c9698901061e1a4c350830d0b72461c5e18baf19ea009c21380dd0b3a316c1408c7b0c0e45bc6924bc385062f0c59d828103b6078c5a081af0b720c3c34986a1061a2d9496bc6070bf2255a96ac37f1e7145be2fc916f0b8a3cac08451878b7207a4187869303b61a84186828305022e2c6318c371936181c57d81490bf204ec8c352d3a5a6138c2758c9aa5a74b4427282851a554b461428ca4a59f004404852cd82ea0252965c015011d4b2600a80908b5703542d54049805e04ec02452c7883e43e62ce90f8a58b106c2e252c38bf21712960c015257f03440474d31978634c295ec0d124f94aee2318398a57301348af850ca56f4adc010801d16894ade57d802515a94ad6278850c944316a48b349cb93960ab451052b389b208da2d5c0dd061e0c44480827f0b5633ea958c1a9011d4abe02b805917e2446464352ad80420d0c897804ca55700843b9876b0dbe1f2402782ad22a54aa636f804ea54f134c2aa52a58e8a1c3a951c4d30a9d4a861bf9152a53f174c94ec4d90a9d4a6e2698552a5332f0c56a47f78fee050294bc57d0a194a5626c8554a527198c2e952918faa1712947c47108153cce2138f32a51b00c40275289806204ec0275119861e0c4c5f2c53300e208da5f0c7a50f852f7629083969227244c43fc9df05520ab4515487d90fa0aac43f4bd5810201325e5cc4b1a2217e46824bc58a4e44625e1c313061a165c0688266977f48640c54bbb8222117a1a9c4f106a52ee6238911896ef017c290839895c30b6c1748a12940311c425446ff8dfe05024e9c5a90ba52406187831111e303d42da827e91b7291c15689d291af24045968bb9177e0c3c34983110d420c345ee88d716ee0a3c141828917ca181c5dd8bc30bf2255c15b89c702222804154918691af24045968bb9177e07a418781db06220c3407c88d711b60a141458bbb17860adc57081490276237415582e7230e174447948db81f22f744808b2d17722efc0f4830f0d26076c350831317ca181c2fc8ae1029204ec46d821f11e1235e07c8901165a2ee45df81e9061e076c189830d15c2052409d88eb043e235a596c30f06264a12480cbbf03d21a4c0ed86a1061a2f84144828b16ee2f945968bdd0c0e17e4570814902762402596cbdd165a2f841448b7700460a2c5f2828117762efc27185f92512109c5ea8bc506920e0c5708bcb027620425f0cb2d178608fc11c8be117724a2e187831323f14a262cf80db251209c43a0873b0dee1f9408382af0b894a2615582a9250f041c79585c4a50b0194117528386fa13c4940c03106b149fe1bc84f122a549f6189830d04cd49ee218916ca4f3168c0728402a4ef167c2e252758ac2161a939c3070c321f028ebc6b30b6707fc8eb45af8b6616ba938c6190c9149be36086f3020d15960528564a4db00bc010804f225e0cfa935c1710c6a1202934c0a70152006a933d1bf063d499608c85d90859202e171880aa4c7157c2c3511580ca445214ec2ad022e176c14e415182a22b142a48a829bcb060c0c28de4a4c3150c326525f825e112a84ece5b0ff641541df909c81df) (ReplayFast.packedGroup 6 0x296c52b446586fe2b341de802509ca10541a2876b0f921da487084c9096a187c2328bd1005e4b4410c926d0a1e4ab428685db0ac2045c2fb80bb017a447a52dc38519590d461fd83510d8124a648f89e514ea0ef4012834f09ca10541a287690f2e24a452d82831865296e4f2891f14ea10541de8025069e13941a287690f2e24a423184bd182a2bbc1bf8a5a95df0a0c5774c1593ca247c53a8415077a00941a784e5068a1da43cb876b0f9213241bb850f069e17e44948283182929d61a78c8b195229d42fc8c3a954713cc5e44a7599522cc4648841708c61a4434f860714e91ec6194892901ca1ec2302c605192929d625e8aa288d311a4233911e8c0b1a7c4f286910c0a247c1a78d1514ea31662fc8c4e94eb34542108aa8923f279448f4a6d817215f41f4491f923e0074589491f9a462cc4676859d069e138c669805918b20d2c64c841b076612fc25e84c114ea29dc536834507f60e4448f876891db1a4434f88ec98b3084c616c2831851279614789e4975b1b045ed802f1625247e8798329072e1b043df802906a2247a5b4c4bd091a2a0258ccba3151f45f42d049e5972e2e9c9858b9d08c60edc25e8a809253118c5fd491f89da44cc65d4915897a1304894479b806e13e41ab434f8f360d3c62c8b1902760a3c5d6490d8b3a301c6f948fb89820e1c06883e48f631e7436545a1897e16823d6c4bf097a10348b9801309aa44ca3abc3e504ca0f8a2d0c38708ad11b62cf86f909d60c943b380db0b8e17140fa815b0b4209cc138849308da0b8c08b87ad0f621d143ab8713053a00cc8fd479b869e04cc348869f11f50d3e5478cd9069e146448a8c9f0762243468d892919e6118c20a879b123e34bc2ce8405001a00141cc877f0fbd247e4948cf3121a346c5478cd908c6245464f8415069e1e6c5fd8c2d123e0a1c5d6479b876214643cd879d0f061dbc1cc80030fbd247e48a8c9f121a346c4948cf3082a2a3c66c834f0762009c06e891e9253243468d834f151e336448a8c9f076212fc25e8333226230b45988bad004e108c06d891f966e1f7a486c34f151e336448a8c9f076214dc48686990d2212f425484ab02ea247c5b481a9035a2eb4336802712524c2c3ef8a7719e61dcc1fd86f90205247e25e84ab069e245464f8a8f19b20ec411f8c7903562eb44948a7891db181c4764915868e3422476c38723211b36366876e869f12fc25e88ed19e60ccc8988b31081a45cc9858c2d175a035400984d50b3634bc8998cbf122a346c2128a8f19b22434260834b193e13ac1d78f39069e29b248ac4bd06964c4425484ab193e18dc0ba84eb0b8e3cac3b348ed91da2da425e89151a5e167448f8d1b069612a42558c9f0c6e05d40d484eb08362eb40138c070215247e48a8d2f151e3364231841713ca342248acd29122a346c6848a8f19b2118c4f28415123d27965478cd9097a0d1c53b83af193d23b66948a8f19b207ac34f84bd11da245468d834b193e4c2c679846322de10545d68c5917be0a9c14389e5052a30b28b7c07503ba079425e80f9030206c4231841913012456331891491db34a4697916f1a3623b498a492f87660d12476cb3119e616745478cd911da12f41a58c9f07660094275841b068a1dbc3ea85c70c6e24ba98ac075262707740f284bd09564c040d75311884e247a8b7d16f151e34bc5988cf3082e336434c83eea2df45f44764b37a2de1dca497c1110959245e0d584aa875b12f426080710a660eb2485c4bd095523b6485863711da245625e84a8921f0e041a4490b922a23b448686990d2212f425584a9122e243c48583f119e645cc2d4892385fe19b248bcd29122e247e1a58c9e922f2cdc1d88cd88143028405186c0922b245447684bd122e24bc3318d2f1a120d1c64f8b311246106c6794917a60a336448a890d09822cc448b83f119e5245625e84c1260a3364988892f123e0e3448a5311975a4c1466c88ed097a13043318d2f0696327c2138923122f242c1c68916a60f12fc25e9306a61f12fc25e84c106de0dc4269801107594c36147866aa5ff0ef41a24c079e56171a476c6910d3e23b447dc60725fd23b668d84bd11da23ec465892d092624d247dc4bf11f523b668d86990d2212fc0ee81e5261e31e419081b3050e0b4447688fb8ba2301a476c4bd261a23ec47682dd125d4c3e25e82ff125a4c3649a848b12494bfe25f8c0788b23422547c4bd098244a438e930516d2301c11e8d2892430294903490d897e12f4490890d1a362acc2448a7e921b24844868a8f193e4bfc25e8a9d822212aa547c1eb03ba2a72490c1eb097e07744908a8f193e2a761a3814e951f2a3c66c84bf166e29d2547c4bd097e2a742608a8f071a29d297fc929175946e606e859d22592d560d48094966f12f42609129260a2da41df8d289253109c20e8d2f261633ca48cc6b30abe07fc8dc831e921b130425f8919097a24a44868b55166e0e345b48d2919b208f438e8c06a37346e43b04b37898212fc48c84bd12524c1459b4b55898212fc48c84bd125244a459bc90d071a336256ccad916b52cc625f84bd26112b66598802115b12cc65b492ff09ca2cfc5aa83430ed61f2459885f30bf22dd4147828516562cdc06d8f39026645da5aac6910d3e4c345958b5522ee0a3c3034b55a61a2cac25f84bd051e04345ba840d0836))) (q (q (ReplayFast.packedGroup 6 0x10ac1c883f7051e0a242328d351a46190c641446588ca18f4320828918fd1196690863f051231c21fbc42b006a0d3c348869f051e181c1fb8d2318a617e462981eb0d3e0a9c5ed89f7052a30b21fbc2890d221a7c1478607069e11942668b310b7e175c1fb8ac68baf118c1a785d7122a338a2ebc5f9082e2ac22dfcc47122a118c62144cd83ba1a44190828f097a2b0451f8b3107ee13346308417154913360f5869f097a0aac15389ec88cb2dd42328b3e88572e9c1c88bb308562edc31e86990d2219ac5db834f0d221a7c5c2860708cb17e4563442b87222ecc01a8b2b174e1a6434881dd03ca0a141458b7f05a206cc5c486710c86286c15b8b7d00ca08bc12d8722872300d40ee81e50b7e2cac1c8828b0366270a1c8c0350b7e12f45958bc5172e0ca45d3834f01c61a4434f8bb709c610ac1408b7f170a181c109859f0bf20e4417f8557099a15521c8c5f909c60ca407180932312490403290cd16fa0e443f2442b806a16fc5db8b2b174e1a640ee81e503662e24049806516fa0b4c232842b16fd16fe147869105121a6433785298b2e155a266c57d0a2a48b42854465976e0d3c34c869103ba079434f828103662e241698b8506424b5a215c6990d220b5c32082b70cde286a1f7c0e50b462ed201ac035260a0fbc2158035075a08f45be442b869e0fbc01a834b08562cc41d68465099a08f45fe44cd875a1674147823d181d11961d68465075a08f42668bed0bf214a2266c4e1099a14a61478c0e8a3b489c8a944cd96622ff419284bd08361fd43b787d50b7e18dc31f84ad03562fba215c34b069e13841d6842b047a300c5fa832516622ff420a87f50ede1dac3ea87c9099a167428e44cd875a0d3c266915324fe0ddc9878bf68a3b18f42df44cd869e13cc1478be688570d3c147842a88cb08f45fa442b875a08f460785f917d90fbe1a78bb307de138c23243ef869e00d45d98b3119f20eb460683ef085612f426083a50a2a0d2c6518025099a1da41a1841b08c9133619582110f7e168c1418c3088cb0a3c69a442b89e62f8a1f7c377261e330c1be8b1e81bf0dfc3de40a386fe4aaa01ac0df014600d434c8691097a0a3c1f7866d09510fbe25e891681bf028c1a5842b069e0d2c2328b310d32079434f83ef05120a3c14180df0b6e0b443b4876f0ed643843ea87c9099a31846198be7164a0a5496844cd8d221a7c303834f0696119459884cd07ee17e41ac841b18862f0457a917707660dfc099926c899b0d3c266851d06fe454c26584f30b8a106c5e9451d95f208e457444cd869e1a8c25f869f098214a43c3823509da13fc008850f06ee0dc2233c4f30a190fbe1a58b3119160ca402c8c910506307c1f78bc915fe084c0728741005e1b3a232c4e509c60a3c654442b804a007457f43f799fa17e462343ef9922307c07285a3187609c414a8bc8872314843df40df869e0e4406f8cc90836338a06fc6910d3e181c06f4391925e0e4206fc3b30682037c1bb9190872333246458b0519c60cac20d87ee81bf32546678d1519d2106c49740a3806a2e5c05180df171e00941a784e507660de41a0876d0fa21dcc372805900ea12f426084ab09524c4c0ba86371766022428c8a6d0a95037e03a834f01be0e441dc931317650e4652883871745037e1be8ade81472e4c051890f171d028e01a8b9701be2de41078329069e038c272802507660d5c1a08771262a2ecc28c87170b3645cc5ce83f7006a2e5c06f8b79041e0d3c07183b3004a13941a2877106521c5c30d80a306af0dfc56f40a396f2083c07183b3004a13941a2877106521c5c3b490f300b20e5c3b587c90a1a2de40718acb096a15fc2c0876b0f921da4870850f0bae1f0c3c983cb0146029410c40df972607740f28075121606bc5bc820f00b20ca41a780e3097a1eb45ce84a92602199c5d98bb709c214641dc859d0da100d61a789e501be2e5c58c8bb7174e2e3c01a8bb7174e2e3c21083b7097a29da01ac0e30842138c01292ff0ede1f543b4877506522b2c25f84b5097a118c2338b9d066644c45bf82130b3e49dc2fa85f70f7e14741c887c30f4a0fbc215842d06f200d41ab43ef897e130454940e389e62de206fc91f13ca037c0718b3111da345434c8ce9082e0fba1accc591a29038e4768cce81bf247c4f2834f166229d419284e5004a0ef406f80e31992338c20a859d068a1da41ac87bf04260a0c610435989e62f42071c3bd069e13941928b31096a01642328acf19fa0d64210837f0fde038c3b487730ed6438487986e50f920e640be8bd309e600bc968821924da143c28685db0ac2045c2fb846888cb0ef4012841525761dfc1a2435996622c220bcc5f324fd037e48f89e50c0a29d41a78b310992037c6648cfd00b2146428e851f19f22c241de802509ca10841a2876b0f921dcc36f87690eea2cc456784b509820dfc0bc80b90b2e0fac1c28cb100620d64287804f0bea17dc5f0926482f30ef421080e3004a13941a287730dca05f41bf876b0f922b3c25a808902f24a8495685f50bee00b488f40e386fe13940158a5681bf133448f89e50c0a29d41de8025069e139425a8415068a1da43b987750f2e1b944948acd19c62c141bf8465080a003400580df01c6187c2b1817d0f2a295e05d92ac8f2b1e541e4417d877a00940be80bd0111187e25e84c125aa) (ReplayFast.packedGroup 6 0x36a295dc4fb06dd4aae00890db00794a8648382af14cd4a2647e81f512cd453e8a784fb071149862dd9072a4ab126c2498a80a26713a45db44d789ae44ca920c52b075148ce031806103e114b62968232a45b01b40f85227883a1fba8b7d0d922de006a90fc28105a94846088917aa41709d497c920183be0a928fdc0110125476e1bf8d4aa3b3024c8ccc0150225464e358917d855e45f28c8c52d046145f617280ff092e0c6a8b9c509217945be0868148a10f4bec255457b89aa13642bd4c218976057c3119086863707d418d875f0ec61bec3858c208fef045c2ed87f6a2b709f490f50d782ca435a59fc2cf167e0b4260ac16d04651c3e60a870ea267136c2bd513184260fba86bc69705e6495c86b81aea25f148c2a8511f82ca0bcc13a82d0a1af14b42eb4c2198420502491c6970d1e248a866c7ff0c8d421e3d587c4a107148c2a949298aea24a2812c27d05a13cae35485bb0bf92e5e8148b97202d37ce00b80929baf3fec7ec83bf1c4909e613c82a29bab1a3c34e85cd0c0d37360cc80929b830aac5de4dbd82ce10423e1c0870f8536d60b381b09a6b0b7430c8d2f8b76191a05bc0b703e134a61e08e449a37459c2424d0982be48442374cfd890a077c2254cf98e1a062a1e2c495066e0f12679c0ff031d338e25391c88fef1fdc2fe4cd9823a10b22dfc031250616fc0264bd197a2310a4fac2af055227d2536c20314d9332619b84971c8d2b2e08b8aca8db30134362c6d90d89330e241847d02d6459a65fc5d9085d1fc63f487f097df420c5f74cbb86fe35ca658c031178a4ad2656c009026132a628489b8993f176c15685fe990748cc0a04c7fa1a238ac70e83b11c4131e627c835a98e30ec43ef4c6182e205a42084c59825e0a9a629cdd520ea0dec8434c4389f24bba619d0a11cea0ecc83a4c2da17a39a41df90688323056c91b9242831f063c0dd8190984307140c54c158e8a2b2a482c905143a0abc5294c0fa00a36741bf8fde832f018c0cb4c0d82e20b525fed12f00a52fde0178bb697eb13cc96c8045808a14325f7cdcd1b7a36d25f6cdc11bae0de46dd4be7807610e41b94be39d9e2a6c77d4bdf8d522f662ed8117223d065e0cb808c97a70ec43de4bd18e421dec8854bcf835a02525e4c37d06fe41325e2d15f00992f062fc90be977b176c2ff4bb7804201345d9d12f0f792ebe3b880de973b38c41d88e2e972f0ecc71d4b9380ca02425a0cb4102112e3e83c90a5076639e25c4c2d324ae05b40494b8580420dfc01792d916ff17dc0264b7d840606ba5bcc59f01b609ca5bad2f506812da606d86d0967f01b411943ef86560fba3d8c2130f61243620f890c96574c2c9794b2589c64b0a30fc0270c3d2c7e355926096330b848cc4b0583fe4762497c025125d168627285a08c1f0c3c3074af9804a4bfa237c0a52415057e0af846e95eb12348c94aef82560a9a574c2e523892b9624b8b6895bf0be492a47fd8c661ff23fac3250fe91fbe19287ee95b31ae48ad4acf897a435a566c17917bd037e27280de9597176c14d40cf802a033c0d1808e8903059c2404ac180760dc2552c1df03ae06c201cc03903e12a8e10180a903e12a6e21084271de529d6279821894db130405581f094b707f40a04a5794ae0eec1d8902494af404c1da900c947f26e404e88ba93db14cc03884a7075527962af809f0ec61d8437787930fba476c06249298ae2137a48fc5430d56161a1e5c09f0abe0f2a48bc06f08f20eaa485c065046923b634786970cd51f9e315827505ea0b440ef82a08fa3081419047c383f248023d2c2ab055224ca368c59f04e116861bc91ae82f300d42d087410f862f241bc87a509ca0d0c3b587c90da22f6479c813302f245da3e1c0f9151e2f623d2c027006916861a585a11792109c5f345a18b420d2c20e8bc88f0f007c9444741979e00d43a087ad17a60cac57280f9121e2f243f7876b0f922f643c3917d22ed1e1e572837f01c617cc8a947418f5a2f4c20e8bd921c62f22368c0dd01b61b445e985b517791b4625f84bd01aa03742098bd28c3f10744974605804e0d0c3b4873b01b609c414e8f388b434c2c5e943838eda1f442a540e389e62f642798bc10986038c9838ae5006a03e48be8bd307061684551438381ba10745d740e389e613c45e0842b01c62f3c27984c309da12fc25e84c106de44cc5de8ae506ee0e0c00980db02762a8c79c841d081a2f4a215c0f9085517de87086d68beb00bc28780450431175e032823287230d5c1c845bf8dbe1df2232c415075e4bb21c8cad916910d5e26085970999097e12f8090806b10ac1a78391006a11942df8bb306962e3c1ab84e526162e7407184bd098244a45cb851907620cac1428b7f0426168c38b87710f7a2b7a2dfc34b171e0d5c272930b173a0cac0718663050a155c2aa8b7f0afa145410985a3245a1432266c0d107d111961a7842b006a0e44348869f0c0e2edc5c285f9097a13048948b9708ca13340d684aa899b2ecc5db86990d2212f42608b890cda18fc54d8ac1071a2a32232cbb7170a17e425e8465035a0a449838b9d0b3a12a427180e30c6e17041a587e7171e1f241ab915288cb1a6434881dd03ca12f425780930cd201945c4832105a6255a215c391006a06a448543f78a3a0cf201ac03515b20d2c5a443918d321a441c8842b261a)) (q (ReplayFast.packedGroup 6 0x396e72d8427083a372a72dcdbb083e36ca704c7d51beb16742e34bfd8d2e1a3c33685cf231d272616d89c891c70aac47149f189c213a483449cf8f7a00845fe4923a0d642fc20d90a8919f00c40178df4914b00c40178f348fef009c21390ea8ab316d4452452da63a259a1f7c211056e0fba26bc2db109d0f26296895b05be27e218bd1e125110a361578910814b4c4405289230ba2096c132828d062e135c1ee932f10ad0a3617f8203022245fc06881ae814b4c6c052418b843e380a052d3110d2e1a3c99b825b04ca0a3426b831701a2098498884ab0fee4644052896713fe289c4d48a41043e3822052c26504b6135c1f1820723220f241c384ab090e253c2bd86970ab24c7c0c581df023e048c8b38485071627c40fc89cf23861d8c3c988cf14e202944d649f192ee263c4c8893d128e25542a282ab043e3d6a0c5c4870196081c13286a50d461a740a481f1100603e40a9847923ce27c40fc89cf031648648e149f192ee26444a382ab18fd0f264a784d7029e04841a5914e814b02941e449cf9506021c4e7494f889e448a3fbc6970d1e0bd499c866c8a5b0b9416c894e851b4c4434b868f0fee081c29686710cd60a341ee87a68a5b0f7429649cf9586285c35889c982b230fa296c25b262214b48c887f7040e02ac06883cf07a627c44e783330d2e12ac4e4848508aa44fa4f8c07302de12aa4e7c4ab1392115486c814e93931a94877847519f91e9e0a4814d024a1152296c571139214b400b87a68fef0984988831706620cbc1968df307ba273c3fd87f7144d273e1ee832f065a0cc41998857264a2fba4e4c6970d1e0bd497d84ab0ce10c5e0658316919f1acc2a293170b0d230e15689ce8fef117c1a48bef26551d4e15687f68637230c467431784ca096c13093110ea60b5c17a82ff1cb6199c146831712ce289c51b84971efd0c5e8c885590d3a27c43b087dd062e0c6c5028a8512ee28244888a79135a0abc07f932c86374c4c4c743178d3a27c43b1870b062e0c6c8be854513921f0c6e890011dea435e09d88ca9cb70bfc17a82d704ca096c13093110d2e1a3c33584871cb63dfe94489ff12ce289c4d488fd148228dc0ac80870a8a087c0c490e50489396e3478697262219ac130825b04ca121c34e89f10ec21f743b1831722fa0c6c2ac8a058a8a26524e4c955141e464c477431b92ee244453c80ff06351d4e502826504b6098498886970d1e156433689c90406446c86b919107ba396c3a98a41147a27fc5188a2713520e342a2821f1efd1d4e3a98ac3157a2a6450c8a85071a0b642a290288ea748d48d089950a8a2a045048a71135a494c10f87530e6a24828d0c7d70fc61d343b291a103fa0abc99352359576285c4db9333246a494a86bd0d7050e492a4e4c6970d1e4c44336867104ca09842559339139229040688a2712ce15140438e3b263b0b7c4ff49c984b6099434b868f262219b433884ab267209844e48316a62f1f8c3b291c315d24c724e4c9c901a2478412d82650d2e1a3c988866d0ce212ac99c91910ab245f4990854512ee0b9471a91b1847a3d8a4e4c0d104c2478412d82650d2e1a3c988866d0ce212ac99c91910b7228142ac8459062e034c1c291b1262e27244ee5317a62e45f28d8c6a50d4604bc8d88cfaa62f151499043178d3a0c5c4ab875d0e4a2a145618545262d4ce60b8828525f145f63588a83154e24c48be898ea66b0b7c4fd440d81de1032461c2af11852816068826504b64c4499a8a0507c54cae9958a66940b4ce417a82ff232225c45328a51140a382604385451c114ce62ba85710d2e1a3c33685cf09bd4cde338828b0cd54cd6132932f07c54cce4db8a17152e087c490532f86924cba998c5090b114cbe22f83d317dd4cb610f8e8aa65729744b88a512326241a4f8d1e1062e1ac418e47a58f4a27c415788e4a6533b9420d8ecc9d3b0a5474e53278d660c7a470c2ab055e2382992d32508b127be4f782a912614c9667e84aaa6470dec72847a792520bd413e8c148e5b1cb43d353218d624c842c387e30eca0c7c18e82af05ca232a990ca83131e24c44db8a17010e0abc10f8e00a63f0b9498ec2d912a94c6e347869d2633174430353179372286410f8242a41746d48e149c98d6217cc2ed87a51391468646c892d24a623ba502c9ab043e281260ad195182a45aa18dc6b123420abc18d4317a3c20c5c4f8920b12ae470c56149958d66161a18bc317063e1acc4ca51a18e1623bc8d088caa62b282410f89aca6272a9c24b8a82a6230994841499585ca2652938c32f065a0e228f0c1fd03f2232a67cc61902b2252e67c8648919f252c15488ce93e31e944f849f782d6478249cc939055227da8e3d2dd095142760ef81e700e6436272dc52b079e0e923fdce5b213a1fec1e083bd20b1057e35682dd02be471c938530f806e086a2c5c4990b154bd67e18fcf07623f12900c6b125e926c604f809d136131e60d0820c914b03d4208489b822245c244bc27524020b42442c03718f121f6442887d055e0ab444b4885914a2214154889aa61b0dac01e530183ae0a9a67ec6970d3a33f297fc3792569230e46282ab11854bd63548a44a5e7401471483bf1fb94bbe0758112a5db38d481183b320214b5e1d98ed093eb1ac452048ff815200f2473c8e7055623fa46dc9f511b54b0e81b901106fe) (ReplayFast.packedGroup 6 0x3dfc7554ad38ab233ea557c1fd24492a3e35686b11519282e072934c934739d42fc8e78933b149c1d5499b995a07c248ad22b0111234e17382d91415210627484e509d6431a367c5450a922aba2e0c4db0a9d142e13b82a0896b058c0d74219a4360862136c8d711a6306c64d8afb186e13cc017829504361c7c39f84b504da09bc06d859f17160a3c65244b5896a2cb45f888d7193613cc4698c1b186e0a5457d802f04361c7c39f850b056e318c14586d1194912d646b8c9b09e6234c60d8c37052a2bec017821b0e4212d41078b45256e4abc420850b0d9e0ca4643821f22322fc2285c8d7193613cc4698c1b186e0a5457d802f043643843e3871f0faa12d413580db17160a3c65285f909c6170458c850a90832d1495792b711ae326c27988d3183630dc14a8afb005e086c390820f061e1a4c18886a110821b3c06d8b8b051e329430385f9138d234e48a8c36896b235c1888313061a30dc25a891518360a544ce82d918c60a2457d8c3703d2076c18883131716052409d88d2922b235c187831111e216ac1428283191a4abc6528b8b0656037420f802315f62356107802f027649ba25acc3711ae07a418781db06220c4c186899b13460a541548c1b11aa0a0c0a443ad83fa07fc440427189e60a5428787c721c21cec10d800b04e104d65478c99026a4e1c5894135896a2a3c64c8035004e0d3c2728343026a1da45ed8a8f193212f426083ad00aa0e9c66983b30762348225ac035151e32645d3841d19da348a09ac13516250eb65478c99006a009c6148325041e2eb209aca8f19320d3c2728035004e0d043b48c29064a4e2409a8cd3075a24546018b610273084402b86c0826b4e245478c99069e139401a802706821da48708c2901c60c9456984b5159a083c93682190d822edc09a8139013a016402e921299db4c2c6764d03841e3d02547c42b151e340a5d3c42708364e145d35389805e2f6a9c3c37f069d4e165988ceca60f106c49791a51be934865b083571a4130a606e80db18524c1c6764ffd9ffa3fbc20d8fb986963f62202c0dd083e16742024e9b9f723a8c20d8e9a9f73109c20e8fb8a6f7122c40047ab813a484a221c5e308851e7e3d5879e8aef0c4c2bb86a682df05bc9bd5237850a0b42795d2370c8d120e31684df073a120a2d3c7f31e5512062d385a909014e060b891e3081e4e029c1c171270318d4168537f84120c829beccf7083a328240bc5e3089a205a3f8c9ef148117ee3f885faa45f1264917858aa6f705ac00d51fd8e5e47f29bcc1e708954dde0f08484a6eb18a424251e382e2478a316c62d0c62137a9b9c4311721452e275914aa6e31504650536f84ca0252001c4bb096e000a9b6c4211a01127e3db849ea6d700949ab877f06814da62c786a6a6cf12ec25b805f0a420e6a9a8d35926a24d72612c55918494d962188cc6a6c7004c089439580ce0242001c7790eea1e0c3b4839500060d029abc4bb096e4d5a9b0c42126bb12dc9ae514b88360d0c8a5935f896e12e42ce83fea6b712dc25c841b0b3a4d6c3ef535d8c7a12729add14b07fd4d6625d84b70a320e4a1a9c4bb09720d4a9abc05907294d560c0849ea6a712dc25c80dd08014d4687987b2a69f00c41aa534d8b4609c29a5c51907311c3e00e804c814713cc017876901464384923405188a2014206bc0d901ae036c38753498622179435352e580e24b929a3c2ff042d4d162f18606a6873da47b9837d1ae902fe0e580bea6833bd476883af1dbd16b62d885ad0d4d4cfe1de80dea67b169c2d286a6a677185c2458644a6730b9c18e5337821e02c2627c2d101ee18d4317840a9897313c62581f08d071a0c2ff53338bc2177c26f52678d7a49422a6c6bb0a9a177c2e58606818b07fc93380c4a66317948e74cbf823232fa922c1fb2489466e8cd93268b131ad433540538d061622028c5e308910006029800100a1301e27587670b3e301a997c2f324ad4cb61b792bb265713f435350b5882a108485a532583fe43aa990c1ff06394c7e3579330a63b499c061531ba01e40bc1bf8da6a29f453c83b53178abe43aa989c54324c5472e8e580c6a3af027c8eb41bb8c3206ea0c8c1f705d601f40c852fd8a5e0e92944c5250aa1494617c87d083770b6410f86b30ac206ec12781bf038e49420ddc7310e5e1d3c3ad82bf0376470a085c9210aca1e4c39b410582160014082525381ba036c7d3524ba5c22df42594049803e012291ac58d210548660d492ee93eb1abc4fa42798bd209e2565c2ad1595456e31a915a99c718a46714c598bde316287dc2f7249511a625b84688f2b12ec3ca4351864e0d425dac2131769152e2a590fb0679424e8338e670766424a8f3d179094e4bba8f0c345234f12743dac7b50ed946862488aa0a32738cc20d8e3ca323107c721517d944a0b944ba514fa16a107477d512d89d6009c21391a70b9127a608b811913d141a68349326a23709d48ca452da63e14b2875d0692385439669f837f1c3942fe2e8845e9a8b35141bc8d4ea1130dfc1bd9088a15307f497e5069a36a26525eec05f17b91cf639e92e69b97108420a8dca9feb082c7ebc2fb22d13d0601b912c9d573a9c75a841b1d553ce606e841d1e713cde7a0841f1e6d3dfe7bf8427083a3fd27bfcfe1083e3f5a72dc037041e017c8964d5f9cb6356c6af841b1acd)))) (q (q (q (ReplayFast.packedGroup 6 0x21aa72fc1d5064137d643b86af10e936d6198833325e1362641b849310d9348e41b849910cd348620e90ae9a23097468283e89a17046c1fa842c9a0b15e41978331016a0f6267fc1df03ae06ca676c32f066633941bc907f083a3b52672d0ad083a3bca66dc32f066215b41ec4cd3a14e419c20d90ba9997059c91f486f892a12244374cbf81a2005c0484673816a19ca659c201022206ca57ac4eb260d1ea630b8af50d5216ec3d490cc82c3058408781b2995b16c42054ca5840236d264dc49912ed31b632e86530d4d308e1e692e6895f12bc3fd4c1f9a4a0efc5b24c19877e0ecc66d4bff8a46149435340b7a46602da449c2e511252fee34585b697c31a74347860c8b97172c26f4bc1978242f25efc6b925a52f6e72f841b1cd92f56119822f0a620b425e5c28f0c150ea60138340814f02ac05383a8973f13ac272900684e7167c1394b57804a2d4627284f316e92be6097837495a32b44778828920752b46147828b1d75111e09285e308a2111a2c1c6452272160a4dfc59f04e11d1e8d581048a3b0dfc28e80de8dff11c42ac46d5a0122f6c7164539850a43c20f9c6d506960efc6c4801d03e626fc1bb826d183e0f047d583b91f4a1df43e78b51070a3eb47d184e1064e13c401892d5256a0f1c2be8539173e1c741f4820f1e8a02e4065871900ae01342e286d707fa3e9a36ac3bf069626fc5ab83bf06961b7c6c4801d137e0ddc0188bd48b8b03bc238840d0b8a10d426c8af887fb00c419587750d820ff494141f3877e0d2c6c4834b077e0ee47d280d315a20fa41e68fa300620c9c1e3801d03e626fc1bb8c19183a2e7c10784f90f361df43ba86d50dbe1f1c7d684e125a2013c387850f022e01e405d82ad159611ac007874701b21bfa5cfc34b077e3c325abcfa3070a3ea2568c34b077e0ee47d289bf07b62b424dfc3bf069626fc7d449c7879a2b024dfc3bf069626fc5ab89c71b112d5e2798f0c938f00741df834b07723e944e38011137e13845ab845708aa04cc2f988111f460f341b84b57877e0d2c4df84e1003a10a45e583bf06960ee47d289c700d601bc1368c1f079a10e492f83e4938f26fc27083bf069609b460f83c11f560ee47d289c71e1a13cc6c4801d005e2d445ab8429173e2f2e7d1837d250616fc3ba80b90f8e4a5c1f64b9f938e0f3421b924107c616643534b5784da307c5ab837d1f460f34996859907c52d5e22b8455026617cc8b14b5186960efc7d44b278c021152585c0d50852104a57cc91703e12b4638e823d1e89271e2978477075526fe1a583bf1f59267e0388533046524062d684108de701ac1e883a68c1316a42e2c471082113de229814c89eb07fc172807d239503068df80c088d7045c9528aca880707dc03f920286a30aa483443038d7a4dfa15cc2a9242907b6033910882970ddc1a4403380660d2c136403391ae07a40f681db03c60c940198d0b25162ffc0a5802500ae0c0c5cf83511846036c15c828b1a22312c21388d516150ae60a580331a164a2c15c8bfe86a3052c0198d0b25162ffc14082b88607052c0198d0b25162ffc14482b9847231b20a5c0331a164a2c5ff833511ae07a418781ed0d26076c0f183110d4216ac61182b918da0adc0a5828f1896182414a8bcb138d052e0198d0b25162ffc19a85ab18460ae463682b711ae07a418781ed03b6078c1888b9f1896052c14a88dd02762c2a15cc3350b56308c0198d0b25162ffc46b81e903da076c0f1828b051234445cf8c4b084e267a083c42115f100ce0838bff0066344411d828b18d9041e0838c6d165a08fc5ab410780660a2c68840338066106c67289011846109c5cf842119fe16e429b88d703d21a6c0f6869303b6078c144866d18da041c5ab8b2d03522ffc15b8c4b052a26fa083c033084e2e7c144823f18d900ce2748325061e0c4c0198bff17ca332c28c83b1165a2d5c01287f500b21da43b9876f21e61be43ea8399230e0ae45cf87970a32235c1078ad106060854611890119ca167406e84031bea11ac1a887bf0b8a041c2ec8cbf0c7613d45f042158e76083c2cf80db0f7e1b0410a86d08573235c10782831846167c6524033806632b41df83b107762d5c6658cff00ce2c9a019c51b09d22b4446b8303173e0ae43fa80331936308a15ccb9f0a3613a419a832515a2235c1818b570b56308c2cf80db0066437c1d883bb16a2332c67282b90de61d9c0ba91b68573083c39d87970f7e4d341398bfb24f213e427b82b923a21e7c8ee403381b6167c0138325041e1da43b9876f0e761efc37c80330faa1b4413984f50ece041c2e285c702b20ae40fa8bde96a3167c28d84e9064a235c10783b10776332c67f806708e20e9c1e68cb309f21efc3798b510ecd32b664d8c230b3e13a4656834500422c2a656c51b09d20c9446b820f0ed232963df84f31a09326e19a823d0b55179e25f85e6993316bc13f4c8d810e30fa15dc159057524de2ce80dd250d17fe2208374818f236c49b40c1818206fc06340538d5e1d7c3b087f30fba014c2ff47138612045c3894c8783be0b42631c6ad02b6124c61f4c37870a0f620c8c543032130a631790249837021c601c549048d2fc6272837f25592f6e11e8f5c975b411c11e8f6688df43dc2374ba7845e01a49164b8b8ba2182a5b0c1f723d52d16239840a96273acc20e8fde95f7) (ReplayFast.packedGroup 6 0x206e00b84db046e210c422881b107620d4417808d043e01f469d483589b62b7c42582630aa2212410f85431b01116e1548846832306441548847031209d484b419190aa169c0c486bd0b82116c42883330662478c6c488350642082c4128263032121be2f282a690a30bb442a46d38da61c0c0c345c185de1f4222dc5a703120ccc19891e3026617cc00c832d065e044c22d84ad106e03fc7728ecd1daa106c8c58ce519da13942788e85006e143c3e390e1050a3a7410d45a790aa0bc435c8d110c56005c26d832103aa08cc169445b906e1234436444584121ae4178832087bf00845d9438d9a0a0faa0c4c18910b9062e1f8842d038a45120c4c86707be0e34433818910ee13741968331066611142e9845b095212cc8f188510b76062c848905b1cba10740d48ee0888b0e342e088670312111422d832d06620ccc2d3905120b6107c763886f1c82021c5c7900d05ea0bfc4184b8f865a0cc411f859720b1169e19883330b4e42442138ed910de484a2d3c32d0662106c20e8ee110de165c5c7445b865a0cc419990552116106c84f4445871a219c222828f1db511161c6832d0662198c333844520b240341968331047e32fc72044458cc60e341988333088a423c1df8cbf1ca511164338663071a0cc420e828f1dbe0efc65f8de0871b219c1c683df890e169c6da8838871b06241988333244a17041c683db1a0a11144338189002e136c4278857066e37cc1ef8fa909550f7e1ed885707be005c196845b106e023c8f58cc89be7219c43b84dd065a174c254926110f521662ed82ab0bf9116e0b282f7196511162e08445071b21b41c68864888b336c0f383db065e0ccc22f844508b5170643a818924e2170442c84aa8b83151419885c119c644e44338df307d20f8c05c8377065a0cbc198833310ca21b41c6905920fa423c8508dc506760fc42df4df383123eb4427485986620ccc91245c1a4e2219c43b84dd065a0cc419985d30b8221642dd8541171e41e485b841d1dfa21be06891dc90b349c40c48331066621448f184a89073216424a886f107134d68698e26991b404c20d902c90bf1a5433745a7891221b2191c15b09220b9464641898312219a0c5c3311e8242920c4c85d10be13740c485d3056a21dc00c801709b60c8c196832f06620ccc2dd8495031609fc68882371be621dc42f885d092a062c2d38855031212a42598df524f1169e75586a91a6a211c40282ab0b4d2e3e5c78e5d20b60ee47264df3a13e42c483990851f763e1c79f85a301ca0ce419d84f90a42396a0c5cdf31d36332c0c54e9b865e0ccc67d885d10be21dc2dd84dd0312174c2598e9b08b240a6091889a9d37424c0d491189beb1a2c9284df390ba217c24a88770b7613740c485d309b60cb41988df3213e41cc1d88555218937ce0c484a88317062c41b4c219d363ec2437c487199621ba434c3070d5e308242fc18910f5216642c849b092e21a242cc85f0932216216dca572052405c1d7903e831706240ba84b309b615546f9927283134a940c4818b1b6a121c7d2815304ca09846fa885505b630fc043885ca54b062c1998acf106d06260c58333159e062441b4fd78d8a013a0c4c85d031636d42438fa503c20ad49578fd71bea336c0c44fd783163e940ea92a51fae21520c4c82500fe0622957c877255e1ac48128df4a55f2b6442a92a585b6062c6da84871f4a054c84c882488b7116c8df5271802e136c19683310aa649c294bc1fd264d3b6e196833106664154845841d1db530862af8c208c4738bc20d8e32831721b431188671a2220fc00b82b509b608dc42e8489065a342443283df07b6209442b8337012202040c5521795b2116266cc3f119b1188e42e88751bea0c1c43b886d096e188c755921b242e1a22943c3c707d1485e3ee92169f5b34147d64e619c8e398420d8e72a4f30cc4199848525c211f2874d0e9258d21164228047103549ce19683310ff62172938d1090ff548ae19883330f8249cc30b922aa4df36244128191106d497e412921510ba47cc43d4eab865e0ccc2ec85db1d55485604f809d24294906356887a98c70ba463144d789ae20da91fc32f066248b61f183ed015702ac1ec522b90da48968f1884ea437157c2b0921590ca341441f502b876640aa909ce53077e165c84746478b72191a8f5c3df104a01fc42e4bbf977e4c828eac09d2471426603e8c3e97b707943534a0b97b639123f6c4eb0b3e282c3a187ed2589425e2f282a2880f0594166439b897212dc203400f801e1e241cd5093865a0cc484c906ca0a7425c8ea90530772391272ad0931caa414c1db8e44a3bb005c95851d58762475272ac3af077a39528eac3bf1ca946fe196832f17de46fa643c27505460a8434a8c86a3a337dc11f8f20a397028c06f51bfa4e2215a5e9c4e917a5426673683b321312ece5d9804ea35712cc3fd516588c62dda8b1c4f9261d44e626d8552a2330cb41998ee39dc641b4778841d215543de088814ca19b0a2c853c28f036d41fe34a866ca04b098c42a500784c221527d6c01709b63ea611992049f4b0cc41999374839f0b840e74fa3890e19227a0c5970b8136266c4887a9a23096c688419190ea21ec43686ab03213c360ac9164831307dc432884f1056219c25d809f060e056477991d503113bce1978333022e0464755c84719f6)) (q (ReplayFast.packedGroup 6 0x2a02138c5a304e1119624386990d2212f426082ff0ce219bc5989303069617448bb8c9519d211946674463950e122c53c43e188c6106453b439189b2154a1abc81f07c20edc2668391099a207c1f083b7068e0d5c5ad44cd899a207e982881e87c30f845728c8b19be0ef41ab8b4e87c30f8426083e3070e333a266c3e10982133444b43e1897a13041f083a51692165c44b8cdf15ca23ec6674741805e00c43a04b498b2e0ed426084bd07c20e941d78ca3112e23ec68746a385fe06ca1f0c5970d461a6440f8535112e0f845728cdf075e328a572c3bb076a322a1f0c34907c22e4a44bc89716de0edc66f489787820ed45a7481f897a1304894834b103e328c1e08b48903f0eec1de8b6e8eb312f43ac898312ee12244c64759897a2b944198a78871f027c903418b90121d6440287a103150a961c78897054a1a2c40f45958b2a4da266cc4592071332e20e8cc98696405a65fc28b246d32ce2e684de97fb009c1d7833e97b743a49414bd9849e19fc8f84bbf8716042a01cc03b00712ed603f911c976705c431a926b081e0b425c7c07d0b6520be88f8275109e20ba5a2c20122fe06ba5a0c55f0a8a43aa595c0b300352b360e58142953b0bfc0b384a71965097e032924d04be4baa326c03d0035172e314866c8a271aac2a092428a231a7434786068987144c261851089f713ec995415f8c9a057a00bc0170b95120e00b84828c5b005c316416f802e05ba25ac0170969058e00b81628a9b005c2a649e5802e4cca4cac017266d24a600b8bfc90f7005c84e4877802e4aaa43ac01722dd21b600b892890d7005c9344869802e4452433c01722a1219600b918e90bb005c8ba4857802e44d242ac017224d214600b9120909f005c86d484d802e4362094c0170251006e00b801a89bf005c26f404b89d2012a425c0db0b3e2ed2424c025067d211e46b8acd03e121162f1844d25ed210e0f18bda8cef1ab433b483f87664daa2ffc4fd0bfd20f62d88b44820f13ac083450b82424572093c1270a1520ee17a911a8163005c058446d896e11b241cc30917b120de1718cf886370c5418d458b83ea162a2dfc37d0b7d20d62d48b2a9067125c8d048318d623702417c695054920b60408545221920ae2b090ea904b0a8c150868d103f075c190481b841245a2028c12500a1200617f8cb28f3f07fc993479583ce095a38fc1ff262d19de16e93208c9b1e7c400464b8bb221a22eec0db1681175e13285528b4f15cc12b45638c9a19dc325438f8d2a1a341768e5f05a109be17792fa82bb167c1bd84f909d60084192802f041e0a548b187210e3e439c3bd86dd0ee21cfc268879b251a01341a086d104de158c1c7809f027a04dc0ae879489b70b4416684c98a62175a249c6010c061a9a1c1c4c9070511fe2c6859326790cce53489710926298a198c5e109fd0cbe27c8d0283f307e40fb88a2865b121423f8629096506260c48da106fa40520c4c37b06f236b200cc1fd2336296a00bc32f0312215c19880170d660c542be8019104a07fc99389e50b4e21920c4d1bf0312114c4158189002e1acc18a83310afa0064196833303fa4c9c3af87610df61f744338ef314b6099c7bf8d050ba22194989887a8663005c2be801909b60cb419880d10aa61772323c4eb0685177663f885c89af3f4c1be8d8e802f21d41328019002e0cb4198809110ba165c63f44479b220de46cd438d86f60dfc7f24305850a181a0afc5dd19b1006619783050032062426d833302be490426b8551071a21ec173882b10ea111c90d854310d6247c25c87d70fb2034491587e924e619f47d144d784ca0e36197925f02bf0e3443a815f04ca20920afc4d70172057c1bb801907da0f9466d81e103b2079c7d2882b153a052226bc0b9002e02440af837707da165c939438d871a135a2d3cd0504cd0e3605c857d065e0c540af8377071a099a237c56108de265226bc8250afa057c1bb80a5247d0cbe812885504c2062442a86bd1a220cc419984d723c6169c2e0926e82bf215c0c4815f003220aa0c8c6630aa9057e22991be803300640af91bf02660cbc199881a82bf057c00cc019108e0aa4803415f8312179400c83e107ba064440e8875200e191c303868b24f2213c43d886510ce217443688390a82057a323c6470311116e9a284570c15006600c8d110322116c42a826309ad00660c485e50032215435e86070c8f0a1484b44d7909e209441f887516c22c6441b8adf10f5006600c8189237e11340c881fd109e219c3238825106e135c40e815901fe490443d8d23177d191e43581fd060a06241988333097204644129215103a490443d82dd0c324c843b1875d0eb2074c3f4937b02a621b42428ccb0d16121c3238606903b1ad498c40199a22006240dccfb08ad206634b866e89bb0dfc7bc4019831200642f29097050a181c11bc6bd0d76099a00cc0170322136c11b84dd00320cb4197827f08b6215440d882d103a207c40c821f105e20c414a8f0306f63c12418c32d065e3d1c1bd8f44905b064422d88551036062400c84dd04fe005c418883d24ce011c416808d106920c60c8845b10aa206c0c4801909ba09fc00b84db046e20c4023884d24ce20cc046821f00fa37fc14a8dec9063062435e801709b608dc4179251002e023410f8831106b01f469c82951a7920be6b782951ad1) (ReplayFast.packedGroup 6 0xd41b94fa5840606c27d1c6570c524bf43fd49df8cae277a71fccc30815351671f8d4506fe4c8a7bfcdcf20d60dfc85e4f798bca207271fce3f1c920df46a14e9b9d3643127a3c42312013d06480842723153cce44082a911313cae2928f058c5e137a2f3c5e70bd6137a781c8990556228a525c45f268a115a4eac9d514950d8e1b184fe8bef17dc0274e5b93a2396c5214017802e144277bc4e317b717e45ed4ef3a51e14d2319c63309bd245602c89149a2b34546e74eeba292352a6efcef91da20dfc6b24d379bce34dc1bf8dde9dcb10dc22a4edb9c9a17e47244ed9883a109c7324ed781de459a76acddf1bd6106c6f149df8cc20d3a4e6c9df13993b3696b8ede9bc3377c6f483b11bc1273615689cc9d930694106471b8e363b167628423084a3f82762cfdb084e400a38dc71b1d4e358e2108eae9abb109c21290669ab7356c7678d6306f63b5a6adcd5b06fe0de46ae4d5b9ab60df476245e98bda17a426f4eab846a136413f4e9da592024409886c68a5f14bc1a74e9b884e10948384e938be20d3a742c0150261397e16181f08cbf195432f834e9c070dfc7014e5d9c9635441bf8e74992b38e464a8e2e9cb70ab447e4b4983b2079c5a481489a2334446d44e539a7e38741bd8e1e888300ec2204dbf9f9240dc2fc903a9aff17e480c4d7784da2bdc1bf8c7498a709b40f84bc998a62f246dc83791b7d32c601084e5196113769a18d7f09ba35da6bfc37906f635fa312c5550c4a137a3ddc7bb1f9d37fe4f28606993305140a381f08313062464c900a9beb39a48ed8e449be743947144ded913a0b8445349bf8bf2138c4df4dcd89fe21426e0c8571002155244bc2d30c66225a6daccdf1b131a5440e4d7d80ca136c1174d79a32a025c2aa4d6f80c602326b4c439026134be09d8dae93ab27541568902996f13dc2298bca9127224c65b49d391e2274c1484d2386b2154268ac13b1ddd344609d8eba9a1f35ec09d8e929a0b35e46be83af1ae9340e7478e95075e3a4267cc0631b991eee3dd904299db35cc09d8e8c99d30cb425543e1a01a404c75b83e1201d33967ab8f4f075e3d4266fc5d119b71ad43364cd98452225a625c1e103b206ca4b9c6950d16181a4adc9731896256a4b9c2e705ca25ca667c1a3033207c22d7c5af037212a2664ccc905ce0b944c4489385ce224a664ca3905d6258265bc88b05d6229a651c2a91439326680d837f1b4532561bf8d4086b327941ac4c918cb21a9a645c3d907d131b6017804a98970bac5114b7589ca2dd2519c02f09e64ae2473c6c70121033606680c903e1104e009841291b701cc00d40c791b6239c06349e394660aa44f14c47943e0aac4ec4c3b8a3244c2618c16d00352ffe7c880db1d5d2e9e0b68169003511062209222974701bc1d549df85520abc4ef460f8c1e47ea5b7c2f1133e4bea5adc1d923d12d3e97d8558969304340584b31873a18c49bb83d8854b09d417682a48ac716ec24c8562964b219c587c0b104ad1eee7608daf203a00c41be8aff0dae1b7c3ba87730f9e1eec941842919920f1c2788daf06fa03e427285a122a64ad4213841d0be615f482390310b5233641f49167023e465a57fc03106fa2bfa584c4e321b92bfe09d801f009d2b962308412954713ac8d7499b884e1d9c6e38646924f0ebc8b249019202249c77584211d91249e20a84171da524069948ef691f701b40f84869840a059417781ae8073178c226860c806b00d401c44fb806a13ea2cac0350b2911fe01a847e892700d424940b7806a02da42bc03517fd207e01a8900900300d463647cd806a266a3d6c035174d1d0601a8c988b8b00d42e24577806a15da206c03508191b1e01a92328b5b00d42d646a7806a4cf234fc03526591a4601a93488c1f00d455145af806a183a27cc03525c512fe01a85ae897b00d492c4463806a21a2077c03501dd10ae01a920886b300d442b4357806a443a004c03500110d3e01a86a683e300d40f841ef8d5234ba0f5c1590c323caa0f2c0ff0ea5077697c85d282f31394286413589f21efa080c4eb1e65038e2cf829516d21b1c5924035806a07ac25f81dd01c610ac0a484591746118c68a8b0f003e0d3c27183591022249c65b841f0f5a33a2071c0350d3e1a443034035869e00d421581e5100207740f5842b029200d40f287cd03de4c2c071834b1921038e0bc803502761d0400f804f0dae438496882950db61bd41ab8135097a037408080e302ea13842568663050a30c23e6c4bf06ee0d2422b8c9481c7037409d81790e82007c0718357026a1a440ee84bd009e1b5c36d86df21c21bd43e792d10202143c1558175095a199c19088fc83df00d421581e506962bfa0f2c1dd03d605240bc80e3261612fc01384e503ca2c24587841d08ae11641bb881e83cb009c0ee81eb0292038c25f874106fe079422c85f322a61f3436e8771009e1fbc09d841d188d07960f781eb03ba07946258ce90146489a44bcc2909bd207e2f992290685187e272861e90030d2c61d475981461fba260d0df0ed21cec06d859f16d213ac86f84c10ede0ab4948446383de07ac0ee81e508c51d1e27286a3804e1d1a34cc2fb04cd13361c284fe8983437c0138b3688c7312c587813b17450d5e24381e506ae1d64400846288cb0aa44ee4463890e07740f284650d450d5e1ab84bd08c6))) (q (q (ReplayFast.packedGroup 6 0x39a46a5837f1c8948be4f88e6923a2352c5fa92d90e421dc472285450f793916722823f2021352e6a5823f1b5148ae05187bc9cd339a411f90369f073e0c11d9036a44b15e491351b186e600449124f8588820a825abcd971ff23f641bf8dd71e2a3fe47128b571fb1381670291b11f0a08e481c51b1847e46c2702ce051cd608ec71a52299b9e352c11e8d7a9bef3c1c79d823d1bed489e05a8256a44b0994048512b98b2079c89585ed054d488e454807d12e1487e2748f388b4f0e241ed8374845308a42d348f385ce0b64479521b869e13ec2f852158bd20a8a909c4e509d24012904c021004e355a903cdef2216387a8f8ce1d1f8608fc7ef51eb9d6647a674591dd847a376a849cf951e8608f470649f993f2424c71551db8226466407480e7019a023a8dfc0ed04fd46be0328092a35b08fc77551a181a22e4a2e4c2810545170e2e484c70b852cde59b877300164aa28c2c4f30a39027e1e5809f2309467e428834ea097178c97b4f2d8d7a1f425b8d327063e27d45614ae18e6a1bf251cd04b0f363cb216ecae105ba2dc451c452f8a5e174a570cae105b945de358924912410e3e1d6838ea2830b944bb50cf90ce095a2d3c0b10b4d20ce4198982a15705bc8b14f4193a228f451d815f13fd301e0ef8c06871f0c7c3ad872f115a26b41c78a709d9b05bc2424ec78d3a3f82569cad308b103c601391ac81db03b40784de192f6155a480c2651962155a306c6a10d26183220ccf411202109420c4d358d421a4c3034be3a1a634d485583af1c4114ae6f08ecd07720efc76343ab8a560eaa54dc6b50c0d28ae5f18a9b145514be2bd86a68a5714ac29750aba1a6387254dcbe31536108c86150998cfe47da828c6b51bfd232635a866e86a325144b088c9130a0d4449d4e679cce05fc7764cb1814a2002260c42709812a3616392b304fd2a2e1f183d925ca4e0c5f24989882a42aa3d8c0570f610b764a9898905ba2582515d077084a41ba41bc1f501fe126441b497b8cb2215c2a942e9951a28ac174897a92f325e454582e91451306e052865e8433036c10c4c0783ae06ba5fec379196107960fa81e4971f0b945c7418b8916062a4cdc1d922810d460fe83508a27009c4cd448f891e144a42cc6b110b12dae2118bfc96630bac60d4743884e301a317c62f16d517fe35790508ae315c4598403b807617fa236c74308d9003e194800e989f1aac2c148d5803e235210cc20f043124de0fa922e899f107c49b446b861211aa1fec4cf07f90d462b0835081af0c2406b416982d2313a3d4c2e52131123624687a8a0cf45dc4c14b37804e2cdc19f4ecba0ce41b42128ecaa0cb29145138495146d3d1e36087690685106620c8f4720c9282651389771412433c5424e5ba2da1212474c2af055623a23d2c7a51cb5466e49a82a913e511962328910a31f0aa44f349d993b2241c1548a1e9a3b0ec47f440f181e207c25b5c27d059d2d765ae83bb077a2daa5aecd1d077e2d728c5cd8f077e36728bbc49709362aaa811d02320720ec480851759556283c16e8a36a0b3172c255486590ca41628b7c3b11aa13d068c58f41233e240240fc0ef103d45968ae90d48bcf179c1a7516380de0e9a8aec08b0035454623984a890ab04b442a51498d2e19c28a2c54d1b6915ae087801a8a9b15342f0881c8ad315a42b58cb30a2144e6935840f18190d5e26984d90be20d5a89ac4fb1f51449e23b84a8a243138c519511d93fa0b7c4b0511b9b423f0c09d8eb6a233077c039884e8f9b058c3e6495185b20b944a85115881e3b8a887c6351a3543a67e48e2504723d52872c01525cd43761b7869f0bc6215c65950db8012044a86cca8114f212344bb50cf8d622722862c6a70ba542de2f584fe86c717ac1b150b1807604941ba404589e6011496850a589a60dd284fc2e7237942764ad816511c1012e018804aa127380411d8e1aa12336e46ec841b1b9125b623c83a68a9713a4210863d0a9525662988230921324244ac894d05c225b27a4ce991e923dd40808f88a11f00c40178f1c9c0f35cc11e8d409a773f7c70e823d1e9d0cbe193832e895f4bf42574b9d9a762e72701c22f1d0a1eb234fc973268a1a7a69dc3b9219d28b61bf8e4a940708fc11d8a031c0634ea511d017140f36bc1bf9042940708fc11d8e0693f735cc7af837f1ec927e64fc823f04723d6a4fccfcf047a3d324edcd4509ba08f45e449cd850230324e5cfcf1c360efc7e1495985b20b9c4ac48d391a627ec1708a2c92130b9417582df140523864708a2305c227e247ac6b70cd9238617382d9140d237e470890911be0aac47a49138caa14942aa41318bc604c247bcabd1532286468489b891c3272c15482af13b521fe489887f11c223da43fc9cd10fd422e0fd888ea10b487c180507d85120532690cd2120e1416e21e834ea0b314d426f505583b607a40a4423580da08d26e2cdc51ba20ebc6dc50518d522b12319c43907b10b5616a862f0c65159646c8565123540ee03383d89e0b0c3c1a783571e0940961518fe18d2a3f8272fce5f0f594076293887aa00f149c039466b9f4619aa7f2c8570aa121560458854858b14c41624fe18a6a17a274ec9b9055a2682606c635181906860d08e9c9fa70a045d382d4816f04c405b4e8580223a12162c2c504613eb62d691669cdb39a42fc8e6c9f53) (ReplayFast.packedGroup 6 0x2d5a1c1c3831c5123de01d8b6308be458226bc4d71fb91a9e79786a7047623dc6c64b638076117c500c2650afa0e5493848f786fe3f32375cdf31a761a9c11e900506fe3672353cf5906fe35c201dc5970075195e15182a10bd2079c2939118897f079c88c44b59206464c71744b1975e2bda1c1cd3f1c3a00841c18dee80d701ac0f8438389e60e0a215c4bf0d4e0a421c1ce2916ea38721b3c3670035069e7ed8fff1b3249ac78b403b834e10ac1c18263096a1bac01d83db09620a041448aa50b4f0a843d244b18ff60a2c2588fa3220d12c614083010f4a303415092fd02563f4a01dc25d0b22166437584b504c60e0c21581a709621e9462c8311034a06ac1ed848706ee0994140828b05e60a8c81282a10bda17a40f3803b109e169c2e283a311ee280404088a3055e2202258c4b10cae099410683db0f4a0c4462c834f0bda11642d34a019346151c76d896d0bf227366f58e651aa604ec79c496d9cee353c70a8b631bf6057472845a78712414c2d3801112da00d2375c4b504c60e0c21581a70b221bac455d24d11560ef41df9000915738ac1dd8e268dd715f41bb86eb1a7606ac9798c7f115606ac14582ff14022bea375c57d16ae0e141bb923f062e12c433389df0daa175408dd2f309c609942be8d3b10260c947158e011a7e387c6f78fe10a7a084401088cf17fa13c45fa87c70f7e47fc11087750b3a1bac36092070f42046c21644b584c60e0c0d3854b07b61c7425a48138102021c447454b98fe0f6c38e43838856098c2c88d7b0706172443f828118b20a842f6902502561164409438f935a042c53843839af610ac13183db034e15f412e838306ee05d4849438386ee15f41c1828b051249e4948823d0a36152a1c1c2651a7615f41bb838f096218dc14492132522482411e838289630c044e684b09af7098c21591f10b9221fc1408c59054217b40958d7aa3e30f6c131825d043a09941c7ca27150a1ac41c751dd85ae12cc145828919c9471e7e98300a12734ec140828b0512424c36a92792522144c8ee516f84ba267a2e4c5c910fd152e70e8e270a9638b28a0d291047a49e27f0ce29256a387a6a3cf63207208f471a442b9a8e098c21581a71fc2381282cce2f1f073d7c11e90169a8f10ac0d389f8895f4bec25782d28a5714ac09d8d4722de350a63cc28f18f2085a7b7ce371c5e37b680b83c1202531e6147905888570f6c0d3871d04c631e421548a19bda0b9c4504c7998fe12d67f0905288573dbc0d38263085621fc12e84b518b2321c2f6822f002235ea146ca27051a2a12215c1a707b616642c882631ede1c741bb857d16ae47c41c2926f04ba10ac31b8c79051e23d4298862b046131e69099291241208fc1c1c3831c5110ae2be837724de47c4469816508563e0c0db8c790cf20a3c0878411219629e27c1c57d061e2d5c7c1869509fe3c127c1c34f08b210cc8e34f6f87b61c740d38f8320a63dbc1318fe189fa1e927c1cf6f04c60994106887f04ba0c4462c8c870f5a08c409584d31af53dbe0d383db04c61c741bb857d18fe49bc8a08a2698f33f2c713823f2001314614880ed003513f662c8458896b21fc57782a3054e0a0c25a41a784ca098c27e85911726024403381a7050240943d241a784ca02440338095034e2e4c5e7828b18f20ddc2be92711a3a49e4948851b18a21b1c22c84351e0f106453c4ce58e3629e2628c26d18a2152c62f4197832e1c8c84244fd84c633942c884fc9af711642d344fd84ca02545c9809100ce4a3492c80111af611641c485a709fa1e9415182a7050633fa6bdc1a90f4a3f84151828508b21d6688a9023114e42f48358f3b0eb2373a453c23b1f063dbc6bd87591e0d228645382d911413c7e3dd88d50762409c78f87591b494a3692c887f1fc20a8c142828308b2445453c525998b21e9246ad00f1d6e368478d832b01ba2352672c37704ca15f4672809100ce11649384d1da51a49641dd8d1ca5531a5427f52a584763d3c1d88f50a4f33d647a792791dfd4a468028fdf1e3249e69048b5099cb098c1bb826518b2164404a8b9301220d8c0318067112e49e4930927300ce018c44b89d319ca08ec946cfdf20020ebc7f649d3835212a44e9862d25b949e6132809100ce2e4c2be926f11a649ce42888650b9e23d2938cff91b2e3c547ec8ffb1fce008427983b116e949be7e68d8d1f863c44935c02116a13fce5c98b0e87070d041c18b749c0f07dc4404d2fa45e34bc917813b1c0d2c4e5898ff2920738bc71c8df10eb23502479d2f311563872475c8f312060b844755269915634ea930d2f5072a272a92fc1e1007945867fc8d9706fe3f62286d1610a1949667ed83b51fa9023e363808ea49b3f7c7ed83c11c3922ae909920906861dac3e4850d09e622ac6f752498b5a102a3f6c2950fd9490e00984ab1f5a0cb2920c07310f6193225ac1d7096948fe59d8beb047a316a91bc6630aad22ae1df8f18911b22ac0438081111922ae4ba807d115548ce7158fdf200a3c645c28d9ca45f3a346ee823d1d8142c68588388a45711041ec51d18cce12ca491c545124539a634a85df10c939161b2803c845708ac12b4ac198b20dbc56084fd054d352e975908304ad2ebe272922a970b4b645c2872101022eba4f8c9f11c0a48bc8e88e691a963914124837f2456267c829522fa45e)) (q (ReplayFast.packedGroup 6 0x460c481430588e238c2138ce2f1be238e45d78d4083b70dcc7d4801102e506ce1b7837109a633d20d0c2330c0e0a3c14581b28237135c1c68446816f0f440f8407992e623d201dc03b0d7601e484b85e5060901e605b803b1a6a1a8440e85f304da01e408d85cd0c1a15a4145828f0b2e09940d0809509662d720d0c69b03b6078c13281b3035e12a459680912592019c68d886525ba10c4198411b861e0c34469828b034101e619288d7041e09942be8af318aa046c017802109e613941bf915314661f1c142828f18262e0c06d86c100aa01e40488b3a834309b446b8c751aee12c208dc8d715e6461462a40b78b2e02dc08d8263051600ec13286bb05020a2412e89730c0e4d1416b81a109b618dc2c482ff05ea3b24701823300761aec305854b0716121c01d82650d76181c2ef93450c1617cc2be83e506ee0e149478465102609c41e187910a561594154813b1daa279a1e1c7250f16091c1e1854712da2734261912d0f96378c76a8e0889b7099405b803b0d76046c131828b268a097414481a10502182c26d854b87b6292a26dc3e506ee14c416b84db05e611942a4852b075a1ab48de80811e6514ae4518a31135223f44ff80810a56087c5df44db88ca15244098e751cf237f44df8e1688b7384c6fc8e6f137e39ca08dc59700761aec05b82630516181c2ea8973268a099412e82890342116c2c482ff05ea3b2418b8e030466136c1f283cd0a961bac08d86d48a971bac52844db80761aec30385df268a09942be8377251e2bec4588a79010223ca22dc03b0516182c35d8a4b00761aec14586070bbe4d142be837708b631fc97988ab0a964a3c57d926888b700ec13286bb06ee0a2c9a282d70afa0e0c8a091dd05e6380c7648ce4834302540488011034102de2cb87af007602dc131863309b600ec35d845a89b700ec8a2853100761aec1bb86070bbe25cc9a2914508ca097441782650a920b9c17082eb20ca136c4ff896711fa020492b81651ce2267c2548e5b0a5520be2be85491b5e410c80b8f27208e38ec0108081224111962328a268f5f00ec05b91450f5e18cc5438c7f22de27e2319c2650ad21aec4b993450c651ebe01d86bb016e182c525803b04ca15a435d80b712e64d141318633118a1ebc2a589f88f5f0b9c5134633812a4b245c992570e820a44048819d105d14c68cd8a44816f165c05b44db85ce228a203ca4505b2286a165ca3d05c24bec4ff42338bc239a205bc03b04ca15a48a2826304ba0a1414780b70d76101c16586330bc6180422b87af04660a4c4ed84db140608e429842338c02124c35d826512b208cc2d790cd04191ebe4ad88e10b5e06da2f1c9f11efe178a319c6bb06ee178c2498601070a0cc43168f050952433448445e393e238148358f3b1b9e42f44cf9053175d14c64508d80899313245168e74899314c47248e431c82132470845318a3a13a470a8e591876398a16dcddf047e34da138cd511a7a34e46a18d4f1a9213a413842cb880e00ec1328569228a098c12e8285051e02dc165837703124b0c64a83e5079a124c22b8369196618b429884a91a5e43343fd85e3118d0b2e147803b0ad20b2c4838d2f05b6328c4eb42cb851e00ec2b4914507b60b2c16d8d4709260e1419887bb0c5a1ebc2548a5685b71aec4cf905305b6124c30085af12b10b2e14782cb09260e141988cb30a6234bc48845e380fa220226dcf05059a0db45d344c989c230ea203c03b04ca15a48a2826304ba0a1414780b70992136c0488b9300c60184033840711a623ac4b581a303e23a1442283e50c66178a4b5c96b0276341411d8dc492d74d0411d8d029143228402388ea89b735bc26d89088bc74bdc2f085e3236239a45f7909d1af9132601d82650ad24514131825d050a0a3c05b936f09920244031806100ce0b6c81181a3095225ac24944c9851e0a1401d82650ad20b2c24984c90122018c26d931519da2442165d037258640446d48baf1e4102de05b82ca92d707c43168e8508720cc2462c2650afa498447b40b78afa02dc4fc899f18fe23dc4628941981e08fc6f948c5870608fc94840b7807609942be88c509261324353890524c24b24048801100c6019c26d8d1d11c2068c42283db016d241635388f7252208ec93c48f79f9a3f0c6c6837f24dd23168b08a0084671aec11942cb84ca083401d86bb0afa4dbc5ab89f909261804119c9590a623c14165823323460cc400880151ad207c2353c6a7181d229e22b80b3825a02ca417ce850d8d1dee030903a816702cc98647599d8a3a9c6b18eb48e47462c69f403b8b2e00ea0bcd2a1143d00ee01d845f02f1172603e831b8636250446282ad12d505e60bc8f7f17de098c39188f7007627c43ac8ac1079a414c2e482811f091d666fa826510fa020443f4293992a280c72e41798e4623dc01d82650afa098c46f825d0526316422e890520a630b41f2899f078e0f349148df709e64b4439090e10ef61f1c0bc8a388e4700ec22f82630e4623dc01d826517de3dfc2c88759079a2e4c5b18c59105e40941418281222a229c9614b6391ee098c3d249d384ca0244031809517262f3c939889713a51d6656087a48e4723dc01d826504ba098c46f8c5908ba164439189050122019c417902505020a0c3ac482f850a4092391c0650e4620bc94248f78b2e00ec2be88f708be) (ReplayFast.packedGroup 6 0x36e4826832b04222bfc06e801f114a1b12286c50d083a009c5ba90b28a1b35947438baf1df1135e01d81330afa135c11d87cb0a8e143429e841d07623dea2a3cf691d1e3d146ba8f6d064e00c43c380dd0426007c362453d8a1a10740138b751f0114367488e971aaa211473d44d789ae3c7c2a3853d0a1a3c6c6d0900b1d6e403c7cc9253003e168c197450d87623ae420e902089af4c544488e8d243e3d82266c03b034e04440a6819b05fe226c092845503d2080454e8265168a0f6c894837703ce10340ba81330afa23145c984cd254a2412266ceb3162640143a38fde833700ec0d3811103350c1646a8a0707620a4e6d2837f204d066e01d81a703360ddc10087a68337165c0d3803b0222066c1828292871f311c53343058076069c8b8820122fe45ec08f905516b643bc36182f9051616642c88fad08321f2a149c03b034e45c4100819b22fe06c48bd82d705161c6c42680671a3a29e20cdc597034e00ec088803b034e4154100917f16b643bc1498b4522e21b0c2c8859903360974131925b05161e9c08f826507b63eb425482c510f60e2c182838f01021baa1c7c7cb05d30ba476a4305a62a0e3a162c2c50b950ba676c91911c99066e149803b034e080409982650afa0b042cc859105d206ac0cd8b5b20aa45c4877811f1f5a0c141458afa860b29e404088b085d300ec1498447034d0a4e01d81a7035245c44268067023e4154100819916b643bc361814d0b32164425487a71f5a0e1496e869509fe274a0d3c59705d20ddc0d3830505261154174837704ca0f942b681a7060a0a4c28686b70076133485b828b09ad133621b83690c66467a182c50d034e0994174837726de00ec26683e50ada097418289db0512267c5ad83d8860b18cc1bb8304852700ec149814c899b1334286c2e906ee069c35b803b04ca1644286920d0ce20a4c0a6885109fe0f941b484548a1b0ba41bb81a70076143462c91cf0d2a23d41478b27029914362c8825d05d20ddc0d386b726de00ec13283e518f22d6c28683d9179206244cf8a028a1b00ec0d386b704ca4dbc17482630a1a19ac63c905506ee16443c58629095519ae0a68df525860a3c336862b0e0a0204374463385124152286c2e904ca046c9b78df306ee12c61f283cd21a22192182cee513bd0ba62cb803b05d24634140850c85d309940d3850d060a488c13182e90d6e4dbc25882f5051618cc3fd866b206623b488383cd1b9918ce2438633143d14362cb81a7007614348c691cf0d2a0a1447a4271943a09c4172896e8a1b4dbc13283052446098c17481a7007604cc2be84b10aca0f2471d89031c7235046f88e2f0a8e00bc279833b0a191c163828956860b165c18247058f220aac17288888dd3254499a895c86af4bec8ad871d105d0c1613181a726de0f6c18283570d6e099417a828b0cd6441c31490d911250d5e182803b06ae069c182848705ae09741ed826305d2099417a889310261bac4d8889d03fe16cc06186b10dd228644c887050f8522764b389ff03f23c322e5c231133e08bc26c80151a35133683e803a860b069c35b803b060a483433882930d2e2144266814c860b121c0d386b70076098c174936f04ca159425585cb051e2274409852d1c7638bc1b883b106092276132889390ca2822448d3151ebd20be0b8938304f6443a2b2c62b11ea0a3c8bf8cbe85d34dbc01d813304ca15f4160881304ca4dbc2be803b02662194160ce291c3a34fc6f784e5004200bc279850c85270a3c41741a78b2e069a0c5c18b2675069e17481a726de00ec132826304ba1594149828922fe12cc44590850ff6276c16083cd25f90a4e44588130525222e4cf91aa8acb4dbc01d826505860b5c140918d10ca09943758a85135a159451342c3895e0b0c51344af90ca325222dc88b1c6e37b2174c263034e4dbc01d826504ba0ba4911895b095e222c140828b09661fec22d899f05820cca445ce2f096638da257c4b104e20d5e140918c85d3098c17483db04ba4dbc01d8265095e0c041408289231a0534259844f0ff616644cf835705820e92257c88b09661fec1c28891102612ba448c1df03c245fc074806f0c99222e0a6913f051e12bc0408087112636fc44844af89661fec4cf84af121238dc71742e987b60ba22f1c4b304e2234c5d990d91cde37e47238baf1a990ba612e826304ca0ba416b8a85115a26b451388650ac90ba6132803b26de069c131825d096616642c885e3089e0ba4432c8ad00fa25da174d36f04e20ba4469917d061e321c5d98357218a0e9486c9249134636dc72b8e6f1bf2391c422c0a317a50b06180863505811bae78188ba8707259c155894685ab0b0c52282eb12cd0b0e17382e513250b06144917f2109069e2be936f096622ac1c1825d04c609942cc8591034e0ddc08d8c0f07ca2d5c1ea86eb047e23dc18082c505820c3c16184fb05a9069e9b788ab0afa069c53c8c9b150d0e0e6f98382905f0a2410b47cb946e279c1558aa88f5f0aac49f4791913a0b7c44546338c66299a3c5c6b711ea0d3c21b8b268c671ac4155894313922702306c5bb13e515969008b048a9715242e342d586023c1416a899f1dca0f62295c0270042356226dc8510cd9135e42891068963275c50e82ab14a500f6426803c888f04445a2406980d223ea1e1cb4904ad0e360a2808e86e3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c2d782328dcf1b9c8ff47059afe4052375c34b0dd64a6c2ab885125d60a441c886f7061a2b7c35c9169012a0754119827706c11bde975908307d2489c13346eb8aa6149c2ab90830dd645a40ec85ae8dd70a4437585530a4e420c10683e90dee1c1407680b504cd1c1618982668def02bc2d746eb8aae4bac90285530a4e420c148839109fa09fc964858f0b5d1b7684185270b5d08ce1c483e907a60d7490d406b846601ac4ce46db8bf22c22138c68d04e11b161af84fe88d7027423546bb928a261c155896086770cec6db46b79b3e363c20d8d9486c30d841c446a7897e0a82350d0b1029d192e4a6896512be258c325896889234954248469fa4ae421a338cf41146d19ae1f6838119150fde27283f68c6705bc0d34491950e124455f45e3825206522d8c9950b1d00f601e801a899b264424c8ac6867316b4266419f833e4062182c305067116be61b83e88b1f07840ec81ae8afb007478d8f5f1f324034807802f0f6102be0578b2a8ad321b427645658d1e20622a3c0ed0e8114f6346885e8a1b1cf498144ed86d242da26bc40b22ce439466140b7922e02da0cfd02b1c7906560cf819503e1133e6af808f25a23a02266d17908e6416c22d44c9946a269c4fe8d09145d12d6039812886c30fa41b083d5079a236a258c17f1cdd12be0299296891324ec4b0898512ea25f4237898088b716b48b644419b56404c1bf903c87df42d41f741b98372334a1f7d061082e41da1f2d0c320de106c8564371991a410219dcdcb1b66105c6dd41b9867610840dc433b931241b2161c2c3264d0ce641990d886574bec2ac82cf059a16c4630415f91ca24b4477815f12550c1686c8489092e2632181c9930916263216dc27b16490b2e8338a78858b0c2c3d542c3a36a1612160cddd07663ae2159c527122d09c634a869d0d42179a119c527174506e620b905c83432d3c478419b87660efc8504197a27a36e41e08d4281ef1b74027408fa29e4674773841b1d9d00ee2cb803a80f30bb4181403b8076066c195845104ca1aec13181b91a6a181c2ef80f70512051c0a2811122da023c03c8197034108b669a83cd0d3d06860cd803b0656114c0d08265121212d440984af2445065e0cd81b901ee0a2403c826500760cac0a38145022234d4047828312e6098c22981a1059e097444582c3244609c207bc19b0d7606e43038d3504c615a401d832b08a611440d0813322fe2d6c07b8197045a0c0481982b304ca0c048198bcf0466276c8aa83d907c90ace35d86070bc234d434f8373079a490a119c2650d762f3c14085df0be615f4159825d24924a3c1628232845b065c140803b16b645fc0cd86bb0372181c2ef89731a6a09942b4832b08a611440d085f3026615f40ba82011dae44d411682b31a8a2f246ad82db0046139c26782c1020a1bd437b876f0fd61fd493b8fa68583357c8ce842710224122159ca5d05d23a046af802f003a013c36d86df0e961f3c15984c3052a453c8ce8e9e845b024481d83e4832f03dc01d819b0d7606e430385e11a6a098c13285690656114c22881a1266201e4148840f0e82004c08f837322e24b2c48483710312488a07bc25d007645fc0cd81b912e6098c16582f505e64214132819705021aec30385df1a6a15a41958451133e37fc116884d01ee3eb44fb924881ef03dc16042db97da4224827837d20ed0b2e01d917f03361aec0dc86070bc2177c4b9826304ca0cac228807905220b4c207827b17262d148c082c1a21e12b420c87fb058106e6131819b04ca15a401d832b08a611440d085d1051e0a2c1429055092606e412e895905b6484444d8b45107a21341f2805500ce0f1c2548461060a101c17382ca860b12a4230833906760c1419b8f1b1b42405c75b8f6b201a494c107802f003e003a19dd315112232ec7b2433994d2297452885491d82332c81842dba6de099448484b308b612bc52841b9833609942b4803b06560a3c82a849322fe0a1414585d10c02098c35d845308a206842f982b503723c141668cad09da2e4c5a284ad04ba267c44590d90672488c86c84ad058212bc11f8d2105b50ce62f184c91a990b064ba8a77111a28946318a7a8343165c0d041a78c5a12120d0c1a7051200ec0cd832b034e114465b86bb20aa06848b8811f0b223eb4145860715f6110408d8a5c834300ec0cd8cb703420994160811b096237ca160c03b033632dc0d0813304ca15f491182c086572f2c0a641a78afa06840d3803b033632dc1318339051e01e4088832a867315f40d081a70076066c65b8263168a36d4195c94112b5069e4e588f6834306840cd803b04ca0a3c69a860b028e051444d808e8343066c35d803b04ca45fc9b7820122e221345c98067034e06b40d041a7a6de00ec8bd88c504ca45c442680671726098c0cd814d08a61aec2b48db5046616bc35388e08337066c35b81a70076099417f889b205204448bd8b4503d2047c19586630ca60a445c9932f0b1e1d02195c03b034e04440a6819b05fe226c092845506ee07a40f38201153a10345a282650242047c8148adf0d6e0f6c4949129070a13347f98565172621d43a0927300aa13b42be84d70f760cac192850d0f960ce419d83ef1f6e372477490b32102084c06d88a50d8a2bfa1f7c41d1d323b7c750852107dd143628687ca8657418c7ba90751da2) (ReplayFast.packedGroup 6 0x8f47b040ed80520a3c014820704ca05243d38121024a18042e683e310da21d4473887b074201be27f84de8053096c130826500520e14227806f0722155c076816f028a45b40b686530956154c293848482db032c130825b005201bc07682650722155c0b7844f22da18dc229838507ba0e1c2868173060a15741c8855722da14340b983050a7a043429b82831af2473c920815302da255c37481a1058e3984043864a82db0c141b8816c82e718a4661416f840e465c361917f0522047c8ac827e81db09942ab8391089e114c1ee91010caa135c14480ec82db0c1455482b314f2122426489f5187d03b61038265232e1b0c3d5406f8052113c229838507ba0e1c1bb806f02de051413080cb040e23fc43a80ed0bda12ac05284db0d26200a076c207026602e410b80ed02e62424187816c82e741644628841139e36ac2108db082df0ddc1308291081e45fc10386c302de492c8ac81330a5a23b4039416f842e1064076c2cb02de332471b8a7880df0a24065826104b600a42278453070a0f741c38377232e048443d806f0602471c259913925f901be1409055040e1b0c16b813301720bd403785c500e600067408afb1abe023c00086d70dbe43843e784cf0db60a54610407385661f2c69d92131c463ce46ed406fa0aa081c361806f1dae166c10386c3026602e403980ed0e3628ac8c485f902e6125c1c14173a62a3d246c18f0918da3dda076c13301722aa453c82b31156065c46188a11db501ce039871b145603b40b78173077e15146a68bfd1c9d05ce74d8ef482df391c7b8823d20e103b698a86f71d2a3e1c3fb8f7080e70acc6a688c31142391a037c41914f21f2c455402980de11440768073028a0984065820704ca14444b98d3503e200241a48283051200a447f817302de232498482930e960ccc1b88a5c805325cc1678d3504b609841038265243a207435a88450bc2279486e822d06e6076c28a83c7005211841b68a5d079229440cf8971010e188a1b6c52d2636325415989fb0422015c98a8085066e3e6480680e5001d0ace53c8087130505ce159925c80df03b4039931105120a0c1038349028a0984065817311fe21d4149806f11c2326463a8c35190217e4533406f84ca01bc92e429389ba06220b9c0ed00e64c4408682890506081c22a814504c2032c132843102e6078c349869b052619bc90e42938956154c1f1839d065905ce22a8437086207c40b986bf1fc905ce62c83490c6e20048ca817310ea01bc1498a5d07920dc41c790cb1f850a4e2968441192a4c6c1498da51b622bd46d04293a6360db41bf829315ea41121b6d019082e15f20b9c01106da308c0b9885108f905b610381f1100605b403784ad06631fec37440ed81da01cc130897306920a0c14482cf1b6a24242f6826511a503b6039826101960a241a480ed08aa31644fc89db071d03b6103845518b20a0c1a4814513f203b464c8847059a1a4c34d866d121232046bb8c75137e305a076c45508620d2419880ed121218bc04b816d09be0db443a4331a32a14b407642c785ca0b643d741a1a23a0b9435d40ed8f960e3c5118c95263608f47c1841b1ecd01ce065820704ca05248bf90550f4e048403988db0a220cc443a90071a4501ce10387a722fe1b0c130826500e60a440d0834912e636d416984b308320b74469407384c2032c103814902421e9c8bf897310ea471c039881d0b1227941d184aa80db01b407682c71d5523b6174922f1d86109c7c144dd89ba08e46a2444b8ff629e2138c271089523164628e372156314a473c9c710f5238e42088e320ee139c83a48e389c2138c83c48e1879245ac4ad48db84ca4a6c5f348d59ffe19047e648d39ede29440a88a228f5741543d5887b05ea47e223cc47922c5066e0cd83b920ad08be1178231119f004485248c7939e2bda462cb9d172d230e6a28e491bce39dc0808e148d9b13ac366404b8312012a450c8cf17e1012e71c9043202a36b480d83bf0095217e1c8885e913b3ffc75881811c51014e28480529137154c975901c91270604252457583e203b42ba47aba25e4a8c3d5488b8aae054416a903e875b0eb444581fb114522460fa8e06890b121492f8ecc91170eb447e42c583f60b1226dc66d2552136a444c0950346239a26bc4d70a19217e94d85f112f5213617391f6908b0e448b348338af20fa2417c07d1331206633482328bdb044425945778bda15da248c8e311f10fbe25c84bb15250c0e248830287cb0fbc1f242c185823ada301d29f0a9e180c30088568c1f183c967478b8f16278a2bac06d151913b62ba84ec84571ab499c40ad815a08aa409c2f117bd204624387fa88db009c23647b199b2225a3d5d29d25121afc74943038606260a3cac2391ead15767f88fe920063f6c57a8e268ab7156c2ae87be8b871f542e147919e56495a3c5c2af11851bde2fc86f68e974a241678908896b077c0f384b48e8f0b644a9474186c206140c18dda85b709f416d473d9c5a3f4411c8f5c8e3b26d45088ab116322ab237bd0731ba62ebc79f46eb82c606d236ec795054d0d867528fcb0302386a073c0e7089508ce11986dd029a044404a834b021a44fc97583608dbb08cc1f486eb021a02bc36e46eb96b61b7636e85528467155c94d86eb0dee1ae41a5830d072245a40eb81d90506154c84188510542)) (q (ReplayFast.packedGroup 6 0xd2c2ba8289051e182c01d83e08aeb15d4048457d82560a822bdca19055a27122bac28900c2019c26785750fa21a3c25745758aea133c13345758122265403285750d2e095a2bac065132a095c0328011033a0af40c9899503e20444141828f0d3a1a3c2b7925105461f3421a85b708f9030e06191ed028115960d489c2857b133c95e426b8c3a09ac15e455d884614be01381091b8e0d12287c4610ab11436088814d08a6000426783ec8a171ae4105419f833e3c42105c20b0641141e2b08543039d140e26f8867015913b60d48105820a476a0c8c66303224a5495385232526124c2928624844f00541138b0e89bb437c2e1876e897f12fc76382a689b7109c55144d78862459a082c14702090e362f28a9a820b00041c640f79f7e3e5c6c581051f8203dc70c81f31e1e472c26b40f781a2133c04a84db05220be41338ea31f2e2e4c6c5801f02763c3c0178249244a3efc96c83e70e420ddc07b44db820a3f041448fa104762e4c7a544cf869600ea082c4d71b16041470c84cf0522136c1ca8fb509ba3c3c7cb91cb1f7d13761d78b551f75136e08280d11c31133e6c584cf09af0d2c7d844cf8cea3e5c09d81051c32133c7dd84db0aae09941ca84d689b719d47cb813b020a38642678fbb05fe46dc26bcfb509ae0dfc7df44d7875e108c00f8b3716d5133e5e786692439041625e8f4b04723e8433a859706963ec408291011f7504166c58f97027606041de8423020a1bd43b780df1f7d12f62cb92ea818303043cf44af8b5e0fb2244c68d20fd121625c84b714f911f6867826688971ed41a244498a120e0a220c85521a90db634e86a50aca25ec1b6441395be099a206c1e724550f96563923913210f8e513808712cd0f8611983ec809707840b2804a8793034413392c9161d0e8e00083ec82631a44098438f83fa17641578b9887070abc2574375944e07f44884371800209943f8433b867642e21b6c68f22910cee19d8d2920d50cee1de83bb1cd50cce1b48448866313b431642dd9e4e2e1480b42cf809a457c96342cd8d1a2fea165d0d522ae1eb2163c00123b10a4e1498de51ccd0a4e75d8e35030240d211aca1f05ca25c2103c365040d08c6043893c845b301c3d68c070979086e53889211359081e09488fe83d3007c89041e3886a3b5a0edc32700621b620dccb7f25a10686209837482e713cc10d4073978a143a004c239047e3022000c073001200040f491708003034400481110001053e4358194800305340048b4505160004132800922fe3e941f18207029204845ad814f08a214444b9817305fe12a496f839f10e905ce2e28ed707b213545f3414f8002081c3d3411f8d1e1a5c33640018012044427b800902220002039c111001100061ee8207129e0ddc0a68387001203445a2826522fe3e9488082070292047c12d8261019605d409980b924b60bfc140828b0d7e01cc0008a790d9e1c740b9816f10821a8c75985f91df9012e11a82568013012c004803280970344004814d040e053c891913f1336099412d826100960d2c0d08fa911ce0a0c144828f09a6135497582311dae30540ed84b3258606e466441db8c1623846df8a5f14a6248c53541a180960024130820704b605340a79123227e266c285826510ea0a0c144828f07c6226c0ed84d9185208c443d839f060a12ac20681a083b70f8c76b886d15160f64166839f060a12ac0d0c1b9042e0b7481a404b80120984103825b029a448c4cd826506ee0f741a586a107120a0c144828f09a6135494d8ed7034230549c184b3060606e4664804a834308bc702419f805e36320cbc059269505ce7de8ef9218e040483a400981a200220b6c64f0cb2486a059c65b0ca2210a025cfcb1f3a3c8c82089bf207900a67e38fd108363f0a004c0290196081c132826104b6267c975800908a232dc99883e300960a3c8bf9055106a0cb41458305095636d4445404b88a20d2c4cf8d350a2225cc1ec804b028a32643d68e5f0aea05c415a8cdb167e103418284ab0a2a1fec4698a5114f225e41f2833b0a06141c1bf8fab2262417a025c451133e05248bf8be7226a135435a8ed709661fec78340098052096c4cf82610196081c13280b306ee0f741c2844f00120a3c8bf9055106a0cb418284ab02da267c1a587fb051e45fc09980b905160a1497c86e90f76012c1f08ebd205a138479c400984ca081c065802904c2096c059844f070a0f741bb834b133e04cc05c817309661afc3fd8a79032e051414488ff00120c3c13686e91082231a0cbc14920aa106408f807282e7096c01480cb040e05cc0a288ff00121a4c34d82890cd905ce1a5802904b6267c065917f02e60a042078ce9042d05ce82a917f133e081c09980b9032e25642e5840d02e5065e31582070292047c82a917f0266099405c82d102e6103403986610cf105ce19680010956112a059c34b133e0f8c3d38455051e02cc00481e30d261a94187869b07b210c4144832d0cda12ac19888d282df3ebc83c90751e6226fc7ef4009828a002464c8c310f5903b62fc87ec80e73b5c2bd8fac805300a414780ed089e114c014820704ca1b0c82a807310be4a7a039c0ed089e00a4065820720aa20d4229838507ba0e1c1bb825b04c20994145807302db1afc2974073a2fe081c36182610266456429687bb20b201cc9179183083a) (ReplayFast.packedGroup 6 0x1a860048c5088570024215469b8012486a1d5c00907551a5e0048ed68d2700244804675801232c232fc0091bc118ee004881e8c73002432f460f8012306a302c009218917160048fa88b6b002464c45af801232421acc00906b116b60048dc08b57002430740cd8012033201ac009006913ee00484fa8b2b00242ca447f801211fa249c009092515fe00488568adf0024400456780121eb22aec0090b89145e00485ac8a27002487744f9801213e21a7c009069d07c600481f08923059465f436988460da2189c1fb23dd0ae60fe82b88623173c26f430f81b615720d9c3cd03650b0618782c106223ada187c2c106923ada160cd5906263afc1608ec1092237741df830e89230b0476084911d7e39fc0518ea489232f4c0f68eb886d310841e4431386fe3afa188c3871d750b066ac82c104be3772160cebf06963adc03a862f05820c3e75291cb1cfd07d60fa8f89047239e205fc1f7031e1c1c38486fb0dda02fc09f430d8ade20ca15ec0090cc6180a019c5f9079100260198349001109b65578a5a80931e2c248891c806700241c38032801301240048b1481c713949274009809200241368af305122b6c46b828b05022c84575842701c50126004826d11ae0084017803b24fa02e4187804906fe01cc02686d70dbe43843b992d105020c32024d27d0172235c62a82bd05122ea402483110dbe30ac3b9828521be34aa188c4c1051634aa187c009007649f413685ab061e03445b2430f8172235c017802106fe01cc02686d70dbe43843b992d1061b235c1458289061a16bc62f430d89b617e45c142bd80ea307c1de91011a2d06e62cb83ec8013002494581b915ee2b9c11c92988373002494581b917d630d411c82bd167506e61368009251600ec93e80b9000206e4188830d0f4906e646b85f31a6a0a3c142807303723152039c02f00421394279837f00e506e646b830f062231d46028ba9185604ec14a82b711b9002628b803b24fa02e413688d7001216ac1898b1b06d20084017837f03710c4e27288d7061e0c4c2c88ad515ee4a1411d8ae68013139446b8009047e164457b4009861e0c4c63d851300122f9460c45179a4a31d401d927d01a208fc5b2451391ae2c6c8e58c5a86d3235c61e8c2e8167438c1c280b3034f115422b803b074502ce1c2875707a617b4218843706d202cc289845f0a2e124c32881a70951145e34d90bf25bd144e1c290e3000216d2059c0b325c113be2188a2088d7109c2758cee84970c94018837b1e8d07d611d823f1c1500ae273859f003e18fc26d87f70c7618e43b4802b0ed5028663785ed18cd016e23892e48057144c08081f50e762de40ac8b690b3e036c1098427004e0c9405082bf0a361efc015867509de20e2015c02b00b61b02050c5db0612045c06d8213004e0c943a887550e9e1d143f981d30f8a181464f80a109de15fc28b824b0acd0fde06f87730dbe1da4870837f09e600bc96c92d107ee49b4235804c8d230dfc5a8464b884e192a258c4b10306060471c44b1896240f233ac7130ff2327a32acecb1aba108c85d464b89d6036c2cf8c688c7f1b34323462f8a4e4ba2167c37d00620b3a316ccf9019a2222312c4e50b3e190421085e48c474b949c19154826b0c9c09a45eb8ee2151406f45e58b8e46943f74591805e00841bf8a330a8a2eda116c58f0459132e48f85430d56450a1adc08b0326213c06642518ac209420cdc35b09962032078c0f107620ed40cd834b20dd066e1a5819a83c70344033419b81e20ec41dc8e49188a40540cd8b9304763dca0cdc3b10772034472440f18a6e03c472c834b033503c607885e520ae0eec84d81e300022e4c2c88f7c8b6b00ec1f64591835a08ec81341e38bd603c20d4c59107d903c60688095212a179482b83bb213603440d48edd09d216d485180f1083a42342d481a319aa078a078ccd52136370c0ba86250c46333c21a8439211a41ec06e837b01e1189622b83771fd604ec351462383ce426c66a88888b6b179482b83bb213606b4813817503523b7401384e9084e18fc4868743211a3ecc07a85b50822338c55541a999aa06a48ed861d835217ae00080948bcb0d1c84a41e38122222403081e28a97139c2ce841f080a1e5c3f2854a89db0af427643a388a60e8a2b9c4e525fd118e15e846284bf0d2c12f440d8d3a1032199c5eb066502b62b980ac8b970994975446d884e11b22c4c9590b95025e13292eb012e46542a841a1886206821b0c74106c2389c0bf8eae8a0f48dc40c40ef8d56141a067cbb908e213643798411019e03ba1e4c5891da60f2477e85e5077e0ec46f581ed1dc117b61c285e7879a1d5a2f2ce890b123b4c1e48efd1ace3bec2e1c02f004213a406f837f09e61da45a88bb707be1474870858103f61d4c96845b786f6310c5c387bc879316241e4825f1bd50f2677d85b70b123b4c6b380df07923a222dbc5891da616dc1d985530a4e3b822dbc589007516be14a80f68793028c75a425f8a52270c12f803b21062b7c1e44589868e3bc22bac56d09f115a667e92dd07b21a549bc43318662179a21fc5a903c5019e04a828305120a3c15e8193033a04442ba85890b5e35f41a5803b04ce1f44412868b0d1e024403080670d8e3a1429a85b7087e0b3426f83630ad20f9a2dbc38907b20f9a2d7c25d106626545c982568b13))) (q (q (ReplayFast.packedGroup 6 0x17141a484b9190a10c453f45c5878218f425b8349171a171425187b30eea116e22d8afc8b8b061426ac28918c9116e25d92d519390d5619c80a106aa0d246504355814234343a184eb067202841aa8cc108b633dc21884d919ba1ef43e68421176245b468f930909aa115c23a81470b89136621883cd07dd116e050835519821d0c275841b0f7a17b466e43558142349c012874309d60ce405084b706f21eb441f914b0842337467b8d1f08e2298a19cc0a10e8612e41aa845b070e0e1464288e3193a0ce457e445b8142343468383550e86139c25c8c93070232d45868bdb18990d561aa845a880b1eac3a04355880a0d541bb874309d6028425c84d919822c745ed8c5c89b313ac41f8025077e1d043b4876f0eea1edc1a98cab093a4d8465c449d896e11c4540445b880a00941bb80a1197a349c58b8741220a1c72202c35506ee1d0c275883f070a10140508743097612dc9b68d0d199a11c41df83cd14dd10163a184eb107e009405084bb096e191c3b78d0d199a1edc1df935d079a34042388a6e86ab0ddc3a180252296028467b87410ed21dd41aa8caf070a339a1aac37706a633c2050c7430f1602841aa840508b613ac25c8b3d16b20e145b38b4b17b62b5a22dc0a108b6149c2a98473897609941ed8a71010222ba22dc5970e860d5420284eb01420ddc41f85570c6e1f14668866918ce4bac11c8bf886ab02841c380a1093a0e041bb8cb5097612e422d835306aa00c458b445b8ef21e0c9b384bd1801101664980a10e8612e41c28c9d190a2bf4271833997b630e2050c597014103d628b845b22f210cc239834e81430d2432583390e8610143c58b4701422e343498c97076e4d5c3c287810f3a1ddc07a8c8f082e4d7a07ac0f5190a13641a98c9c89b303d4642836f95fa0df464e40f5a4f610c407a84d509b20dbc1e9835908a9192e19c84050e8613ac32587bd107e106c210873f0ea233ac2cb83911a3249ec1bc8cb88e7f0ce42cb869387da000496d86928c971e2c3a183390c96106c5a984eb09722d9c56b837f14c210c45a58bdb1679192e52e8b6706fe2b5a19cc40506921e2c3a18339192613ac9b687bd16b10ce63a1878b0692101419c8c93196a2d64275883f06f62c3219cc34919261d0c3c580a1080a0ce45ac44d78b2619742ab433989d61ef420d8ce71742165c2ab90830cba0ce2202c3490c5e1e2c3a18b4d191210146558ccd004a335c24f837f1605127e25c914b26ca2982202c62f0e861e2c5a68349191202845ca840519a21ebc6338cd706f2294404082391152172c5fc449d8c5e3332202c1070ed21dd42028cab0e3a2c0a202c7c50842041c3b4879726be331c31b8ccd01eb4a5493d40a1869218bc3c58743096e1f3c07a8023080a322421387ad195602846688107077a127a050d103014208e425e8bf8880b1d0c3c5862f069203d43e784e30f9a12742128c9722061d0c3c5862f06921f3c27180f50f9a3194202823917e512763e784e301ea1f3424e878526ce12f45f9449d81ea1f3c25e84e30f9a1edc24e8c9722062fcc11c8c64893b12dc1db935481eb1f3c5a38b4d01ea1e149b38b33080b172c0dc40f58b2e12dc3ce840516a61edc39f86f50faa109c01387ad1696155c1c88637093a2d7c8808b430c962cd45ac80f509ad1f3e5b387ed0f9e335a24fc49f0edd1fb62138c9c8f9f327427587bc893f060424f47cd884e1ef23e2c4b7020e0ef421091a68f7b0ecc9ab877f125d1eee1bf8b108f6b0e1421881b28f5f19a45ca81ab09651eb61bc86470f5744141a9478b81a21e2a24ec4b7075e12723c5c597072a01d429b89c30edb155c34384b70386074433d8ce31576443445b47518842109c5d2474786f20d4a3a1c7471a661d0c3a88b730ea7165c09247518ea233843a3862f1a651d463a1875116460ecc9ab90f30ed2037c69647438e8e34cc2cb825f0c5e2dcc3a983dd0aae1db467188650e8e34cc3178ce104be2dcc1d987428edb1a1c25b81c303a219ec54088b7105a2aea3a9c7471a66097c5b9862f0b2e12ec25b8a9514e2155c0438ce312fd1d1e3a38753070a344a3a9c7470eda33844878ca703da2dcc1df83cd0ea612ec526476d8ea61e2c65384e9107e0ec438d8b730f061db41d480d100ce0f223c5c90f0e8d1d4e696837716460dfc3a84747998a1d1c1bb8d2d06f21d461a48ca68e9700943a04747964612ec25c803106aa1de43c1874716e61d0c38d81ed19c11d1e25d84b900620d543ba8769003a1d043a1c34b194d1d062748d308e3b12ec25c803106f60d5238dc3b126b1144e023831323da04fa1eac5570cbe2a6a092c0d107d902de0b38201024a144c05b83d50ad11c4e100917f03611bde0ff931c8de71bcc834855f15211bce0fe89248ddb096c4d946db85ca1d1a00bc01706b11b4e8c789248b93172443e435ba066207209bc13702761b4a004c00906b518b6004862c819f002406746d9801246fa21fc009087d0cc600483308d9f00245364575801215d2366c00921b50416004810480d30024034419180120642220c00908810b2e00482ca845b0024116414f8012053a036c00900d905b6004816c8d8f002444446bb8012380a301c0090c0501ae004806a8bc700242f1445b8012116a19cc0090671065600481948a8f00242a340b7801202da352c0092491) (ReplayFast.packedGroup 6 0x325c1388a59079a32241db8a5084e30eac552805b097612dc5318a590902059c65281b103b2120c43684d306660f64138845f08f6124a1cdc487036e0b5c05b8687096e12e45598a7f07de059c1e083db07ba06c455a88b5040a4c9451d435386a6028458b40e58b4603941cd43ab851e016a05bc05b016e0a3c59440b7816e2d9a0cdc4b70846009c27483bb23c102de5ac80b716be066c5a58347168e108c0d6419b96b202dc5af83850336108c1d5419b95ae2d641c280b716be066c1d5c349168d066e1bf84bb149e29541d783cd169902de0cd80b7168d066e0cd841d16a62d645b3805b0b5202cc5a5837906a61de43c181cd16da1c6c5a6860908e24a3c00a84a90866196c1d541cd8b52198c301929322a21634249419b83362b5a0d6c379034f1eac2d0419b83362d2c5ac81a58166016a0cdc0b7168e1c743ba87690b422d9a05bc34716b1016e1a5805a814312ec25c934e80b702dc3a1805b039a02840cd8b47192e10940338b8c833702840e6805b016e1d0c210875100ce2d7a050c417039a016c0cd8021035a019c02d819b082e00843a18451093e0f448798797093a4d7c0d680a10e8612ec25b81a5034e343467b87b5086233741d793670726121460585150cf2242a0d2c0a11a3e340467581a50f6a334224fc05b0336105c3b487ef1a32105c0cd802101421d0c0d38d26893b02843a18cb9034e3302228c0a10e862e940d38bb08337073402d80b701421d0c25b8b471942325c31e819b0f6611420cdc0b7168e1d0c0508ca100b6325c31e81cd096e066c228d2cd0941066e05b8b47039a1ee43f580670e861dd40508ca100b6325c2288c89082e12ec5c6819b190a0f34548419b897612e4018819a882f105c57e4451876a4d4220bc05b0e86105c2108b10882f016c58880a10e86105c0138450882f105c0e6806715b911460d38b1c8897019c5d541cd839a034420bc0b715ad073602d80b7082e02dc3a1844b039a10840688b5e839b07340108743034a069c66885ed19720dec38e91050c8d069e27581a6839b00843a1936d0399112e05b80a101a22db220bc0d1168d0f461bd871d220a136a0e6c0d1035b1d0c27580b701422db45af81a78776112c9ae405b8142069c650805b039a06b463280d104760ce65c98bf2839b270c02d41a780b60ce4276833900b6105c22885ed034e2b741bd8b90834f0d540508743096e109c0d383d106f62c740e68b0687a317b40508743096e33040e683d088a3016c19c8355082e1d0c25b8451093a2c0c5ca837b084e32ac24f81cd198d127e25c8431153d12761aa84b907621c6c0d2935b14fe1e04213877715ba2e6c38e937288a3105c0508b1d06fe349a20bc0a10e8612e41aa914b082e0f441c285ed14a2298424f8431076233da20bc74306aa452c20b8451019e2e6a228c42709b6069c24e8768882f1d0c1aa84eb014211442138416893b1dd422dc71d160d114656e8bb1172a1c741d88002882f02843a187ad14f203c469343d181421d0c5c88caf1982109c0d381a519550ce602d8743161a00841e88ba10672105c8a584db19ce1da4238877522521c741e68cb487a32c3401083d1082f0dfc68343d18e86452c673861d24310d56010802715b90ce605087431a1a2e846668027084e069202dc0b7168e016c59480b701422db40138743084e06945a684b7034e2d4c0e6c54b26b5069638d877f18e1016e05b805b16a602dc0d28289168506963a1841b26be1e5c3f280b701422db427390f880b702dc144805b034a2d3202dc0b7168612dc238805b0dfe2ccc1958b35056e28520d2c0b701422db41d8871b0f021ddc53c80b70e86106c5a98b59039a10c45a580eb165d02de05b81a506aa0efc53c41a58b8a069405b8743067232241e88c8f26be1e643bb8757079a116c64243d1816e0d541e88c97078229e21e8c1a5191202dc0d3c4b708e22a820d2c0b706aa0ee453c40b7816e0d5419c87430c96109c5d0823f051231ba05bc74306aa0ce42e281a70eae02dc0d28c8f083e2e3411f84d483e708fc63241a5896e105c31884710dfe016c1e884a9095607cc87d8bf30aba28540d282b718c9105e25d81cd093a10c46448c85230e1e041ebc77708b502de19c81a70e860d542738025077e4d6c21381cd07ae105c24e80b7172a2e4441f837b15b9105e1df8caf14a20dec58343d788622e6c11f828918d5073625c8a7e81d712ec25c8884816f1d0c2138355077e0ce405b81a701d61d5c25b81cd015e16d423a8a80839b1d5c22b8431093a028433981cd07b215b4543811f014a1a620e6c45f038607340e880cb07ae03d435a8a69126a144c45e41a78b8a105c3a1835509ce325c01283bf26b633ac58883bf034e009441f834119a21da426c87750e3a32e205bc5c5082e0d5419c80b7192e0efc5888a51034f0dfc68c40b786aa18dc19c84b90eae12a40d38471079e11dc1ce80b70a9229fa05bc637096612a43ab80b709f205420d3c63709664b8425483390eae1d0c2dd85c506aa12e40d3863114fe2a142b4845122a210d42ba86cf07d918c61dc83bf1911069e19c85c50c6210c40d3463186721d5c31b84b309524b7c34586310d2602dc525469392e611522e2c3390691105e3a183390842105c21286930b8a0d1c64746938842192e1a48c928b8b0d541e087430672)) (q (ReplayFast.packedGroup 6 0x60c35140b78c86066a059c335001e000c5868b0100760e1409240a18a4e175c1ca407f80062f344878bc68083341c1a38c9c800b2f4c3bf871a80070eac001834b069a2fbc1a9877d0dbe2c346838ba115fe3132001c00306960dbc00183790811000e002834b0082323c03f8cc7014213a41d8800308b5028600780d100ea33dc4e185970ed901fe0f6800e80830d2c007804115fa02843bc878301a201fc0079367067101fe0f68c88808301041a98b170efa1b7c62b80310042003c02687870172112a020c7470eea1f1c3be86df0082016c34381c303a219ec147835500fe00c4059407f8e8e1de43c1805b001e2b740d684231622033c0e68b030e362c72020c05b008213943a387750ed20d0414783548083016c1a987790eea1e0c3b48041051e2eaa028c05b051e2ec2020c4bb096e009c1d4833f098a108c1c9800f19ae033c68c4005869600140208c1d050a016a020c00501ca0f5c3cc4005801e001420e841500822e842b28d008083001420a841d0082014407240418d0e070c0e8867b008200841bd871d00621df43ba86df0ed21f1c03f80df016715cc416804c80ff003c5d584ed00b60a1c6134041801e2b742768b10800b00143b487750081001602d84b7097201449a980e508020ffc00284c706860dec56e828715d901463cc8777008303ac38e8ae2801f12dc03f800f0082298c1e084b700fe2a82020c4b7008201fc4c684bb152a02dc1ee8051150101fe02080b70976052c538807f07ba219203fc05b008201fc0b380b301f60eac05b84b30cce2e840bf8c6e82cf059c0a5807f008212cc0c280a50351061625d8a7100820f4405b41678296294425d8a71097229fc03f8041016e016c343867b08e211dc1e783cd19f627740b38a85030a2a0c1f68509263e00043ed89110fe6327a0c2c26510c9059e2498442829702dc04380fb8082003c25d897712fe03ec44783dd02cd03ee05b800f008225dc1df84bb12fe12e44c5807f07560cd402d80b901f60fb41d78377246e0d742388bb119824df40d38d2681f7003c02084bb12fe0f6c0b3407f8082003c05b80fb04ca01fc1ed81b1029625dc0c28970836302dc020826500fe0f6c00788ad115206161de87bb1a31052e03e80b680ff12ec4bf8a7100fe22ba07dc4bb029629c40a58a79016e010443283dd000224444bb80fb0756016c2dc8681039219ec49b80ff150e42fc5d0414b876e445c0a5416792e20cdc4c140fb875602dc0bf8185174901061be83ab00b616e434284b70386074433d84b9008206dc55282d701f6052c5408a7f02ce329436781b1122222b41028a27063a1d8c377831314a2205c542828d178503ee1d58041036e016c25b86650aaa244c29391c9076e2a02020c37d00b603ec33183ef00b603ec33184a900b603ec1be800f03e648dc2c9847f0ada0adc198852500810ade33185930ada412c30240fb86fa02dc007805b056e0e6c0f9841714f2294420280fb084a02cc11f828b18dd10960078cbd06fe2c0207dc37d056e0e6c00781f3082e29e4528840501f610261bd8b16880b0eac007833500b62ec49be84091a1a13bc2028cc0882f0eac0078335016e0ecc1df8cdd17620f342388cc126fa2974202c3791a4d0e6e00784b71502298c19b8aa0856f0df41d5800f066a02dc02d84b709720f6c1cd8ab315020efc1d78bb1079e4b9460584a9240a194432d8667154228541a78c7d26fa10cc15b8c2487370df41ed8377090e003c05b805b0b721a1c34084a707360ebc5418a870a86337462784e5107d0e6e253837d07b60ddc24383cd08e205441d5800f066a016c2dc86870d0219ec5d88cc126fa069c553858315550df61d5800f066a02dc25d84b7152a10145388757077e0e6c23884a715220df49be8bb086fb0df405b439b8eae12ec25b8a9502ce0eac05b8fa50735101625d800f016e016c538875707660efc1db8cdd08e60af466643ef87b6155a1e8c0ab10c90f0619b8a80876f003c05b83b3077a33421d7c00f016e016c1d983bf077a337491b8cd083e712e40f98a6086fb149c239854e83e712e453f8337153d052e00780b7077e0ef468f40fb816e003c01283790809014603f88b6801f003c0a58050801f327405b800f194207cc145805a801f324c0078c9700a20ddc05b805b15fa0df464285e719120edc9ab87850b2e1edc301805b096e18dc33284a3030a3192007c05b001e32843318557001e165c65040418cc6124c2e9400f8076014400783770ead003e02880b700b612ec25b83af017200041e08c890c6201648c3851910b624443c486e515fa00740208089001e03ec1478b8c878300041bb805b079e324c22f84930ca2449a1d7c05106670ddc1f642718696324a028c34b04e20144199835d190a0eac5c68afd193a0d4c3be86df15fe30e2199c0b700a20ccc1cdc47307d10cce1d5834b09762e34000891b15fa04ec61c427180a202dc25c827113160fbc1ee8a7f00fe22d2138c051069609c425b84b915660fbc25383db14fe2ae42ab9371156909c6028834b07560e6c64b4051897229841d5834b171a02dc0288271192e06044b8427180a2016c1a583ab171a02dc4b8817f23a23192028c34b016e09c41998a511926014422f8001010222a2028c05b00a230e4933853913b10cce02d80b3192509c61a580b70976) (ReplayFast.packedGroup 6 0x106c2f241f3883618fa0e8c1f912cd033e2cb803106ee0fb4000845f06ee198c3058a9b0a9a033a06acfc304723d3a067c3a325b500c66cb8ff91e2a3ee406a80cf00623fec12f8e250b2e00bc62484e5076607345db8ff70172052c1f640d586ee0dfc1a48fd8819f3f9c067862f1ff5033e7f380cf03da3892018c5190061033e7f380750a6e0d2c7ec8dd701be1da487092d9047a09244cf8f5480bb08f4085403183a2035419484e109e600bc107834b1fb200841bf80df226614741ef86910ed202e40fd858121c205cc96c8117013a1e3c0188e2501d6019c02e80bd019e1b02018d0f300b2461c01883ca83a3035419484e109e6083c38b877101be3ee206ac3b11f7100c62cd8031064e1dd487986c107fa4a0c9a580d51fde10a4572416b8d621ab456440f381e636f204bc20f246101ae36d911c8083155c5c5825b069603442a98527029639540a5834b0aae010400082610b96025c03590e8812f172c4bb82930506025c37493151ec501063328289008229e20a5c1d103e612ac2a9852707224a6c2ab800102964d8c8f38632829707440f99101246e0d2c2a985272536182c26b92350b5a0e24148814b087a103a0a5c4d70416172c25592fb000233a431981d502d633e40a5819a83e707441ee85cb0002121c29b8203220248dc26b8557253648d41058e830f22182c035825b019618ec7fe81d394f21bb42648a91154e11bc55041d1836648dc30541c98046007c6a041b38a0e155a0d8d2ef081e0a420d6d0e10e762dec92341a982b2028c3aa82be8187125449240bd817a0d2c75340bd8186376c05e8eb3035206b497591011d1608e475241ad817a165c75940c3817a097c75940bda412355c758837f035a1dcc36f876921c2030c6ab8eb1077e0094274832517020dfc06f87690ee6438436f81b3017a02ec73e820f09e61a4401792d125b2147402781170bb609240d8821d133e44ec75487330e6e01643a280a30d82038414d41b180ea47a20d4cd5703a23acc0d88ddb03523a9c0128eb103921d043b986df0ed243842748eaf077a06cc73e80bd0d2200bc96892d9009e045c11e913b15c205020e8ceb10c5e3aa46ab85370362376c0d48ea71d5e2e040e48e7d039b016499f87730dca05f43b490f321c2139401283bd09e600bc3488bf725a229d428e83df0d5e02ec08b85db0ac20394234851f0731070e39c805a836306a475381c304be3acc1bb9209035a1da43b990e10dbe06c46ab41c38ea606a47538eaf1d660eec0e18eb10b7239f42e18d56838706a47538eb103923acc75783bb09d21d6419e87690ee6438436f81c31aad07261bf8d56838748240d84129825218b20d9cbf71cf906c603a80c39d6239f401792d925a2013402781fb013a045c06141ad89d20d041a58ea7077e0ec46ed81ed1d5106a61a483871d5902462678090834f0bfc8a2409180d6174456f8a9b12e617842ef815f08260bfc66f81990a0602442d84199a5d611f20afc25b00d617440cc89730d6a4d141c68adf05fe337c74188c90b96121c90283dd08ca19c4369815f055227844d089eb1a1227120ccc06b02cf1744305812b8ba21ad4525406b85fe01ac0d48adf0256133c1338279024e06640d386510cb60a140b3857d0035069e56f826704f2122408f8aef0dba0a9c4f6825303ae0fb41f483d906be140c2b586a0833301ac26781a707d904ae56f81a900d604ac133859700124d1c14282a282570024577825d06da04aa004d20d001214f2095c2a70dba075c0f390d508c633fa035c1ad01920bfc0d4812700d614f4095406b84ca06b41c881a918b2049c8b38acf15be172c90280c905fe080c33a81990cae0a7c035819b88b209941c88283069621ac0cd8a7925da28dc16c8a0e835b0bfc0d481ad0362066415182a109120a3c60341998332022c42780cc836306a417f81ad04ee06c40d982a70506301a0d9c2ff050a12220d8c1990116457442785aa835b0bfc1018161241a04ae153812b22c906a656f87a4834f032411941a582b2087c5ec40b7a44202da0cec5431099066e34b8ee2832710d422b4185871213ec1c480d301960f7401a8af903e1060e1e992ba82cf15dc2814137861a099a064c0c90c9e19640049311069d03263278659001219942ca80c90fa2099a064c64f0cb200241a785cf10cd002600486650cc6429a004c5970b4a199433185d102ce06740c98137019203340048441253617c209bc59707d24b24057813682cf03442cb92eb0cca198c62585a50cb21f4423e414b86d60d943ab413795be352c133412587420fa2001c003026d03ee00183f68057000c01540eb80060b12072c003241d035e0018c82819f000c06b40b780061c42059c0030e29028e00181d280ff000c344405b80061f4a028c0030f810106765865506d23bb2007cb8f038e1ea2002c4370365000e002804104e20d1c57e8271068e30e402d8271068e000c64281a5192e003c0f6825f050a01fc6448ca1183a0a541da935921ea4b42002c0a3001e016c14780b30516000c0f6825f000a32f463b8bab1a4e069405b8d18800b0dfc0288c41000a3172028c37f00b60a2c00180e5000a330463e8051034a033c68f40e5800632ac5ca8c67034a033c66840a3801e02cc6838c4d17ae07b412f837f014633345e98d0c819f0dfc272813b0846)))) (q (q (q (ReplayFast.packedGroup 6 0x1b206ac275054102ce2a08495014f426487540898c56024417b85d119b6021446440658d72204c313866c80bf117c10487a680af1dec1f44015802a01945874047863a470c0b5404589a64852015c72f0e9a0692013c3a5119e0e9a011c05f0516017c14780bd00560d2c02280270c5e434c29b80df01d60d8406a8423014e3d341088057033e008c06d82851f15008e19280230d921b2c36086e10dea1da40448103008e2122053c0df04723d4406c823917d2029c7ac405f8696009c02f80d5004e00ac02f80df003a0114075873d0b2e0d2c31790d30a6e037421080bd050602cc06c82130b3e0382075c7951f9503862758325068a1da43b787d50b8e18dc2a885150f7e13cc46a40dd80be1cf4013802b01be0d2c022862f21a614dc07c90df06c21dcc37c87670166037406c40df9ae208e46c640dd80be1cf4022802b0696009c31790d321be1dbc3db8ec501ba3d347ab864111250376017805f0e7a0114015834b004e18bc86990df0ed243cc0128325047204e47e280dd16ee143c7e340d99dfe08e4788405f80560d2c02280270c5e434c14480bd0eb2008c02f818102ee01ec0bd8fdb1eae36647f490030a42437c3b480d904d2227407d8f1681b313ac19280bd1f22085478b40b3982236147c78f911f263c2c053c37f0399017e013802b051202f4011834b008a1d6431790d30502017c0538d8f1faa3d3c7898f8d06520164108802f0bb9029e05e8023173e14bc00680d901b62ffc6c28f0b1f2605f407d405f817a008c3ac86e30dca1bd43b9810901b62ffc07b81071f19011601580850a51009e0158597004e02142ab4027806200ac1a580450c5e389c7168e1d004e02f41448d3f050638a470d86251c19009e69f8e1d1c4e38847008e2d17c6437c3b490f3124e388c02f8521072e0f1c1cc84610eea009c21084eb0422165c053929d254606847298e1f1c5213c41258b0b2501029e70e8e271c4238047168be321be1da4879892700be14841cc876f0faa1dcc59c86371be6029c1408e0d08da0402053d0df0ede1edc07c8e2708420d8425240458696165c91b862f17c60a3c1458361036e25da015c0a7005602a470e402b814e34fc05980a71c5613a41928e010a360844010837f005647ac14786d5236613cc0178591008a033c14192d91c1a08842cf82990f7e48c436b80e101d6013a015c0b306fe029c01540cf86fe0084274872121c21dc43e383410a8a119a022c37f09d24b4402285eb0e4100ae71589f905ae0a2c14086d51c1a109c01540b39c52029e4fc80a705161b52053c0a71a7602a61a38030814f27e414084eb004a0c9405383bf047a35c47a182130b3e3d6406f8769236613cc348853b0f7d029e7ca859f1eb608446ce84eb004a0cd41929005181e46cc5c2802f09e6088c38c87bf0dbe1da438780810681002e39d90e1052a1b440058172814302cc39a824e8027197400880130002198c52540138cc6182c2eb852704ca004432e857f0a46134c000808502be19a42858663010e17bc3ab922d081a0dcc00991fb0542034c13a819a80230994008814a810f00043d24011800202140af86690cba198c1c28087268a099494d84ab0002154c29381b10c6633a400880130152077c326408780020214334850b08b21e942f78674810b00c42cb865d0cc6021c0508597019e021410580a7011604a2053c6690b2e0e4406780a1010a082c2e59205094e2b7c33184870a6e03ca042c0a1019e129c042865d0cc618dc28893450d4a034405340cf8142129c04285970cd2197432986630c6e08cc2888a9b268a114c35280a7259e4b2409886c6814f38a40fd8e2281430d2c3318085014238b471486371c3a029c711859d0836138c2f28d3e814f02840428e1d014e165c06786690cba198c07a817f046503d670d8e2d0a224d1407a840f017a3834013846a82ff19a404280a11c36172c285832b0a5902862cb8391012a4b040509167082211d421a80cc8143165c94d91fb0956028431940a78b2e1974331808782fe0fb2042c0a70cd2198c06785970cba02149a2808704ba05fe0008a4a814f021c3318669019e165c32e8085268a09740bf85cb0ca61a7c841856f086617bc21d819919d2149c05380d303e106660ea81e10a8e0a420bfc6530956000432e9363233202941ee80f525ce3b32043c6630cba02149a280750b2e0e4433484870a6e2b7c25380870002172c525920501e7096c07980cb032a420c21d856e81e72df41c383dd01e62bec0e940878b2e19a433183e0810b165c13883a3010a09c42cb812b25d6198c2538adf0be601d42cb8669090e48141a580870722104c2d88198810f0e44205853701720f7404386ed049229e426486f3154d021e01486b704723d647a780731dfd021613886630a22033c334865d0c6e05fc1a580f5010a3f447e380291f861674012863e810b197433182710a2205fc07a8085010e25dc040888e810f01f404388ac810b0d2c03a80cf0cd2198c31b85cb0a160214043873d047245f47a7841b1ea5021603a8977010a1cf411c8f4f1ea616740f9417f8cc60e342f98597019e19a429b8637017a0a441a5840f15f609dc44686ed02fe0004285824906a109de7e8912d1f8509c62cb820a84bb08cc911420b8cd2198c22a8459000208ca0fdce2d09c616741a58e1d1a7e) (ReplayFast.packedGroup 6 0x263c520822b0eba1c941328b311505004e01082d50026000418b8085148a0f8c35580b90b0e43fc3ec40b98ac2096c4d44085a1d620ac33f825b135a26ec49e849b033900860008265010a057c2ab8020816708fc6fa402180420004042815f0025008612d80b3090e032c1308001010a057c13280b901a60bcc0a487a501f2008481c40f984c202cc2438265019602e4000808502be034c068820305e6059492d80f90c220a0c16840f984c20994000808502be291406989a91482203c3ec87e901a20bcc51b814913a21e943eb872f0ac20c2c355834b01ca191414b85b9049a087411c832b0042282a05cc261000202140af81fd055202e407c82e7029227ca05cc261000202140af80b91056029c4dd40b98002057c1328371136e2b140a486ad23ee285c33f81ce8167032c0688261000202140af820304ca02e4059825b01a607f407c812b10562a9a095c085019600040af820301a202e437680b384c2096c13280d301f207f413280b3136e2b1450b822b043e20543ae40b3905626ec05989ac81f30b9c20340d383022902065c0d104c20004042815f0406034c24380b90195034e000808502be09841328931126a23f4065825b05ce23640538561101e06fc26587d70c221cbc8e6932e819700041328931126a23f4477825b0376236205cc2f322ad02160b585cb02ea0d2c05c80d104b6267c63f80851fbe40147158c0f1fda00942728915068102161a585cb01a2096c4cf8c7f0062004c068820300020bfc002822d0596043c0a78459025e03e2010c0d1040600148ab925b025612a41ee844d06ad004e1328150800b36247fa8001014a034c042831701a23de435a85d104ca0d3c9a2801305ae0bd412d86bb000a14dc008862f245a0d34011819508ca008441586b3046246f2010c9d112ce28ec8ef872d235100162e880a51ef21ad41a7801305ea034c06585df0db2000404282891fea41449a2825b0d760b5c31b85f306b614d42ae800501a6000435d831701a20d2c525837707ba0654011802108ca1514452816e804306541a588e3000202e4011846502fe151409a802102dd06561b88022810b1ad42e8809105fe02120b7cdb91bb244b46b240738fc61d948e28a1e804305bc01092ad083642ca010c8e302de008403982cf1e6903e608a80f904c20004132891106ea21fc0a086fb0ebe037c513412b82561d5a0c9c00102f1061e58c88ee830329144d48b1913fd05fe000826511fa24c45a0891a82f728a44d78a73151207f48bb417781e230ca095c0cb0512034409582030222229c375412b8222117c0bb812b095105de0ca811108ae10e40c98569073e178a073c11325de039c22c416d8222024203cc26100f104f62708bf4800704f4001412d81a20322080c5990d7d035e0688c7e811305dc04480d70ba21ad417f8101012202164b98084811301e451b88b1155602240e391f314f102260448a0f155601e48ba8619146e22c433b875b0e9a0afc10e8aa702da150c4d9871f244a2a42044c079146e2a9c044812d130502260bd813300f228dc0448aab05ce05ec099808915560bcc4588079146e07fc55391c30eba1fa453c848f0a822a8431a911f0aae1b4c7e7417b924a14340bbc983154e01e40b3ca37025b010453c4079825a05dc4c188b1154e01e48f28aaa80f309240bb898300f21af455385d105f625cc3378167007212ac0bd8b6f270105f610e82ba817702ec0c34177954e1af412c85c115be26cc5078b19155501e6286898302ee2a9c12c8ad900f105ee4588b61141d01e64d988b316c201e45094177954e09644d9856123aa22c20b6d23d11610326064855682d313cc07141619122422a06bc1a707d9033606681f51c7903360fa8bac8193032404a4093852a06b4876408b822e035a031c49900fa33ca020cae90eba1c9417291a8802f34447e440118002099405c8011069601041c282bd0aae197c88b80c90cca142c3008459085217bc21987a525e20c140454011808209942ab8391002e0984031897300221ad49a285271c7e181c29e838d0b960a241a58419000228dc06886d30045005e132929b0aae005c031408b9ffe36647f181691fb5018e132855704c2000422c85cb00c6183c2f7808702d5018e132855700260e44008800108b24a6c2e5855310a2149c0b68b8901160b1c9608093052209fc031812f0199022e10181610116081c8ae416d84c2000425a82a70f4a008a0b5c0d1004505a601085be802714f400984888297113c207414985e6321a09cc49b176904de15781171062216415c829d03d2296a042c66d010a19ba09ac3c902763762096c259136503de8b3840f02d1015e286820102221e9c088820101ee21d4000812d022205341c284cf026e015a098c1110e2504b60888713088e0bfc52282d70002228c098872b025904c6098844705fe291451b800111461e3451380810a9243dc1e28453143d04c6223848705fe291417989ff0c3228dc16b8a4303de201c394844705fe291416b8001114604b65138081180504a65e08030824337c44df8e0e820f0e1c777410381b60a540d6404184ca0102002c3850009040608884f681f704b472240f78242052207ac20f026903ce359816a80db078403640eb85120a2c1e440e18b5e05b206fc31516e1037621384dc81b3079c21f406d83aa)) (q (ReplayFast.packedGroup 6 0x2342cb85571716165c975834b0aae420c0969117050a0e24353809506ba038209bc0b301ba0aa40694033806602f202dc209224501363a28acb0df6045c0fe86b10ff2176c184814102862ef42fe813701b600bc00f84f309c6167c02686d70e76156c3df82730c42016a006c1ff01950006000800c824b0004092416180020582044c0010111066e0008f02833300040e84195800217220c9c0010619064600084ae831300042094185800211f20c0c001075905fe000889082f700041194179800219aa0bbc001229905ce00081f882df000411b416b800221f20b4c001147d057e000826682bb0004106414f8002220a0a4c001104504d60008820825f000444f412b8002225207cc001115d03d6000888681e3000445d40ef800222a2076c0011169038e00088b881bf000445640dd8002226206bc0011161034e000888081a3000446040cb8002223a064c001117d02ce00088a2812b00041f44087800222f2033c001116d01560778a18806f0bbc86485c080270c1c009400b80ce363402a8d41001200dc6b9823d1b5e18bc6d2800b1b4e021c1608283051e361c6d880ed1ad9021e02a8d410766165c00480010c3e1da4879928717b9002e02a8d41006e35cc11e8daf0c5e36941d985971b1a002427280870ed243cc5bb846100160b0404a92371b56358418780b2812b0b046d884c10ab2361a005c009051e0a0c6d88d87001635b2043c0551a8218bc6d283b3004a0024272800106820ddc0dc40379b1a01546a08335000235b401d80951b5e0efc6d48087006d02e61c2800107cd00de00484f300aa350401284e5066a368c0c4834101c61da42fc90e11b6200dc059c2851b0d025619a803b25d5015605c80950696015204ac1ed1b4a0ec4033c34b1b41015602a8da1001213846c6800100ce0b0405984cf012a18b40ba81a3019236c42fc8a890a860372064c00100ce0b041428d8701b614bc6d4841d01b2369a02acda10002019c1608dab07760152059c00100ce0b0405980b984be36ba059c0b31b62182c1a38da1084e133c2f9800107da0ddc8968aa70a8229e2059c4cf0be600240008067025a36bc1ca8da5069635b46d0852b07620ccc0b44037852a00dc0b940ab864a44dc3a540a5a1f60bdc142821681471264679408b8612022a02ec6b51bfe0d6c4b993450a2e3bca010c02112cd006e093801a801300247e64055884629e2004c05d00aa405400484e900220b0400084cf1b5a04ec792802f07da0ddc1ef405d8012015480a83bf01e207b471c4009a06e410c2cb8055202a0044160800101420ddc2ab8637001206440d990450be644b2004c5970aae002402e40a18b2e023600083ec80bb40f402a901500220b0471c84b1036e0ef44bb4011802201561a3903680230044821805501e2409c792800100ce38e401d903700ba021e1c283ec80bb4054274851900b20ca46d6802f041e007480d81890e961da43ba90f30d8203d4885934b07f6166c214916d205d01566d6801120863c9400080671c720e2c1a59015007613a41df903700aa1d2c3b48775010e406c2db805d0f35021e1c2808680ab0d2c02a4087879a0faa008c34b202a36b40008c731e4a0a0c1478f9f208a057481b901b070a06e2004c597002202540648009153608ca02ac1890bda4b0a006c00d00aa43f404640859d2e379c11e8ef880e70c2c050405380360a0c2be402785064852011c01b050215f2010c9470552232a009c1590145001622a80308003009c132800114ca0004013802104c208d450f897100e6096c4d58561140a2942000c087000a009c010800104c20c5c009825b0002099406985610046290c47e89f50a124c7c3ed87f30062327c22e8c5913a1008e13280df20d2014c2a28a848027021c00280230b960874010800104c20c5c00980a504ca29044c78ac31262037c4fa90a90ec62ad4385825b133e02140558a8301721f0c0658323142e10c48f18aba810f0014130808704b6034401180b322aa00142e58027004209849428001062e0d2c29680d301ae03e40bb828c81af158400090eb0a8a0a32069c9b91352112446c40d1800a009c000826102f102ce00280270002098400980b30fce237a059c005004e000422f802300260bd42e5834b258603440598f7e81970d2c0689052810f09940698a40804703440118005004200041308013010e1e9441d852c810f021c0688023000a14dc12d802700420004130831704ca032c06b8a4101f305e42848a4281af00040bc80d3105632a2069c00104ca035a065c08701a2008c002853700420004130831704ca034c06580d795860abc49840d384c20994520808701a2008c002853704b600840008261002616143ec87250f4a26a441d89ff043e0f8c12240cba4161612043c0050196034413080870045032e0098f7901a2008c0138757000209841a58c59097e11741e68bef032502e61a580d1102102164db8a971482248489280de804f096c0688261069600441ee8021000209940028027010a021c011821d133e035c4bb891102f6289c10d912515d10216002800109f9009e002825b01a209841a5801300220f7400083890062021c3f38c59045e12fc013833b0519009e1ee834b0712009c31480d1002211e40c286611c09001600980051715004e130802100020c5c0098265158a) (ReplayFast.packedGroup 6 0x2242a185bd0271011e0dc81a480770084075828100460a2c16b8193018e1e941e187cb043a00ec02981a70b76034201dc7a502660b5c006803a80430a04011828905160b5c0068193018e0234010813309ee0f0c10e80930077011c01d80a1148a290c059854300fa268a049c1a500a70034023c0470eba1c940728240804300840e6800701fe05b415481a880431e9429885f30142150c09b8021011201f407e80ff1bfa35440498e16804f049c01380ad00a503d600580c7011a0ddc12480a1039204ec0178f2701ea37c2072c1770556066c03e8946818f023402481ed016b01fc04fc579016a30da03ac2f30f610126018834b03d20a140728049008a016413c8502809302341c4834d04b2078c0a68075018e05ac0ce91af062e489404f8048833b02840ce41e984b2078c0a680a10c1607a44e1819d800e067468a41e9811a0e24895825904f246840c2419d818e02442a1819c8047049c01180ad2429079e5c28fde83c30bac06841c7810e150c07140e597c2039204ac543012906b6020886880ab015456341878276001a09cc0a11aca3be40618e8681cb005488440c382be092427985f480bf2eec02f40c181423cf4860900120e2472c6e840a58d5e16ec2fd8b1e80830bb44e181650b821a2c8d082d2801f0a1487d4007922206b400788fd0082151406980071266232c027893501370bec0bd404f8d56126c1758138801f1acc06980071196003c24b892480831514003804f0082232a027c6af01a6001c47e88cb0806079a003c0d3010215140c380e5009e001c2a2818111fa24d417380c2800f1abc0698091014a209c414818111fa01dc0608487094e1e7c83482c30dee001c492892d0ec619fc28481c701363f5c1fc91f4809f03940c386af0a8a034c04081e10122209c414818111fa23bc03b80c10f3e41a416186f705b2001c3ad85090a0a026c0278fd70e9a1b5c135855a83c3061c07289350d5e151406980810302427c47e40e581ca2b7c49a40e581ca07840f3c25911b107860698b19101e23bc3eb91fd04dd0396496818704b2185c357854511b20c2c2b08b1901ca23bc2ed82a511c9061e0f0818705fe24d20c3c1e1030e0b5c2a281e6830f096417e82ef126a061c46c41e183c23cb449941e183c224cc0bd893483c315140f081e7830223f4061c0c3014d078617388fc83b30c540af41d3853a2b2c1c184f30431004e0fb8012805f4b6401785f683a3053c671413982721f8440491c0833b27544748938829f07b417f814f014200944fc414f93da02948aa40fb81f6116207ac0f500fa23442a1819c81eb03d42a1814e813309240af407780ee026437b41cf843a01f412040bb8e16056405d8012818b07f418f875f0df62b340624019855e04641c7926523720062092c4cf024907362678aa68113133c0444047899e011a079c4cf01e506462678190830b133c0c24179899e05e20ddc4cf0bfd031e26780c68373133c4f74151899e05420afc4cf02bd053e267814e836f133c55a41b3899e263a0d8c4cf157506b6267893081c7133c07141a9899e25a20d3c4cf148d06962678a40833b133c46640c9899e03220cbc4cf142d060e26789b682db133c4a4411b899e21ca085c4cf10e104262678ac281b7133c4cb40d9899e2a0a068c4cf149102e62678ac48157133c4de4095905e034203fc4cf0129016642782a0807723f402b8966804b05b40ce4001800202a46c740058772065a000c00101423672000c3351ad6366c279820f1b1e13a4192800503c648240f68d930762146401287df0ed21dcc3df86f90076367c2cf859d1b0a36541d887df0ee61be43b490f3017a0004287934a8077078c05e828b050a002c6c280db047604246b88175235d009605e8031084e10742118d9f1b2a366406c862c800b34fc0128005017a0a2411f800a804b363c6cd8d6b1a7e069410e85370e4613cc10784e915e21fd43b4876b0eea438487987c9004a364408d910b0f3615cc93f8c430bb2157c2c0892102161cd402c8519269601fc30d80aa804b363c69f87f500761da48798d3f006202e41e383cd230e364a002cd3f1b1e009427485370e46109c20e84230062367c6ca8d990b5200141a087690eea43cc0c18429086236448858d6a8307102c9478461032e364a002c377023610c4002883d0306124a0d2cd3f047a35c20d1c07d1cd5068628486af03421f8c3fc8683263d068637887010626072c922419f9716017602e808d899e023202ec4cf0142067c0bd82ff095620742f085d10a220bd42268385012a0d642b8839d00ba11d43398588833f17441ad4199870e0ba203cc26300f103de8b680f68313343c7aa417b814236d202dc44f00b5029605080a482c304cc0b040d983ae03620b9c3070351050e17181ea80570b7c015400d82e60032096c3850c990036006819881c3087417692fa814314a4050866501c207648b4814281c3165c0709235222e0642050c529014248d40cf86950d1a165c1c880e102f611340d0815f031204b43379169095607540d191170659068e207916d052104b62cb812c82f7165c050817b0a5204b40d0c2590287165c9758142833f165c1ea865f0c7205ea0cecb45012103862cb855701c2165c04684bd0c1605ec17d81438b2e48d404a922702bd05067368e24825b0bec0af40e18b2e))) (q (q (ReplayFast.packedGroup 6 0xac3558543007e01f403d808300c204d407680ff023220dc09780630b16252c383867d0df61e842178d0b03b604fa031c0ed026a150c35582eb02b6055403380630e520384121406382321bf440387a3027e19240ed867d085d00fe2a186ab09320bac12387270e561ca43d0870b100e028c0c7818d163e1924495841f038a19f4216402b89320bac05081b701c6042c08d8183000e01f4031830b013a03fc05f81190e061c2405b8043007e00ac394815b02aa055c0cb824103621b04020821d0f8e4bec2618289010901960fb817f08a603c2030c07d02ee114c069405f926a114c563405781e205ec043405585d6158c3868062802300a400881b3089a264435780cb089e232c0b08259127a158404e882d12ed00462278007089e05fc22680290142015c07f801105ae0b7c1758c5900be01542bd8a1b017a078c147919900ca27e202ac25918b2113c0148041014201544dd89f3010e027415680bd011627e48cc828302a62f5202fc0a114322b1c02ac62b102601548b440579552073435780d702fe09644d98561013a20b453c405583aa32fa008c44f005203fc008804d817a466414481e301423f3c4fc8e1b00fa0a3c03281c68023316407f844d04b23a7462c844d00520134008810505810136026810905f60bb42668054809b0ab417d860d01d50046227800b00220a0c0c382c08023002c227825900520044160804d21ad00460058009089e10a40508377051e466408980e917aa033477b83850021013618a82c10276034c03e8e0f1be2040c14a874905610046008901f1e3a26fc7cd404b9baa219a00cc04b0052015c098800702be0064050804d02a2017c0408e2b1aa21e9409d80271bd1017e00c802902a206040af82490142289c5478a87051a427c000834700bd012e03f802902be0234025809e80af00a40468019090e0d2c02b85f3196e0604003804d02a201840408a2700e22a1c05380d880e3289c1738a8680c302341bb80a11aa239d46fe8e4b09ca030a02bc02902be015c912807e80af00a4030815f043a094c12a805703560a0c311819080c300640a84057803200a41a5815f0492028402b845918b21e94919405f9e32079c80240578402111c02b86c305ae03cc12187290ec20c64990819b01e100a6933805f24a21a2c17c8029088e499c102801900c201d403b81b5035e07c422c85e3086a01c496f4089870e424203bc20503be059412c856680eb018417c8029088e499c03a80fb02c501d603092510d1e0be4014844724ce08140da81af03e2116414782830bc60d8c21a84b5059a049426f406185f200a42c7810f015e01fa014c1ed24a244243478061032100660468adf029e02d40af400582be001400c814f240a094c12a81908033013403a92970eba1c94359815f001a02242d992250396087413682450a8a00a44bb400582be024c0268075252e1d843ee875b0e9a1d8c3c986b30266023412480c500ee010c01f808903a200648eb891924c646ec1e5823d09e211640028a1923a62af2002c34d0eb61d343af874502660ddc2148bd125020a743bc8783000a474c4e28ad321e1006694b875b0e9a1d7c3a287a10d66057c124886310c22a645068a95070644448e985010a0a09a41128019152643c44f0811703a609b2044c04d001a475c044897e812702349129155013d022602680750d6600342d981cb04da00a607f802880eb1acc0998181055e1e940488c590fce264455b852d14322ba427a81190ec604ec05d40538bd213fa026c0e3026606040af80b3009a01740e3808705ce08ac3ae87250486087491280f91682037a026c0b3026a0524099808d06ee03c415792970ebe1d943a2845918b20374026829c8097057c04692250af214cc8aa804b13ca1b1403a402982ce0732006c2b3011a00a4044807d01a600342298177089e020c03d80ed0bb2034c0af808d06ee038c0598149026a470c3af875b0f421d34685802d0002066c8e7869d231a09a409180d5078605f4097402d9fae076c016842e8053022402982b3026603fc05e828f05124bbc05480288113032c040897680a704cc0af801d02be00840cf828100460652023c0a11e6e3a1a00ec0c7011a0ddc12480a10012002c023801d01123c9c029802e8113002c0638009008e00740468377049213840448093170a030c0178705051e446a049c089018e00240058047011a3c6c02983bf09c2002c1bb83df211e0e1479040898012031c0058047003a02341bb824900a600bc1c38f2080a7031c004800b008e00840bd81330276014c0ca4047811a09240508e3b1be24b640678e2f070e38d201dc0a105b90086063808d06ee092405080210076011c004800b03660224064807d1c7604f46f84089834a002c004800d0326031c0468377049208ac3ae87250112130c3e390e125b237c403e80e281130abc00383c3039e038a023c04703520b9c06d404785ca078201ecc870522053421582c904f6113c34d803c80770b540108009008e03d401d8053804e0b02023c021001600240c980c7011a0ddc1248133196e040430280471c7a3ca400e802e808f02842fc84e301863c9c04a8df0807700840058009018e02341bb80a102ba1e9407a85f305820a3c3668253019a138c0618f00804302341bb82810512008c01080eb007617cc27b80470a62) (ReplayFast.packedGroup 6 0x1ae4050866d10260234000837700fa00ac004801704b2078c1418959019a04844fc402b8052028435c848902f6204c046800105be0c840eb82a70af600c2014c08d000201f40508175051e00a412c80031dd646bc14581890062005c11d8d1480530234000828f029a01f40af804900273bac003401184b20032001c00315b2001a001c007196e000c00090f70366000c000814d03c60284071807d001f05447354003801a1584001800f0022264c0438ac7013a07dc0dd80608023003c006856100020534147801101e205a41f240118a8600040508128801f04440d64003801a003c0019112801f016c050800f002204bc0008543029a43dc0f181a312a9004658c800f810e2ae44f98a1b013a047491d80010e6e43dc0098992801b02840ec8183135200344d98011005200cc4dd89b91036204c35788d90b72003c49e81e5054a2682014c011136607644d4800d030602842a1802905d624f479681ad054a26e40888037134216ec46c8287055a4022014c01103b226a4006812b030602842a180411c7601f449e8029207100460ec89a905da0036015800d15b22362006c02b001a00a487b88d8801b00ac46c800d011a32dc4dc400d934a00444dd812b030624f40fb807d0a860034405402b805626ec01580331372060c0958133134a00d44d585090342024449e82df05f6002201ac2fb134a2b7c49e82df025601f400189c31c6900ce04d89ba805726940c1802b0066499c49e40338a861aac41b89b2805704ac0c18543137200ac49e8055136500ae4d282e10306150c050802905f240e200fccb701190066000803080231abc35480aa801b12644d9400b80020232002c0a10012002c01d8e3a80030064001815f0022001401080bd000200ac063824901420ddc16a800d007e38a46f78e2b1c5a0c0414084e317ea13cc29d8543056a383443c884a800b067c001815f003e0064008802b006a0b5c1408023001a031c12480a106ee1e940008e291bde38ac70680331c5a138c10792d917ea13cc29d859f21ce001442984d0806b05740af8193014200fc14884890a5a18ac3f3827d04f60b6c42e822900da00d4037402b8006057c0088193003e00ac2e8828b08b200fc1b1828506221ff4296402b8022000c145803f12120a149c1815f0042031c01540198006057c063801900060a3c0af80c701420a2401e802113f2094c00f800302ba1b3201ec01f014205ec244838501cd007e00f8147028a000c0af819316920f0c08680690259007e00f917f00861a2c65f8003007a057a021c00308a6007c145815f032645fc215828503ba00f201fc00d005f057c063801d1c35007e001917f02be00440c980a1005e00fc16b82910912007c03587b1044e09ec1b384fe803f000c01f82d70522052c09980a106ee010c11f8047070e0224471801f011d010e00182d70522052c0af80c7033100fe017800302be0044063813306ee0034019801d05ea00f6049807e806702840198000805f000c0af80110326031c229813301420ddc0808021000200bc00680339c5a38a46f7801f09ce38aa017cb5b04ae0b5c4848227007900ae05084ad0606389c800823f0019007e0af8249018600bc00f80328023000c0af80c70031000e0158259002200a40508051007e17cc65b816f00f20194031806700ba021c02f8a1b00fa03fc02082ed064207540eb886f13e6000c02680431c55000e07f8087013a01f443c80b915720c2c0508c2901ee000c0218dfd1bd20a541418e16808702e4043823b0dcd000e03e80a1001638ec6f880091c66000c021853f0a760fd41f98157012d019e4d289bb05e205ea031c03f04b200ac031819f1375018e028803f0be6019465b802b0022001c033809d00ba021a01fc05100560964031803f1376021c5b080b880cf087c16f80670cfe15840b98119036d019e10f815905be093c0398731022a27a43a782a104d20aea031c0630056004490b8a1a80c7004422c84450056021c12c89bb013a02e42b08ac7037601440fb8061905a2a1a028c0290056264c02e80290056264c01fc011242d00ae12c8011005200ac0d980cb127a150c028802d12aa0b8491d821f102a1cc2016c0cb04b224f404e81b30ac21aac65b88cb02c220b40b789830a86262c030898d005a05c42dc86070bc20bb401f889680c318dc050846109160fc425690011ba242bc060813b2612041a028c029130606cc2a186ab04b224f4065898b132216ec2ec804f12aa00b40c5898c809f158418586ab0c32070c91d402d8366096449e85430d56032c93a87d70fb21cbc3f4913b043a44e497d848705ae2c7a015c2eb0c6e0964008802b037e06f40e081f700ca04ac07680e3038e1aa42b085d901ae12642b180a5100a1ffc40385050f421cbc02887291a1610bc128824f0c2a184c110824701060cba015c2eb04b20044015802d021206dc07186a900fa073424c85bb091a050c0d8819705da4bec01fc99f270100b601f8011009e03b42ec81350292150c01582eb005202841bb806100f6020c22c82b3026616ec2b188050f42342c016800b05163762030c03f009e150c17582470e52201c2b180d6809f00fc2a1807d05d6091c2a1804f05d61ca4403856314f100fe2a186ab0056096401489b901e205dc901402b85d60964008802906ee17cc65b80790932)) (q (ReplayFast.packedGroup 4 0x67c5f086bd24ce02341a780390baa264c0008009011a06cc027802d12a90016007828510490006000800b013202840468013227e43dc0a68005051e078c141800d22d600c4003801c801b000400590f7013200840184005803e000604680190002023404c801300760014142800d004a173c00a804500660162006c285051e026401d8021180e169a002c001013200ec050808d0026002c0028025003a0054643800792ae2f0411f8140800b00043d28099007602840468013190e009c002801a80030004005803080030234050801302f602640068001007600843059147092200bc14785cd030a45540148005870200040028007235a005a002c0051a2a23aa00dc127004609e401a8877003600ac0298032801b012c00640218042003201dc0c70019009e013800c80070924001401d803a003201ac867001900ce281800c805f16c4006402b815a0032011c0b1001900560b580090635004e000815f0502008c14582890c16053406380070026067401840139dd60654018400fa2d21224980400982ea270c004808d000201f4050800e80130054004815f011a000403e8049051200040a68012805305e41c4401582ea028403e808d0052002408f817b02be000400a802f02820b945214015802a4afa004c2fb0012206c00340098052) (ReplayFast.packedGroup 3 0x2002c00380110006000456c80d305f618dc02b80a100620ab400280dc800700040508087038e0024078800d01de000c00a8030801b038c05091728013000400f860b24ce034c03c85b9019603fc1758ad0800f00040058011000e023400080030012000401880a1001a2b7c17d8991055a00144a3400d80620284006800f0026054400ac129051e3452009c001006202840848ac70a86345481c828305c200dc50c400f8002264c0d9899116320ab44aa82a5128d003600080a105f20a2c4c981b31322150c0944007800200240058011228e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29363 : (runProg 6 (evenMask 217) (s29363,get4 s29363 0) p29363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R Z7683 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5661,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2105,(R Z6331 u44 44),Z2105,Z2105⟩,⟨Z3100,(R Z6934 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4747 u48 48) u112 112),Z7785,(R u22 Z263 22)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7058 u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z480 u26 26),Z5010,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1550 u86 86),(R Z5995 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2652,(R Z6675 u44 44),Z2652,Z2652⟩,⟨Z3439,(R Z7296 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z689,(R Z5173 u106 106),Z689,Z689⟩,⟨(R u104 Z1845 104),(R Z6121 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2870,(R Z6791 u68 68),Z2870,Z2870⟩,⟨Z3663,(R Z7476 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4033 u48 48) u112 112),Z7706,(R u1 Z39 1)⟩,⟨(R u22 Z1026 22),Z5715,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2153,Z6420,Z2153,Z2153⟩,⟨(R u63 Z3139 63),(R Z6974 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4848,(R Z7815 u116 116),(R u15 Z315 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2371 u48 48),Z6563,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3259 127),Z7105,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5036 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1655 u92 92),(R Z6026 u68 68),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2719 49),Z6696,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R (R Z7348 u44 44) u83 83),Z3505,Z3505⟩⟩,⟨⟨Z711,(R (R Z5439 u48 48) u112 112),Z711,Z711⟩,⟨Z1913,(R Z6151 u44 44),Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R Z6829 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3719,Z7587,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z150,Z4423,Z7729,Z150⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R Z5747 u48 48) u112 112),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2235,(R Z6463 u92 92),Z2235,Z2235⟩,⟨Z3196,Z6993,Z3196,Z3196⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4903,(R Z7849 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1478,Z5868,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6595,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩,⟨⟨(R Z588 u44 44),Z5116,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1735,Z6058,Z1735,Z1735⟩,⟨Z2767,(R Z6720 u68 68),Z2767,Z2767⟩,⟨Z3560,(R Z7397 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z729 15),Z5588,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1944,(R (R Z6248 u83 83) u92 92),Z1944,Z1944⟩,⟨(R Z2987 u26 26),(R Z6855 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3767,Z7632,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4633 u48 48) u112 112),(R Z7756 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5775 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2295,(R Z6492 u92 92),Z2295,Z2295⟩,⟨Z3219,Z7023,Z3219,Z3219⟩⟩,⟨⟨(R u1 Z423 1),(R Z4982 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1509 22),(R (R Z5966 u68 68) u83 83),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2542 49),Z6627,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z5141 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z6088,Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R Z6744 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7438,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5628 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2075 104),(R Z6286 u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3049 127),Z6893,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3831,(R Z7651 u92 92),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7687 u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z790 79),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2122,Z6342,Z2122,Z2122⟩,⟨(R Z3120 u92 92),Z6944,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z269,Z4755,(R Z7795 u116 116),Z269⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5814 u102 102),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2353,Z6539,Z2353,Z2353⟩,⟨(R u63 Z3247 63),(R Z7067 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z5019,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R (R Z6680 u44 44) u116 116),Z2664,Z2664⟩,⟨Z3455,(R Z7306 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z5177 u106 106),Z693,Z693⟩,⟨(R (R Z1868 u68 68) u116 116),Z6128,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6808 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3670,Z7488,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4107 u48 48) u112 112),Z7710,Z88⟩,⟨Z1064,(R Z5722 u102 102),Z1064,Z1064⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4864 u48 48) u112 112),(R Z7835 u44 44),(R u79 Z331 79)⟩,⟨Z1400,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1400,Z1400⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6568,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7110 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5042,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6031,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6704 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R Z7352 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z715,(R (R Z5460 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1920 u102 102),(R Z6158 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z6834 u44 44) u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3733,(R Z7592 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4460,Z7735,(R Z162 u20 20)⟩,⟨Z1129,Z5751,Z1129,Z1129⟩,⟨Z2240,(R (R Z6473 u44 44) u92 92),Z2240,Z2240⟩,⟨Z3201,(R Z6998 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z382 88),(R Z4914 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1491,Z5872,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6608,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7131,Z3321,Z3321⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z5124,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z6064,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R u22 Z2773 22),(R Z6725 u68 68),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3581,Z7421,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z734 15),Z5597,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2001 u40 40),(R Z6256 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),(R Z6872 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3794,(R (R Z7638 u44 44) u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4672 u106 106),(R (R Z7760 u44 44) u116 116),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5785 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2304,Z6510,Z2304,Z2304⟩,⟨Z3223,(R (R Z7028 u44 44) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z437 65),Z4990,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z5972 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z6656 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z7161,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),Z5145,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R Z6092 u116 116),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z6764 u68 68) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7444,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5639 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6301 u92 92),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3057 127),Z6899,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3847,(R Z7663 u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7692 u44 44),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),(R Z6401 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,Z6961,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z4766,Z7807,(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2357,Z6548,Z2357,Z2357⟩,⟨(R u127 Z3251 127),Z7074,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6015 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u20 20),(R Z6686 u44 44),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3462,(R (R Z7332 u83 83) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z697,(R (R Z5188 u48 48) u112 112),Z697,Z697⟩,⟨Z1885,Z6135,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6820 u68 68) u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3682,(R Z7574 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,Z7721,(R u1 Z92 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5728 u48 48) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2217,Z6444,Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z6984,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4885 u48 48) u106 106) u112 112),Z7839,(R u79 Z343 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5852 u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6580,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z562,(R (R Z5051 u48 48) u112 112),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6040 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6710,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R Z7360 u83 83),Z3538,Z3538⟩⟩,⟨⟨Z719,(R (R Z5484 u48 48) u112 112),Z719,Z719⟩,⟨Z1930,Z6163,Z1930,Z1930⟩,⟨(R u113 Z2955 113),(R Z6838 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3741,Z7596,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4512,Z7742,(R Z166 u20 20)⟩,⟨(R Z1154 u24 24),(R (R (R Z5757 u48 48) u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2278,(R Z6478 u92 92),Z2278,Z2278⟩,⟨Z3209,(R Z7006 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4920,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1496,(R Z5935 u44 44),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6615,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7135,Z3326,Z3326⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z5129 u102 102),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1783,Z6078,Z1783,Z1783⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6729 u68 68),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3593,(R Z7426 u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5604 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2007 104),(R Z6264 u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3004 90),(R Z6879 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3813,(R Z7642 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4709 u48 48) u112 112),Z7764,(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z5792 u48 48) u102 102) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2326,Z6520,Z2326,Z2326⟩,⟨Z3227,Z7032,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z449 65),Z5000,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,(R (R Z5981 u68 68) u92 92),Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R Z6663 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R Z7166 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5153 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z6098,Z1813,Z1813⟩,⟨(R u127 Z2846 127),(R (R Z6781 u68 68) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,Z7449,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5648 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨Z3068,(R Z6921 u83 83),Z3068,Z3068⟩,⟨Z3859,(R Z7674 u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,Z7696,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z5703 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2143,Z6409,Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4834 u48 48) u112 112),(R Z7811 u44 44),(R u15 Z302 15)⟩,⟨Z1355,(R (R Z5833 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2367,Z6556,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z7080,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5030,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1628 u24 24),(R (R Z6020 u68 68) u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6691 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R (R Z7341 u83 83) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z706,Z5192,Z706,Z706⟩,⟨Z1896,Z6146,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6825 u68 68) u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3699,Z7578,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R Z7725 u44 44),(R u65 Z127 65)⟩,⟨(R u22 Z1084 22),(R Z5737 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2224,(R Z6455 u92 92),Z2224,Z2224⟩,⟨Z3182,(R Z6989 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z353,(R (R Z4898 u48 48) u112 112),(R Z7844 u44 44),Z353⟩,⟨Z1465,(R (R Z5859 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6587,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7120,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z576,Z5056,Z576,Z576⟩,⟨Z1729,(R Z6053 u92 92),Z1729,Z1729⟩,⟨Z2756,(R (R Z6715 u68 68) u83 83),Z2756,Z2756⟩,⟨Z3543,(R Z7387 u83 83),Z3543,Z3543⟩⟩,⟨⟨Z723,(R (R Z5504 u48 48) u112 112),Z723,Z723⟩,⟨Z1934,(R Z6234 u83 83),Z1934,Z1934⟩,⟨Z2965,(R Z6846 u68 68),Z2965,Z2965⟩,⟨Z3747,Z7622,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4596 u102 102) u106 106),Z7746,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5764 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6484 u92 92) u116 116),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3214,(R Z7013 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4962 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1502 22),(R Z5956 u68 68),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2534 113),(R Z6620 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),Z5137,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,(R Z6083 u44 44),Z1789,Z1789⟩,⟨Z2806,(R Z6737 u68 68),Z2806,Z2806⟩,⟨Z3613,(R (R Z7431 u92 92) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5613 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R (R Z6276 u44 44) u83 83),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6883 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3827,(R (R Z7647 u44 44) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z251,(R (R Z4719 u48 48) u112 112),Z7768,Z251⟩,⟨(R u90 Z1265 90),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2330,(R Z6524 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7036,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,Z5004,Z459,Z459⟩,⟨(R u90 Z1538 90),(R Z5988 u68 68),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),Z6668,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7170 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z680,(R Z5162 u102 102),Z680,Z680⟩,⟨Z1821,(R Z6108 u83 83),Z1821,Z1821⟩,⟨(R u127 Z2852 127),(R Z6785 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,(R Z7458 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z761 15),Z5653,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2090,Z6319,Z2090,Z2090⟩,⟨Z3086,(R Z6928 u83 83),Z3086,Z3086⟩,⟨Z3864,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7684 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5662,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2107,Z6336,Z2107,Z2107⟩,⟨Z3109,Z6936,Z3109,Z3109⟩⟩,⟨⟨(R u22 Z264 22),Z4748,(R (R Z7788 u44 44) u116 116),(R u22 Z264 22)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z7062 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z481,Z5011,Z481,Z481⟩,⟨Z1553,(R Z5999 u68 68),Z1553,Z1553⟩,⟨Z2653,(R Z6676 u44 44),Z2653,Z2653⟩,⟨Z3451,(R Z7297 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z690,(R (R (R Z5174 u48 48) u106 106) u112 112),Z690,Z690⟩,⟨Z1846,(R Z6122 u92 92),Z1846,Z1846⟩,⟨(R Z2881 u24 24),(R Z6792 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,(R (R Z7480 u44 44) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4035 u48 48) u112 112),(R Z7707 u44 44),(R u1 Z40 1)⟩,⟨(R u22 Z1027 22),Z5716,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2154,(R Z6430 u44 44),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z6976 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4855 u48 48) u112 112),(R Z7816 u116 116),(R u15 Z318 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5845 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2372 u48 48),Z6564,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5037 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1659,(R Z6027 u68 68),Z1659,Z1659⟩,⟨(R u113 Z2727 113),Z6700,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R Z7349 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z712,Z5443,Z712,Z712⟩,⟨Z1917,(R Z6152 u44 44),Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z6830 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3721,Z7588,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z152,Z4424,(R Z7730 u116 116),Z152⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R Z5748 u48 48) u112 112),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2236,(R Z6464 u92 92),Z2236,Z2236⟩,⟨Z3197,Z6995,Z3197,Z3197⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4908,(R Z7850 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1481,(R (R Z5869 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6596,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7127,Z3318,Z3318⟩⟩,⟨⟨(R Z590 u44 44),Z5117,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1736,Z6059,Z1736,Z1736⟩,⟨(R u22 Z2768 22),(R Z6721 u68 68),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3561,(R Z7411 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z730 15),(R Z5591 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1946 u40 40),(R Z6250 u83 83),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2988 u26 26),(R (R Z6860 u68 68) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3773,(R Z7633 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4635 u48 48) u112 112),Z7757,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5779 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2300,Z6494,Z2300,Z2300⟩,⟨Z3220,(R Z7024 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z424 1),Z4983,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1510,(R (R Z5967 u68 68) u83 83),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z7158 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z646 79),Z5142,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R Z6089 u116 116),Z1799,Z1799⟩,⟨(R u63 Z2820 63),(R (R Z6745 u68 68) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,(R Z7439 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z749 79),Z5630,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6288 u83 83),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3050 127),Z6895,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3832,(R Z7656 u92 92),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z7688,(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z5679 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2130 u106 106),Z6343,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6945,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z275,Z4757,Z7804,Z275⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5815 u102 102),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2354,Z6540,Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R Z7070 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5022 u102 102) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6010 u44 44) u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6682 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R (R Z7320 u83 83) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z694,(R (R Z5179 u48 48) u112 112),Z694,Z694⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6817 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3672,(R Z7567 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4108 u48 48) u112 112),Z7711,(R u1 Z89 1)⟩,⟨Z1065,(R Z5723 u102 102),Z1065,Z1065⟩,⟨(R Z2210 u44 44),(R Z6438 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6980 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4869 u102 102) u106 106),(R Z7836 u44 44),(R u79 Z335 79)⟩,⟨Z1401,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6571,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7112 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5043 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6032,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6706 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3533,(R Z7356 u83 83),Z3533,Z3533⟩⟩,⟨⟨Z716,(R (R Z5469 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1922 u102 102),(R Z6159 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6835 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3735,Z7593,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,Z4468,(R Z7736 u44 44),Z163⟩,⟨Z1148,Z5752,Z1148,Z1148⟩,⟨Z2241,(R (R Z6474 u44 44) u92 92),Z2241,Z2241⟩,⟨Z3202,Z6999,Z3202,Z3202⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4917 u48 48) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1493,Z5882,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R Z6610 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z7132 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u92 92),Z5125,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z6067,(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,⟨Z2774,(R (R Z6726 u44 44) u68 68),Z2774,Z2774⟩,⟨Z3585,Z7422,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z735 15),Z5598,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2002 u40 40),(R Z6258 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R Z6873 u68 68),Z2992,Z2992⟩,⟨Z3797,(R Z7639 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4680 u48 48) u112 112),(R Z7761 u44 44),(R u65 Z233 65)⟩,⟨Z1254,Z5786,Z1254,Z1254⟩,⟨Z2312,Z6511,Z2312,Z2312⟩,⟨Z3224,(R Z7029 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),Z4991,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1520 22),(R Z5978 u68 68),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z7162,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z657 79),Z5146,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,Z6094,Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,Z7445,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5643 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6302 u92 92),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3061 127),Z6900,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3848,(R (R Z7664 u92 92) u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,Z7693,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z6402 u92 92),Z2135,Z2135⟩,⟨(R u63 Z3125 63),Z6967,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z4767,(R Z7808 u44 44),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1341,(R (R Z5824 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2358,(R Z6551 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7077 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z5027 u102 102),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6016 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u20 20),(R Z6687 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3463,(R (R Z7333 u83 83) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z702,(R (R Z5189 u48 48) u112 112),Z702,Z702⟩,⟨Z1892,Z6136,Z1892,Z1892⟩,⟨(R u104 Z2899 104),(R (R Z6821 u68 68) u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3686,(R (R Z7575 u92 92) u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4152,Z7722,(R u1 Z100 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5730,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2218,Z6448,Z2218,Z2218⟩,⟨(R u127 Z3165 127),Z6986,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4888 u106 106),(R Z7840 u116 116),(R u79 Z344 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5853 u48 48) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6582 u44 44),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7116 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z565,(R (R Z5052 u48 48) u112 112),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6043,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6711,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,(R Z7361 u83 83),Z3539,Z3539⟩⟩,⟨⟨Z720,(R (R (R Z5490 u48 48) u106 106) u112 112),Z720,Z720⟩,⟨Z1931,Z6164,Z1931,Z1931⟩,⟨(R u113 Z2956 113),(R Z6842 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3742,(R Z7609 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4539 u48 48) u112 112),(R Z7743 u44 44),(R Z167 u20 20)⟩,⟨(R u88 Z1158 88),(R Z5759 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2288,(R Z6480 u92 92),Z2288,Z2288⟩,⟨Z3211,Z7010,Z3211,Z3211⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4953,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1497,Z5938,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7136,Z3327,Z3327⟩⟩,⟨⟨Z618,(R Z5131 u106 106),Z618,Z618⟩,⟨Z1786,Z6079,Z1786,Z1786⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6730 u68 68),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨Z3594,(R Z7428 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z741 15),Z5605,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2009 104),(R Z6272 u83 83),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6880 u68 68),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3820,(R Z7643 u92 92),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4711 u48 48) u112 112),Z7765,Z244⟩,⟨(R Z1260 u26 26),(R Z5793 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2327,(R Z6521 u116 116),Z2327,Z2327⟩,⟨Z3228,Z7033,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z450 65),Z5001,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1532 90),(R (R Z5982 u68 68) u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2598 49),(R Z6664 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z7167 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z669,Z5156,Z669,Z669⟩,⟨Z1815,Z6099,Z1815,Z1815⟩,⟨(R u127 Z2847 127),(R Z6782 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R Z7450 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z758,(R (R Z5649 u48 48) u112 112),Z758,Z758⟩,⟨Z2086,Z6311,Z2086,Z2086⟩,⟨Z3071,(R Z6922 u83 83),Z3071,Z3071⟩,⟨Z3860,(R Z7676 u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4000,(R Z7702 u116 116),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z941 u20 20),(R (R Z5704 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2144,Z6410,Z2144,Z2144⟩,⟨(R u63 Z3136 63),(R Z6971 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4836,(R Z7812 u116 116),(R u15 Z305 15)⟩,⟨Z1364,Z5837,Z1364,Z1364⟩,⟨Z2368,(R Z6558 u116 116),Z2368,Z2368⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5032 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1629,(R Z6022 u68 68),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6692 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7343 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z707,Z5431,Z707,Z707⟩,⟨Z1897,Z6147,Z1897,Z1897⟩,⟨Z2912,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2912,Z2912⟩,⟨Z3701,Z7579,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4320,(R Z7726 u44 44),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),(R (R Z5739 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2225,(R Z6456 u92 92),Z2225,Z2225⟩,⟨Z3188,Z6990,Z3188,Z3188⟩⟩,⟨⟨Z354,(R (R Z4899 u48 48) u112 112),(R Z7845 u44 44),Z354⟩,⟨Z1468,(R (R Z5863 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6588,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7123 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z579,(R Z5095 u106 106),Z579,Z579⟩,⟨Z1730,(R Z6054 u92 92),Z1730,Z1730⟩,⟨(R u22 Z2757 22),(R Z6716 u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3553,(R (R Z7390 u44 44) u83 83),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5505 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1941,(R Z6242 u83 83),Z1941,Z1941⟩,⟨Z2977,(R Z6847 u68 68),Z2977,Z2977⟩,⟨Z3756,Z7629,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4605 u48 48) u102 102) u112 112),Z7747,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5769 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2292 u106 106),(R Z6486 u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3215,Z7014,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),Z4964,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R Z5958 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6622,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z7148,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z622 15),Z5138,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1791,(R Z6084 u44 44),Z1791,Z1791⟩,⟨(R u63 Z2808 63),(R Z6738 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3614,(R Z7432 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z745 79),Z5615,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2062 104),(R Z6280 u83 83),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R Z6889 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3828,(R Z7648 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u22 Z255 22),(R (R Z4720 u48 48) u112 112),(R Z7773 u116 116),(R u22 Z255 22)⟩,⟨(R u90 Z1267 90),(R (R Z5801 u102 102) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,Z6526,Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z7053 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z460,Z5007,Z460,Z460⟩,⟨(R u90 Z1539 90),(R Z5990 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2632 113),Z6670,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7171 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z682,(R Z5163 u102 102),Z682,Z682⟩,⟨Z1822,Z6110,Z1822,Z1822⟩,⟨Z2855,(R (R Z6788 u44 44) u68 68),Z2855,Z2855⟩,⟨Z3649,Z7462,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z763 15),(R Z5654 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2096,Z6326,Z2096,Z2096⟩,⟨(R Z3092 u44 44),(R (R Z6929 u83 83) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3866,(R (R Z7680 u44 44) u92 92),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R (R Z7685 u92 92) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R Z5668 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2108,(R Z6338 u116 116),Z2108,Z2108⟩,⟨(R Z3118 u116 116),(R Z6941 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u22 Z266 22),Z4749,Z7793,(R u22 Z266 22)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2347,Z6535,Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z7064 u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z5012 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6000 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R Z6678 u44 44) u116 116),Z2658,Z2658⟩,⟨Z3452,(R Z7298 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z691,(R Z5175 u106 106),Z691,Z691⟩,⟨(R u104 Z1849 104),(R Z6124 u92 92),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6806 u68 68) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3666,(R Z7481 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4036 u48 48) u112 112),Z7708,(R u1 Z42 1)⟩,⟨(R u22 Z1032 22),(R (R Z5718 u102 102) u106 106),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2155,(R Z6431 u44 44),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4857,Z7817,(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),(R Z5846 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2374 u48 48),Z6566,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3261 127),(R Z7107 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6028 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6702 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R (R Z7350 u83 83) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z713,(R (R Z5450 u48 48) u112 112),Z713,Z713⟩,⟨(R Z1918 u102 102),Z6155,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6831 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3722,Z7589,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z154,Z4432,(R Z7731 u116 116),Z154⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5749 u48 48) u112 112),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2237,(R Z6470 u92 92),Z2237,Z2237⟩,⟨Z3198,(R Z6996 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4910,Z7851,(R (R Z378 u24 24) u40 40)⟩,⟨Z1482,(R (R Z5870 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6599,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z7128,Z3319,Z3319⟩⟩,⟨⟨Z595,(R Z5120 u106 106),Z595,Z595⟩,⟨Z1737,Z6062,Z1737,Z1737⟩,⟨(R u22 Z2769 22),(R Z6722 u68 68),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3575,Z7413,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5594 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1950 u40 40),(R Z6254 u83 83),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2989 u26 26),(R Z6861 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3774,(R Z7635 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4636 u48 48) u112 112),Z7758,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5783 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2302,Z6495,Z2302,Z2302⟩,⟨Z3221,Z7026,Z3221,Z3221⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4987 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1514 22),(R (R Z5968 u68 68) u83 83),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2544 49),(R Z6654 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7159,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z5143,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,(R Z6090 u116 116),Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R Z6746 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R Z7441 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z750 79),(R Z5633 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6290 u83 83),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R Z6896 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3842,(R (R Z7657 u92 92) u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7689,(R u1 Z12 1)⟩,⟨(R Z810 u112 112),(R (R Z5683 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z2131 u106 106),Z6344,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6959 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z4761 u106 106),(R Z7805 u116 116),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1333 90),(R Z5816 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2355,Z6546,Z2355,Z2355⟩,⟨(R u127 Z3249 127),Z7071,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z5023 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6011 u44 44) u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u20 20),(R Z6683 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3458,(R Z7322 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R Z5183 u48 48) u112 112),Z695,Z695⟩,⟨Z1873,Z6131,Z1873,Z1873⟩,⟨(R u104 Z2888 104),(R (R Z6818 u68 68) u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3677,(R Z7568 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,Z7719,(R u1 Z90 1)⟩,⟨Z1069,(R Z5724 u102 102),Z1069,Z1069⟩,⟨(R Z2212 u44 44),(R Z6440 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6981 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4872 u48 48) u102 102) u112 112),(R Z7837 u116 116),(R u79 Z340 79)⟩,⟨Z1404,(R Z5850 u106 106),Z1404,Z1404⟩,⟨(R (R Z2397 u106 106) u112 112),Z6572,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7113 u44 44) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5047 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6038 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6707 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3534,(R (R Z7357 u44 44) u83 83),Z3534,Z3534⟩⟩,⟨⟨Z717,(R (R (R Z5477 u48 48) u102 102) u112 112),Z717,Z717⟩,⟨Z1923,(R Z6160 u116 116),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3737,(R Z7594 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4476,Z7739,(R Z164 u20 20)⟩,⟨(R Z1151 u24 24),(R Z5753 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2276,(R (R Z6475 u44 44) u92 92),Z2276,Z2276⟩,⟨Z3203,Z7000,Z3203,Z3203⟩⟩,⟨⟨(R u88 Z393 88),Z4918,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1494,Z5922,Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z6611 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z5127,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨Z2781,(R Z6727 u68 68),Z2781,Z2781⟩,⟨Z3589,(R Z7423 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z737 15),(R Z5599 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2004 104),(R Z6259 u83 83),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z2995 90),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3799,(R (R Z7640 u92 92) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4696 u48 48) u112 112),(R Z7762 u44 44),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R (R Z5789 u102 102) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,(R Z6514 u44 44),Z2318,Z2318⟩,⟨Z3225,(R Z7030 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z446 65),Z4997,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1527 90),(R Z5979 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3395,(R Z7163 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),Z5147,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,Z6095,Z1811,Z1811⟩,⟨(R u127 Z2840 127),(R (R Z6768 u68 68) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3635,Z7447,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z754 79),Z5646,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6304 u92 92),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3062 127),(R Z6917 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3849,(R Z7665 u92 92),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7694 u116 116),(R u65 Z28 65)⟩,⟨Z937,(R (R Z5698 u48 48) u112 112),Z937,Z937⟩,⟨Z2141,(R Z6404 u92 92),Z2141,Z2141⟩,⟨(R u63 Z3126 63),(R Z6968 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),(R (R Z4809 u48 48) u112 112),(R (R Z7809 u44 44) u116 116),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨Z1343,(R (R Z5828 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2365,(R Z6552 u44 44),Z2365,Z2365⟩,⟨(R u127 Z3253 127),Z7078,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,(R Z5028 u102 102),Z512,Z512⟩,⟨Z1606,(R (R Z6018 u68 68) u116 116),Z1606,Z1606⟩,⟨Z2700,(R Z6688 u44 44),Z2700,Z2700⟩,⟨Z3464,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z704,Z5190,Z704,Z704⟩,⟨Z1893,Z6139,Z1893,Z1893⟩,⟨(R u88 Z2900 88),(R (R Z6823 u68 68) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3688,(R Z7576 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u106 106),(R Z7723 u44 44),(R u1 Z103 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5733 u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2219,(R Z6450 u92 92),Z2219,Z2219⟩,⟨(R u127 Z3166 127),(R Z6987 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4890 u48 48) u112 112),(R Z7841 u116 116),(R u79 Z346 79)⟩,⟨Z1447,(R (R Z5857 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2401,(R Z6583 u44 44),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7117 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z567,(R (R Z5053 u48 48) u112 112),Z567,Z567⟩,⟨Z1712,Z6051,Z1712,Z1712⟩,⟨Z2750,Z6712,Z2750,Z2750⟩,⟨Z3540,(R Z7368 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z721,(R Z5492 u106 106),Z721,Z721⟩,⟨Z1932,Z6166,Z1932,Z1932⟩,⟨(R u113 Z2958 113),(R (R Z6843 u44 44) u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3745,Z7611,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4540 u48 48) u112 112),Z7744,Z194⟩,⟨(R u88 Z1159 88),(R Z5761 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6482 u92 92) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3212,(R Z7011 u44 44),Z3212,Z3212⟩⟩,⟨⟨Z406,Z4954,Z406,Z406⟩,⟨Z1499,(R Z5954 u68 68),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6618 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7141,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5134 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1787,Z6080,Z1787,Z1787⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z6733 u68 68),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,⟨Z3595,(R (R Z7429 u44 44) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z742 79),Z5607,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2010 104),(R (R Z6274 u44 44) u83 83),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R (R Z6881 u68 68) u116 116),Z3018,Z3018⟩,⟨Z3823,(R Z7644 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4712 u48 48) u112 112),(R Z7766 u116 116),Z247⟩,⟨(R u90 Z1262 90),(R (R Z5796 u102 102) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2328,(R Z6522 u116 116),Z2328,Z2328⟩,⟨Z3229,(R Z7034 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z452 65),Z5002,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1533 90),(R (R Z5984 u68 68) u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2607 49),Z6666,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,Z7168,Z3417,Z3417⟩⟩,⟨⟨Z671,(R (R Z5158 u102 102) u106 106),Z671,Z671⟩,⟨Z1817,Z6100,Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z6783 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,Z7451,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z759 15),Z5650,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2087,Z6312,Z2087,Z2087⟩,⟨Z3073,(R Z6923 u83 83),Z3073,Z3073⟩,⟨Z3861,(R Z7677 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4004,Z7703,(R u1 Z36 1)⟩,⟨Z1023,(R Z5708 u102 102),Z1023,Z1023⟩,⟨Z2145,Z6411,Z2145,Z2145⟩,⟨(R u63 Z3137 63),(R Z6972 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4838,Z7813,(R u15 Z308 15)⟩,⟨Z1366,(R Z5838 u106 106),Z1366,Z1366⟩,⟨(R Z2369 u48 48),(R Z6559 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3257 127),Z7103,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5034,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R Z6023 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2712 49),Z6694,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3500,(R Z7344 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z708,Z5432,Z708,Z708⟩,⟨Z1911,Z6148,Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R (R Z6827 u68 68) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,Z7584,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4332,(R Z7727 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R u22 Z1086 22),(R (R Z5743 u48 48) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2229,(R Z6458 u92 92),Z2229,Z2229⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨Z364,(R (R Z4900 u48 48) u112 112),(R (R Z7846 u44 44) u116 116),Z364⟩,⟨Z1470,(R (R Z5864 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6591 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7124,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z582,(R (R Z5098 u48 48) u112 112),Z582,Z582⟩,⟨Z1733,(R Z6055 u92 92),Z1733,Z1733⟩,⟨(R u22 Z2763 22),(R Z6718 u68 68),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3555,(R Z7393 u83 83),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z727 15),Z5507,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1942,(R Z6244 u83 83),Z1942,Z1942⟩,⟨Z2982,(R (R Z6851 u44 44) u68 68),Z2982,Z2982⟩,⟨Z3763,(R Z7630 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z4608 u48 48) u102 102) u112 112),(R Z7754 u44 44),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2293 u112 112),(R Z6487 u92 92),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3217,Z7015,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z415 1),Z4979,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R Z5959 u68 68),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6623,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7149 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),(R Z5139 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,Z6086,Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R Z6739 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,(R Z7433 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2063 104),(R (R Z6282 u83 83) u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3037 63),Z6890,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3829,(R (R Z7649 u92 92) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4738,Z7774,(R u22 Z261 22)⟩,⟨(R u90 Z1268 90),(R Z5802 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z6527,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z466,(R (R Z5008 u48 48) u112 112),Z466,Z466⟩,⟨Z1542,(R Z5991 u68 68),Z1542,Z1542⟩,⟨(R u113 Z2634 113),Z6672,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,Z7172,Z3436,Z3436⟩⟩,⟨⟨Z686,(R Z5165 u106 106),Z686,Z686⟩,⟨Z1828,Z6112,Z1828,Z1828⟩,⟨Z2859,(R Z6789 u68 68),Z2859,Z2859⟩,⟨Z3651,(R Z7465 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z764 15),(R Z5656 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2099,Z6328,Z2099,Z2099⟩,⟨(R Z3094 u44 44),(R Z6930 u83 83),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3868,(R (R Z7681 u44 44) u92 92),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R (R Z7686 u92 92) u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z5671,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2109,(R Z6340 u116 116),Z2109,Z2109⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6943 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u22 Z267 22),Z4750,(R Z7794 u116 116),(R u22 Z267 22)⟩,⟨(R u90 Z1324 90),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,Z6538,Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R Z7066 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5017 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2659,(R (R Z6679 u44 44) u116 116),Z2659,Z2659⟩,⟨Z3454,(R (R Z7302 u44 44) u83 83),Z3454,Z3454⟩⟩,⟨⟨Z692,(R Z5176 u106 106),Z692,Z692⟩,⟨(R u104 Z1855 104),Z6126,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6807 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3668,Z7485,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4105 u48 48) u112 112),(R Z7709 u116 116),(R u1 Z44 1)⟩,⟨Z1063,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1063,Z1063⟩,⟨Z2156,Z6435,Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z6978 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4858,(R Z7833 u44 44),(R u79 Z328 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2384,Z6567,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7108 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5040 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6703 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3530,(R Z7351 u83 83),Z3530,Z3530⟩⟩,⟨⟨Z714,(R Z5457 u106 106),Z714,Z714⟩,⟨(R Z1919 u102 102),Z6156,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6833 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3724,Z7591,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4456 u48 48) u112 112),Z7732,Z159⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5750,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2238,(R Z6472 u92 92),Z2238,Z2238⟩,⟨Z3200,Z6997,Z3200,Z3200⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4912 u102 102),(R Z7852 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,(R (R Z5871 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7129,Z3320,Z3320⟩⟩,⟨⟨Z604,(R (R Z5123 u48 48) u112 112),Z604,Z604⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z6063,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨(R u22 Z2772 22),(R Z6723 u68 68),(R u22 Z2772 22),(R u22 Z2772 22)⟩,⟨Z3578,Z7414,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),Z5596,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R Z6255 u83 83),Z1977,Z1977⟩,⟨(R Z2990 u26 26),(R Z6870 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3793,(R Z7637 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7759 u44 44),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5784 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2303,Z6503,Z2303,Z2303⟩,⟨Z3222,(R Z7027 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z434 65),Z4988,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1515 22),(R Z5970 u68 68),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),(R Z6655 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7160 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5144 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1801,(R Z6091 u116 116),Z1801,Z1801⟩,⟨Z2829,(R Z6747 u68 68),Z2829,Z2829⟩,⟨Z3620,Z7443,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6292 u83 83),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3056 127),(R Z6898 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3843,(R (R Z7662 u44 44) u92 92),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7691,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),Z6348,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6960,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4764 u48 48) u112 112),Z7806,(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5817 u106 106),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2356,Z6547,Z2356,Z2356⟩,⟨(R u127 Z3250 127),Z7072,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z5024 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6012 u44 44) u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u20 20),(R Z6684 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3460,(R Z7331 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z696,(R (R Z5187 u48 48) u112 112),Z696,Z696⟩,⟨Z1874,Z6132,Z1874,Z1874⟩,⟨(R u88 Z2889 88),(R (R Z6819 u68 68) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3680,(R Z7570 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R Z7720 u116 116),(R u1 Z91 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5725 u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2214 u44 44),Z6442,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z6982,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4879 u48 48) u112 112),Z7838,(R u79 Z341 79)⟩,⟨Z1413,(R Z5851 u106 106),Z1413,Z1413⟩,⟨(R (R Z2398 u102 102) u112 112),Z6579,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7114 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5050,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6039 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6708 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R (R Z7359 u83 83) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z718,(R Z5478 u102 102),Z718,Z718⟩,⟨Z1929,Z6162,Z1929,Z1929⟩,⟨(R u113 Z2953 113),(R Z6837 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3739,Z7595,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4500 u48 48) u112 112),Z7740,(R Z165 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z5754 u102 102) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2277,(R (R Z6476 u44 44) u92 92),Z2277,Z2277⟩,⟨Z3208,Z7005,Z3208,Z3208⟩⟩,⟨⟨(R u104 Z394 104),Z4919,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1495,Z5930,Z1495,Z1495⟩,⟨(R u49 Z2522 49),(R Z6612 u44 44),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,(R Z7134 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z5128,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1770,Z6072,Z1770,Z1770⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z6728 u68 68) u116 116),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3591,(R Z7424 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z738 15),Z5600,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2006 104),(R Z6260 u83 83),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z2998 90),(R (R Z6876 u44 44) u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3800,(R Z7641 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4708,(R Z7763 u116 116),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),(R Z5791 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2319,(R Z6515 u44 44),Z2319,Z2319⟩,⟨Z3226,(R Z7031 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4998 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1529,(R Z5980 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2595 49),(R Z6662 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z7165 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R Z5148 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z6096,Z1812,Z1812⟩,⟨(R u127 Z2841 127),(R Z6780 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,(R Z7448 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5647 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3854,(R (R Z7673 u44 44) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,Z7695,(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5702 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2142,Z6406,Z2142,Z2142⟩,⟨(R u63 Z3127 63),Z6969,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,Z4827,(R Z7810 u44 44),Z300⟩,⟨Z1350,(R (R Z5832 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2366,Z6555,Z2366,Z2366⟩,⟨(R u127 Z3254 127),(R Z7079 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5029 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1627 u24 24),(R (R Z6019 u68 68) u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6690 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,(R (R Z7339 u83 83) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z705,Z5191,Z705,Z705⟩,⟨Z1894,Z6140,Z1894,Z1894⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3697,(R Z7577 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4176 u48 48) u112 112),(R (R Z7724 u44 44) u116 116),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2223,(R Z6454 u92 92),Z2223,Z2223⟩,⟨Z3177,Z6988,Z3177,Z3177⟩⟩,⟨⟨Z349,(R (R Z4894 u48 48) u112 112),Z7842,Z349⟩,⟨Z1452,(R (R Z5858 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6584 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z7118,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z573,Z5054,Z573,Z573⟩,⟨Z1723,Z6052,Z1723,Z1723⟩,⟨Z2753,(R Z6713 u68 68),Z2753,Z2753⟩,⟨Z3542,(R Z7386 u83 83),Z3542,Z3542⟩⟩,⟨⟨Z722,(R (R Z5503 u48 48) u112 112),Z722,Z722⟩,⟨Z1933,Z6168,Z1933,Z1933⟩,⟨Z2961,(R Z6844 u68 68),Z2961,Z2961⟩,⟨Z3746,Z7621,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4576 u48 48) u112 112),(R Z7745 u116 116),(R u1 Z200 1)⟩,⟨(R Z1181 u83 83),Z5763,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6483 u92 92) u116 116),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3213,Z7012,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z408 1),Z4955,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z5955 u68 68),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6619 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7142 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z620 15),Z5136,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1788,(R Z6082 u44 44),Z1788,Z1788⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R Z6736 u68 68) u92 92),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,⟨Z3596,(R Z7430 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z743 79),(R Z5608 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2013 104),(R (R Z6275 u44 44) u83 83),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3019 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3826,(R Z7646 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z4716 u48 48) u112 112),(R Z7767 u116 116),(R u22 Z250 22)⟩,⟨(R u90 Z1264 90),(R (R Z5797 u102 102) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2329,(R Z6523 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7035 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,(R Z5003 u102 102),Z455,Z455⟩,⟨Z1536,(R Z5986 u68 68),Z1536,Z1536⟩,⟨(R u49 Z2609 49),Z6667,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,Z7169,Z3418,Z3418⟩⟩,⟨⟨Z676,(R (R (R Z5161 u48 48) u102 102) u112 112),Z676,Z676⟩,⟨Z1818,(R Z6106 u83 83),Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R Z6784 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,Z7452,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z760 15),Z5652,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2089,Z6316,Z2089,Z2089⟩,⟨Z3082,(R (R Z6927 u44 44) u83 83),Z3082,Z3082⟩,⟨Z3863,(R (R Z7678 u44 44) u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,Z7704,(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R (R Z5713 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2146,Z6412,Z2146,Z2146⟩,⟨(R u63 Z3138 63),(R Z6973 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4845 u48 48) u112 112),Z7814,(R u15 Z309 15)⟩,⟨Z1383,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1383,Z1383⟩,⟨(R Z2370 u48 48),(R Z6560 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3258 127),(R Z7104 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5035,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1631 u24 24),(R Z6024 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),Z6695,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3503,(R Z7345 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z710,(R Z5436 u106 106),Z710,Z710⟩,⟨Z1912,(R Z6150 u44 44),Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R (R Z6828 u68 68) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,(R Z7585 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4356 u48 48) u112 112),Z7728,Z146⟩,⟨(R u22 Z1096 22),Z5746,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2230,(R Z6462 u92 92),Z2230,Z2230⟩,⟨Z3195,Z6992,Z3195,Z3195⟩⟩,⟨⟨(R Z375 u40 40),Z4902,(R Z7848 u44 44),(R Z375 u40 40)⟩,⟨Z1471,(R (R Z5865 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u112 112),(R Z7125 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z587 u44 44),Z5115,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1734,(R Z6056 u92 92),Z1734,Z1734⟩,⟨(R u22 Z2766 22),(R (R Z6719 u68 68) u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3559,(R Z7394 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),Z5587,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,(R (R Z6246 u83 83) u92 92),Z1943,Z1943⟩,⟨Z2986,(R Z6854 u68 68),Z2986,Z2986⟩,⟨Z3765,(R Z7631 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4620 u102 102),Z7755,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z5772 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6490 u92 92),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3218,(R Z7022 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z421 1),Z4981,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u22 Z1508 22),(R Z5960 u68 68),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6624,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3359,Z7150,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),Z5140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,Z6087,Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z6742 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z7434,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z747 79),(R Z5623 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2066 104),(R (R Z6284 u83 83) u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3830,(R Z7650 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z262,Z4740,Z7783,Z262⟩,⟨(R Z1287 u81 81),(R (R (R Z5803 u48 48) u102 102) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2343,Z6528,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7057 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,Z5009,Z472,Z472⟩,⟨(R u90 Z1545 90),(R Z5992 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6674 u44 44),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3437,(R (R Z7295 u83 83) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z688,(R (R Z5168 u48 48) u112 112),Z688,Z688⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨Z2860,(R (R Z6790 u68 68) u116 116),Z2860,Z2860⟩,⟨Z3661,Z7466,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5659 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R Z6330 u44 44),Z2104,Z2104⟩,⟨(R Z3096 u44 44),Z6933,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3873,(R (R Z7682 u92 92) u116 116),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29363 ok29363)
