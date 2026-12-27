import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s29386 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277149) (lf 134151828045866) (lf 90117)) (node (lf 1237135) (lf 10939727968) (lf 1237135) (lf 1237135)) (node (lf 15503777927) (lf 13690994728) (lf 15503777927) (lf 15503777927)) (node (lf 7852679251) (lf 14966734898) (lf 7852679251) (lf 7852679251))) (node (node (lf 22541666164741) (lf 878287698908119056) (lf 9003056058540317540434) (lf 22541666164741)) (node (lf 58827831894059) (lf 9297969740255699828752) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668972421186) (lf 918836590779252790) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 1099000917913403462) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973581) (lf 927848736091652124) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 8053391384) (lf 31339638579221) (lf 31339638579221)) (node (lf 8657838173) (lf 113256140816462) (lf 8657838173) (lf 8657838173)) (node (lf 3187075) (lf 1098953083654602760) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 981891933365026870) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 783712103512260636) (lf 66524816023593) (lf 66524816023593)) (node (lf 62129454227497) (lf 1004418175020449804) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506479) (lf 93469494558756) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3391851) (lf 12348915768) (lf 1204363)) (node (lf 12953329821) (lf 927820693310210064) (lf 12953329821) (lf 12953329821)) (node (lf 129207314784459) (lf 119854821228584) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 891817741928415288) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 981874338628845584) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 8855301925681393827856) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672326) (lf 981886981401952314) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020102025499227553884) (lf 6124949611188743929864) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570207763) (lf 107215269134376) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 1080963973643681816) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876163) (lf 138546787582048) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 747674511205515276) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 1135009371618508858) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 112160655720476) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181262891) (lf 860280998322323492) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8560280143281303289912) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 702640713149677584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120960038027404) (lf 1080959575597432878) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443547829) (lf 14966997074) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731940491) (lf 107214866432024) (lf 9731940491) (lf 9731940491)) (node (lf 1974447) (lf 1134986279256768528) (lf 1974447) (lf 1974447)) (node (lf 138003407790235) (lf 1135012667535835200) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 738665112927502344) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944596496403) (lf 878301994572759086) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 113263388508184) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 860280996443275272) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 134149814779916) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 119860458971226) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 9298239962830412316700) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 105014367191076) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 765703203366191142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 14764834908) (lf 4765048839)) (node (lf 22542605918217) (lf 918829991159250960) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 1080976072835465268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259515496) (lf 122609103093828) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154239499) (lf 138549404860440) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 981870486713761816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832853149) (lf 1135020369486250062) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 9002839845076273135624) (lf 2105473) (lf 2105473))) (node (node (lf 12147925125) (lf 878304193998700596) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 1135026961187029016) (lf 31339772813353) (lf 31339772813353)) (node (lf 7986798631) (lf 1004418174752014344) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 108861583835156) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 1135020366734786638) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 864793387331960872) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 860285396771553322) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 1044926379994939430) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 11945934898) (lf 155659)) (node (lf 8191210140627507527822) (lf 131952335061104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 113255469662248) (lf 15637995657) (lf 15637995657)) (node (lf 8255332403) (lf 1004411580500721714) (lf 8255332403) (lf 8255332403))) (node (node (lf 9740061028098481635332) (lf 878300893047848976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 819734303461523472) (lf 11745452171) (lf 11745452171)) (node (lf 1810643) (lf 1080976072969682998) (lf 1810643) (lf 1810643)) (node (lf 16846250203) (lf 1099000918181838922) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214731789) (lf 89620667432988) (lf 2214731789) (lf 2214731789)) (node (lf 64324987412501) (lf 1080959575597105176) (lf 64324987412501) (lf 64324987412501)) (node (lf 876645) (lf 9298239990318203011150) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 666609715228344332) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 864793393975787578) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532897460) (lf 8855247889082935050268) (lf 105565532897460) (lf 105565532897460)) (node (lf 13282196222757368004648) (lf 1004396185324437524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309875) (lf 101166076067876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3309933) (lf 990893079265837112) (lf 1597587)) (node (lf 303139) (lf 1080943082922508304) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 138546787385384) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 945860937456959544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 1080953530431176720) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 112159850414096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 112163071721536) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 8117197971152999383048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 119857706909736) (lf 5570453523) (lf 5570453523)) (node (lf 1098979476296319140) (lf 981886979388424216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892547) (lf 122606687084582) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 6789203536828359393292) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 14698373275) (lf 14698373275)) (node (lf 855786745484361882) (lf 112160655999004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846250187) (lf 860288694903832612) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 134151425392676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 13556596804) (lf 10000375941)) (node (lf 1368103) (lf 783705503087001616) (lf 1368103) (lf 1368103)) (node (lf 5302214671) (lf 7084369478396991160372) (lf 5302214671) (lf 5302214671)) (node (lf 8121147479) (lf 15571083368) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 107215269134360) (lf 10537279629) (lf 10537279629)) (node (lf 1581201) (lf 9298140877041540218896) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029609626) (lf 9298140903429819285568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 747672309497905160) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 131955086458904) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 860288693024784392) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 6567779561946705330196) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 13690994755) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253865320504) (lf 95663954444328) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449927759) (lf 1004400584578973734) (lf 7449927759) (lf 7449927759)) (node (lf 3162443) (lf 7453313359374526644262) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 16375513196) (lf 13355786375)) (node (lf 57727112241161) (lf 783705506442493968) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510206993) (lf 8855364995867386429492) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710125199416) (lf 122610311200836) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 5301985295) (lf 5301985295)) (node (lf 133602945179827) (lf 1134992876326060056) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353229) (lf 13691191382) (lf 16980353229) (lf 16980353229)) (node (lf 8658067521) (lf 115457848393736) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910023) (lf 981891933230809140) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 131949449314328) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 1098983321566609416) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 127553281785876) (lf 3162407) (lf 3162407))) (node (node (lf 516119) (lf 10939531350) (lf 516119) (lf 516119)) (node (lf 1459221259480481796) (lf 102262634922024) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211049) (lf 14966669354) (lf 7584211049) (lf 7584211049)) (node (lf 3342675) (lf 97867943788586) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 127555295051826) (lf 1138821)) (node (lf 6509830173) (lf 702640708586242064) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 113257751363624) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 1004418177570586674) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174032212100) (lf 878307490117713936) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 837748701299949584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400341) (lf 100063611977782) (lf 16443400341) (lf 16443400341)) (node (lf 2072701) (lf 1098993770618060882) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 1134996726765027356) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 112162266054680) (lf 64324987297813) (lf 64324987297813)) (node (lf 843843) (lf 138546787385430) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 738667309266403340) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 3959660571) (lf 3959660571)) (node (lf 12886417588) (lf 918839887569354780) (lf 12886417588) (lf 12886417588)) (node (lf 131957033582820) (lf 122605479165972) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 7748461263454904713252) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 7453376419664914595896) (lf 1409359877)) (node (lf 1351843) (lf 6420169578360718196752) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 8855247898978539700270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101522781798452) (lf 1099000916973879352) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 16040452267) (lf 112159850692624) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 927847082126590016) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105000128732) (lf 6789068426640514777096) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161191059) (lf 131948911853603) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 112163071459352) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 122608834625599) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 7305739392490930634764) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 107215269396544) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 927827293198991388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727060930667) (lf 122606552907812) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1098968476817063972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3219847) (lf 884804) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 112159850037264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 918839889179967540) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798647) (lf 16376127604) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479093893) (lf 10939449368) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1080943083460100112) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 1080969471739166784) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 6789167505832317108232) (lf 2056415) (lf 2056415))) (node (node (lf 10182836931262867980292) (lf 107214061355054) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 1080977167783411736) (lf 135801968418967) (lf 135801968418967)) (node (lf 134155989721252) (lf 14966390792) (lf 134155989721252) (lf 134155989721252)) (node (lf 3359007) (lf 93468420816916) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 138552156323875) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 112162266054696) (lf 17248559289) (lf 17248559289)) (node (lf 16175194347) (lf 91265841004582) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 11140628518) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355901063) (lf 107214061027363) (lf 120953527566404) (lf 13355901063)) (node (lf 57728185999369) (lf 7084360451406527102992) (lf 57728185999369) (lf 57728185999369)) (node (lf 184724396556304) (lf 1135006070466068532) (lf 184724396556304) (lf 184724396556304)) (node (lf 8389615707) (lf 14966161476) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 102258474024984) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135028616763637916) (lf 119860458618970) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 134149546344456) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838659591) (lf 107214464286772) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136281) (lf 864776894657396764) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 1004393985764278284) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 6789149506826970382372) (lf 3424553) (lf 3424553))) (node (node (lf 1319063) (lf 138549404860502) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 981890277923356712) (lf 56630687948871) (lf 56630687948871)) (node (lf 8657969257) (lf 1004411579963850794) (lf 8657969257) (lf 8657969257)) (node (lf 3539287) (lf 8560118005998136262698) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 108863999754296) (lf 1138823)) (node (lf 4362346513) (lf 819734300642705424) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 8053768232) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 927831143100301328) (lf 2885787659) (lf 2885787659)) (node (lf 1351821) (lf 7600923328666862616592) (lf 1351821) (lf 1351821)) (node (lf 16443482261) (lf 864793389479493690) (lf 16443482261) (lf 16443482261)) (node (lf 70926889558125) (lf 1099000919389798492) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 720655664502898824) (lf 102265520603176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517816152213) (lf 864791188308672536) (lf 99517816152213) (lf 99517816152213)) (node (lf 106994141370981130044981282) (lf 9298239996915272777818) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 91268860657676) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 107214866743354) (lf 10537361555) (lf 10537361555)) (node (lf 67623924883483) (lf 8855301932278463594524) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315742795) (lf 1004423673115541524) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 9002839860469435924516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 909828287046959160) (lf 2483134469)) (node (lf 1351717) (lf 918820095554453520) (lf 1351717) (lf 1351717)) (node (lf 14765629642) (lf 927853685101936686) (lf 14765629642) (lf 14765629642)) (node (lf 16443662517) (lf 1826884) (lf 16443662517) (lf 16443662517))) (node (node (lf 1206973497100812292) (lf 10939072536) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403384971431) (lf 9298086833846011674640) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 981890277923536960) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 90169080578056) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 13087211560) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 105559559241752) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 1004384089891045384) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 9002839847275296391180) (lf 3293461) (lf 3293461))) (node (node (lf 85837127537679366701088780) (lf 1135014321366990912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 981870488727535644) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 1004413778584485924) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293509) (lf 1098968476817391652) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 120959835799626) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1080943082922639376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 864790092555223092) (lf 131405532717199) (lf 131405532717199)) (node (lf 135805928259766) (lf 108858027065412) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1171471) (lf 13087014936) (lf 1171471) (lf 1171471)) (node (lf 32439284424723) (lf 783712100156669976) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567305453124927516) (lf 981897982155374670) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1958111) (lf 828737102790721544) (lf 1958111) (lf 1958111))) (node (node (lf 12147925139) (lf 107214061436974) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 8053768216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274567) (lf 891817738707189768) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 101165002326036) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489035404) (lf 113260637192270) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581699) (lf 100062001020968) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 1004418176765280294) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 127554489745446) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13745036271623) (lf 119859854393379) (lf 134148204101700) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 8043591143241168617488) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63228026216531) (lf 98964100350004) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255266875) (lf 1004423676470984774) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 13892968591) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 5771690008) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778327) (lf 138552156323936) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 9002920909869565952008) (lf 17249050817) (lf 17249050817))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 85768349745180) (lf 31339638497305) (lf 31339638497305)) (node (lf 1908841) (lf 14966423564) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867))) (node (node (lf 1269911) (lf 1135026963804553306) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1135012667535654952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541480) (lf 1099000916034355242) (lf 140753663541480) (lf 140753663541480)) (node (lf 3473755) (lf 111062083518506) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 101167015591986) (lf 155653)) (node (lf 1826967) (lf 13087211616) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 131955086458920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852679219) (lf 105015306387506) (lf 7852679219) (lf 7852679219))) (node (node (lf 22541666230281) (lf 89619861667856) (lf 1044956067077619804) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 918834389205827600) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 864791192066850870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980598971) (lf 1004418179181199434) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973577) (lf 107212853395484) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864371) (lf 138546786926616) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321697) (lf 113257751511118) (lf 6510321697) (lf 6510321697)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 100066497658934) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 918833290499489820) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642281) (lf 1099000914021089292) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 8560054952304818077732) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3178861) (lf 134152767569976) (lf 1335435)) (node (lf 12953329809) (lf 79170608758800) (lf 12953329809) (lf 12953329809)) (node (lf 120410282221707) (lf 1135026961187029032) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867123) (lf 1004411580903374904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 981891930814890000) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 864770301345923088) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856248672278) (lf 927853686309896256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025498824900700) (lf 6789032397843495747592) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3422740499) (lf 13691543592) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 100063611633688) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876131) (lf 1135039055815180400) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 9002758782482003574796) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 981896879422521372) (lf 138001260109995) (lf 138001260109995)) (node (lf 109412288176133265261412394) (lf 1004396186398179364) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375425) (lf 120957285662756) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 1044936275868319800) (lf 9463472261)) (node (lf 12148056197) (lf 8855139796094808195088) (lf 12148056197) (lf 12148056197)) (node (lf 14765629580) (lf 1080959575597514798) (lf 14765629580) (lf 14765629580)) (node (lf 1135041812513980596) (lf 14764728412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 105557411520536) (lf 10537246859) (lf 10537246859)) (node (lf 12953444497) (lf 981863890047156240) (lf 12953444497) (lf 12953444497)) (node (lf 9224371956933029675210) (lf 981890278326222912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 9002749773083725561864) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029715) (lf 837765199141748782) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 13690912792) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 1004396184519131144) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 1044912086343778316) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 119860459233370) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1134992876326813724) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 122606553235492) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 97867675353126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 134155183489116) (lf 9597689991)) (node (lf 57727112241189) (lf 7600842263873569800208) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 112162266611764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515448) (lf 115455096930372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301723147) (lf 138551552344088) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 85768349646872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766861) (lf 119860458373206) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067577) (lf 9127362568) (lf 8658067577) (lf 8658067577))) (node (node (lf 810733704834072708) (lf 112163273736244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813337) (lf 131948912312344) (lf 31339772813337) (lf 31339772813337)) (node (lf 6912794663) (lf 1004423672310235144) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 111060607123476) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 1135020368882270286) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 112162668757032) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 828755794152849450) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 1098969576328691750) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 108863597101106) (lf 286739)) (node (lf 2214830105) (lf 1135039058432458864) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 981897974504865832) (lf 1908873) (lf 1908873)) (node (lf 7718199347) (lf 909832140035276850) (lf 7718199347) (lf 7718199347))) (node (node (lf 9740061028098951421956) (lf 819744752043212816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15772016811) (lf 819734305072136208) (lf 15772016811) (lf 15772016811)) (node (lf 2007251) (lf 112162400829494) (lf 2007251) (lf 2007251)) (node (lf 16846250171) (lf 1004423677276291154) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035172900632860393480) (lf 107212853477404) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 95665565057048) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 119853210615894) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 9002677717688710758412) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 878307492936286266) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105565532897460) (lf 810733702887145500) (lf 105565532897460) (lf 105565532897460)) (node (lf 13282196226605860028456) (lf 1004403881905946644) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326259) (lf 828752495953510436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 1044936275599589432) (lf 7158066364012550996100)) (node (lf 319523) (lf 79172890460176) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 131949449314344) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681444) (lf 1004418177973239864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 1080971122617221136) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 981896878617214992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978131) (lf 1080976073640771648) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946164) (lf 8559919828922833928200) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10134659219) (lf 119859854393384) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 102261024309272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892515) (lf 122607895044152) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 97865930522636) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 107215269314624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078634) (lf 1135019266753396764) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846250155) (lf 1004403882979688484) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 990882084149559332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 14093533252) (lf 11074117765)) (node (lf 30239724216359) (lf 810727101253877776) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 819754096281436212) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 884799) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 13691543576) (lf 112710479126669) (lf 112710479126669)) (node (lf 1974465) (lf 1080943082923098128) (lf 1974465) (lf 1974465)) (node (lf 9224371956382669815962) (lf 1080969471202164800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 8560036922513145774088) (lf 2105535) (lf 2105535))) (node (node (lf 10182728842672787832836) (lf 112161864310830) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 13691191320) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443580645) (lf 1004403881100640264) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 6789140490831622602772) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 13691805792) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 95665565057064) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927727) (lf 860288695038050342) (lf 7449927727) (lf 7449927727)) (node (lf 3195211) (lf 8560118003799113007142) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208351879) (lf 89619861889040) (lf 1044943972181000260) (lf 11208351879)) (node (lf 31338833158153) (lf 8855220860888101011472) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583948817) (lf 927840487338524724) (lf 7583948817) (lf 7583948817)) (node (lf 2056315) (lf 127556167467076) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 878297595318222876) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 95660598951960) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832738461) (lf 138552156323926) (lf 14832738461) (lf 14832738461)) (node (lf 8658034801) (lf 120955406614536) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691192343) (lf 98966986031156) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 1135039055815114776) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257863) (lf 1099000913752653832) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 9932996628) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 13087014998) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 112163071459368) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 93464864260138) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 101166478721066) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 11946262578) (lf 1204357)) (node (lf 2214797329) (lf 79167521751056) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 1135020364117164072) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 1044940128856637490) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 112161125957648) (lf 1138699) (lf 1138699)) (node (lf 1400997) (lf 8043618164838932889616) (lf 1400997) (lf 1400997)) (node (lf 2007261) (lf 1080963974181027894) (lf 2007261) (lf 2007261)) (node (lf 68727732084845) (lf 1099000918718709842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940489) (lf 1135014318951071772) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 98962489376792) (lf 101716973740197) (lf 101716973740197)) (node (lf 843811) (lf 1135039055815114838) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 8117306059743079727116) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 864776896133988380) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 1004411578487455764) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 8117396144929766834212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 1368227) (lf 6641530507245635469328) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 918839888777314350) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250566708) (lf 557119) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 1135019265948090384) (lf 11745419407) (lf 11745419407)) (node (lf 67626072694811) (lf 927847082797678656) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754468896988) (lf 81372987424776) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12013723795) (lf 131952334995496) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 927847081589604376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 122609103093823) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 7453313345080875483148) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 1080971125838446656) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 85768350122012) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 891817740586237988) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 8560280132286187012132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 16375513156) (lf 1006706695)) (node (lf 100617059360903) (lf 927820693310341136) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644899552838074382) (lf 7600923348458071916596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 16375513183) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758472325) (lf 13086933016) (lf 13758472325) (lf 13758472325)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 9298239982621621616704) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 93467615510536) (lf 2056383) (lf 2056383))) (node (node (lf 10182836931263069331460) (lf 981880387217866798) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010591510958326464662) (lf 113257751363608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 105012487815176) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 6789203541226405904404) (lf 3408159) (lf 3408159))) (node (node (lf 990879889489084564) (lf 138552156643452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 98962489376808) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 122606687125542) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 108862791794726) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 107214463729699) (lf 1098999263142838340) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 918833289694183440) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184725470298128) (lf 981883681256456244) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615675) (lf 134155384815684) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 105557411561496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826911) (lf 1135026966556016730) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 1044909887320522760) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 112160655343644) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781927) (lf 1004400582834143244) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 91270471270436) (lf 3457321) (lf 3457321))) (node (node (lf 1319055) (lf 138551552344150) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 105559559241768) (lf 47834057990151) (lf 47834057990151)) (node (lf 13577380161132323242088) (lf 1004418177033715754) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359067) (lf 828755797172748330) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 111063023042616) (lf 1204359)) (node (lf 6509830161) (lf 837748699420622864) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 138546787303464) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 12819300408) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 5033271307) (lf 5033271307)) (node (lf 11409850508) (lf 864770299064221712) (lf 11409850508) (lf 11409850508)) (node (lf 134155184259220) (lf 864793391090106426) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329366109) (lf 127556167499880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 105557411561507) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 112162400288792) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892581) (lf 1135026961187274842) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 747674508521160716) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 10537361547) (lf 10537361547)) (node (lf 11585104751532957909034) (lf 864776898415689756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315742763) (lf 122605479493652) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 11006410788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 8560235107285029503032) (lf 4630618117)) (node (lf 10773348927599102173218) (lf 7600761199080276983824) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120960038027404) (lf 112161863761966) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980549861) (lf 14966898758) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206980094371930122) (lf 13086556184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 981863889644470288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 105559559422016) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 738665110243147784) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 138549404860456) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 1080969471201902616) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 860277697908342792) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 9395798028) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875818004) (lf 113263389466702) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 1080949679992864796) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 1004418176631062564) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342661) (lf 6789167522324991524902) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 127556905664586) (lf 2617368583)) (node (lf 1035927981061849222) (lf 79172890591248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 112162266333236) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393833) (lf 122608834625604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140973575) (lf 131948911812632) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 810733698323546136) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567320846287716380) (lf 113263388655694) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958079) (lf 8117396129536604045320) (lf 1958079) (lf 1958079))) (node (node (lf 99516339626117) (lf 107214061633582) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 119853210615832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 1004411577682149384) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 828743699860488212) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 113262784675918) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 1004423674323501094) (lf 16040911055) (lf 16040911055)) (node (lf 3260753) (lf 11140956198) (lf 3260753) (lf 3260753)))) (node (node (node (lf 22541129293831) (lf 13087014947) (lf 8560280150977884684358) (lf 22541129293831)) (node (lf 10920940896786378424328) (lf 810727104206766096) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50033618214931) (lf 1080962874669400116) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 108864469827654) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 112161126055964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 119852807553048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 131955086524528) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 8560280116893024223240) (lf 17248952513) (lf 17248952513))) (node (node (lf 31337759301653) (lf 112162401181750) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279119913) (lf 1080949679992406044) (lf 66524279119913) (lf 66524279119913)) (node (lf 62129454243881) (lf 76972189843468) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 747687705345048612) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 1135026965952036954) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 113263388508200) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 1004403883919212594) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 120957688315946) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 828760192534904882) (lf 90119)) (node (lf 1564815) (lf 138549404860512) (lf 1564815) (lf 1564815)) (node (lf 1908935) (lf 13691191336) (lf 1908935) (lf 1908935)) (node (lf 7986896947) (lf 122607492431922) (lf 7986896947) (lf 7986896947))) (node (node (lf 9739988966106397196292) (lf 107212047712272) (lf 1099005860212736104) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 819734302790434832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 112162400550966) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315739) (lf 1004423676739420234) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143082815497) (lf 981874339434151964) (lf 18143082815497) (lf 18143082815497)) (node (lf 29140480991253) (lf 864786790262095896) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450695200) (lf 1135020364117311566) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 6789068428839538032652) (lf 3227907) (lf 3227907))) (node (node (lf 10330320810210796666888) (lf 1080963977066709046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 8043591149838238384156) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196226605860044900) (lf 1004392886789505044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 6789203550022498926628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3195245) (lf 891813885987291192) (lf 1597579)) (node (lf 105563922071696) (lf 981863889643962384) (lf 105563922071696) (lf 105563922071696)) (node (lf 129206375243915) (lf 131948912312360) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727329415221) (lf 909832140437930040) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403029131) (lf 89619862126608) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 112163071639616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067245789) (lf 76974940848136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570224147) (lf 13691805736) (lf 5570224147) (lf 5570224147)) (node (lf 134702322458773) (lf 1135007169977434136) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 122606552866852) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 6789167508031340363788) (lf 3260685) (lf 3260685))) (node (node (lf 12550627467) (lf 112163072270400) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 112160655802396) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 860285396368900132) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 127554355527716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 9003056044246666379320) (lf 10000343173)) (node (lf 15369412773) (lf 702640714760290320) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 95665565466670) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 14967079004) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 105564055535640) (lf 13758472331) (lf 13758472331)) (node (lf 16174817455) (lf 8855419019271705673744) (lf 16174817455) (lf 16174817455)) (node (lf 8191345281055680184474) (lf 8855419045659984740416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 6789149491433807593480) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465171) (lf 878304193596047406) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 119860458373144) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 860285394489851912) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 9002902897670079692812) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 13690994723) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 864786790262095912) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 1099000915631702052) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 101166210285606) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 15570141288) (lf 10134560903)) (node (lf 31338833174537) (lf 783705505771405328) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 1135019268364009524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466164280) (lf 122609640030276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154239495) (lf 89620666974236) (lf 3154239495) (lf 3154239495)) (node (lf 102816619602099) (lf 1080949679992307736) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733389981) (lf 13690994774) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067569) (lf 108860778528776) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 927848737702264884) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8053850136) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118569510) (lf 105012488142856) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309861) (lf 115458653700116) (lf 3309861) (lf 3309861))) (node (node (lf 516123) (lf 119857706909782) (lf 516123) (lf 516123)) (node (lf 178127595151426) (lf 102261024309288) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129856946281) (lf 860288695306485802) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 115460666966066) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1135039060579942512) (lf 2214830097) (lf 2214830097)) (node (lf 15570878600) (lf 113256140750888) (lf 15570878600) (lf 15570878600)) (node (lf 16577896691) (lf 1004413779524010034) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731907719) (lf 837759150552727568) (lf 9731907719) (lf 9731907719)) (node (lf 12550758539) (lf 918836588229115920) (lf 12550758539) (lf 12550758539)) (node (lf 1728661) (lf 100062001283126) (lf 1728661) (lf 1728661)) (node (lf 16846119099) (lf 115455969452114) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724190736521) (lf 1080971123422527516) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 819754091852234776) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 1135026961187029078) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345582600) (lf 112162669617210) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416630964) (lf 837755299040804892) (lf 12416630964) (lf 12416630964)) (node (lf 16175145191) (lf 9932627988) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 7305739405685070168100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3211631) (lf 101162318069816) (lf 1089541)) (node (lf 352291) (lf 1134986279256260624) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 1135039055815114792) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681396) (lf 1044940129259290680) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476885643) (lf 89619862323216) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 112159850496016) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278171) (lf 112163071918144) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975708) (lf 9002641686692668473352) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 10939531304) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 1080966172666970136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990891) (lf 1826879) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 101164465455116) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 981891934036115520) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 927827291588378652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772246187) (lf 14966620196) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1044925280483311652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 14764703812) (lf 11074183301)) (node (lf 56628540203047) (lf 819734300642836496) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302181903) (lf 837768493180338228) (lf 5302181903) (lf 5302181903)) (node (lf 7986896983) (lf 884831) (lf 7986896983) (lf 7986896983))) (node (node (lf 13758505101) (lf 13691805720) (lf 13758505101) (lf 13758505101)) (node (lf 1974417) (lf 79172891050000) (lf 1974417) (lf 1974417)) (node (lf 1810525) (lf 105561170116672) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 747672312182259720) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931263069331474) (lf 112163273687086) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 138552156323864) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241445) (lf 9127321608) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 90169885884436) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 13691543672) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253865320480) (lf 819754091852234792) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449731119) (lf 1004403883113906214) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 828753598149492774) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 89620667195420) (lf 1044946171204288580) (lf 13355835527)) (node (lf 57728185999397) (lf 783705508053106704) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096273) (lf 98962489655348) (lf 7584096273) (lf 7584096273)) (node (lf 8389615731) (lf 12818677828) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 878300893853155356) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 98959536488472) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980353181) (lf 119860458422362) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 127552476479496) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 107214464090164) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 138546787581976) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257831) (lf 1004384090159480844) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 134150351650836) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 131954482479190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 927847081589604392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584194665) (lf 122606955561002) (lf 7584194665) (lf 7584194665)) (node (lf 3424599) (lf 828755794488393770) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 134152364916786) (lf 1335429)) (node (lf 4362346521) (lf 783705503086870544) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 6443155496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 105015306715186) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739467) (lf 112163273441296) (lf 1006739467) (lf 1006739467)) (node (lf 1400973) (lf 9297996761853464100880) (lf 1400973) (lf 1400973)) (node (lf 1810581) (lf 1135007169977974838) (lf 1810581) (lf 1810581)) (node (lf 68727732084829) (lf 120953527591004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10805715085) (lf 95668450738216) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1080962874132037656) (lf 101716973740181) (lf 101716973740181)) (node (lf 942187) (lf 1080983764853325914) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 9002749775282748817420) (lf 3211529) (lf 3211529))) (node (node (lf 6107127819) (lf 981891933633462330) (lf 6107127819) (lf 6107127819)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449976939) (lf 1004413777510744084) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 8560118002699601379364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 891813888537444408) (lf 4630585349)) (node (lf 1400995) (lf 6862891436130552741904) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 864786792409727022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 1564740) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 89620666875928) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 927820693847523344) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 8855365002464456196160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 6125057697579801018376) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 131948912074792) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 105558888153112) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876069) (lf 122610311200831) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8560117989505461846028) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 107215269593152) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 1080949679992782876) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1004411579561197604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 1044925280752042020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 127556637229126) (lf 1543577607)) (node (lf 819750800901554310) (lf 981863889644093456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 864790090944610356) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 16376389748) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758603405) (lf 119859854393368) (lf 13758603405) (lf 13758603405)) (node (lf 63225610018867) (lf 1134986279257047056) (lf 63225610018867) (lf 63225610018867)) (node (lf 68725987057693) (lf 1135012667536113728) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 97865662087176) (lf 2023663) (lf 2023663))) (node (node (lf 99516339626131) (lf 981891932828155950) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 6443155480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449944167) (lf 74773166587912) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 97866467393556) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489084556) (lf 138552156905596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 1080962874132037672) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 1004411579695415334) (lf 16175194319) (lf 16175194319)) (node (lf 3178833) (lf 111061815083046) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7305658333200028598407) (lf 13691805731) (lf 127550597431364) (lf 7305658333200028598407)) (node (lf 10920940896786378440740) (lf 7600869285471334072336) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 184725470445584) (lf 8855419039062914973748) (lf 184725470445584) (lf 184725470445584)) (node (lf 8255332411) (lf 1004413780866187334) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 13690535960) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794719) (lf 131955086458976) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 1098953083654275080) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 85767678656540) (lf 35737953542169) (lf 35737953542169)) (node (lf 15503777959) (lf 860288693293219852) (lf 15503777959) (lf 15503777959)) (node (lf 3506473) (lf 747687702660694052) (lf 3506473) (lf 3506473))) (node (node (lf 1564833) (lf 119859854442586) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 1080969471201902632) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194345) (lf 1004423674591936554) (lf 16175194345) (lf 16175194345)) (node (lf 3391835) (lf 9002839863767970807850) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 120958627840056) (lf 1335431)) (node (lf 6510092321) (lf 864770297587499024) (lf 6510092321) (lf 6510092321)) (node (lf 129206509478091) (lf 119853210615848) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 14966784056) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885804043) (lf 89619862044688) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 8043645186436697161744) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 112162669068346) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227619436) (lf 1099005865245966440) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1543675923) (lf 105564055535656) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 100061329932312) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925349) (lf 131949449314400) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8117315066942334484492) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 1080971125435793466) (lf 12550643867) (lf 12550643867)) (node (lf 11585104751532957909018) (lf 9298023790048298139676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7449960523) (lf 1099000914557960212) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 108862657576996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 945857084065988664) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 702640712478588944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758972044) (lf 1080976072432812078) (lf 13758972044) (lf 13758972044)) (node (lf 139104664461493) (lf 14966931530) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1206980094170578948) (lf 107214061027352) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1581231) (lf 79171280355344) (lf 1581231) (lf 1581231)) (node (lf 121510733373595) (lf 1080969471202082880) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 8117306057544056471560) (lf 974959) (lf 974959))) (node (node (lf 7748434236364146507923) (lf 138551552344104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 105561169854488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 1004392885984198664) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 127552744914956) (lf 3375385) (lf 3375385))) (node (node (lf 10478164982626875817996) (lf 13691543638) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581247) (lf 85769960816668) (lf 1581247) (lf 1581247)) (node (lf 1639378441399517284) (lf 1004423674189283364) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162439) (lf 93469628776486) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 120960372670546) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1134986279256391696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 981896881033134132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926621122665) (lf 111055641018431) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3154255887) (lf 131948912074776) (lf 3154255887) (lf 3154255887)) (node (lf 63225610002451) (lf 864776894657298456) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832853197) (lf 1080977173957705806) (lf 14832853197) (lf 14832853197)) (node (lf 1827007) (lf 8560117987306438590472) (lf 1827007) (lf 1827007))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 1080983764853276696) (lf 1515577) (lf 1515577)) (node (lf 7449927751) (lf 909832137216704520) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 8560117993903508357140) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 680003) (lf 100063611633704) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 122606687453222) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 134151559610406) (lf 3293521) (lf 3293521)))) (node (node (node (lf 22541666164743) (lf 10939531331) (lf 9003002008747719229510) (lf 22541666164743)) (node (lf 1400875) (lf 8855247882485865283600) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 9298239976024551850036) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599027) (lf 122608834936902) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 112163273539612) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 6442778648) (lf 1482805) (lf 1482805)) (node (lf 1827035) (lf 1135039061183922288) (lf 1827035) (lf 1827035)) (node (lf 141304157569216) (lf 990866692060708872) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 18143619751945) (lf 107214598225974) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279119897) (lf 85769960357916) (lf 66524279119897) (lf 66524279119897)) (node (lf 66527500754985) (lf 122604942295052) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440943) (lf 9002758795676143108132) (lf 3440943) (lf 3440943))) (node (node (lf 1564827) (lf 131952334995552) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 13690912808) (lf 15503843527) (lf 15503843527)) (node (lf 7986913395) (lf 11945893938) (lf 7986913395) (lf 7986913395)) (node (lf 3539291) (lf 127554758180906) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 8560118010396182773810) (lf 155655)) (node (lf 1826959) (lf 138551552344160) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 138552156323880) (lf 1630345) (lf 1630345)) (node (lf 8255332435) (lf 891817741525762098) (lf 8255332435) (lf 8255332435))) (node (node (lf 9740061023700435124228) (lf 878297594512916496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 8043600150440423374864) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970752647314) (lf 112162400632886) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315707) (lf 122609103372362) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140957193) (lf 981891931620196380) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412517) (lf 95663954444312) (lf 64324987412517) (lf 64324987412517)) (node (lf 843877) (lf 1080977168320561230) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 81373255860236) (lf 3252619) (lf 3252619))) (node (node (lf 10330428900450345598996) (lf 1135007172595253302) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719541) (lf 810733701276532764) (lf 106115288719541) (lf 106115288719541)) (node (lf 13282160193960349040680) (lf 1004393986301149204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277107) (lf 97867541135396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3244397) (lf 945857082321043512) (lf 1335443)) (node (lf 1335331) (lf 79171279847440) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 8053850152) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 1004413779926663224) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624254603) (lf 107212048171024) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 927853683088670736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 981896881838440512) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 630578719186059272) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570256915) (lf 10939449384) (lf 5570256915) (lf 5570256915)) (node (lf 828761849185206420) (lf 864793387331960856) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990887) (lf 105014367084580) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 93467883945996) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 112163273834560) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 1080976071224852508) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040943787) (lf 1004400584444756004) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 11006738468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 13288128580) (lf 11074084997)) (node (lf 1026919682161262724) (lf 9297861653864642740240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214727) (lf 1080959576134516782) (lf 5302214727) (lf 5302214727)) (node (lf 8121147507) (lf 15570821224) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940485) (lf 105557613084696) (lf 9731940485) (lf 9731940485)) (node (lf 16174669969) (lf 981863891657768976) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 981890279936835648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 91268592222216) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496389) (lf 864786796906020910) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 13690994712) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 1004400582565707784) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 8560280119092047478796) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 13691543648) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047669792) (lf 112161863352360) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7449960527) (lf 1004396186532397094) (lf 7449960527) (lf 7449960527)) (node (lf 3342663) (lf 828753595465138214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 134155988795496) (lf 11208302727)) (node (lf 57728185999399) (lf 8043564121643404345360) (lf 57728185999399) (lf 57728185999399)) (node (lf 7584096335) (lf 927840485727911988) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259417144) (lf 120952655151172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723143) (lf 107212853018652) (lf 5301723143) (lf 5301723143)) (node (lf 100617462112403) (lf 85769960259608) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103053766813) (lf 131955086458966) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 111059801817096) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 107214464008244) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558569) (lf 138546787385368) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040927463) (lf 122604674187272) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 120956211920916) (lf 3326245) (lf 3326245))) (node (node (lf 188431) (lf 119859854393430) (lf 188431) (lf 188431)) (node (lf 178125514752004) (lf 1080966172666970152) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211053) (lf 1004403883382341674) (lf 7584211053) (lf 7584211053)) (node (lf 3293523) (lf 1044926380263669798) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 120958225186866) (lf 1106053)) (node (lf 4362346525) (lf 138551552344184) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1080977167783411752) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 945860937054306354) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 9731907717) (lf 9731907717)) (node (lf 15772115115) (lf 7600896307069098344464) (lf 15772115115) (lf 15772115115)) (node (lf 16443482323) (lf 1080963973643943990) (lf 16443482323) (lf 16443482323)) (node (lf 9298289549712696230074) (lf 122609640243282) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 107212853674012) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 864790088797028376) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 8053850198) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 90169349013516) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 112163273785402) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 8855274910680699322396) (lf 12886417590) (lf 12886417590)) (node (lf 16175145189) (lf 14966489108) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 7453313358275015016484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1098979471933341752) (lf 872488965)) (node (lf 417827) (lf 702640709391581200) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 138546787581992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724918087124272316468) (lf 122607895412792) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624369291) (lf 107212048367632) (lf 13624369291) (lf 13624369291)) (node (lf 11745452175) (lf 1080976070419546128) (lf 11745452175) (lf 11745452175)) (node (lf 67626072694859) (lf 1135019269169315904) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468946140) (lf 6051198663690790535176) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013707411) (lf 13087014952) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 102262634922008) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1925315) (lf 14965833791) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 828739301813977100) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 105564055797824) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 8855364982673246896156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126030764498567338) (lf 105014366863396) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 90167201792036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 15570108484) (lf 738671712145571973)) (node (lf 88859811084653856798556166) (lf 864770297587630096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 8855274923874838855732) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 1826924) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537246853) (lf 113262784528408) (lf 10537246853) (lf 10537246853)) (node (lf 131954281660560) (lf 1134986279256850448) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057755) (lf 1135012667535917120) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 9002758780282980319240) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 927848737299611694) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 113256140750872) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547813) (lf 9127583752) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 13691805816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 864790088797028392) (lf 12953526433) (lf 12953526433)) (node (lf 110620845065368920025317422) (lf 14966636582) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260747) (lf 9002839861568947552294) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208417415) (lf 10939293736) (lf 1044956066809086020) (lf 11208417415)) (node (lf 57727112224777) (lf 6862999522521609830416) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470445646) (lf 1080962874132316212) (lf 184725470445646) (lf 184725470445646)) (node (lf 8389615723) (lf 7248535620) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892722831) (lf 819744752848519196) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 100059182333976) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053652125) (lf 1080983771027472474) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034753) (lf 9127690248) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659603) (lf 98966986227764) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136297) (lf 810733698323644444) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911047) (lf 1004392886252634124) (lf 16040911047) (lf 16040911047)) (node (lf 3375401) (lf 6272640672762163413028) (lf 3375401) (lf 3375401))) (node (node (lf 1319067) (lf 13087211606) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 105558888153128) (lf 1630279) (lf 1630279)) (node (lf 8657969261) (lf 891817740988891178) (lf 8657969261) (lf 8657969261)) (node (lf 3490135) (lf 7748461266753439596586) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 12348588088) (lf 1597573)) (node (lf 6509830169) (lf 810727101253746704) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 131948912230440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 122607492759602) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 927820693310300176) (lf 1812045835) (lf 1812045835)) (node (lf 11476967565) (lf 918839886764048400) (lf 11476967565) (lf 11476967565)) (node (lf 2007189) (lf 918839889582620730) (lf 2007189) (lf 2007189)) (node (lf 68727732019293) (lf 122610311331932) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805715081) (lf 107214463729704) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025331) (lf 98964099989528) (lf 134702591025331) (lf 134702591025331)) (node (lf 876579) (lf 119854821277786) (lf 876579) (lf 876579)) (node (lf 3227913) (lf 6789149493632830849036) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 102265520914490) (lf 6107389979) (lf 6107389979)) (node (lf 67623924949035) (lf 864776896805077020) (lf 67623924949035) (lf 67623924949035)) (node (lf 8255283307) (lf 1004418175557320724) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 828752498637864996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 8560199078488010473528) (lf 1409392645)) (node (lf 1466531) (lf 7084252365015470014480) (lf 1466531) (lf 1466531)) (node (lf 121509793849485) (lf 864786794020339758) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664576181) (lf 778308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887580933094851559428) (lf 107212852920344) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 927820696129224720) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 927847084408291392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 6789140484234552836104) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 10939727912) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 981890277923356696) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 1004379691844468744) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 828739304498331660) (lf 3277077) (lf 3277077))) (node (node (lf 10477894764999764770828) (lf 1135012670153392192) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 8855419025868775440412) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 909832139095752740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 9003056033251550101540) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 13288439878) (lf 2617319431)) (node (lf 1035927981531652258) (lf 79171279978512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 8855301945472603127860) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 108864469516356) (lf 16577781943) (lf 16577781943))) (node (node (lf 7526974222789667537028) (lf 10939531288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 63225878454323) (lf 85764591550488) (lf 63225878454323) (lf 63225878454323)) (node (lf 1567320846489067610) (lf 113263388573774) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023647) (lf 101164197019656) (lf 2023647) (lf 2023647))) (node (node (lf 10537312403) (lf 95668451147822) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 131948912230424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986815079) (lf 122604673859592) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 8560090972305744085012) (lf 3473695) (lf 3473695))) (node (node (lf 990878240020267148) (lf 113262784593998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 864791188308672552) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 120957419880486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 13691543619) (lf 1099005860212703300) (lf 1122313)) (node (lf 10920940888539839889416) (lf 810727103535677456) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728595) (lf 1080962874132398132) (lf 1728595) (lf 1728595)) (node (lf 8255266907) (lf 1004418178912763974) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 13892706439) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 113254932480024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778331) (lf 13691191392) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 9002902895471056437256) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 981870486713860124) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076870068535266164902) (lf 1004403881369075724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 8117315080136474017828) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 119859854639194) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 105561169854504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952553) (lf 122606955888682) (lf 17248952553) (lf 17248952553)) (node (lf 3440987) (lf 11409063978) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 127555697705016) (lf 1597575)) (node (lf 10805813393) (lf 112159849906192) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 1080983764853276712) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 122607895085112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033287691) (lf 107212048089104) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 864770299735310352) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 102261024538682) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227619420) (lf 134155384815724) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3422724115) (lf 105557613084712) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 100062001020952) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990885) (lf 1135039055815114848) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 8560036924712169029644) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 107214866939962) (lf 14698127515) (lf 14698127515)) (node (lf 11585104751532957843482) (lf 927853683893977116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8255266891) (lf 1004393987374891044) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 111061680865316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 9002956965054864048184) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 8043483056850111528976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120960038027404) (lf 95663954772014) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980549813) (lf 14093639762) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094371930116) (lf 107214463729688) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1433745) (lf 1080943082923016208) (lf 1433745) (lf 1433745)) (node (lf 120410684874907) (lf 105561170034752) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 8560027915313891016712) (lf 974943) (lf 974943))) (node (node (lf 1220629) (lf 878300895061114926) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1135012667535654936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 9396125708) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875768844) (lf 13691805782) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564859) (lf 1080949680529866780) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868452) (lf 1044940127917113380) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211591) (lf 8560054953404329705510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 127558113624156) (lf 2617434119)) (node (lf 31338833174565) (lf 6641611572038928285712) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 112162266415156) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 111057050353732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 13087211544) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 112160655245336) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980353243) (lf 113263388852302) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 828737105475076104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12147990677) (lf 1135014320159031342) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558581) (lf 119854821228568) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986798663) (lf 1004413776705437704) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 9932668948) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 1080977173353726030) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 1135007169977434152) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 990883183661187110) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541129293829) (lf 734172510832263184) (lf 8560280153176907939914) (lf 22541129293829)) (node (lf 32438747488267) (lf 810727105817378832) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 1135006070466347060) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599019) (lf 1098987173548294214) (lf 16980599019) (lf 16980599019))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 131948911853592) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827023) (lf 138552156323960) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1044909887589253128) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188949) (lf 981884785264377910) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 1134992876326158364) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642341) (lf 1004411577950584844) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 6789167521225479897124) (lf 3457327) (lf 3457327))) (node (node (lf 1826971) (lf 131954482479200) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 119860458373160) (lf 13893165191) (lf 13893165191)) (node (lf 8255348851) (lf 11946156082) (lf 8255348851) (lf 8255348851)) (node (lf 3244381) (lf 11409391658) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p29386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee1db90faa1e30f648785089877e422215dc3c30575091e118824688cb13fc23244c389fa130a21ac3e1086910be1f0842e885b0f84216509b846e426a22fc4ff08bd117627f845c88c713fc231435587820d521acc3c106b10d6e1e0835a87630efc1d843ab877e0eaa1d4c3bf0751096e119825a84af08cc12b425d84660972179c23705e50bde11b82f6890f0f8c2434255846609521a9c3c106a50d5e1e0835685f708dc17d42f5846e0bd217cc23705f10a4611a829088070f7c201443187c210c2219c3e10865132e27e84ca898f13f426344c589fa1312264c4fd0991424e1f09092a2f30f7c8bc43258a9e0c922dfc2330b7d4646022915702c5449608f82e1224a05428c7c187231b20243a0c8470e811d4e3a981eca31700fc1f6518982a2461e89a83eca30b04841f551838a96164429386428ee3211c3b847ef901a1fba3c7c8470f1d460612a8257001e146c123517f8c5e0fb48bec7b9107d45ee08f83ea8edf08143b7517980e615d42015177846e1a0c33e82fa81e303d4078802aa2eb14a400f8258a2e713d437a8504a2e3083c8b7c1910375457e0d380eb04111d3e3d7874e97af08748af4b198d060eaa2e8c5d30ba214ca490c809108b211c422436b92422c64579836b15dd2c661c1837117ad24861c2836f07022c62464c8c911760e0c49048c9870a0e04464516d8192075a8b5c56d0b2145a67598ea5036a3baa8b3c06722cb011404851598f0a1ec21f5c3d7007e053c89a83ea86d30da48ac51638dee1aaa8b0c939136a0dfc46f515f89ea1bd428290fd079945761f085ad0a65456e5b28c2701062b321d6c3bf0759320e023806701210da6641837f06d22f72641cbf706da320a8accb2316020d9c59e5157803602428aac06704b5454e2b985710dbd0b8611782e0a2a31a0c1d650f78dee43da1e9c6f907a5453e40f871b90061c6a8a6c2330ada095a8a5c0dd05550ebe1df83aea2930efc34183aea28f06740ea51458dc618a434f51438a7616222eec5dd0bb214ca84cc22d01320a12625c53b07d53126856871e962f426458b914318920e0c625514386d20dc462c4b17a1322c5c586836b161d45060268162a27f33bc67e84cf19e944f6372869ea14f0f6c2d090a722750fa601d83e8a27708b405082848e0315042cd83d7045a026401d87008f73200c3dc473990061ce289cc5f70bea1b7a89bc3d7036a432c87a91358f761cee3d0873aa2671b3c361854d0bf144c629285270d1d427e2ba909ea25f1be4357511d8dd20f2a359c0d50192030c359806b00550c961188325223944b61eb83e98a820fa2895c107155944a614c8f3aa24f026486e51258f0a1cca891c3df09fe100a890c0a105051e164278784a23f08c418f911d809a091a88dd11b04d609947ba511b9f8e09847c54fb19f62151c2a190789f633ebc29f8fb0a23304ec243433d87720cf238ac7150f65421e1da9086a22f00d41f45115814e10ba889c19f033610ba888c46d08ce2a9a3bdc7a3040b217c3bd41f583ea081408c510f900e1d2e42b874aa21b19fc33e8532a21716942f042598466096284fc233213d44262d48431085a008c3428532a20f0ef41e951058a961642881c68109ce1aba880c193096d43fe2e2824b0555118627f80f908c143f63d5880b901a202a87dc67b032e0e7287cc3bf0d1643de2e886de83b313f41df868d0dbd075e0eb81ef03b1436628c90d90b7943d6184811f02a143ce29e823ea1e3158c03083faa1df02b429585290a4a0a440d0802aa1db0984875c23d21d3021c873c75f0e2b214438a50e5a19a1d82871c7eb10be1cf2870c26f0479437e34d85bca1bb00bc413c10701711c1e3da85ed0e0e209c2dc43e587ae0f9286dc51921b3208c4278810a1af1a6c318423b845208ea86ac229007209021f6c3d707d9434e2cd85b8a1a30fa42de90cf8f6a433642088268eef43343bb470b8e1620f43184701850a1ddc38087b107d91f263e490cd909e1ec2865c545007e0fb2864c61b0d1a0be2863c12102a1431610881ed0a0a1d4442f8804a1870f74300812109091d8e3b18737905e1cda860c16d0c9242fe0c58667217b1d14406884aa1770ee40b5864b067e42e6333878d8f1a217c42150b78d02131a387c3e10e1d16fe2b6834700de096a2ddc5bf0a1216ea85ac12d02c542ce2cc85bc8e1f16b405884308e0714e438a871b0e061c3c41d881f0c5e143c2c450898d160eaa096c12d02560822230c5df08c11ace0e081c70186082409590888d631ac436186b2a11308cc06b802b0382071c8445097846e0c7484b50b189fe11823e2c8030f8942be42787c88f7b1c043de50ad909e1dda855c7bf0f951f9638587e4a15315641fc481b8e06206a3c3c70b0f0d1efe38187bea14f105c3bcc7d10ef142963e4884f10451dae428876a8fa31c3c3e84769909e1da2851c55b0b111cbe41a872ea14305dc0ba802aa13f01cc12d509d8f2a217c42943cd876a0f3284dc315025e0bda84cd09921360df41b28b18a13742646418363167942661bb835f06ea2c8a84bc12f0c260bda84ac1f103f20752849c19b033e10ca848c1f303f6075211ec2290479423e84790911f520bfc80a509186060c347c3508f9f12400c1839022a11b407c2f69020a1170dd41bb88dea11301bc10443e787ae0f9a843c21d0795) (ReplayFast.packedGroup 6 0x3dc2ea9210a4ab06741d740d189d603442214d0788d232da55bcab71a3a2b442348d06956f2adc236846b1a052ade5668467156d494e2ef80f908c546f607991bca4a31e5c3d242a98ef60aa28d6c21d2359474633d91d0a49f2ac467b846d19f54936274924b883610e2924c1730ca607b43c8833ca48f1d443a08182a48b015c128524383c2060a920c149041606ea91fccf709aa2ea291ec6cd21920d5a91dc17506a548e612482d106b548de06a81cea46705cc9195235825e0bca8a5c50522961a7a919c4f9076e194c169833d24631e4c410522f890e126a916c3e307c21312915c01b02c51cfe39f81b6a4530be41ab522783460822912c4c9244707ec858522190b606f28ddc4dd237547560c8867323aa06f290fc7410ea148760fd84c8a43700ec1f680b918c71ca43dd497190361eca4b7c96f12e2318c90cc0d50885485e2679172a28f03548a351fb8d160a3c1d751bf877e47ea8d2c045221200aa63fd109012131ee8a5850492df25bc6314c799dd63f5c1308fa292df25c48d2896e98b31d045c5c7a7079525c64b88c59099a2f5c63c4a7f8d0246fa4b7cb8b14fe31e42368c7b0dee25ba5c5cc7f18f22e2c4b88c59236f083c8e487ab101646da90ac3ff08bd484e7778c6b9fb609847d349718592485453f496f92e225bc2348c6b18c617542fc858d0b1e44349095215a42a0b2c63d521588da31e2909c4e90d5d48461ff8462a41f13a4897520d8fea201a905c3cd241306f4903c74d0f551e1e27484428e13178c1674169a3c60fb20b3c16902ce0b843c38708a40b06640cd802aa407067c0ea52018332055c0e951ff8d8a1b34357467f81aa075c8a381d50d5e1ac40cd867f064a47f6148829aa3f71a1c1d686178c2e1b7a8fcc5cd055147de1109146a3eb206c3af51f3807602f28f8c68b075d47be37f875d048147b636a82baa3d70644339839ea3d320bc3d251e7a31a062a8f2c23f23c71d9c3dd51e18796467c0c551dfa1420d628eec68d0995476e06380c1005547660b984a4a14f19cc0c883b709aa1b9c10884f5100a201c3ca874b105e0e7c1ce81bb037a1a8434f90a70132166c301811f0b72208c85687850eb60a0c17086510b9620428ebc04901ad4756350885b8e9e216a8e9c1970cf60e7a8e8c197096d473e0338258a39b15b412c51cb82da062a8e4c6e90799471e0cf84c8a38b07ec08c51c38326134c8e0c671096d46fe20d84c8a37b107c05951bb883646e60d4868d099146de26a9172a36b1d1c3fe51b3841e46c637983cca35f1cc43d551ad8dea0f328d5c047048d46a688781bca34f1bfc399814ea33b1bd48ce51a5819a110a8d1c681099120de3d68836a343011c88e473f8e961cfa8cfc7450f5546761bf9086a337173415551998ada45528b0c7e50f6d457e33884b4a29720bc40350a982da42a289bc7b90eb14486026911d8a9a091a88bc811100944260318065041144063868758a1ef07b440a50f58baa118a879c019012143b62a2917ea1bf17542fc50d78ce220f2868c6e7218b135428250bb8276187417c50a98e82062a853c69f0a7e1a82359c0490d65312e27a90c491930f5c8684869806643b2433c53f21ad219629f90de90c70dc485d486189fa457a42fc0351895217633f90f690af02848534855919245821b5c3bb22950da61b5836890a30ed488e484f87ae445a423c03f226d21062d09120907b13dc880483587b242a2406c22921e5200e1f091088ff700fc87a42a987760aa2142c22d05090a0e116828287eb0f641fa43fb87b20fea19fc3b9067d09461158250849f08ac12742ab87760aaa20bc3db082d0e6e1db839a854f0eec153423f845208fa120c22904810b8e11782e287970ed41e543c9876a0f221e3c3b5078d1ebe01f83e689070f7424143f787b20fda1fcc3d907f112061ee8480896f13dc25b47558f5e1d523d6c7af0f591e7e3d7879e8f271ebc3c947838f5e1e0a3a3c7af0e8d07b640681ec8e9b20343a647d3901a1f4a3d0c80d0ff51cc640687308e8b20343a2400d8f4200323b3c7a10ecd1ca63d087288e3b1e8438e478b8f421e2a386c8030e191f7640187dc8e4f200c39347e790061f9a3bfc8350efd1dce41a87728fdb211c3f645a390ae168a417c85710a91fd642b87f48f2f215c3cb481190be2042388c85f0e211fce42f87f28fd7217c3f5479590be1e52416c82f1079200641788008fff21043ff47d990821f623e6c8410f991c8e42087228b9f21442e747d790a21f5a3adc84f0eb51bfe42786fe8fc3213c3f046c190ca1b02410c8690d81205e43086c0902b219c360481390c61b02408c85d0d81173e41685ce8b4720842d14565902e159228cc8130a311d6e40885188eb3205428c41ed8eb207b23abc75703d91d563ad81ec8ea31d540f647118ea207b2006c71100191c36386800c8e131c2400647058e0a003237fc6ff0019465e2218432873b0edc1ce439f876e0e7a25ac4f70969128627c84a0894713e425144a589f21292229c4fb08a510561ed841488330f6c20c441387b6104a242c3dd0909141627a8504a2e708748b94b19877e2c6285bc4fd216d0f4e1de83d2a2ab08cc8aa515d846a45728a8c3bf22a1465637a9086a277168489d511387c2444a88ac3e12229446630e9118a1970f5c86551938a864352864c2372191)) (q (ReplayFast.packedGroup 6 0x106211dc23b21ca16e20fac25d03ea1b6c36592cd0bf20f0c1de8d489b6f15646d9c5ed0b0d36be20c8da5817a134c8594da187860ef41674d69810e453c2c34d5d8f7a0fe26acc447082d352606682ce9a771c9c86e4d278ab2161a640d0ab082d07d66e592cd251e1b6c36583c3077a07d42fc82ce8e2b04840a7425d9b964b1412e46d38a5a0a42264c71507d911f601a83ed0e2a021a12ecdcb04ba3504947823307820f0c8c092b308fa352469d8d591ad111f671a83c30782095c29282550032154c293801b00a24acc11991811a823204963803508fa35646ae860b0da638842648e288da70f0c1e082570a4a095400c85530a4e006c02892c71a7639fc74884c99a4e1b4c0fe83f9088a10c42644d5d845e0f5c1e183c104ae149412a80190aa6014496383ed0f621ef43ad8d5d1a7639426aec3bf07860a447108de507f2168422284311c4935666ac83c1077a0e3c310832a9ab30c7c70d447d806a4b1c1eb83bf07860f0412b852504aa006414885530a4e006c02892b319021b4c0fe8e071bc208b41f687b10f7a0fe41fd84450862382c2d080a10eb61bfc23e8e0f0993121c24484c89aa709c401a87bb0f661c7440d808906e2450a6a2c77707d935061e083bd06d132066408e6b0a823a6a69dc23307820f0c1909180990314dc29d8e6c84bb0974640853d0a7636ba640ce6b0a9236fa12ec25d1b951c6e22383f88e1304bc17d460582da497c16fd0bd030d0b7602c808885ab14b4321425d85be0b5417e825d05ba18146df83071c25181617e825d07820ef43028da506060e2c6d4460585fa09741e083c3060e351216ecdaf060e380a16ad2c707860ef416a8e571cd636bc2ac928f1aa601641378033047e1d943af871b1036021c384858685ab0b7c9638e150c06391c16e8db319024b1c73d82d50c0a35642cd92d51bdd0b7672382dd1b823574640c04104de4b5c1f642dd9c8e1564301822f07ae0efc1e083c31a824a3c69d8059006a095412b80190a4a0a446d0859b05ba1d646db87c5190210c26a0c603077e0f041e18d6504de095412b928f0c0a0064292859b0522350270ace152566384a70ace1525670efc1e083c3257a09526b2c04102d208fa16fc3bf07820f0c16f8d651c2a4acc95ec01b05f6149c12b52b387820f0c12a4e9d80b206040444e1587820f0c7018da51a8b385412a804100ce351413792db047909761df83c107860bd41798527003609726b2c3bf078239ac6df8e9d1c26010430992bd05e90b7e16f8e46990311141fc43b3813202e216fc2df076632049478d52990332046aed28f1ac9320616a8c809ab34a3c6ae4c8180823204693c7bd0f7f1ec41f6460585aa0f5c302822f0a321efc640d2c707820f0c12a8257251e014400c85251ab23574218844510690b5602083d70c0a08bc2cc82d705aa4acc3ac4605a58e0f041e185530ab209740338d5885af010495c42d5877e0f0416b82d519010ece16f928f1a750b7e96383bf07820f0c1d9826f04aa095c6d78db31b82014400c85250aa600d41488da105ba36dc2188445106a1ef43d8884e85bb166c1eb822f077e0f0405083ed0f621d6c37f82df05ba32021d9d2c70766395c9438db287670ecc96c8daf1a4e370496886051b6d4b4601a855900b20f64117859907da1ec43dd87b30f7a1d6c38e92d08c0b00d4693855900b20f6411783b325aa36842cd92dd103e1d642c385890c16182430286eb0bca20543f783ed0f621eec3de871d07f649ac04452dd806a4aca96dc0350eca1ee489652d98ab20164019823d0eba1d943af87bd0e36206c41a808708d6161a96bc03323c54b561df83c325a716b40588290a5a3206c41a83fb0c16182430280890b0e16242e1926b0dd61fbc40a52cf8b361d6a966d2c51b954b2e2d084168f871f943e152c989f603a40f64763823e0c143b152c787820f0c2ba807304b94b161e083c322994b0e01e830b03021d8a960c6910c614afe00c80d6a57b0bf495c52bb8eba1d943b090af0e4e433420b80b908d616e295cc16904814ade2ac83f4a56b02842d08418a5671ee41f652b1886e035a6e5cdcb255f0f041de838e9b970f041de83691b9504ee09d861d05f54ab686685b6a5571d9439380b8a5531e0c41047578efe1d5a953c09901794a962cd90988ec7053c3b1880ca5471564950c05907f54a7e01e814f0ec608fa934c04124d14a76305812909054a6e416862ea533004c12352978c0618ba94ac76704811c2607e8708a527011c948c54f048d4a3e1e083c3251b019c12a528b876e19cc408523783e607ec91b52898f5a2082943c041250b0f948f1d1e30479185e30d8616a50719cc35052818156028c21e50e7806609ac2a3830d0112439c11f527f80ae00d4044927d8e2a0f9a93dc64902da1bb410b81870e7a1d143f5884b094a199c1f792798af2103293bc1a90d1a131a8a5c6e7229549d607580ed005546be8d783caa4e70644339839ca4e3195c1ad526f8ca605cc19f526d89aa06f2935c16d0c92128a934c54907d91e4e3c9880ea4cf428401582e706ad499617583aca35308440c984d123521412931c37102d6192c19f4ae9899e2ba2930c2170315497e3248662826b04e409a8208a4bb2d3426a8adea4b7057c0e74c8582d605b46425259842a1ba41ba83caa4af0efc0ce8208a423) (ReplayFast.packedGroup 6 0x5bc6998e8907ea357c07f8e21090212140048007024e0414084931f1bad04263d88769007609a4855824f0366354c0749248820b13f427f859c81ff34cc01d853b07da1ecc40d87b10ed21ef428684f309fe19dc2568109229e39d48bc8dd700ae09a4855824f24fe162423e85870c9617140b5865d01fe041487b4109895a19dc699803b0a760fb43d987d70f621eec28b83d7016a13cc1fd8125082a11ec1f980e70132042220ac43b19c90fce27f847b07e6003473a805722f2375a084c5c71a6602d4279843b19ee196c32e8815102e07b42d181090bda11d2092c7e10a2a02d4092848302da10ec5a343fb8b8e12b433b803b0a760fb43db882d0f761ca43d887e10f7a1454267862b0cb6197440a87d3082a114c281849f07f51056071841487eb1b2c0b78e891a6612c4005803b1c9214ec1f687b7105a1ec43f087bd0a2e145428683d7016a13cc03b84d90cee12b42038e7507ea171c1fd847b093a127c073843b0e8e133c315865d102a140e28181ec8e8f13cc5a38cf70cbe19740c4874710410fee28a850d07f50fce23d83f30dfd105601d84d108290fd62038e7500ee34cc27984ff07ea0fe424f805d0876336c5a08503243e061226cc03b0a760fb43db8801105a1eec39487b10fc202d427e84ff1c4212147068009023613642cec43b19b1136602280b509fa136432f8e27062a10ec0b18ced035a105623480b682df1b2c2cc8e9f0a2a1b2c258800b0076392429d83ed0f621f842548485090205bc08d90af013610543d9881b0f6e200441687bb0e52143405a859d0eb21f3c6a8853b04de16223e7c65f087613f4676927b16891d6604d80b509fa01dc02284d90cb6197c21d8b450312111c39e87eb0949167628a86cb0962002c01d8e490a760fb43d887e10952121408d90af0136105498c87b7100220b43dd8729016a1674022875909b318bc17e8163035a136405b47598cbe1d6420384471b69167636584b1001600ec724853b07da1ec43f084a9215e026c20a87b3103614342ce858509fa119c68b459d9c92197432f865b0a2a12a4242811b263202d43ac8d250b391d660fb81ff0eb207548a0475986320c7c6fd400b891a39247308e731cca14e43008e791bb612a41ed825d0f9e1f443f287590016121273cc4ff0ab615642cfcdd322f2396a2cec59d09e6167c40a87ef09521204242816f094a377e1f7840c836706cc082930f016d376e2cc8e709ac713fc6ef91791d0134d609782f8896312c42468e8a89631b2c7428e491d324c6c734853907da1ecc40d87b10f7a366469a80b509e613f427f8ddb0cbe358c203843b1cf2111c5a08cd719b2336c1fc816d042e061c258805d243d358e3658e851c923a6498d80b51cd214e41f687b31036376c6cc820703ee13fc6b18e970b0e10ec08c911122553a5e2c192df1d2d376e7248d990a7213fc2c4931d1ac609a46ed931fa2f2103298ece8509fe101c21d8e79088e337a98dc03b1cd1366627f855b0ab2376c8bc8e788d97125c6cc8d950d96366a86ac53d21a94c662548e208d97026c72485370b32364401d83ed0f621eec3da90af0e521b2a98bc613025e0c7417c4da58136369298ad2a72627318c8965311908a204a987c717010d445621b9114a61b01842b183f8a617085c37685051242199a304c6030e7615141eb83090ff6047c318862f0416064c30482e305c2134c25a816b0fee1ff43c7879f0eaa498c02d91eaa6131fb43a8518f82da085c373918f0a094c1e1c290c0a60b16643f187e50f9a1edc20c800122594c0e03491228e171c2c3db4b8398be2e0c2688c5ca60304840a552ff8a5a121a748ce910f754bf605a829aa5f713f427f92f9816216b421a44518c260be2227c49f093a114422790f6a5ef124c35552f588ce2d22073c0e301ce1bfa979c4fd22314bc61ad838ca5df098493f52ed8da21b243574b618da21b24356c63f0d592b8657092ed16b613545b052ed89a2134c5b352eb82be074a974c0e923f14b9e27e8ce3099e33aa843d119093536061ac82f485531bd484380e90b9a0aa2391c46719ad1c5e39187169ae71bcc1e4461d89fa046c090811f1b0235cc30e8486a5cb04bc8a052e3a20e0d5c1b4511987c644626bfc2c9072135c66bf91791ae11a8e37386a2a5c31a340d483aea5bf16646f0c5411bc11826304867305c52ba6490850495c32b845748ae2a5bb25c42c351c583de471296dc2ad04b1097604d825ca5b3181c305839ca577026c2cc92ba8e4b1cdc39244d988d2136296bc7e70f114b4636a85f887f7120c00383faa59b1a0426151f58b5a10ca6dbc5371b6e47d411e52c7820e02fa95ec09b01714abe28685b8a41716648dac5ed0b71460604d8599082d453e2ac805907f11f0e24287c3106943961a0825aa1bb1a0c35550ab8ab6491274dc7e91d231cec0a74e7f8d9a1b1431ec63d0d5539ee01c80331d4d39b614681a5075139ae8b083ec9caf1524728c0410481391e70a86629c6b1e143ae4e29841e482a710c1290c16121270dd2c910290b5e2a482d69c2b1eb44264e138dde198c707c84d0f5a0f2a705c6ef0795016e115809d00b60032703ce07105216f2703c7b92195380e009802101ad37be2cd8de187da433c2dc4dcb9a824abc70d4dc18cbe18ba6d7d1b503151b2e8668dae8787166c432425d8952))) (q (q (ReplayFast.packedGroup 6 0xfb43d887e10a1e050c242817d0ab2156c73c808b1ac6038c0a181051a5205e427985570a1e00d428383ed0f621f84184810925e61c0c24184a50fe21d543f687b3103615542888513032a12cc37f881300fa197409385eb0b15042627f817a820b00d428383ed0f62144428980530dfe027404f810925f637a2045c5590ab639e401a8d290aae141c28785110a2613cc27f8497020a124c24583ed1b321c0c3d881210fc2120c24284a9095a042497d808b02fa05e425287f10eaa014c37f809d0f9d022e2ad855909161c0c2498d990a1e125c08281211cf200d428383ed0f621f8424284ad09061eec38e873b1a52155c279814b09a201542be8b6480ab022c044820d00aa014c98484a48f23038c2bc830d061e3652071c0e31cf105a6137823e81c7367c01f85590ab605a41ae8d290aae141c28785110a26154c27984ff1782358c1f687b10f761f8439d8d3122f2448c20380511a661e446e492f3062e1c0c090848509060fac0a886ff032605b4252817d1b0e038c9844d319b3e00fc28381690ab2156c5e08d6307da1ec43c2835d0aae143c2a98dd51a62455469987911c12184c18b82f70036096a3c8c03f07da1ec43f08785023e0fac1708179067e1e4424587ef0e0612942414d3186620d04704811f05c12f066cf803f1b360fd42ac855b0a0e143c2a9917f0afa34c46ea9123080e0144699847d020e0a645e04da5807e0fb43d88785023e0b8493183ea9a6313fc8bc8e3a9a5313fc69891791a51366e283850f1b35367e2ac855b0a0e143c2bc875910ca0fd424b80411ac6366e8bf83ed0afa47926cac75907e936266ea8d5b80ce43926acc03d029d34fe71d91791b9d336695687b482f738248bc8dc882d3156c2ac8c631a7e4bcc0b48d3302f61c0c0908d588e0713fc6ec91791ced05ee0bd817f8af221a20bdc57902f63364432417b8ab615646318d630cbe05a46998271006206046ac80070e0602220b4c55b0ab2318c283850f19b204146ad81691ac6197c8bf8e7882d334fc2ac8cd9020a356c2ad8c630a0e39e40b492f30ab2101c73b8d5b024234c42ab85070a1e144428984f307da0fac3d887bb02fe05ec3f0873b090a120c0a884a503261fc43aa80e71b0e0c6c1fa826d047d361e27f8c67092613446cc4d718a9e0c6c8d54d5b807e39e269fc55b0ab2318c66c81051a7e375410186d706ae154c8aa8cd9020a15642ad8c631a7e382408f8d331ab3141c6ac4d3f8ab6141c27f9179080e372469f811f1ab306041f58e789a6713fc6ad91791a7d336624b8cd89a33141c1f64cd98af204fc3ac83f50ab6156463185070a1e358c32f8e79008245fa631c4ff1c4645e46e64bc189fe35c24e8c26304de34fa1fac4ff07e921a624b88659b3621a4432497189fa13fc053843490d316642cd8d9525f63622432c7591b0a39246c8853d008212c242fc22d0a6e4b3a3acc00b053235e2315c12f06320be428f82468b470dd426ccc59030d127e26c8bc087870a646b6400b9b1e168c24f800b0c56392497d8da3092a36f46d8859b013214dc1eb803b078637142468dbb07d21c043d887bb0f6a0e4c3f08729219a4c5c05e85bd1b4e134c710462b8b46002c24a862a8e8f25c48a1462b9c9214dc97d87470eb237d46f683d7091a37cc1f487b7105a217c300862a90bf4bec1928df88f9f37c48bc8dc68c571a6c31547599c9212343ac87cf0fcb125c73947cf9c9212343ac87e50a6e1f3c2fd84971d26182c3808e19072604bc18c82f88fcb39242ad85590fa3125c6b147cf87ae166c11687be8eb3166c11685370eb20f5c1e18d991d1618043dfd13707d11d662cd822d0a6e399473c87591cd11d1e724853725f6123424b87471bda399473c8e691ce608b42cd875987ba1a6c30090d88e8f14dc97d803b07da1eec3da8729219a1c1c6fa8df90cbe379c18f84fd09fe21942c984350126008405e81ad22811c1e2cd803b0d9714dc25843c387ae0f0c86783e88b4739242d1853b1ce1168e724800b1b36123474792fb1bee049c27e84ff0d9610b42c98e7100761efc11685a28c5f180431746cb9b3602d424a84428cef0bf4123412789fe156c2ac81268cb700840b145a387ba42b43ad90990c1618041c98e17262e3a7a2cec05710d1140e3dd87290765136668c84d11a3d12c638383ec893f002c97d823925f911fe097816288f7111c986424f8ab6015c134824e882b14f487043fb8a760fb2093ce7d22f23772005c00b092a049a1fac55b0ab20fce6cf91791b69097610e86f5079643f48b941b398c60fb2093ce491b2a049c6c8853b00760fb43d890af088e46046cd416f8dfe11fc3ad412580ae0492093c00b1c9213fc6c991791b0e101c69c8d91024e124c6ce41278a72015c1348125805e0fb43dd871d020e021a005c00b1b1d041627f855b0ab2361c8bc8d9281ff2ea42688cf6801712c436580b51c921b44364848d00160f5c29d803b01fe04147418e890c020fb43d881090eb61aa42208e870d362742084c4ff0ab615646eb91791ce9041601d8e490a760f5c246809b0212041442f87b10f761ed48578729219a10646d28e8e821300ec12e87c907d90416724853b091a358420383ed1cee1ec48578d5881ff123407f8e830b323a3a07fc5150a1a12c4365800b0076392429d80b509e613fc1f687b10fc2) (ReplayFast.packedGroup 6 0x45fe377917ea6e70df499d4c8f8c92192c6475371843a084410b8adca6df169c148536d81da05dc03a536ba0463d641849002999346a45af4b9d973a134466446378c6e458a999cb3904162e5a903c16d266506fe9a89207037d4da66558ca908ce328a650c193032232829b3c4d319d94d961079351240e06da904c20f24124d429b1c0a5014608226eecddd14a14d86007801101f505ce0b9935aa6bf0b948a8935d83f20d5a84ed09d250502fe27a80bf0ffd216e33884d30326216a62ec4cf18b94cb631486ed26594d6e268819318954d663f787aa85bf19240b682df0ccd43f617690fca6af137c0d553558c7e1aaa9a9c4cd09354d4610783caa69f149c29685e083c3052410583cb0f4e1eac3a0874d03c1216e0dd885b22894d361ba896ea6970644716534986ae0d540bb8258a67b1b9c0a484d52679391e1c192590c52391a9a3c6291a514cee371821126754d160248162a6870b941d6534189d6075a99fc233046e0d5299ec20b0a0a202440387410e9607860f08186a6771354314932da65a141299cd28b0ce6214c34f53378ace16426c4c5db1b114cd617683aca17b42f44685333842a052426c46b585d20d5a334c5430479199633486b50cc94cc63248666a65f03ec104532d9012201c422882f0cc61aec8a250e3a1c64982995c16d23914ca62758442a64f01dc6ef532585be198a991cc3b08d230e263dc48909951a8e10586e309aa31ec3515321a21e141298fc6ed18554c76034845ea62319c498852318772194c918926ea6370b94196530fa1c6062a984c4d504b94b761729150a5b707e41ad433d82d60cf2252c64909494b3e0b581868e7f082c39f8186867f1e3c19f52c980820fb2963c6db0db21b541ad83a104114b0e32583710ccd487e90f8186a55b08540a48c5903114a4e85e818a9deb152c77a52918242120a85cd0b924dd1fd610788508c7b1fd43d241db8d9e1b1c31e418d8cd2212c3a28189831a076c0c441e183c206ea936c31105ad31a66348a7d08d231da924c4eb0881489e37791c8a41713342214a5994b2294c8f2c46714ad478e1c28b3aa39308548f051b583520ec28cbc07304b132d665a8469199545fe10a91558796385433351418dc618a4331512b8c9605ac87b50f180ce01941ad47c58ce220423b6c76d0f8a43c2891c0311d75445e0c381e1036d43fe0c88c4a817f19ec88b40bb817e000405d50fd833a0eb2870d3110ccd20ce4228832a157087c0e75099807e180c8764e9d8c06047c1714e99a5ba0fb274bc11f0f9d3a4e28f851b0682439400d82fa8d6708cc359423b8a8608ea745c5a5232d23262a088c89b8314e46e04d9f8432367a744c54324153a1e01c8db69b6714dc6d94e85805e4b1a741c53723691d8e01e87629cf709c49614e79842249b23ffc2110ffd356e2688d5a82d314f40b44e77807208f22cfc03d0b3d39d629d918a9cd300ec1f64e518a6e482a716c3bb259138461dd90fe9c1b1bb44314e0984d242aa6fcc0411cf537de10791c894ff138c53f43e987ae0fa2420c22d108137d609f87589be314ec4274ddd97f611a460042838132166c1414ddb897210ca6ecc41f01e6117a6ebc5670ad21b7a6eac56d25b50cf6325833c9b9b067c2634dc986160c3c7614dc78b4a10d26dec06d0411367e1e3877b06d5366e10f80ed041136660fa826304be38b2469c61705f1234610a81868fff134428247e391a2234c29944db89b61ffc3f14d95988a037456644e78b5a02c427784e7086536262eb85329b0f13f49134d718442441a6adc1931a612ad655a8467157d34fe10881ba9a6308440de4d298dda497a68cc80f0f5a46525e0c44719b91f4674492fb1bf11f3e30182e08f23133c5a6458b8636162a308c121023e38422f5c4fd0c22121a264c6130c8510562bc8077081905fe71c85eb082a05fc1368dad04e214ec2bc8759007e0fb43d887850f9e35446b88e0082ff10542f581090a760f642bc817f04721d6401f84c907da1ec46a88d710f2105fe20a817f0a7600fc1f687bb0ece167c6d644c9806a042429d84c91d391f3e090860b06020fac1b682e0882b15e470e849710ca00fc084853b07da1eec3b387b10bd6373c1ec84150f2208e42898e508f2336b402a82931c02393c6f4860b10bd1c0e3f588428bd7122c720459f861608fa2c5c04b252115f602582468aaf1d6c2c98970882b0c5c20a45139c020c146d644158da207fc309834105ee0bd400d84148a23038c20645079a96038e02180e2882b095415683ae87eb00c474e43f386820e320bdc4ff07e5052e27f859e824f00cc20a410989fe34fa082c3212525038e033808b8226024202ac5790aa6156c2ac80e300aa34cc981808b0eb221941fa810502120c1c3e841058af2154c2ad855900aa34cc981808b10ca041463187910fa104169818d888117156c2ac80551a66038c17e85531baa04141fa91ab2526147c6b1830f0612318c0458108820b0c1418581091ab6318a045cdd500fb0d0417b801b21c9015628385791cf200d402a875907ea09bc8f18d1880ab15642ad808b1ac639e401a80e31a52155c283850f0a1a13cc18483ed0f621eec3da87e10e761c74866810925e61c0c03e81210906052c242819300aa15ec2dc812680fb156c2ac808b1ac6038c184810925e61c0c73c80350a0e)) (q (ReplayFast.packedGroup 6 0x13d47318e589d1b14e49fe4e6f89ee13e421b93fe8903394c29c8e6f07ca1ec43f084811d193a563ec87c09d1b3a3426694009d1b3a342448e949ccf0c3c6e047cb8fae1f2a731d2b70f821f642374801904642ca3edc4811cc5135e7298e671cde13ec27a85ed08de1f6c40084d6a7fb4ff4a025401a806500421c841b1a01501627d84f50bda11baa01c4f709f213d46854d0189f613e427a8d00a80313e427a8ce4a7ff12e4671516187da458424053fd8c1e0f92240c60109ee13e424044d789ee13d426b53fb814e00aa26bc69b09ad4fe605180a72161104e27d84f70b32104a95bc4fb09f24ada9fbc7bd25454fd630582e08833166420c4087805e021a6a9c55b00ae1ec46a9876924894fce8d5851b239d4c1e236846b18cd47d61098083260d186605891f48c2b186430a86dea7e3082c1068a1ea7d711d4307c7d90f691836307860d0dbd466e0aa815b01e11f0e074919a8bd31bd410e83cb0f4e2114324866702da4fac1c186490dea087427a83b508ce17a412e83cb0f4e1e8c3a087ed10222344252926b0c0e12ac09080590f854fae1c193eaa7df1bd41e553ed86fe020c9f5d261233f467c8ca44a582da12929f4c383232948ce2e683bb09ee1e9c3d587a30fda38b440884b309450d7e1af9232a55b0dd495653e784660aea8f6d1ed06b54f9610c83cca55313ec1dd85cd25520aaa899c2191c293e0e2e28810958f0e047c144ef8d0213bc563481389da1ac2277c68109de2a741658812952716349f348138d0244cc5628a250dd6299c2e2868315260edc33593e5157619240b6881110261cf440288430fda198c935862108ee2b0c10b93df030e133409f849aa7cb13d456151338d022894340838514a92a1e31f86b089df13bc1e282ce89df1a0436786c30bf2228445184ef0b1a4432277c6810d9e1b0c2fc8ac70dde29541c083c50d062a4c2a591330d6213342778a3f27ca0f241688a870f560cb43a69171827e45c2277c4ef15554f962bc86810d062a4c33586ef07921e9c3d188450f2a0e740c88a3f09da1ac43108664950f1a0453c88a311421a0c54986cd05a20b4c54393e527cf163c88653e58ada0e441aa47d38fa61e020a9c17f1c9105360a980030299499605892d324ca00aa15cc2b927a14f8e37886e719a54f8668a8d1f09a62eea9e0cc2909a62de29c5c54927814df6376938aa5cb1bac9be519786324b9235ac6550d690cf61b8833c82d300cc0b450fd8d0e43f22bac575232d05be1ee816e889f13ec227416782d6059a33fc4ef0cfd4f6e31f832ea6ab1b3c3639354a7734ee49f093db19594f861c0838516614f7e3768504a7bb433c1f245038a060fb207fc0ff19e14f6e1bf8b4aa6df4dbc14d53d984f24f5e3b887a6a7ab3f6c7d3826320c917862b385e08e871dcc3a153d38316467c1e353d180ce4ef2837c0af097e06aa7efc5491ac93d0e8338fdd04c63ea278dcfd11f36098c8274f119e363c441318f429f573f7c7d5826320dd4f3e1c08b648ae315c412b53cd9f8a3b5c1308f88991b05ac0b68c8c9fcf0b9458c4fb582c2013a7bcc25d17d53aae7bc8c029d433aac1338ea09d9b153499b4ec19d9a3e5c7da8ec09d9b3f9c7da825f1d993f9e76f82611f993ed613582651ef53de6600846717f531268938c4905053bfe7bc8fe71f6a098477f4f799ef23b041318ecc9ef309bc7bc53cb9f8a09a480f53c9843a08445b852cb81424b2a111c22307a53f3e13582611f9d4f1e1328f7ca203018488053c584a60e3a75fcebf071d4f0e2a283ea9f6f15147db53b995ea30141c18bea9ef33dec1348fb49d970cbc75fc34106593ad67bc8ecb1d7e3ad41338eb69d974ee4136825f1d954ee69dc8edc9ef34f0c138826504d63de29e1d3c31ee209a47ca53c384de09847e553c18a8214ec7da53bf8a7a150c2a49074a77b15c412c53bb8ae20ad412c53b984c63b1211fc261047d4ede30186309d773eb47ba82691d754ed63008630a1d343a47768eb904c63b1a874d0e91f4a09a47b950e984c209bc7ec4fbf8f92105a7c1c5831c293dbe7c1826904de3dba7c1cf8304c23efa11fc057006643a411f510b88aa442a9d9c03f21d94e962a08fb0a6674e949995371832238a2999d371266538563778e1507954ec610a88d6a75f064c2688d3ea75b1bcc1e552878a924a1a419c8330be54eae37985f2a753106c22f53a783e2080408c44a18c9212829d2d371042a083c571537b819a10f236dd37b19f5169e36d86d90b4e0a449c380a90411385670a8664a7470184128529382da4a4c92f53a182be4d02862c6e321894e7e27c864921ed4e7626a8c4aa13b42748f5538b8dde4e2a9cdc04301ad06fe0a481bea007064c90448518c521b8c10c837710a2385492f4b95899e2e5231bcf5920060c147c441db8d9e18dc0ed85d0a7334e649cd8aa306fa28729cdc37506ee28aa9ccc96f14e20e0c50b535d85ca4d741d6539788da32aa88bc20b0292445a9cac6cf0d8e1aaa9c9c64915094e4600a802301ad4e3e1ff8074a57f003c95f538d83aa12540e7538b8dc6333a334c0390cd14e261728e6ca70f02b49b740bf876e02fa9c2d30916d54e0e2b78402a7031aac24986aea6ff03bc22f4bc1a0362f0480c537d8dda1bbc665537b88ce337a9bcc6ef22a94dde0768074a6eb0164875c03321d5) (ReplayFast.packedGroup 6 0x3d9633586211ec5386e1d483ab03de277e3619106920f173470d46a387c20f8c7b1866b0ce219b426189f7120e23543518141209a416482e9305090922ae6c68621092604fc7b288aa93af0674a2248ab827e00a400f8025002e075c06a88cd027e075c06a916d0dce0f7c1f082170a0a202440788450f5a275c0fd845f2222273c7b388910596277c4554f678706382a4ebc1d701aa45b41ef83e103a651140f9889108be273c1c1925f13ad36362498d8d02be3d9c7b2d4471eca51de06a81d6a29718144f34f65899e270a6c6c4971b193d8e729914b042e22da6c6c6e707be0f841f18f631ec236347b28f6709aa515445b922d0986085c0c781fb0cd61b3c2328903089e2402459c8b3134e278a467c45d119d51d6164889093af227c23489d6a8e719cc3388994a8e30ed41dd944f12b151be2e185c528db276c4d68958936b037c06e89b4a8d713a4466540fa81e13ac27689d4a81f23f42748912a7ff083c0c981baa7ef0ed41dd944f127d49469289272a63307fc36f4e6b8082152473593188f93111c73487c9230147be38583e492cb08a401c809b23dd222606e80e91112269c4b2531380764c4c1d953a385ca0d541a986cd281d4b369fb87b09aab150442749b98a9208f24dac94d135a26ea4d9c5410b72433c42748f991f227d24d8c563274526ae36686aa93530ee41dd8940934f0f7c1f0937e9317137c9664891912226e400f8017005200949ff894987c213a421c48f987c20f8c6aa4891934e262c4d989b1129223e41f09449135211a444880cb2491262e4d8898b07be0f84233946a931711b44484949936251b44da86e31356513c4a483bb07c20f8c27a821109aa1414402880b102a4a2c4c5546da89e25241ef83e10b82173422e89a8a8930f7c1f09448a8d74dfc4d45459a8aa5164489546986f20df449c544f857e513aa33c4e1288d508ea119420a8cb0d2412d546382da27aaa30c1ef220d517e1be927aa8bb08841e9544f857a513aa2cd459140d516e1f0843893bf11a423689dea8b313444fd54578dd6160c8fa52cd87c20f8c9665455a8aa134c26a89f4a8ab242c2678906935719244d5544f8582513aa29c15f093551461728328a89f26b44d489b308d622424d6c5df289d262e4c586710d7226b2a27c3df07c203e4232544d83f207c40e944d9827e1362a25c0d5088151262ea845ca88f067c91654458442074a3c9c217218a1e4c19e543fa87e3002a21c38507022cfaa20c91f12362f845fc90a716e1183e3078472a87f2dcc9848c06a87b0b941c8543b815e10d29dfc16b06e249829c5d309145d4cbe9b1932e979f0df45e7500386460e427d7c4d120050b5628e82d4981f303c2348c24885703cc2154fada77e4e2c7d785371f5950e6615837d17a950de37c90dca86b100c2928434a867011c0485431807650be29d855b1d314e0e14e8574885710ac8584b5188d22d42987c16d261e1292871c38502da438c25251d98baa4e0a257c40f0ca6476425183ef095e11942e0881084a3180c1818250a30f461c0a647478e8e37c2a16c68b076150ae2a6911ea8530a4c15d54278b5212ec2195425875a4b4aa11c30706223d52a10cf6d060a4052a0fc0df09f61e9c3d587410e6207b40c1941d835e042aa0dc191037919de2a68676a833185c17d541785660962a0ac5491cd1504e1dc816b0ea950465a392f5a5ea2d02a07c1f907595036374819309a638a2a05c65506b20d6c174839082e71bb40b953358d0e4cd2a04c683225d501e02b853b08f950161c091948d7f150c35f5401862a0e429ffc9a7134a00aa466c8cd119600aa13cc58304f14fd69fa934d16954fd61bb8383162131660c4821518b104a609493f4a7fb1b549e88358a7f708d4118829aa10b152429e902a9f6f150429d8545210906ce29d8fb6817706cc05d51e38702478a9f3cb6906fe334235fc0390d7d4ade292851d0b214abe29585230b21488e11a93e6a4430b9c1a950bd8dde05b485e9330a43b48140e751a78456015c0c091a6a3d3156c2c351dd877e0f0418a82f2a2fb085410c8a26a2c3166c2de515587ca45f46e042518ab60ccc133858910321da43c28251000e0b82880c22d01321bfa392c725029d42fe11591009f7f11b46064827909e1eec39488269d1b3efc9344e6f9cd245f49da4e5f8c02121272ccaff16f605245ea4e5389aa08448a54d01843e03240ea41eb83d634020d1c1a70345394602193fa9bd7488434f478d8d3e47a470541eb9bd613e427a84f71a1607ac672841b09161e326f5c49303d537460d4868d075906fe1ba81be8347068c0154d7b87fa176c2314d558d02132a412c45d08be1b3c90e478d8986131436792228d7f4aec8c946b983524772344d2c30f1a0cf20f5c4f909ea07aa342c6850d1214ca209c5d5216107ae2098b551a1e13e427a81eb070a30520f5c4f909ea1ae465d81eb05922af40418c148d731afc0ef86b9070645523edc0ef08c5135e2a2916089031d9c33441eb8d7e077c0f586b9217d104e26b8e5309023a344128d7b0826397ca0287d50fc239bc3ed4413882642bc4118e50904b396472984811d1a17b429c84fb09ea11bc3ef87d70fba1ca4412881f080e35548938deb255e36cc1348dd121670ab42ba4e63857e15d226bce5309023a3426b4e599ca6120474685ed09f6)))) (q (q (q (ReplayFast.packedGroup 6 0x190c3138529121d189e92c87a7108a1ba4314925f0c4d1a8e2988521013e190c1ea852f267a280c00b8029035a058c0a486291ed914be351893906fa22ea208c3d50822422ca2788bd06fa256a208c3d50a62148404f86430822237c4ad944f0dd221e2294d46713ee280c267825c88230f542988521013e190c3718629082214a4324925f1c8e21343d6919511b114a629885210a5e14a43f186278c521b8c1f08e4710ea085435d8f670f1a1334a2589be882318a437183e3289e22f44ac8951042e4dcc30288eb027e2534275849a87ab027c45f8411289e24fc35e88bf0c4e25bc371887327ee25b410b896702da222435c8969099e4d6c282880910161d043f6884507a91ae69fb83e107c61ae4a33896111da06449ce462787c20f8c339867112c21ae44b44411813e25bc1c1896d1a3221ea1eac4f50dc60f54324816d1a52463c9359331102a49843138623082121ee8b984cf261225a4a3388ec90f349643d5880b10ea243ca338a03242e27da43ac029002e0f8c0d681e102c64d4a3e2c5310a4214bc29486490fc51af63519469122d1a8e21d88df06f622fa21dc379070a25ba163d4491201027e04f89cb013e0b1c48584eb087512be37d8d7088770f84a25441589d6272a163c09f140e027c46c8a031396105445382c712b2269c4ed80e90b9a10ea163c415114e1b8c105946310f60f541f083e3135a513c4ed8383095e13ec3d387ab0f461d043a687a111a205040a382c713fe51bc21d81e301ce1c7c35189f50d7226640f4928a8d47134c86b92bd03791056a3183df03ca10ec35e946f13fe51244ed85cd12b2513c1c1917f082a489a257c3830fe910ee371820b28c651c41f083e3087627d426e922d0986063c335939f13d510ee371820b28c651c427b8671032607b440a81e98c9227aa0f2c0df01ba51b206dc5832661027e0f486a303ca135437382110a0a201c3a588050f2a06b421d84f505fa0f541f083e3013e036ca278891095e21d44a689c307761ae44c78673283649cc8f5819122de3d8c01b860304fe059c38889b505922252257c4d50dce084428288050f2a06b427a82fd07aa12bc4fb887912aa0eec3e2813f028e221ca39899524e647ac0c88f630c0609fc0b3871105920374451488789aa1b9c1088505101221143c7874110e2260493193bf258609a44954871870e0b9419547c589aa1f148c789e68f8b0e1449544af89aa1b9c1088505100e1d2c1f184dd093648b409f818f0375036e26a86e704221414403874b07c20f8c9848383139e27dc35c84dd133e45c424d409f89aa1b9c1088505101e1eb404f8df71121027e1e2944f0f8a04fc0a3814109aa19c437382110a0a20143f98193096a435c40487ed09ea0f544578887116626a444d80d903ce027c06e80df01b621c44a0894f001a1e4c25787e9253922ce26a86e704221414402879505960e1c19582d105ca49cc236899c9137084426a86e70a0a203c27a94131352312c0b6897c910f0f14a27889b0592221a44dc4d50dce0eec44d8c4b02da0b2444f489b81d203641ef83e10592117c44d48af878a513c4ad83bb1166037416488ae9167312c0b689ee8f8b1b9c26a82110a0a201c3a593ae89c311b44f641e98d46079426a86e704221414403874b087600a400f8025002e233427081e911a913861f083e30d721374460849b032204fc0dd41e983d202d400f80170052009446683e1087907a637391a883cb10ec014801f004a005c1f181e5116e057c24d84eb1199079621d83e303ca243c0af849b09d6273a0f2c2170d461b9c21d84f507be0f841f181e50e7a1d043f588090a0a133424d815f1ece515435c882511ea2404945844b094a240a0f2c6a308760bf41f188b3124a057c24d84cd09d613840f28649137d079643a86e7042e141440488450cc6189c31186670fda0f540f281e924c2061c208926b137d104601885550242431c39987bd0fc21d6c24185c7229e12920f4c16d137d079637382170a0a202442286670cc620143f987ed101613d40f2893d0822062c0f4816d0f8924f610b86e70a0a201427a8187231e07a43e2c7c513cd079693589e70ce2457c0f28814882300c431188090fda202c1ea83e10242431c39987370f7a1f843db8e5f090637c433884a5102a01648a78e5d08221bfa492c2170dce0f7c1f18f67120605b4930818700ee239e09f849b099a1414404884524f2199a459c43b070a239c1f1815f093613ac49246a38d46503c1f083e31166064c0c889fb0d72268a459c8e3042e283c37686a3099a141440787ad100a238c6c68a0f042e13d4455895f27d2513a455c3bb0e22037407488b28d47516c4ea443b87c210ec351849328962752351c43b141e238c3108913092622aca27895f13c6212c35183851279278e376821707be0f8440587ff13f648b4412818f13c638b46c6c16d13e522ae37682170706383c351cd2913e510ee31083e11156124c35189ad289e36347b2890111fa11a444080cd08753d961f083e3261213547b183830cd619c426188d49b1b0f841f1890f09aa3d8c3358671098627da351cd8d1156124c1f083e31eca130ca2c86210d453d96310866b1eca48b4a2c8f629ecf19244814f658d9e19ac37384f507be0f840c781fb08ca3d9426a88b7121e23ac4818901042e0eec0b68649120d) (ReplayFast.packedGroup 6 0x20062988879127620dc4c3824b07262002440c4d1140920061188233046a3ef47b98fdb2276150c856880090f700ec95348798c4e14c443d88790496220243dc237046a0ea40ce8837076208c44bc897f10f623ba43cc233106e189c440887905fa0d841c48fc4910308dc11a83a9033a0ec4118891d1252239443dd2fd281921e611982311ee60b5c7e846278592189a41bc237046608d41d583a90d9a4b6a313c627106d21d612585831c1921ce06a8221240520de165883710e3220c236893290ab08c411982351f7a09847c04837914a24b446b808305962814500892d114a007400a89fd0dca024446b8213255e08c41198eb506ba160c86089e88d7b08c411990e88cdb13a45434339803a08c429182330a56005435e4337872e0cdc19c90f68a6314c416088370a6219b4438885513b211ac45248718a6219b445489dd08d227f242ac46d08ce226241bc2bf0a611f8e7e6904304c63e5a381d3ab106e35ca336c0f90bbe488a298c9570e0623a4298866d128e08c411a86f50fc625742ec86f712860a6c05a9371099a1344357868112a51f8e33689470dea1c0c47484d50fc6250c1d88953281a1fae05a93fa8fc719b44a3870311d21f169fd80b526e11d468318fa3060e403a298c231046a1d44298829a8f1b03549fd47518cda0b3a381c231046a0a6c06a894a8d7b024435cc59121d11a8e1aa83530d8a19be0f891068307084c04181828cdb0b2448a8627803a08c429182330a56005404890e905961642302cfdd1f52098477843b183520ec22ecc237046a2c622d1c41b244914c606682bf129514be2ec82ba8a5308448624521841649cc26a879d10160f7a286c6cd0d8a51841d644fb8db633da270d3310e06129226cc50d19b112b62ad853d04c61622220c563217d105601a88c8876308dc11a868d07611046107820d111d0f8e2a283ec87c3087c9c643df8dce141219ec6e701ba4d6a0f2c66f0cda14620c2c29524a9058e27d8906813f160c9bc4029842a4eb200bc017013e25244e7402589d2126a00bc017013e25244df401f8a7639d42ac9136802f027c0b18411030a22fc46c898b11aa22dc0ef88070e96084426881930c7e00a400f8025002e0f8c0f281b9027e51ac24d41e58052007c012801707c202d446684e90881077e37687fe830b027c0c2898b1292270a0c2c09f082a104419e84ad07be077c31f816d07c6079439e8185027e126c27489ca83cb077c0b684f9121651c4453819303ca1c42256c33d07be229c041892e87bf0cf404f816d0c921384a3a86ef042a269c4ed82bf12b248cc1e5433d813e105431f816d082219241ef83e30dda085c19e89a7095a136427088e7030d13861ae83830446224226cc07724c20d741118854895b085c376816d09f21cf43a087eb101249ac25293df0ffe12b426c8901089a1d42259d18d27bd0cf620a8411013e0cf409f84b3129223f2259c2170dda05b40c987ff09a2202440387410e96061c0c281b9070a041c442433d842e1bb431f816d09f20f8c24d84cd09d24f7c404880f0fda129419e819309660f7c1f080d9089a117c4dd433d90121e3c402888109b20cf438880df01ba24044d688ea867b063c0cb88f522a24b74168833d11e113661da83bb289e23aa259d35b28260ed41db83bb289e22444a28871128110560b18415013d10460b1809f082210564a48962882313b41f1863f28a507a624b81d682c7058c0f48029003e009400b83e1087223320f4c163013e00a400f8025002e51aa0b1c16d06fa192404f816311221bbc90382150dde0df41f183cb0b461e9c3d5813f108a202c33186210936133427691731215058e17e809f0a6200a40b1822109da10440e9944d033a0be4a2e83c5289e47fc0f44411813e058c1eac4ed058f125c35841e9a2ea4bc20b1c09f0592058c0a48881121605242368469058e24320b1c2c903be0bf400b802902c605b41be84f907c6061c3a087451012212c0f493df1a521334310849a83d30b240ef890b28e2229c0f2921f031e064c47c41df8416084c440409f83be281c04f85310a42190c0ef8a0f03d21044266897511c627cc27c83d5078a513c4af83bb06fa363437682170a0a202440287410fda22ac0c3926b0292244ca3389fb059612cc7c18a0c882325d447183c5289e00a400b83e3093604fc0b182210596519c4fd837d1b1a104439e8187042e281a208c95f141a171437584f707aa0eec408867b1346451c4ea43d58c9227ca0f4c1df013e25d450788e306fa363429885210c860f8c44886ef042a07a426c849a83d30df4266825d140d077e20883d5013e14bc0ef88df11b21f148a088430dc60eec1ef83e109ea4cec45b946711aa19c440885c10b9a233a0efc09f07aa14bc29885210c860f7c1f186a30a52224431386e30c52077c10b81e928ce105424d813f22961814267850520fa41cc4048741108a062433292cd1be1105616582170c521b8c26685051012211469482c909c2227a0f4c6e30052005c1f181631ece126c8a084cd15d1077e351890b07aa104435185291122189c371809f0a5e0eeca3386b90b8a10540ef81e913ea4c448a046b9859627fa20ac3d50d46189c31486e3013e14bc29885210c8610541f1849b027e07a4a3193248c4f243c1f089cf01aa4922294c6a3013e0f5429785310a42)) (q (ReplayFast.packedGroup 6 0x215c6ad8fd50836264a126c237046609347e182d3082214c4140823304623dcc01186911fb6150c2de882b0ece395c7e8429fa35a1dec155424d882214c414082a305b613d40118691077608dc11882270542093414f8f87066e0b6437a91ad0f460e540c8839910da2044809864f072f150c86c4395a35a1e8c3ca8531049a092c1ce8675046e08c47c380230d22089c809854310de436219bc53104960b24165887085b314c4125891c853f14c4125829f054213d41dd8395066e1bd416c82cb12390b6e10e821b042223dc164887e85b31bb43788a08854707744c184110a6208dc11a80231632265c13f87eb05460a0443e8691003a08c41198015125a092c7e18f731fb60b6c16c82d3072e022c76343978a8614c4125822704de00cc120875d0ec21bfc3ad90cd01ca01642e586510b6e38443c18564854714c41198f19049624b20eec7c503ba26bc48489c7046e27a427c820f046a008c58c8997032214c4118829b016a033445280dd05461eac9f286ef14010a8e0118531077608dc119874d03da06f40b287cc83bb08dc11a8023163208c40ee818f05460a6c066839711e621fc0cb8469120a29fc47f4397831e08dc11a8023163206440c9888d132611a453f8990854708dc11a8023163226340c888fa83bb1f14298852301ba077444782cd0e590776298852301ba1f140ee887f059a189a0eec5310822148c8d687ab0e9a1e8c37a829f01c2039406e81dd09ea06dc11984110a620a7c11b8fc3054608d40118b19077626344de8397102219244e641b7846608c47b982371f86008c3488227046a0a6c7ed80b5019a166c2a181b710d616f408f803d0e0b433438245238f8a08dc11a8023163208c429188f313121bd414d80b5110238a2291c4f50f8a08dc11980230a620eec1188235106e148c14d80b52722220442a888904221c440b2835b09d247fa444cbd711ed21563a487a31a622152440c0230a620a7411b852b099a47fc35893490d7318fc1c84523859a08c429182330a5608d414d81130d7121568d688f6906f247437a93c911ca13d40118531077608dc1188233046a46b43d5829b03da02d40b293710f9b0d6c26691fe8f8b007400a82c90596024495786bd10e224b2397c4d11079104620882cb08221cbc4968933059211b4441472f88220b243974779933611b4446472f803a005404882351da608c429182330a5608d42c88f6e8e5b1fdc4d246278fee23ea208c23504623e041198fbd0a4614ac20887f71246098c2c88ffc882308d401186910bc63ffc2dd88290f7208d41188f8124d23fda1d8d1ad27ca22921b3c4f909ee2792011c02306ce189c16687f686cf008c1b386270a6208c411a878d053602d444083b111ee244443f86e901ba08641e687ab0e62042c04188b487630d9c298829d0c4e0b3c011878d110208c411a829b016a178c1d884110ef22684458819101ba1f14396810b10aa009c95a90a50b751cb631389b7046e08c4396872f0e961ea40db83c7027e0d741b9832712e51f162988779116203743138411046208d414d80b50f8a042c396874b1ab628123e2c3670ef222c4011878d1102020c47047798c4e0d9c011878d11021de444787c50a62223c06e8989032210441188235053602d4085872d0e9620da3e2c08311891de6313841106ce14c4011878d110208c411a829b016a0ec46fb940d0f561cc43e2888d01ba042c42a85a101424ad43bc82848f8b37dc3d187950f561cc43a6940d0c4e10441ed8531044e1f140c8927323d613540db80a1256a229408f87cd01ba042c03f807b0e092206313891d1276246447287c509aa24b2011c0230c4e2692011c3670046189c298829d059e08c411a829b0192274c4c689c711f613543e2402393a60b344918231046a1ba414d80b511021eac3988022910b032414d4879833e139468043b18762189c43c88f70c4e08c411a829b01aa269243cc3b110f224449fd80d513a521e61d886e911021eac3988879110a4fec05a888901aa0324011c023138d009e118823318d5008e2988027003a008c00a821d112603740858083119922262668909099e241447d80cd10fe11a492588fe910f057c1c8488591ca1e344914881879a46b49d84879876208c411a829b17ae242406a89c690031e344c643b186ce189c1d88801032226248db89969003189c1d888010f5637dc4d788370dce084426a93209003189c1d8874d10021e543d18df7106f08c411a883690031d343138367076208c411a8801106f20dc4d748018e9a08c411a8801132e20de97e8e78900337dc3d2882f24e647ac298827f050219cc10786e90e621d341188227046a1f1426a892d10fa271c400869d05361fdc05a80cd0bc606dc452811f01ba042c03d807f0e1a1bfc41487b10b7244b42a18f9a90031f1426a880112d618a450048018c42083c11b8231046a0cb409f92fd036d1fde298829d046208d46a4829a8f8b1ba43e243b18762189c4db8bd714090ec649d83b1140a13444fc89d30fee2784234846711620b3450547f78462106c7cf826104c63b9c205905a876308cc31389b71faa281429884d1235a27e43d189d3040a106c3e189e086cf189c2988237046a0ec41d583a9106e19ac0c7819d10f226dc49d898713f224441b3824b10021fdc44084b68fef1fdc3c7926f13e1) (ReplayFast.packedGroup 6 0xfc289ce910f5d100e2b5840285c3227472a4195a85637d20bfc8af0b9a36b42da8791049222bc0a9854b0da21b7436487eb030a08cc266803d02fe18e4208843925f638e41f38e4f0e5a37a20bfc5b5007a08a43c88249115e054c2a5916b0bc6122c0bf8621115213fc8bc835d09e60e3419883410c22144c72d8d2f1aae399470283d900b2182c18282e112de1e2433287390fce1f74386884b029e0544710819502f205f426881ed18ce037c23a4513915e122c2da8791071a0d04198803d0b9a0f9c3d887850a2639040948e008b6b16d46c745cd8f2209240a983210b9922be2da88ad9152061427f879122f2133424d840d0ada10e422188ad12e2096416092b6915b13f427f8019003622ae97f84348b6b1e4424b88a9030a13fc8bc84cd0da207fc27e840d285610e422192fb014e10d41d78593256e178c2da8315068248d22dace390b6a3a7c6e1889d05ad16d69d283e50f6a43342da869b1ca922a63c880e3114b482c0c2489f9a724c046b04791913e373c3c88e49114a098c6d648a5914a36b2453c4cf16ed22969438e3891470aec16748a184c64a1a44fc7911b5a102c71c92871b9e09846a8448189021f1a44ec3071c01209e01a88268a8f151c18393b69113180430188891b75226e301885491334a54415489389fa385c88c8e8e912313346e28db11ade002c09f8847093622269798da69107291c51f84cf148120de6a38df11c0917362a68185099a17323c8c185099a0a6422145cd848e034c2214375849227441348d3c86bf39240a982a31be1061626692ed030a224426681f703fe13f427f887f25ce20dc68081d3027e1e4410b816d06be061c3a087a7222244fc165888924b233842348ab286bf13f40c2887f0f22224441b86c906ba0dd46b88888830b133436881f703fe0d7c64e92ed110606140ea435f9122317c27f8cdb06be2ab44498ce51122317c1af8aad19ee192427e8ced0cf60edc27f8cdb09e6173444c82cb195208641bb86ef25120f2a1afc4fd19da19ec27f8cdb19ca080c36b82cd057e0b2467a8c3b195230042e180e90de60dcc1af8d73190e1e8c1028795055648e487d489398760b04449489989fe225666d889388d633d2448c4cd03ee07fc5b092eb1105223e9fa8cad16620df4628488d9566133c555488b80ae0422444cca7099e32ba442cc07099e2ffa3c8c7911689220e27e888190fe33e467684d3174921fe43e8bab099e2e8a43ec4d109aa33ca41bc4fd106e319243bc05700b20422438cc290c52309a437c5390a7a3712436d2f31c091c0e06f91f88cdf0e042c18702866f366419b450d870e14349ae83570d8619ba435c04318fd215e10b814909aa490c92048558a8a1a6c385912c8993152c264483798ba317a400cb8709a631ca3fbc3111ea51fd63d091c28f07134c3c146b782d605b435b407180e236f20d4c1a90d1a4d0a356c6f90d591fae12491530ada054a3e6cfa906123e1a3e4c0f700551f1627486b081cb039412e478d851e39fc20847838326457c31e87f48ef311ac8f2476d802a132427a86f70d5d1d8616092d28e5b150c3dd87b50ece433472b916105fa1a4416a470582421212295c52b0ada15ac03a802a8d7b19c42678811100a0f7a35bc76d1361005e00b92648d67005c7284685802e1a120d1c0170345194600b921c8c9f005c9024647802e466a313c01723bd182600b8a9283b7005c0ed45dd802e36222e8c01724e9172e00b92668b6f005c2ee4565802e4692299c01723b514c600b85d08a47005c35944f5802e4432215c017214100ae00b802a8823005c29943b189d6451a1ccc5cd1b3d0e560b6833886cf191c3ad4339842a4f4a011c02308790cde0fa8dbf04ce36a216dcf1704c63cd216cc1fd26310b4e2a087c8854709946a9429f808226e20d9c54903650a0610e917c84ff05d491042278dea4f8a0f0c5d70855077609791dc81e3005c14e853101e106fe27b8608836f0ee48954167845e059a0cbc215037d048e1ba81e081c313e4918407f8706489a03dc20b2189009e07b938e8047110c2728434802b0a7c16982810046005437b80e122060b341658231046a0a6c05a89c10cf6065c27a85e30d2214c41dd82271126269443b892301ba086c8d687ab0f461cc40f68795021643ec1cf807f00f6009c091827f0e0a16ea00ac2a3002a0ce449940158a62077406e80e1004606dc37c910305a60eec00e80150b8a0d9c95780910d7a24a449b89271172065c33d86eb02da192410990f683bb0b4c0708023036e1be488188a10cf622a40ee888285a708d411b80231632200407042a3846208d444280e0853f271c140c78d01c10936041810a83bb038401186f92206228427b85310b8a51741ae83bb113a22b432486eb0b0643820dbc531053a0b3a072c4cd150d038611b823500462c6411881dd054603844bb88ef01ca25e437a81b70dee0a6c05a9371099a1344357868112fd06de3fb897a81cb0b24165888b08da2612070c2a305b6104411b823500462c6412688f3050203844c482c905961de2070c237046a008c58c853101c2092c48c40e1846e08d40118b190a6246b414f87ab131a078c06e80e501c21d340db4281846e08d40118b1911e60a8c2088531046208cc35b85c50b9a0a844cd899105960b344c4829b076202d49c887ab0e9a))) (q (q (ReplayFast.packedGroup 6 0x16488042038a9a065436881ff048e003c008801300960a4c1d7820304534734160916a840707dc0ff81cf0016391436882030d921b5c27e84ff02fe1aac278838d06b60be42968435087902261eb83d91cb5007e0bf8e55003e002c7228dad062212546c7401f8112007c700414b85fa0e3200fc293003e39542a782fd0da207fc1d78228803f0c6c6bc82971bd208b427e82dd2232052c7278e410c020f74724805505c2217c3d8801f1aa237c471c401f89fa0b7488c814b0eb2390430083dd1c920bf48d58e390a36007c9818e3a863713f416e91190296390430083dd1c9214e402a82931bd208b4170875b0f6238e41f48e4e85c3166c72742dd811238020a5c2fd0a9a052c123800f0806012c8d081950e2a0b747208d511c7235e471d83dd0242151402c83ed0f6244041498de885bb052c0ca8d8e8297052c70e4229a5321142044c089061208a2044c2d101110946007922a8113052c70e8d8f01120b846d6942b0eb102260448d8e8297052c16e832504a20c046c7425185fa052c128854d048e004c16e86d103fe0a4c1d784511c010b760a582fd04a2395418791211b1d09460a58759061e08a60bf8e548297002c722817f092a052a0c2c00b092a39120bfc00b092639120a5c14b1b8a0c3c6c2414b86160c346ce408980161264722400b8296125c0a5831b1bea3924437848d0112002c0bf8db11b763714300915482ff002c044814b091a0c6c6fa8e4910de01541368d651ce6399432f8601030a1622005c08902960c6c6fa8e4910de04fc005817f1b5635dc70f8d6504c609bc2838dce811305fc70e808902960c6c6fa8e4910de01541bc837d0b12207c3dc83e51b620c3473941858636052c6fa8e4910de207c40e87b9105a0f946e08e72829722b436481f702fe441c36b82030636054c124835906d21cb2044c17f030a022418d8e490296054c13182290a7a00f49428e1e845306140bf86d704060c6c0a5815304920d6472480890a7a08a402a88650016124484b8d771c3e38ac6fd83d7259239ac30587b10aae389a0c2c31b029621a418d814b02a6392404482630a7a167c185929f0eca046c39c85eb0e19052e18d8e49011214f4266872d04da052c09f830b0ec6126c6b2886c82971cb4044831b10ca052c1868e5482970c6c72480890e5a09b429e84fd1aca39cc32f896f02be2b9c5af84d116c9022604480b5114902260a580890f11052e6d8808981120c6c0a5803f0eb234f418d87591c9214ec16e83e482970c6c724853b07da1eec39d8089029637d43ac818504a2153c24585cd230e227c17e91aa84a30c6c724853b011205fc266849b25e6094420383331c6237ec1afc30922f50cce3d9881b0f621da402a82670b12197c70c8e81066626c2128c31b1c9205fc6a58d6b1a8e197c128418586361d646fa817f099a054c24d81850a26352a0c2c1851b9e320c06688a482970c6c724853b07da022469e82dd027e0d7c0a9814b11210d7e0bf8dab011234f418d8e490a760fb43d9881b0f761cec3d8876900aa099c2c4865f080e37146da848b13620d9436e42dd82fe36ac3d9881b0636392429d805510ca002c6b7814b04ce162432f84971b89052e0718dce81130c6c0448759029636c401a835e82970c6c16e808910ca00cc1af814b00ae439c3f2414b8296054c02c90e71ce50d7e18d8e4905ba09c402a835f1be21d1c93f87bb0cbe0fd216ec31b01121d64724817f1c3e36ac6f8803504de4bbc3dd82dd18c50fd66b182dd8e3a0b72044c17f1c3a04fc254871325e600c403b831b1c92022438c871d0e6e1eec41b811f0602053a044c271006202241fa888a8e2705fc18d93531c560d7c73244a98636392409f817f08ee4d4c0a98269095249fc70f44a98636392409f847726a6054c02b803104d20224389822b02420f7437f87dd09521f9c97d8e7b06be36c46f680990f111f9e18d817f1c4e0d7c73047dd89fa2bea3e7ce310f9e367218dc31b1c711db640084d5099e2e1218dc76d0e5a0c6c6d6817f04061b240fb86d722420c6497147af8f0a04a23b6c54925921eec3b3829f0e5a0c6c24b826b0eda0c3416b476d881635aa18dc40b0eda133418d849b0e2a363c979817f0a2638c46fd8603061221547174513a5e6144c18783011c31144e97984fd0a26046c08f84871a8e38642fd81810a8a432c8c387b7035a20b49608ae08a271ebc28987330f62053c86587cf830235aa3d7cd471c321e460c093c28a271e1428986030f223a5a289cd6b0302144a3c8c54521964f0c3db837125351db6101817f0dae133418d849b25e60d5c70f8d911ce63814187811f0c061db43d78d570302053c39c883f0f211ebe301811f02fe387c18791991ba60ccc3e7878510721e464338e708edb364438a803d1b620cac8d0431b86361db46c8803d006e36c43c4c2991af91db601d803f008235b414c8d848e2b1c5401f80351a711c566c880311aad0c6e71c831b02fe1c546d68d8f0616387238ac2d71b591c366ac81211c811b766dd87151b090c6e38683e70dba0c6c3dd873b0e5a363c2458611029e06042058d508e5b05fc70e46dd8d9207dc0bf86dc8e1b05fc36481f705fa1b7688386dd162e387236ec54b02fe133410186d706ae0d642b6876d22d5173626686d10d9213f40d686af15c1100e27f84028b6b) (ReplayFast.packedGroup 6 0x3a5a291c7fb226a0f8a28bc1c10211144e02284908a0f02b408444ff8b060e1433244fd8ce6394a279c1090c9e1242038cc0b099e304a005c00b00e112a60058c7e8933002c4354491801642d2247c00b265d11f60059418889f002c469441780164d8a201c00b0c290fee005860c87eb002c6cd43eb8016375a1e1c00b22710dd6005861686bf002c92b4135801604d2199c00b0ac90c6e00591be85c3002c884420980162172103c00b22a50616005852282f7002c87c412d801604b20a9c00b0dbd042600582088117010c04540798016070485a40038012000c05c400b801606146c7401f8a2a18c2005c079081605ec71c803f1c920fec3da90cd0212103c97d801f04ce098c0058e390a7601e40a980551d3e38bc0828dc282a701e43e88de7020a368a00fc109081e38e401f8e4907f61ed4866853b02a6007c74f87d100ab17b4869401f801638e401f8e4907f61edc416865f1cce180400f400b82124bec71c803f1c920fec3da90cd02f6081c005801f9c7200fc72483fb0f66206c29d8055003e16149d985ed0c06224a005ce390a76002c7228583091237cc8698e8e840f04242078e39007e39241fd87b7105a1eec39d87b10fc214ec03c8077003e048430090c71cbe4ed48c292910416470c0b68dae821338f4724817b00f20b84103810904c60c6a103c2e1040e38e401f8e4907f61ecc40d87b10f7a01540bd801f0bda160c6e184ad0212054c2238e9f07f24ecc00285151d190b8671c803f1c920fec3d890af0f7a01540bd801f05c217b42c1833308f6111c0a983f91d3e00149d98515082d0cce03c84071cf90b8636c86c90bf238e401f8e4907f61ecc40d853b00aa05ec03c80770b0a081c1708333053210f467390e319e90cce03c8b4916c610f4234811314510b8636c86c90bf213fc66e82990879081e36c86c90bf238e401f8e4907f61ec43de807909fe11ec2238dcf19ba038c21e417b9c7200fc103817b07f63922103c17b040e1ecc40d8e391c92015429d82e10b0d0c6e2038db485c3392427f85f100f201dc1708c0d182a1de41648afd17e605b41c191c885c313fc23684671812294c1648af717da0b761c185e8840f1ecc40d8e3902f6392402a914283ef11e432684a2832b337c558846919ed060695590d482f7102c03c4169a32600e4955414f82da479c9ef40898ac61d6a03cc08900f236c404480791a7a05a46b7814f1c9210146da8059030a36141eb802f1a4a007c0058e45040e07dc27f8493091237146dd854511120f8c090918527661ec43dd87b7220205f43f0873b105a368c9488485218e4ed497d81930ce21b8c6dc81190136113c08388970dfd053e0c28d8507ae00bc692801f0016391443b853b05ba05f4249848907da37146dd87b10f761edc4448121215e1f8439d882d27664a44242863102a2440432e81930ce2368c97d8db901361bfc28b822b082e113c0bd4079830201e40c28d9080f306540b48d7d1ce2007c8c987650e4e1ce42a18033001639142448e6507ba04841708e6112ca4af403c814e85c34bec8938dec832b355c0b48d37003e0654a0a42dd803e002c7228db10a7646146dd848f25e637140bf8da682d305a416e8d5f011236e416e8e610a9200d400f92b885bb002c72284fd09fe44520b4c31b1c92015404481691a7a36c401a82dd0a760fb43d887b3215e206c170846b088e161c1ba817a85c3022417041698112007c29e816900820fb47ef87b104de0dd48578d33088e4b2c14a8d4282d3015400f8d5704de05a43af881b1b6639c218dc089003e101418d8d571b62396c01984471ce2150c120875d215e4b2c14a8dec8637022400f831b05ae34f218dc089003e0b5c2028db51b86111c6aa87b1215e0b8696582951b450b7629d8055011237c443b87b108fa1ef413783750e3605ea101c2ad053507fe28f8590832b1eec3b38e568303007c16b40898112002c2448e4482ff15141af408981120604715817f0112060471886011a96007c0058e4509e6125470f8d8b0e2a151487683e302421ec43dd87b707d61da43f0873b105a05f4382929102a218c40c986e3032a0fbc63184e1094a09a402b824f1c121fc423e80dd282506560058e45003e05fc04481811c62180470f85451a96125438a83e30f6e20b43188d8b02421eec39d81510f621f8438290ed0dc6064c948864907d605e40be87b30fae388c2068d2b001613cc2bc86671096202c0f68505020611342384181853205fc0058e45092a06046a88089040e1b240fb8119032a041c5098a2b0702441c50e4195803e35b46be8d830c3a1e420c0c00b1c8a125438a84891aa205fc044801f03021f3c3ac8d911b2e10142a286011b260164876838508fa041c1e1416f88d22fb2044ce39053235e40b792fb011239241eb800b1c8a124c24481950f6207fc43b8759007e390409091011bd107fe02a8d6b1ac2359c6a1860110bd06566f883e91acd05be04487591c92002c72284930912354443b8df10f621eec39d87e1215e14ec01f8055003e34b47278e3d1caa39048c0809b0b3218040908e6f218e397c948816f2766053c3718693041606bc115844f0211022614c820306260c840ca8405011207dc0ff81cf0e2a002c72286d10d9213f435584f1091210f497d8e551c720f8c3d88d8f0c2235446bc8e3b1bd2)) (q (ReplayFast.packedGroup 6 0x1bac449490184224342264c3170991186e30d8900840f092410341bf8f1606fa4c2c213283d260e01891a6930315148aa41638776058a4bfc59b136525f621d9438817714ec05d4173877205ca2e5d33f0b9525ee230857492f311a45a04977952e1fa465449758396071424c45298a524df467f86e719ed14a64a98529194611a454b4973871e25b400a8047190623444704971870a2a8a4b6c01121e525ae07d810892d3433c86942f183420bc24b3cfeb204225962cd85b892c74b8488c45af802a16ba11dc23b1f152336466843c886b10f421a896189ba110a432cc0510ca301a42dc20b10b5257e0c8924092bb388496b8128920f333c66686e3120d255665784d5172122e645c8954920f4ccc59c8cbb186a333464c8cb3172e333c324816d0776241a4adc38316e125669dc88ea92af0e041bf8b52917322e41bf8385199925565f98c2707062bf2294c25d0a5249724a9cce519524cac5a34529a32a47243d5816d101633ac67485291741048e9be81228c4f4cfc31342f1802a0bc41d74951826e0422176c2ed0755174600a85d0929f125c194494d85d60ea2483c673120d252e6e588ac85e30a3c17883ac827704ec1964949a5a64cd48ae47cf834600ac27887ce8b5f14c42d74947842e2cc24a2c2d124e5016e268805a9287159412c49418b1e104249fc575081924f6340815292771b3c35749078322241a49cc16d23c124de10f80cb023124ce75c892f85ae3b8a496c92d04d609947b9492d9d72097c763492b925624b47d2826b1dd924b613682711d7124ae80f8f8904de3b5a05dc03b017524364868f891ee6099c7d2490d921a09b412f8fd892533acc7a782611e9916e62a093dd0b71249e81682d71f2d249641487b9109e49a475b4923a2363b620c0c0390301081e0fa8206923b17e486f8dc692331b0c36785f8922f244c82749158a721c4a489cee304d23f42488cfc704d23b62487c25900321b5a486cfc504c6407a485c7e511bd24260d184c4920b3e8c775826f20bd240e0fc80b3085524061d2813705f523fe1e0842b0056042409b835a91fb1b8c32488fb81d24aa247ccedb208209bc7c948f784962c7a47ac03f1e0523c621d88f106e60dec59e48f191e225ba479cfc71f16098c815486997ae21a465748f1870a0e0458742db85b63c320d9c1b323dd23be57b8bed072a3022476cc0717d6301457a8bfd0dc64caa03fc16d00fd23aea1f8bea91d30efc08448e7a09e419c80890991ed123967788ee31d66426476a48e38d8a4b42470c35906b60c4c1c848df86b250f41ad48d984d23ef246bd3eb1cd12356020855b04c61c52469c347071d2346215838e8e2709a438948cf95ee30441c18bec80bb211c02e48cd886a12f422148c5815e068c21a460f8c1e44b2460c38506fe2e6a45fd15902511cb60538437097a10ba2d0c47b088e1cb2050c5a10142111c640847a810b00d493e8084917b0f0420887e506ea4d2245dcc5f04ba3142220c3d908810aa65f58c0117f60aa45e347cb888e46043e5847291734f3c59c48b7815a00aa45ad06920a23dac0bf901291673f6c777826920c922c65768af306ee2c0232cc5690cb122be03a864e915b0fec1ba832c91530e141b88a4c914b29dc3148ac0913f1f941ad440387f6100a2d7c5af082122761f591048eb315b42b28758912f1bac33348938dda1b8c68f45498a8a15249d28fb88fd7152c1fd8642893f127c26a84cf176d05ee1df815302f61faa448c159005521be366886e911713545ca488999964ccc0c58741101243445cc4877826a121a437c5af0fc904ee09d849a8d1b1a348da486d8aee104242dc14910b521ae20f90b090d331445988cad042e4cb2432c62917a121762b28254907b1f940a9483795ea2dcc0a48bd0903f3e647c283091e9520760b78a4e900308441068a568ff708941c7834702111fc609e802a8fd71a1c20847e988d2328a3f3c2171439100e201849a8fcb195c32a84108fbb192c58e47d18b52054a3e7c13509351f3656a8acd267a29123c8c37521351e260aa85d08ec715cca324115822a3cf23afc4f10d0a31ea3acc25b0c9e10ac08447538a82183c427474783f607cc0e94739888a1c3a39bcebf07211cb674a84728e4b183c6f8471da0460c447ac471b8c720cba178c2f108211c66a05838e8e2b14ec74c471380ae156c6b4470d861e3ea208ac65f1e81043e08a810f02111b7e0c986711bd51b76031931c8db307ec100813c8d5313d435446d78d0a1832368c0af02111b260d184c68d431a14261464d85fa0bda30ec5150b26121425384348c2f49dc96945cd8c96173230ac3a1053518461ba82f68c1b16a421a45f1a7b20f2a1d3c3a7052117ae85d91b9223117a601b87252579108e0d18423016506960d281a10055175e0ba813c8b9b092c1b790b88a1b041c77843dba8461f347a6416785ca143202dc67b04224f7c40287f3107a0f6c0c984b5100e1d2c3ca88090f1e0edc3768d5b1a7e0e7c1ce92d92482026c0a3814102ce4a7462587e900b61e2c93181288b3f457421e458981e20aea2b2c06f00d604222abc1fb2226424c2eb846285c7119c513405d8a8a00ec30183d9023e432c0bf83090a461ec43db820b21da06bc3c2882d1d2e0b8c318816b0ce61b8c350909d105e440402e87528a9f14e4851453d8612) (ReplayFast.packedGroup 6 0x361c336842f00fd089e0468231008e00ac088935508c61ac42668293022e0914166823900ee19b44fb8165021202bc03fc86f00fe23841248227195a32944ee8bea844f09743798952834f043402388d3022e0e4418f8299011a1944999824506260e3c20382bf02220b341498105047208c41ae80770dfa069c015842b026a175c6c3849b031e06843e787632806133421e88ff2816103c32289a50516241c113850510121dc43c18cbd111205b459d478380ee119c4778cb70b0609ea145c07704ba0a2c4368b6516c6160c57e41a7822e0444046865108160afc166807727121e0c21181a710c202cc0b2842913ed1e0e03b94030fea110c24d895908ee28843c1887f20bd1fd69998077099a13c421e8dd9081e02bc084816511121fd448382270a0a119c40488ef196e32c442280da8feb097437987f480bb017482b48d3821a0a4c0238c8301220194031838f072225cc18991ed11a60b3a086c10d11db0f041c74305860a4022298c443087a12ec306439599a6133c662428b84ba0e5410a8c9f1a22342c1e386730c7a12da086c28b021a101c4768391062e400c1ae80770816246414a82c1059a005431c86410c7e124c29881d7088614a487a845d03f65092476c10d05160e4418b838f059a0a6c021809121e2234e20588e285170a2c047838f021a0e4418b891d011a234c1ae811305fa01dc20584930c7e110c47689fd1f49234e08b81110692234c4fc8108923b283c145c10d002a25b44cb82cf07220c5c145838f0086038c14a88d114090a2e205810d080e0b3c00a8391071e0a6c15782ad0c72190414548b79322280a086c39108160432436d37904ba343c1ca8b64821b04341c788b712da0054203835d11c6263c523891d0086038c215940b065a24648b180430122484414a80e31232238c00a80770aa214c42bb84110b5e25d424d9119084221b24bac04312da25d4958491d8aa20e3c471898f06ba01dc48e891922c6005414d832d04fa0ba4172853125a617e422e86e112ee27b426681d70a5127b614089ec923b0e3c471898f12da10f44b0891d0d8e3b2c2bb89fe8feb4ccc48383cb06721eac5b38b5b0fea2b8a4ffc9ff0535291e160810c93e327c459c4a2199ee4df44a9486d92ee06549be895310da11a45a0839519ad21b650f839515510436205810c8b6f25b421a410d821a101c45b82cf24a62252145c5b705760a2c3f2886c821b22dc167838f144219b40864a21892a288451fc2950885043637e84070aa222dc167838f12da0054929832d1d960d1417485b702a615dc36b8411087a16ac29781f3021928864cb896d002a01148b383150856281607891ec83b7076c2fc49e3a64629824dac9e3136a2b3c2358d04936b119c2368ab8911322244da8b6284f309e42c187731092225a45bc8b7072127e60fc835b055a43bc8e748b7822e0444507808f011a0054502802b080e0d741c788b7065a044c058843d027e044422f82cd00ee27e2507c113053528363de930c9417282416b904720923f440508ff694133e747c08f7301423e7a4fcc9f926d24b943798cfa940f098c82f4a05825a04cc1964a0394e631445888c5f27da2f42500c9931f4927fe2a8832d05d24572094d0090252412a4fecfa70bda01fa476c2d71e3623b24fdc4e325f127e69b48c59282127de9b48339282122de1a18133116e04224fac91d087927ce1fe841d082127c650e8469166526360fc898c93df1d8414d49ed879609743d18205155a30ec3818cda93d703542ab49e985c611b45a8410d83f6043424c49e78daa21ba4dec96f137a25bc5e6837115d9279617c934f089d278e5698d1f08d234224f0c03f23111d8e3b191cf27a244c40a94951805604ce099895093bb1bac13987731092036a03fccfb19562d2403f8ce693b70db464a49d98872118ca1d49d5862e15422e9c5d30aed274e21081aa937b0e144de49d19eba3e54182900691d304dc09988e905e9273e3e8843286c30d84591436388760d8c5ee49cd82da2bf24e5cb331676119c59c493d8df224f24e3d34f07f51f462d287d09383292c5ea846d17a522564e08894831305240c449c399ea33f499e8ba693834444557846919b923c6634930714ea119c53d48b191e222c44e08383269927065e78bf685c728a41718a20937f117c22e925303e608042d349bd86de2c324ddca1f169211b45a349b998c229cc2368c5e936701044d9483d878220f2369c3a10da60bea2cfc5250a3a14b42cf499f93722bfc4cf8bf49373478c9f349b796ca0db464849b595ca4e1459d48f5807623d24d9c039007a3c2244ac895155926be30c8dd125a526b6231861f8daa1b3c30f85dc93534b4c21e47838f06266a0ffc52703fd269e5d78a4308d22eea3bcca59181e29643bc8fbe934b177423149a3980629442368c008a0700ec28149a1974e2e7c2338ba4933f0e0c615499d974e32ac67a930919f9266e5d385831751237e17283ad0d9a237a444c3391112334a4ccc38315ed265e00991568f07265c2c18cff195a1e0c678499799fa32ac3c18cee932b160c5584993a0220c147b4498fa2ce263a4c8cc5b02da2c424c7c96d008a0244313940121e126360f881ce80ab14dc02a4651802a1942291c03f0a45262e2a1916093130e0c85e498780764c52315c04d0c550bb634382ec9127))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0f981ce979b4b847368432874b0d0c1a283a505b2042254cc46708da2a625a7c46b19650b8e1718b4f08d62d8a5dfc5c510292ede87489588bbf0afc2ef8894976311b424f4baf936a18a455b44d989b20d6a5d6c8930dce1bc46914ac3959e2b0c2698a408f9303cc3e44bab9fa209847714ba399ce1c8c6724b9fa10e0cb251dc6c70aed271e2338a3a83930ef415e89c6838707240e18108972b3b241318ef290671bac4198896970b09847e843a582120e942174b7788560d6a58dc5df059d2c662c482ce825304a41204b17820e3c3a094ce3502512c3e9ac84a4920b2414574cfa3250e413253acfa305ae413230dd2b30c3529ce0418c588c37095c42e861b040d27fe09c906e93fb41541318fd292c711b467c413b865a126c4b1813a9307269c520846b175923a647482f692f30e1c03f497381620e8c148497187022b9a1cccca918762ab41cc8cda92af255c65b838514e9072e0e581c5091d25a613582711f65132e34284ca92cf470c6614965954a135451b46618dda1982444c889061e0c0c7aa48899eda0c0480a431b863629cc4444927807e00d4759450797e62f9460e8c2714ae1bbc9f2863d23a102a6054850691130c6c4444907825e113a481c69b149923be17488ee916f25c44b948afa12a4e3484888ae9123006c07d81328e2b124c0eb4521874627fa26cc2011206090c7da42a384360f7a132ca4f14ae4e2c52e423b8b363782039c23b059601cc149829904ca22e49dc8369066222c4121824505fa22dc16680150bc6110c21e93290cda238c2448493092a0d54470862705a20ba40fc8093084a46f420885210aa60a8a132c07305320a4c165823b0bc60994493920b0e2909965748265120e22442a089691cd101ce2f1823b059601cc45884d88e2b0b342f1871514a1249e16685e30e2a293c12e8a5680e70b2c11d88e3081a249c1b493b900e62ccc22149278476178c26c41db802a1bdc0ed49258402240a38ac9250e2a041c76c94311d891c567518f2f006a1c5478b49259dba041c79a47158ab63cd438a8f2e80e301c4453846914b91dde3bb8e68917b125435848b786d24e8c45843dd963610f2151c3dd1f6e22dc8328eef05463f6a1eed04b1ebe3b8c7e883dd0242260a45bc54107ca1ec43d987691036161c77692451fb113667c4901f202e23547e2435187da136438a423b85960d4429493b904760d4429484050b1e16342fb85f50af2178c5bb82cb059a178c40e896508ba22dc6ee8925163218a40ca481d8bc6259a294c0d526510d46165835127720d44202858f0b1a17dc2fa85e3162e2ddc16582cd0bc620744b2845d12b225e42948ec11246406c04092de903b249c475435185960d4445c858d0582163c2fa82cd002a17dc1658369117a22c458b93a3103a0a64221843d099a1254249841d06560b444fe852192e22c3c1bf88c1070a326c2908cd4961f11a453a481d91620b34599892d0872107440e43518bc62ddc11d82c1080a163c2c685f70bea178c1a88967052a26a21a8c01502f61b341788351053610f44b092f922ba43d40fd831a86a31b341df8295018a034c1d583af00560dd417b8351161d08ee2c7858d0bee17d42f1823b16ef0a4c4b3423b85fa00542f1823b0b26104431c832916c3372c1ba49bd841a289a1b1c21b042228421b0c36306c226f25a8c4d31a2d2d165228469176125e650f8979168d2cce24a8493065d2c7614093789637258497c4b1992ee06541408e14914f13544534b17802a18249c04b0f83f601d2586d02b1db209bc7c54afb858215d2577ce0326892bb606780c30c4d2ba676f8fcd04d2410a55cc41701ad2a4e122855094ff005427a916281433fac80d8fc5014240624c8cee106223ac211dc991047525c653f837f12e129fe50e8381145529d64ab8b3294e70a3c208470986521c24197436386c626f252cc155030901ce06980c50b9601cc3134a5380964472526c54119b20fb24cccc2717e60ddc5e9481d92e6207423489991821281614c832e92cb45743b0861925aa0dd46e84927940a3b044b289228477249c2dc823a948f405c9438f88944300541df817b0d9a16bc1ba83aa924b3b0449185bb0a8224924b3c967202d28167bf8fbb04c23b4247fc01b11fd280e1b78b1a93ff16ac34749fd97ae20724fcc25f1d9127de853890093db48348e149dd88c603dc8e649919d8216e4491498f87d610424bac7e506b10a8e151884e8bbf177c4ba497b97f2510c66a497581f20aea4b9ca1314b60e0c5274889a3e21042132c8891d4209c41328f1e92a70db4645491d81062ab2483c911205523fe00c81ab0ac923be3f28354800f001c2da48eda6924532469c53b0a82410a448cff11da209a47dd48899e6a3a8c1348f168c670dbc58f462d84c23f12285c6330a1618b243fc97b22f121de26e85a290df058444846258c4a1d6a1b2c41d08710d8e1b18b0106ca2bba1b1c37d06c521b67e78f988feb15948e647cf89a62b0a3c1cee10ec73b6c34d8ede8e3b1c747c4442f82660be21b0c43b06f60d82145c7d1086212fc22c8108844f29142368bbe834f309c2368a5a821b13c443b849a80bb404c7b5906920a2392c02e8f3e80ff23b408688d3022e0e44122838f080e04441668293020a08e4118835d00ee069c3589355099a118c113802102ea) (ReplayFast.packedGroup 6 0x7641a28dd08017002c283c2cb0721048e3ac8c5f174a33dc6548123168d13662fb87d0821b2a2c0868a6c88830a043088b3888032a5c12e8aac8783020c4c2439991162e72154c9ff035612f424d41cb8c921f720cdc213010609ec3a1818a82f74fc41b18ba4821b092c52d405d970a3e6a005c2fd06ba005416582c1071e066c1e0800b0af210142fb85f50b1a163c53f805d02f60a5408680d501a6031411281cb086e0aa40ac8c730dae0f0c41e864508424ccc1cc8c7f16a201c49bc8bf287334ccc4998a7515862d42154c94b173e108420841cb8872117451084950aca282a086c29514fe17d42fb82cb071e0f0417e80150396279c1e18685021a3afc505410d85fa04320e5c3c1002a029c5a7894b065a10441a287d082f70174165838f02f610f42218495263627ba0bdc05d0016163c2c682cb071e005453f83c105fa0a6c0bd8655068a45741968495091a057c53a86a1110105ee2fa85f705fa0f0c0bd85ab0d0a1a3c456810d892a057c07cc88114e90176005858f0b1a29fc20282cb03360e3c16085e3002a0a64a158313052604344b0843d2806017407c81ca80bb0d243f2859300ba16e479d905320123fdc8238fd11ebe00dc29f8603023e026422041cb853217d42fb83c10bc600541e1817b0fa214c43c6868f012617ec02e81cb0a12166c7698f27104e3fda0e5c5b91e76414c80490471fa23d7c01b853f023e1102086c00b0b1e50ac14c858d14fe1014165835d021a377454c88ea821b0a4c189800b0b1e50ac14c858d14fe17d42fb84050af20b2c0cd838f0582178c1ae8015021a072c15486450fca164c58e90f5084e2f3c278888119e10aa62c7858d078203e440183c28397279c26c410d8472163c2c68579071e0d7400a8249069209d407c817b0ee61ea447e839905024fba005c2cb071e0f040cd835d002a141c2a88959062a0d0417482e705ca0aa414a810d081a32c406a80c5123200ac1128401001616bc4e98410821b00541ae82cb03360e3c1e0850712b20c541a082e905ce0b941548295068615441608919081a076c87481cb1bba029c00a921118b2115c0158411084e033c112810c83970e3c1e0835d0b5e316420088eb0396471c5cf42a98aa20b04165804f053609f43b08c87087a43a415449598a0e0b2c1c7819b058200544ac840d11c6246457d835b03f22edc06980c511a12ede21e94250535256628382cb0336256424a815f0d62103457d8bb692b30cb4283c2cb071e0cc40cd82fd0bc60d74122911f06260a4c14c89590cda10349d08961087a110c48c8afb196e4ccc20784cd075617e43708c5d0a0e0974a20850492b30a641498313048a447c165838f0662066c2f188e3081a076c57d88e1131a256462ec8b3122e3edc1f285b90f62166c3c290011fd214f47a84ac395c2020c5618965233a4de43d5864910163172678d061196b16e482645658782159463384dd093627fc21c40f9a42243d407c8201239a23825a7c15f23ad2a665e790f48fcf2a6465a846d169d184610d87e6877f0efc3084c1388d2304a65bc6d506b605dc8ec416f84ba05ba651cea504d23c6258ec977163a065264bccb7093530ce007801b146923f66578ca51946325c6568c330ce623f2677d23f19fd33b626a8ab298b3163462c42f180420bc41484a3b8d8a28ea3f8c64f0fe1338610c91af021522364468aac830b055c0c24c719d663da41378f4c940f3f5c5038fa292d325a477d826d1d791b664868a4685770aec36c8588978724ac523471d8e3a40725dcc3fd13492e3e05589a492e710342ba807283fb1c3469a908e80f307f403c4647802a191a43ec87d18e124f606a93408da702b436940f781ee485215bc06b056d243e2d6897290d30ef449e4759911e21a20dfc03f037d06ce31081b28d7b08cc3ac44f789ee1af200bc235002d1e36119890e8dbf134c36f407983de01e22ecc5d90f192e3651a886a96a32d445de8bc3099e2ee223fc70d08fe423a51ac3ff18e5271e1b193de934f28d45c7846d1719260e4d3898308da269c4e3898299b303549d04115822a3cb266ac64f03a9196e008865a998705740ab802a96a32d4426a84d11a3532de0e98199033e121a659cf59203a06d47964cb181a6013a653c92506ad2f2e6138bd906e22bf21b1c21706c50bde17b82f5026e45220fac5270caa4d220c2c24903ea061238ecfa3061a418a386c71d192a1c347a64bc5927e3ad2575caeb17960e0c5e24c9f850e34d264ccf8905ae405a64ac30b061a3db2444c88926d531c69b38cf893fb27f47ce476d8eda31c24bcc3fd0bb611720cdc979071d02ce0cd80b299174e5c54b450d8a1a3d024b5c4610aea25aa643c7c91903177485842b7856e095263fd04d1fbe3e8a63dc1fb08c62312639c7c908c531ae7af831120a50efe1df82f290d700ac3e4886a95332a6455043b184420ec2634c7c90d66117a633c8ff04b131961d1890693132a5c5588989155120ce324883295332a6454f406d80da03ea323c647179d318e04190e2970f2e1c519846d17111f363e68a2a98bb2b044808a3c98b30ff42064b5196a2348261acc2f184e13545be4c0f81062b92606c6ed0cc5302e06180cf0055296612481f514b13026137928692d7117c22e80f7277915962b2834712d52f76583808317912f4627681d6979f)) (q (ReplayFast.packedGroup 6 0xd5413b838507e2255c15f8c370f861e0465f816d072e107c5cd439784164d2a13bc1a3059a267c1aa8b3d0b0607ac37588c71186023c0468111022e02cc1cd83b704920054458836906ba01dc15f81f5160a473c2e2851b0aa62ee44ab87c3166a1df4102877f0c921dc441886c104ee17cc33986790cea0e5a1aac1a3011e023408b8113002a22c41c0837f06aa2b9c20fc64f24b50fc6088808d01664eec731846286ab068c1c0837f011e0234088811706ba35041b482cd133e22c400a80b307362d6427c86f3076e46cc3d18355005610ac2e58d870c8a195c5af91cf0cf620442e18b53079b101c9294355859a267c047808d0222045c08980b3073646cc3d587a10f46083c0c881a307020dfc6a0801516b213e43798393076e0f345af886102ca07b41aa82ad216602c44df8b0b01d2255a1e6c79509f20edc1b4867b21f6474c168827d079a2494207872f11710f361b48d4106ba04241ab80af0c8a25ac40885c312ad068e0d18af9057e068c580864909f20b344cf86eb15e6023c04681110166092400a88b106d20d740fa8aeb239e146c2b98bb90b962bdc38b87c30ca2081456b87a32365068e047808d0222045c059839b076e092400a88b1059a267c1b4835d079a2fdc37582bf03ea2bac8e7851b17722fb407487c30efa1fb45f7864902da49ac47d84770ce619ec5fc8bf10ca2068c85b8b711172133487f43cd87060854166899f0de604440598249002a22c41b4835d057e07d457591cf0a362ee460887c3040a1e8c1e6439b87360fc45f48be107062bc21f8c01511620da46a081a502124e24215439b802a22c41b48d4107360b941f8802b025a04d40d085d687e322c49c4836887370e6c1bf838519350e6e5978381164d0d5621193b881674ee4059808f06ba0da4458827f011a005401582cd133e044c21e841f1172119c4ab40b386d222c4047835d04fe023400a802b271210941f88c2f17d20afc5fb82cd133e1b945808215079a1e8c3ca867306ba0da460c84f90226044457585c5251619141aa82d1073623f487d827d16fa3084059887908521b6c45c43f1811e0d741b488b104fe023400a802b084a0b344cf811302221bac3bb8af317de2fe427c8649057e4e245758be10776171433988150fde49ac252865f07de17141dd84f90d821dfc48f891b06d20cc42d985b1277237645f688fb25d20fc44d8827d0ed6108c28c847917e1197e33986eb251620c442985f30cbe1a723bbc2cd133e1bac047835d06d222c413f808d002a00ac212838315f213e43248717960622c4166899f06d20afc9c48aeb15e2171494587a3235a22e2212c01511620da41ae84250a5a147c477442591620d749aa8717011e0da413f808d0056044c205829b048a139c212863f13551096458829b048a1ddc208842527711dde20385768e2f023c1ae8369116209fc046802b022602c438b42e9859a272a0fac2e903e91c5e21e93b8840f1b34362820711550efe3628345077d148600a822102ba330c0618cd489e706544bb83811bb9139e49289e706b1124617e90ba87c315348b542c386824534161838e87ab1ddc141429f89e612440fc83e0810f041c8938717010d02160838520800f001c04241e9807e00ec7854127944206641ea902d208607a443d8767053e3b7c09384e6853f410c14c80e31f2e3f34131829e90f71eec93484e785323e5a0f4ca2107aa40b479b803b102606b427387bb0e5221ec8f98ff3013607a481c44e7944206641ea902d11a60fb21eaca21202e288434883d509ce0a642f685bb10521ee49348f8889cf28840cc901e83d3139c0f44a218ca2517445846a595da42541ac465189da2a1a295c4071b6e40920e9c21f011e023432841999026125c29583d50192033c4098da10a96030c00a92b7266e16448b586a5081651340cc81d303e60884451c295114526ae36289aa8d7b0acc35e4a0b87224b741c743d587aa2f424f7c2fd05ad263e1498b188d4b1a9c35283fb131d274e16091cc8a5713b44de419983f6066429549bd8dee005430486ae930b1bdc2fc48af802a22ba0f1c1e3020206f2474c6c71ae10e961d288e880fb147c28d807c80170b3400544c186be13024b4c40f0879256610a86490706384a4a3c9470de24c7a4a3cc250dd6309a259c2170966061a142c59b050923d64d988f492770b2403f48fda4a237da10ec21d195208545a3421d843a251a47cc7ad23612366363893a915b30545ba84d518350c261848e9c827b07ec09e48ab8692095a0eacbf504ba30920e1c4a712b9056e00a8cc282ab087c0ea815502b6070a445c9e706b51c4e8a88dd109e108fe11f8f9a8ba3032c2d5423f9fa208fc77145ab843e47140e7456f8ade442a290c5ed0e251306217835a88cb0dd42908152838717440e143a784da09ac77942d988ca02bc26082d8815b02b416c85ab074d106604d84188e87166c3a145498a923ec2401ce9b21851f764b488f88983130421942f78c260bda3d4c30920cd1d8636286cd25ee47fa3accfb70eb241dc29f90748eb314dc29c90788e8714fc7034305860a3e6a385c8d91da512fe2a2870a827304e405784bf115518463a087ed23964c9c252428185021842220c2810882084c54f46d78c964e4a09ec201027a1f22347c4d309aa30722b2c20b13791426304891883b3) (ReplayFast.packedGroup 6 0x15641498ff707b202322c3c2931fd116162aa928a8ae70a642b2c1b505523cec7a08f3f11363caa25dc12110050aa601b82a88357101414c81aa855300c401f8ea6835706ac15443bda8520b3a176c221039d0aa621e844305da0ef4154854d0b220f441f584bb0f0e44c22a2d413109a4b0a176c54d22d63b342c881ff256e02441898231071e227c1008175274e2ee421a8011131d0aa618982a905d90ea629f854520a10bb614983a885530aa4057843c855307ec2a682a90a4e14b446684630baa1642154c54d03f608c44d288cd256e06ae190800a812301fc16480470122018c1de83cf09520a644cb896d0526101c15485650a5a0bb42b981ab275223322b9c31f127a0aa22b2c31f055224f4122807f0592011c0488063077a0f3c2548299132e25b4149840705520c4c1188443087a269425e88cd211206aa2adc20f1c150aa6023831306420c7c203807f077a0a4c16582c9079e02444b6899709520aa4212c0f711290aa62ab8425055114ae557899514a1146600080908a2f3bc477185231da912fe25f83e289eb13d418f8f6a89eb0a6418f84f50a2e102c7b4451786420c7c7b6853f1ebe3c1c01d83ed0a1b1ed4866805509ef0a4c7a844f5863e13d47af408987b2022227ac31f1e0e0a4c7a88eb306423db404c853f104d1396005859089b30eec3ab8e10868f0d1c42e44b38aea4734206433f867e1df2258d02f04ce3f8a155c5c5055512b627a86ae893f02642a08826885b07e40f8820102660d0c8a482f283bb07743c84277802a09da00ec01d085901e60fd8078877f1b541df444180d6505a0d0c1a112990a061408440842308442b24481800224da23dc1370da511e60e38dcb0a2d0a2e36a828a88e307ec4ec43518a6e0d42223c04318d10c6e00a831a887f1b9c27b442d801e28d20e4c2cb039110968448bcc85d30ba44f8442389ca21ca20fcf0d250e3cba1f8c433171e10b21d2c6290a190e6e49693cc872f0b745fe4375899a10fc440435586aa1bcc3748cfc86ab32ac3728cae847b00cc11e859d0eba11ac5064337859601fa192c07d07b50b6e26c92b6853f0bf41c840bf8c9202fa142c49f27c108ce26a87ce8347256c5be418183022c0c5ef8371185d06060c089db16d906061c2836f16490516809869b201d045e811901d0d364082088d37d0596224a05dc01513462e343bc40b981aa008a05bc885180102ce0598eb71f2a3e2ca038f70816742149438ed90b3a3f1a04dc5450c61000649d8000812f30f466e8c89049609cc3b787c2811f0dd41d24001830202cc089840b00023cd479b8f171e5e14ec2f688d51e1a023c19282931e0a3c9401f8dee811f102c08980b30302000405b8f291e5e3cd479b85ed1e2e235478683d70ab608bc29d8f390c0602341498f24811b166c86d90d2807317b47ca4001816602dc0c0808d011e102c05c908d022e04442058097046a00e4049802b013602ec09a812d0002002414988d307da1ed486687b10fc203f40a281a31f2a3e5c7c88e830c1e111430e41a38c6e0b5a0a2d0371f9223547c740bba5aa389205cc181016e023c205808d0222045c059809700720004816902b05263e2c479852a807303f40a2902d20563f1c0d185370ab600e405c87211036161c14988f2807300e41498f8a812f03f404b8145202d025e0f582cd01fa0004049809b012e025404c8de51fe23eec6f18ff91fda3fcc29d855b07da02ec2f684b10f66235c30785930b2e165400a881b04221114462802b0b0a042491d86ed02ca323c87b40b7880e02da0d1d02d0bda40aa0a2c8d3243502de11981810166044c08b8111011a023c20580fd053e044408b83370226102c07e80b71f9640cc8219037052611ec14284811f2902de0888117066e4dfc089840b01fa0b6c81a8fcd20720f64149822b00c2026c23d8447050a068c3e387c10f7a2bdc5fd80390e521d9c00687d910321adc21f80b7101a051423884ad099a12ca16dc111022e0cdc089840b01fa0a4c14282da866f08dc96a80b112a10b6e29b81a3007219a474392bb20610a7e11b8f351e6235d479b8f170bda04cc2d0802b01623cca142c237066e0b6c099802b012602c43f1828503463e52142c03901721c7c39487bd10560a147e5903308f640da142c2631d123f22119c0b30816407c08980b3141e044408b8237011a023c1198d751e4a3cdc09985370bda00ac8698093104620a485687b9050a0e4c3158f0523163cba119c23301663faa119c0b3141e03f481080990a6e01544118829215a1c9c3dc92a5017239a41c980370c563d6a0e9c4510e1906060c08113057e074c9f9829a83a7045c08982bf251a023c04693bb022215d4231928f0166102c16681d306aa10f48468bc083a7102c08982c901660b3411981d3065618fc2498396846702cc0898117057e473c0c0840b0aea0a7c292808d2776023c119928d0ae6329c63d82c9059a0c949c684950d620e5e221908d1339060608b82bf239e4a349478111011a023c14990ef02120d340c0829f929e0c9a0c0c11702260afc9468233011e0444947808d239e43bc084842b01260d3414980b3081603f414f8f2d203e3e2431b818086ab08cc099834d0da200aa13bc1a52291068e7cb8f0d1f1a3e3c2f687ca81670b2408981170222023404788b1002a02cc124839b0346))) (q (q (ReplayFast.packedGroup 6 0x4c34235800282a33da40d581511ed606ac28680bc83573d3c7a6814511423da20a2c163028905fe2f688d482d7005420882910d0e0bc20b1c1631e9a3dac2a0816b1e0e213c3dd8729224e13da0b5c16305323d320b1c163047201dc638928682c708e403b816312524a1a0b1c163250e09ac7ac41638ada058c11c80351ed61504896810705ae1ed478382fd219a0a547a890d30bc64414192859082c7101411c80771ed615047b0937504d624a47ac856d05ae0bf41c6839106820b2c88283da82a30a64783414588163aca08fc4d30ce2064c10787ab0f4a1d343d0882f27fe06f48e084b5228a04842f440e78092110a070c3bb177d02f629d8e68813b102c0394095a58a1fd2048c463130502362b688ec810f019c000916480af1f2422f405395b62dbc0418a32806301fc1e784a8803f001c283400d800e0e42004c2cd15fd001e190800720d2414c2a0800905323d0442787bb0e52161a003c2fd09ea001c00480bd00a6007c827840505fa13d40038009013a02f40299047001a00c408f829300b20f647fb91010e3e3a1200fc00d05fa13d40038009075202f402986030bda023400f9046801b0bf427a8007001202741d480bd00a6180c0068631107e1c9c89385b0801b003434882fd09ea05ac0038009013a02f402981b5209a06b401884f10912129c25d904a801b02f434c82fd09ea05ac0038009013a014c0da81af02f2015c38f87d5001a413c71981070bda449c23a84731fee312c22284490e1e4122006c4f507520bf4003805710724a5c0b58009013a02f402986990d2206d482681af036206b471b8031023e08bc19085790a9a101482383d900b2021c3e3878b001a14f404a8544810f15e471b84f10912002c253904b22d625747e88545089a4c3202bc2fd02d6001c1d4831306420c7c02b92971076206c04388e7080a002c766924f0fb613ea043c4f5000e1e1429e83310f7a02f4349869905fa00241d480530c0608bc1ae80871fa2427c82383d9254615643ad859501c1021e134854e80af13d4003878506120e4c29e8331215e1da417e8091001202741d480bd00a605e43498699035e06c471b86030062047c117864b028a413c0739047213e244c7e88057049e0a740b1918120924b4c0438ff681cf1ef41ec914f0ab2039c3ad8595036d051627a80070f0a14f432582fd00120ea405e80530d261a647198e370c0608bc1ae8579080a218c87090470b2a022205ec09d0012001c27a82fd20a2211c82883d71c9639341d486030062047c86593c313c21ec40be8179276612fc3c286e30b860c2204ec09d05323cfa04ec00709ea002417e912900a7180c018885500a6390c26b84891c7d014e29f8603006212fc86593b30d321a4c3d880530f65007e27a80090062001c08f809105fa44940a883310e6a427c40d8fd1122647a2004c0911dde0c840488ef10a7e001c3018d4d1a9e08bc27a8313063e0bf41ae8ee30a2e23941eb90cb02fe00243d887bb0f6e1ecc1058699215e1f84416809d0af21534860929d1dd206fc00f8ed30b361d6c2a984e4803f024400383211de2180c27a8ee3007e0bf442a8eeb02d60a5c05e8ea508323b9a004c03f097d001e04883131daa001c1899008800f13d41898321202a007c00382fd06ba00242028dfd1bfe00c429f83ed0f621ef42bc900b00b20fdc95085c90a1e157c9d984bf0d321a4c8704009800e101400484f906260c8480a84f50062007c29f83ed0f6e20b43d887bd000e15e417e835d1bfa402c02c8145201a4ed4317849d0d321a4c870855d08960fe20a2c313064213d404882fd053215941cf40bd89721862004c3130642405427a801f0a7e0bf44f0800900620a6480a853f07da1eec39480bd1e55007e1899012800f0c8418984f5000e0bf480a90132012404401f853f07da1edc4168145003d001e189900909ea0c4c1908091099a0bf40d59013202a04847db89e11daa404400382991e5506ae18984892019007e2f6801e82d70d7417e84f5012206ac2d085b306423edc2b9816b007e0c4c80882a50a2a18041dc85ed12050ee6806839f8912403a152c31306ba0bf427a8091035616842d983211f6e15cc0b58ed5202200fc42a900f081a17b42cb8fc30aea0a4c14e8fe918923cac21b887e82d7462c3db882d0f621ecc0f5809d8c06026c34992970dc61e1429e864b02fe05ac291820b061206441eb80531dda0a940c5839f0e7a161442f40538a4605fc10587850612064429e8603023e08bc01f83d7054a0e7c2cd875b00a615142aa81b680a7014c04e86fe854b192c1dc816b023e08bc01f83d70f321e743cb878f108a07b440b8da52586039c2aa85e50b2a0a942e7457385fa0c8418984f5012216cc2d090130a460f5c01f81ab1f6e462c3d88e4d1c963bbc08f878506120c7c45a820b02f21edc416860301364a5c37185730b87064494191d5213a2164880805303d916ce14c84f51e7606ac827905101223b8c15485a1081a17b408389151fa215d414e8c490b630a4c7fb45a18642414c19084f5035616843ac829923161eec39485871e81168619080911de1165e134942e803f007c5264587a24e0a4c8004007820e001c0bc8141035e462c3db882d0f761ca43d8803f07ae17b4893872511ae161c3c2822f0a7a4a5c07383b90cba312a046c5ed045e) (ReplayFast.packedGroup 6 0x90416b90750eba3c4483586bf0f7a41b439c930c820b0bf4082413988f6124c0db41059e360b5c7b940fb80fe0b2403f813908160f4407d90df080e494c4b6899700620f3c00a835d00ee0e3408280b50086038c1d08447053231cc3e4842b031e03dc36a88d906b627ac14b93a92806446424d862103120724142823c8313067c0c48363042229045719457176506262c186eb0cca212c3a28731140e2b84949818d03161db40a481e7021628f2082c38d00fe04e420583d101f6437c203925312da00c41e7835d00ee075c221817b031209e441281d905364b840829433093627fc15741d9a5a626bc93b81d906860a2a13cc07f07a225b42038443038a102c86f803103ae0054440827901ee25aca198fab249e160c7a3907b21060b4c83f4279888625b47458619186650cc14d41c5a3fe236422e886907b1062667a8cfb19ce2d2463086ed13864a4c31086b08273102c03f83d101f6437c203925300620f3c00a835d00ee133409c848909260e340e2843d2652258420e84e9280606240e4823d847a347468f8bbb16c6216c68a423d86c62eb42828809100e1d04422874b047a2d5c5da88571a2508f68e58b69268e2daa0e4cc7718ea31bc5c48c3114fa31f458a816d07760cf20c4c40f071a494c00a835d00ee06241d480470536154496987e50392187c1ed831b12de15dc12482790c9231b42368a7683930d0c2018459021106269298077031e07e40fd8463047a0a6c11c81890b06067e4b787cd08da2d946878d95177a3114109816d0292067a0c4c27b0eea1dcc40587450f4221240e4896f0f9a11b45b281891779072637589c70cce1aec32484b71a15071603f83cf080e04e420583d124a625b40e294270d56072427882d58aae0bb20e4c96d284e12f421383a9008e0a6c2a889af107a0d0c22c823c838b01fc1e784070272102c07b845d08be25e4a19939503f62f3c2a8875e833f0eec9234139932e010c1d0844703f2071407b843707f103ee03f83d1079e005420580fb01c60e840fc81fb0392023c09c872d05320a54249838d0aa2222a09cc07f07a20f3c07d83a103f60724047840b0bf207e40718043080e00c41ae807707860e341ad864523fe067c24d8c97027210ba0cfc1fb05aa23c444a8ab7136a11c48a0819f109602443a2933b03120b8a0e4c0fb006210b40e4442f88720fe20e4c6d500fe0f3c1d081fb03f2038c4b6899707a20e341ad842f087217ac9cd849b0392105a217cdc7027249dc228849a885b01fc07d80e308160b2c14c8493272a23c45d78f42884b372c21643479b960d1a20ccdcb0fd50b6e6e582da8153372c05444179b961302204cdcb0d7905566e58154811f372c04744039b9611921fdcdcb12850fe66e58ab887ef372c633428b9b960a2a1facdcb085d0fae6e588fe87b3372c4e741339b9604ca1eacdcb0fa10f0e6e58402877f372c3fd410f9b96043a1dccdcb0a250ea66e584a88743372c24c439f9b96123a1c9cdcb08f90e2e6e5844e86bf372c20b43339b960fea191cdcb07e90b866e583ea8573372c1e141359b9604d2158cdcb06650abe6e582e08413372c104412d9b9604b20a9cdcb02a504266e5810881f701fc15e8dcb055e1b3c03f83cf064612a402382e112da03ec084838d06860eb49b742af9b9601fc1e783230952011c14d8dcb00fe0f3c19184a9081625b415781091b960f442fc838d069622542988152855f0abc9b0423d85720ac411e432d86920ab4056432392da01fc19188cd087a14742d681ab05350c8e16588948063372c03f8407008a0c8c19282c90062459424b800b00f24ca42ab84248647372c03f8045000200c424a83230d62102c003855103f6063c18a8387010e101c09f801506ba12340af800b135a0cb405a89b51306281c26a82e3191a1cfa196c44311290c96000919086430b44310813f036d0c7e17f830b1ead0c4e6e589e500422242184cdcb01520a42178cb3101062faa14bc96d27350a1e10592ce847b4b1c2d341dd9b960c5409783bf285608d415281dd06860d0405482951afe0bc4143830903fe4adc69a83a3074222740a986ab0666042499b85e10a6a116422d843d047a0c4c4328a51020e0a5a189d42b062a0a940ee834103fe34d49c68495091a49dc1ba8c78847b10f411e938d092a123493b83751d523c4c1308f1c847b21946018f151d5a3d1411e8f228613372c2fa8c6507850bc618a8d7f0bee0f440ff8c9f059d077618a81dd07a20e2a152c3cf07210a1e6e582870562241a14bc12f077e50ac00a81dd06863c0414b829b268a012406a835f0f92225214bcdcb256e0a541d183a11d5a0fac0a981090b22178477a845908b63be41698ef683bb426c0ee85f503fd09b61078b30849f255465441bf93e632020dbc32d000e0caa0d5c0072355058e2ea925313b9051648e8c00817b3d7c001cf6b028a3da40d58f07017a1ed486680551ea20a4c7b581451ed206ac78380bd0f6a433402a8f510f761d9c2f681631d66000c0338f4d250e464c2dd826d05fa0ab43488f5904b24a3428d85270682190c1ed41ab828a3da47b585ed0a820a647a692690f6a433486982951ea105462a08d45108101862a083d48007058c7598f6b0a820f5c7a781ab02a20a642048f0705263d8401d8f5100c2166c1f68de10f621eec3de91010e52)) (q (ReplayFast.packedGroup 6 0x137420e8c1c885711b429485e30ef22fcc5bc86f3043230740c98421185219b43c3899917a602d49b2814915f910866fb863d2385107621e8439016a13a4a068c2884331374925420f8a5208642078a4f145e083c2f18779083629545278a2f14ba470c47c87fc8433293c2948a2f087a10e405a84e909ba2974a068a5482e3133416682c902e22f5c5fa417189d21bc4164841d02e22dc456b821916e910765fc8b031836086616e809682e30334164933309ba133410c8bf10a0a20143f98170843313345eb40718c7e025c9be80150c8218e420882cd0c42099410c933300e22024403880f108a20bc3d68c0d24be1aec456841d07962fe220ec6210d3d01c616693330a0a1334475843908421074038421997e6305432482188563185c30c41cd910e032416581c7039a480400a81c101860ac4605818501aa057c024838d0856009c44a44bd85260cba25dc0bd0f52404224ecf2d2042405c4c38fea87ab14b432c83d4810b3f1480f8ed7010a40821cec5d5073900c60f88030868f07e41a34089845602221a9c51b06a50e86345849c84db1bcc1d0420b841609b200ec01b003901e6024807885b3059c46f409f8702027a106c1fb05b1078e10681e282ab055485543538a4e2ee2187c8b106d20b941a9430386060c3c7a444b9a0ee461484043019eda4054180813886d71c3445d403980723e5a0d3c1f104020fd204bcc2706d6025c61a81a717ae2fda0d3c2c914b611b41658c2a812f025c61581a7180a12de066878689470b241ae88b106d212869af8fe70cae19542ec409785962fdc04b8c0488ef1a0426f86ac86d714a46024097984e025c61086f7184e0b3452d91ad08d21eac60890df06d606645be436b8e9a309c6ad80b50f0d025e1668a5b09c61a0404b84691821076605a817192d2470a0a6cb4703b2053492e817117ae2cc20a6cb47029a4bd40a689bb0233087c07780c902310abe15785188233000408c41d982e22cc40a68b4915ea2d2c0ec8621043a2b1a0ecc17127722cc435884cd04ba2d1a0b8c14d059226ea0a6c2cb27722d1c25b82cd143e11a45a085d5130a2d1c59891950dea1e9c422814d0c422d2c92f8b42829b2d1c598825d099a46541668a1f0dea11a492e8b4d26121e9c42287ed0f460ed45a58b431a521924428869506d60764588855502be192424d800b08ee3d6425084a3029a05c46ae8732896f2cc457a82cd143e2d1c5a594050f4e21149dc8579119616342c784b92266097425b8621099a1aa225ccb4b0dee12de1b58649168502de6008c07016e13546e68028896b14941ea84ca80070c2c00144a9898a130c0fc923c886750b43468432893f16344a0449d851e0eaa24cc5f50391015e00a8056815f4a04057810885c315341708590891f15d42b8846288fb0054284912e885f02f431b830b06023e1a03ec07d22d50bfe0008c8284d708e4496826b06ba24ac2b6801508fa152c497830b05fe02f476a8613262e425c1a784110d160ae4217447d84d63bc4239c30d125d11c60eb916900510fb611c892d0c5a3b5a171c2bd23f9021601785370109096e4f482e2845316fc114825b19310d361a68f8b1f223e1445f83ec869b090416b875d200a1ebc813425b8ada01bc12d834d0b7e08a4847910500de274a114c06f0a9a08a2232d0171dae3cb4810849f1fd500f601f803d22450e8637786e91a45044e08983a088b70d7447544598d3633aa227c3d10df911364b18cfc82670cbc0db813306860bea1bad2f906e9112e5b38d1128ae34820e5c1cb1646194c5ac4449887a00a2217c54b22d510b61ed84950ea1100e2018c951321100e75b8dc91d5d0f0e8cf91ca800b041c2a18e7721d61d940028d3a82c732cc014409d86ba02742fb835d1ae22bec0b182cd0a5213ca1d4c4930015060e041820b0f4e1eac3a0873103da50740c1402997522e841d48b7300520b3451c8adf0106084c8e587410f4e382c1e1402997522dcc5d38ba1005228e4a2b8ade80532e9c1d48ba9174219245b9899b112e21343d68403075200a456f43a995be0ea45d4440385922e421e1c2cb17210ea61c28b7284330864709439d802a21aa1b5d37d0ccd0cfe34d9052867b033c0274233910608cc56484d1159d0cce342888d1b9a0c6e51c8ced15590bbe21086a085a7433c4c541eb80420bbc14840b39d6a02ca070c1eb01c10a5e0f584d8851707ac870428583d643da13cc1eb267107b60f581ec84c707ac388423d83d61d52108c1eb104107660f588108393152c1998410833f0cfc1b5418f831e0e14501418f92a62d2a0c6ced9250e3ada0c5c40502c602720c4d1ff0aee12b209cc81f28420c1c3fb410583220e7207dc1490179025e2ea85a2806307e41d4402d80fe03ec1c382bd251a102c00382fd031601fc016829501f60e1c15e928d0816001c0188f811e364f547d280bd0b3617b401f8de0805b01fc07d8387057a4a34205893b000e3eb4203899705fa00c400a829b012e0414222818b02721f240168f1b1ee60fb43d887bd261a27f209cc43d08860e1c23186cf0bb604e40c4418b85ae3c6a0c4c007284a27544a441058b3e16da04bc93b01f6001c14d807f070e0af494682cb08163eb420382fd00620d7403b810503123c6c47a83ed0f621ef44fe930d088a025c7d2846b0a5506267d682631366) (ReplayFast.packedGroup 6 0x10142a586210af20d7424b8199002a02348829337256e124c2b480f9091613240a6844f0392493c4d1889503021994449925306a625e4106884b23ea03cc3a381a1135e10cc3a6802902f60c6c05a941b151907261ae85790fb613ec1648135843a38549b440f9811a44142b481ff256e152c99b8015080a04d416486b8811b124c2fa858d002a17dc0e4808d05fa066424b840b080a152c2bc820903fa118c22e84270e8e03e20fec2cd092e06540fe8ddc841347fc10441fd8c420d74332884b10160b342458a87029a079404181fd016a11c20f2caa9155a07943248333261507f61ae866510961cc4166913303b225dc16289e283cb2acc556888d042e0f7a0ecc21303c906660038231080a152c6bf801f1d9a441495b81ff230615a409ac89524a60b3c22e886907e102362fa85f708321d8410440259dbe16747e6401b80361f14126401b804a04d400d40258a3e07640cc808d05f242ec69a8024811b15340ec851f03fa4e544d58279011a0b0415f8287213e494c4784135857e147c0ec9395135609e409a8199044904d62df854d055a0a6c0ec856d08820664151812d026a0096012822a85470d7c084806fa6ae1ac200dc51f03b24e544d58279239a453400d806f05f20e441ab42798ada066415e8869239a45341fb801b00de0f3c914424d84f21534194824d057a0a861c3914c849b0934358428786ae22c4114427983b21534749851f033208ac17a82f9117a3b2a126c54d050908ae2a680130042006c8e68dd5057e035c14d41d98a9a15b40cc8683286e43749ca86b1099a076414a83ab04560afc16184a3019a12548a684a106d508ae34183ab0d621334a1b87c5257e125414290e50e1a22c445d41d98a9a0a1a04ec09d0451016603291cb00b20762108c3ef18c507a620791c083cb037412641d98dd20ed499884a512b2192429c8d270ab2188c40c881b0f7a1d6c0f288350b8e08420eac90b071d07461e78224837f17dc24c413783f607bc0968137036d01ae12a806b091d06ae37d90de834b2b744b88ad68303339c554846d19c9023e1e7808e81771be411080ba81971bbc1bb920880132bfc61280cb185a00244808809108a1d040c080970dce24d4498937317aa27dc5f3816717b6192c3c98371034a0c8433141818012032c6168bf5236e3092076c4cf054500265bd80090a52268a075c74d0f4207646ad40cb95fe00244d184e901962a1c4be40cb801203ac612866d1cb2032c3368bd501d62dec61289470722483c0dd868117ce307c26881be81973d648c880ca81d719b40938391079e1be405dc2bd0cfd002600480ba8197025c4be927b182d00260658b7b184a00248db8c2c801330941e291ad17ae1e9c3d587410e9a267c0658b7b09a2307c37a80eb078a00240768bd51cb20e4495691171eb201dc05a848d238a42da076c66d180503ae1e284cd133e0752065cc03002a032c2758481043e07ec07580ed1986074205dc2c917e9019610a8b0f1c1500de16482ff05260a64834840b00ca02ec0d5836105fa06047b680370eb2063c221848903d20e141b68c91151611b464941e9860212e201bc0bb05fe251c01b418185320a4c032840b017641a40d58361092a0c640af86b10886386c0c0818f0052300427e8be2835741148178f390e0e3fd205dc00707190196164896d05fe011c0f4822100ca189c3628d7080cb011c28c806300ca265c17f81ab000e00b428f84170daa02ea0f4c1e90592011c28c8063000e00b41e783b91eda20dc07b8e5883d3102c14c82c9008e1464032899712da0bfc14982bd04624ff43518627232e1b143668655220e07bc1d782f9048a25d42c981e9205e3f8c83b8267017507a683481e90d96419a01bcf6d20d2408c7ee8f4120a640042cd854107ae00dc11583e9130e1c046f087b10f761ed40da90ad0e52433414183b30b7a0a842368279066a15841b38c90860312c48c2903f04ce3f9217ac70905e902ce00080fd06d202ca143c6f90d4e15b422084cd080a118c14383911162125438688bb053627ec21e42878df21a9c142cb33092a1cda107cf0d05ae3cba0f1c6110af24cc20dfc2170a0a443c4af41bd837e26920ddc4e9281106961b882868343013c09e413982720c04186830282d70df404b40f78bc61de410c80f7183a11b452a40f78bc6083c3bc8529002a06845bc8801032603dc274920f087250243588097128e19ac33e8be50c760edc4f989a524a603645e485c5182a19244e6828481ef14a410781a116f2200452b85e30ef2005461486e5034a19c42948b7904321a3c0c980f7081e470c3fc87fd0fe61e843bf874f0f3e214c0dd81e3227a04fc31081b705a243ec5f282bd02ce2f245ec83bb01c20aac19d823c81ef14a45bc82190d1e064c21e846101ee02d406280d302d621bc0de86df17ca1d243108795128a06da0d2c52916f20864614868f17a6069421e80b510e21b7a0d2c671081e470c3f98853228a025a0d0c52908da28bc268841d14ba06940d0843c834b14a451786f10855068620791c30fe62014480416b81ee25e4015886f034a068417591fb02d619040db442b816a46a220ec4e90cda1e1c3e2863b0afa2ba2107c5290bc610745178a4f041e1bcc33687870ef2295c52580b5012e08641bb8faf14a91076294846d0856103c21c8bf316f2)))) (q (q (q (ReplayFast.packedGroup 6 0x382c3d388450fda1d043d691cb01060162002c001274e47140aa82fd05920afc002829b0126398c059851b0a3a110412b8259068200641488a0b03520eb4367846306ea14c43898a748167000473182cd22d61032049c0050166000416493a7238a0b3417e838f05b2024c07f8009012e000407e82050bda15fc7778fa70b3a3f6a049c001057e0a6c16680fd0b224adc29a8291012608fc16b921b1e1d02ce00280b3059a005407f81251d5603bc1a941258a4a146c14d8001057e0b249d3801503aa26a207fc00121d102ce002829b00020afc16493a7238a0554166856b0ace1f6c05992d3087a268407f9368816700049d385250a360b2400a81d4800b074c059803d000a146c292801500024e9c2b689750e1215ac9bb832f05360a3443740b3800a0094000851b0a4a00549d38975059202ca012c0011cc61032002c1d300020afc8e2801503ea47ec208800504ae1904a284005859200049d3830f279a14d400080fd083e06340928005004904967b881251f1507d615f829b25a60b2417e937b277232620e9c001057e0b2416685270a3e074c0fa825706d2164475a908d0011074e00091c5266a14b429382bf05924e9c14d82910032096438c417186d200041188293048609149dc81d300024e9c1ae86b5081a0b349dc899f1172119c1ae8e6309ce27cc221895702e102160428f2c8427006421a420d80020a649d3854d059a0da48b588e083a700542e88789126d073e57d840c810f02d4106829a8007073c7d281d3209e4a1c16b8205203e24340438002840b074c82781cf1f4a00b494341d3a0ca073c7d285431dda413c42781d30f7624ac87487671cae27bc1f981cf1f4a40445008307092e419a0e7d065039e413c2a0840720aa0a4c7fe82990b363cf401d85031cd2378423587b10f7a4c3417f8fd8839f413c10285411dda213c3dd8729224e073a106d0b3081908161498ffc83a74a1c7d241cf85323cf2050c2d32259019e0e9842e80470b3400a8407132e008c2ea921108c6111c63981fb03e601140e74023859a25b416082cb080e019c10293f305320a4c8d5851d1162008c21880a0840b14a4166840b1bba0814105c0e312190816166840b05820b2c033829b04fa223c0a689e312ee0a041028194834b234c8c54067834a0b340339433010e0b04071896d064e473c946829b0a4a0b9414841a584160b3420584071232238c2e989971666057c35281a5064e1c6c17d420b88160a4c14c8047059a00c44718359095e06b41b4849c834b005487e9255033a0a54149828f075a075c20890970aa1044e0e381c10225068e0d288c1034502b61a380ad0211081670587a70f4618441028aa90e06335a104cae107062d420fecb45177907965408a7b099e29e20f1cc13185101ae929806a811b0084008808c8393097c76740ff829a0b341e293b9078a082c1e387ab10161e9c42281ad01b61bd412e93090ffe133407f81e319d6468c67140ff899a33fc8d180fe81b733d46728c0119ee1bcc06d41c58c2a04220dfc5270ada36020d0cb33150d066625393c1114e13445bf417b829a0524014413d86820f3c1e8861a826b4f1c436410b839a4d12082c0bd0c0a0c4475c40f9857a0f3c1cf405380a61de2046c2890b11022600c80110a3101760418096807b00f40468493147d00f600a803d0a4e14b40df81fe80a7096c1c28ab6807b014c2a586430926023421c840b007a0c5c02e92b700e601c62d485f705720d3c1ea405d89260234221803d0b16152c0298643062e0bf400a8411093e15b4046840b00ba326449680f8807b014c2a58643092602342218497007a0a64193403d80a6152c32184050926023421c8015011244142088105071e00f41a482da807b4414003835d05fa122c24b849308160234a3b803d00e1041637d838707a90226003840505fa02342458497081601742c6856d007a03e2029c08d0816125c24984430c7e294c6588529016a10e4053848b00ba00542a586210af226f4882933722d615a40449409225e0af4434866b0c1a06f409e80d903e60b441e9835d00a602f4082809718f2042c5de814916c9042e280822702923322082c66b0cca212c421880b0e621e5409a8363020a269c08590fb09dd041608281df02922ca209ac8430f2a212c3988135020a0524595413594822e045bc81d915c5042e236810b181e002207cc0f70011014e4b7866510861e5407c8933020a014a07ccc4f189a11b4537408987220b3c31382f70575017604680cd011a124c221403d817a484c01e893300ba0b5c1f385411f023e1c7b98fa11f3a1ec42cd860b01110236202808d01f204d40bd819909e6494c0c582ce833303e4046813502f6124c23e819882f7088c9dc413581f20234202854b0c4215e40bd82cd266e1f6c27d8223026905ee24980f9002a05ec0cc8609225d066637c8015080a441444a835301e607120bdc08d08163b5c3108579029a08740bd808305e2385404b417b9562385454b40f98926122c046840b01f20b342c6818b002a06546ee814d0a9618842bc83851dae1994041884b1016079207cc14d092e4abc2a59337220a023420584050c4215e407c87db09f63aac1c28ed71eb205f470a82c926d103e692789a3112a0604449838506a6192433191f50e8e212c5598aad0052202c03d408d8816) (ReplayFast.packedGroup 6 0xf1600a8c72877f00543e443b9800226e212dc00104b50ede00a886e84cb000413243b380022bba1b1c00106c50eb600a89f2875700044b24195800206521cfc001116d0e5e00089b486ef00544d24375800222521b9c00111e10dc600089c086d700044c143678002265a1acc00113450d5e000897686ab00544684353800222921a4c001077d0d1e00088a8867700043bc43398002475a19ac00128650cce00a86b2864f0004277432380024e62190c001257d0c460008ddc861f00542ee430d80022ad2183c0011c050c0e000924e8603000455b42fb8002456a06bc00101ad0b3e00082ce844b000411242f5800228a2172c00115010b760008a7085b7000453b42d9800229ea169c001142d00ae00a802a859b000452442c98002293a163c00115290b160008a908587000450d42bf802a104215dc00114cd0ade0008a308557000452f42a380022982147c00114d10a360008a8e850f00045314279800228b2138c0011599097e0008abc84b30004542424d80022afa11fc001159508de0008aa0846b0004553423180022a0a117c001155908ae0008ab0844f000453e42238002284a10fc001151108760008aa8842b000455d420f80022992106c0011429081e0008a6c840b000451341f58002288a0f3c001143107560008a2a83a7000456a41c9800228da0d8c001148506a60008a10833300045224197800229020c6c001151505fe0008ad082e300045694169800229aa0aac001155d04de0008a1c826b000454d412d80022a7a08ec0011545043e0008a3c81b7000454640cd80022a5a064c001159d031e0008ac08183000455240a980022aca04fc001159102160008ac480df000453c406580022892012c001153900165558001800203240024001800a033415f8025010a00f41648391059a00042ba800d0e6e01bc24a82fd266604741ae80650fb6170453a809f1339019604282c900de036a000c005002a02141648391004a00f406380c111a2043c09b8533059a0e3c1ae800126da009c1f79369282213ec03280a880df009400280c1018e021400a82c911a20e4401e810f026e0a541c78fe700dd009604282c9001a0474000802521d1049644c898a823b0474092812d099a301c600802909a22ffc340912f012e05341668009072e2faa096c125010a0d741648f79059a049475582c9000a031c004811d016a2fcc57e8b7918521bcc0cb8bd326aa00745bc80b5052a4dc413b8be4824b0334002411d8592001434880cd08b60212002c0050109036e1ae80da800b0b240068005072104660cc8c23114e3072054c2cd1745026600182710081021616480a9053202a406480cd010a0afc04c40efa02e40847f593131e5902a604288b1015203ba07ec54d0b2103967c58311205d02a60428293015222c4221849509261c3464c40a980020a4c11a82bf238a4e9c0428099043e0c8c2d580a9198502664478001148e24ac9e68c99007a4734007847e810b03f404280990192047407280db859a3aac9b49411042a0d541e587a7108a267427d80db0b064cc439140fd819a026608e809901df0004232409985260012042c11d01ca0b3437e80850002033407782fd087a110c24a8493065612f411b83530132103454989f308aa2d8204cc2cd01fa164429a854d0232083c2818099205904667bf82d71fd9026604c850302d23e2a042c11d02320004092840d1cc60212092c0ef002a0d4c16685910a9a001204fccef049e027c563866f0c92116208cc0e5023a046409288eb00020a6415f8bc4824b047417e82cd080a1f6c7668c98823b4ee4066811d02e2001208ec001059a0da406693a7256e4abc07f800482074abc95b916b12e903fe12283e112e9039616680e5116200549dc80cd000a05c41b48245041a4adc3f240e5896e039407f8127029a00a40a48f590203125416340ff859a31846288c5f029a25bc16e8c5a81cb049c01482cd01ca33dc654855b0f4e211406d40e5a6aa053416680e526d232ac65687db0de232941f784e10b062faa00dc03d0035021600080848143255c46740879d6a00f40438ee103923b0a043cfcf0269017e096810a809b0a4c58d40419dde017c0208eb905323a941498ed3009a00f4778853f21a620a43dc8e691dc5017e77780031dc601040438eb8809b178c0208eb900be1534026916b1d8d013602f8eef00823ae41498ed30b360a64752803d1de2013476a86030a7e08bc77181030ac61014772405f800617b4777404d80823ae402f8319009a44747778ee30006021e14c8ea50076021a02fc0411d72017c0018eef1dc6249c043d12d0f6a433402a82931da5017e01e80411d720a647718927017a0b447528eef1dc63bc486587bb0e521ec485683d700823ae46a682931da6261c11d87010e860a0c1d981b1035e49cc080879d0f3607b43bf811d0556017c88040419a9a021c2bc8ee300823bbc07f8ed7007a3bc40928eeb07c61a6c3db80a1105a3b4c2a38ed503ba02f418888670a1614542fe85ff120617bc2f3828a824b021c771803d1de249b424a80bc81ff021c23980fe810f3bbc771800302fe3b1c0928239052a021c752412580063b4c77180411dde17b411d410387ae1efa056c2ad040e0b3c1c383cf07a20adc2b880ac81ff00f477840b386e60ddc04b409383ce040c19c4059842a)) (q (ReplayFast.packedGroup 6 0xaa404e8071048e152409c834c812f00ec050407f803e002c994406b803e002c12b825500d61494109402389261f7200fc2cb012e00a40a6819500460d7400f80cd00fe051401d825d062213340418919238e10440ed8390812f0b2c0c1814d00460d74005800d019a0b0403f809704fa0a6a03fc02300fe010204bc445012e08ac055877b0ab5025e0418097178e156c3bd87028307060c01d82c11871060e0a682cb019a0eec011835d007608d466f8bfb01ba156c0c1816d19ad06560c4802385964ee40a681c100464ccc03b80cd032a08bc1e1821c832b4ee40a681c100464ccc03b80cd007606548ca84690f4e42a466b4195a77205340e080232666002c00f844900760c4406683b519b633940b683c11c1606520e0d3b9031615e4020814d019a00ec1888145032a020c8ca86f50f4e2114998821c803f00ec00f407b892e1c5200fc01f0e1e01ea00fc01f05961154387881c836b0894157409d807a0b04039856d229a1e3415c834f013a0caa03dc29b0017002c205800b00f600ec07182990596028436c407b866e002e005818900f506ce1c98387071506ae7de897f1fa1002e206803b15f6002c14c90e90621002e0e782cb00f60e3c1c8840d007601ec48c88e300160c5c245849306b610e40fc8177014e131ca1a41a3808209bc001407b80f6062e0e7807280f7062c1658299058200f4039809d00f622c20c5c2950082178c80b902112fe3faa050c39f117211a4050415f999a341c08e40ab85464ba411a406d815601b20adc2931f75048e1378fe0819b03340918ca88267160c00141238fd200ec1f841098212315c16e846d18a9042662a82dd007611a462940ed97ba0a3a073c00d0e6d039617e847e81a3113405440b78a3a1172058cbb10465024e20d83f680d7427c035407b9d964532030c1330211016607588588097494c19d40438776037411e403b807606240c5403b8356175448c898500760074021835d00160ea41c8807f001a122c18b86390c8210341fe82bf03c20d940258059289a033c2304059857e0d9414a85af084e2204482404b83560a042ea85f90dc224644c2803b003a178c0eb804f029a00a41f9887d00b1010e0d582810baa17e43708919130a00ec2f180430916124c0258f590162053402c815b016e020c03d80610046093c049812280c310344b980731d463b7c76c829d21660184768407b8baa007403d40b18baa0074221807b8116071a025c1ab0baa17e445893b90c721904221836508720afc1d685111475010e0d582810baa17e4370891911c6261401d80e700f621dc0688043034622e405883990a0a20143f9804a816308245eb404b8bc6012c07280b112f50396663838517e102c645891c3081e281421e404b91620bf41b48b3f118e230c4fb935d164d010e07380b100f603442ea891910ee06ac14085f90dc2261401d801d009603940e38077008610f420780f30242472c59b8add167e04dc59c89ed01d904866608cbb172632e44f6850481e71cf43a087f3101214146678967172d012e06884cd15c20464119849b088610e404184870666012c2018ee10bf63b643b181b281cb17542fc86e103560a041e587a70e8200ec7ac80e70eb211142f1825d08de1f543ef87d70fc21cec3d983e5205240bc24490270242180424181c700ee011c8e58f8b01ca356203dc5d50bf21b840d5898527720a042f1814d00b213340ad807b0792093c07980231bbd01ee3d387ab101601746748ce519d62ff403d80830052008c3c1405d8e82184402e91ca82b708ac10e80cd0c222e2a02cc15b19ee272465489c519ca33e402c840082b709742828cad194a055e3088808824700a412781b519c103ce0a68cad05e24c3c65240e78baa007428c81c681630d9c0e3403b8baa00740e086fb0076125c24a800b01ce110c1ce829902ae056423f88b1193100ee0e086fb0162175400e83b7111e057c0ad86f70dc204fc2f1809d092e1254005814d02463cb48109017022e093c18d8003007629cc1a840b18382057c37b85e301e6104c0588429110213c47fd90610b3632d20afc15f03821bec1c88023038d056e2ea801d27f2056c19c41c78baa007403982c1096507062ea809d0bf1062601e800a813b00f4005858d081601cc0c4809d06ae01240e381c106be10241fd4357881601cc124818b059615e414082ee83130b2c999840b00e609240c5857903120bbe09f8495088605341ab8311032a11541ef86ef010617c20c4c2cb044a123420580730b1e1634160849504ae47340bb825106421ad421c845b05de01c41d083ea81ff0b5c7d4404d91b2062200ac01501fd0006000804c815b000405641e5800207920fec00103f9118600a87f081f3000407c40538002014a036c00100d90606000818083a300040e840f7800203da22ec0150969116e00a849e84670004119414580020512177c01505dd116600a8c0a831300540c44031800200c2189c001062506f600a81bc88ab0004279409180020242223c015095910ce00a889e877b00041de440180021002218c001114510ae00a8b76883f00044c7428180020a0220ec0010dad0436000810c8637000418d441980021f9a208c00111190fe600a8b8c87ef005448443f3802a1b221f8c00119150fa60008b8687c700043e643df800226221eac00107f1) (ReplayFast.packedGroup 6 0x41c400782b91dfa05b410b80350a0a0f9c40487b10f6e1fb442287bd105a12940fb914f0136198202bc051004208bc10c806f05ca19c40f282db0c920b64375852917ae093408480eb01c20af41554055803e1e1a028c46d18da0ae4236945717a5011e079846d03cd01165e583850c6500de03f836d032900c60ea836d0319003e2058407008a015c02a836700ee110c24a808b008e0a4c17f80310a32018c04481c700a2118c36386cf27fa124c883803703de0ebc05c82f306c222247ac800f12dd02e617e8245061e17ec05e80b9202e4ecc007c0030b06003a05cc00304ce26047e84051808a14a402280770886022c023829300ae146402884950816124c05c80531eb102e6113823f00a6076c0a08147202e06943d8811507ae44047f540898a32018c0449253057a14bc05c88cd0369022e02a804500ee110c24a80571666124c38682b90876326203bc05500ae102c14c820a80af00b402ac00901ee01160a68213008a0e140f040458116011424b84950d62045c0684045846a0f3420380770116084c02282fd0816405c16b88d3038e02247ac918b0f621ed43f090cd1f120a4c19a824500c61b7400e837705aa1b5436385a50bf6058c1ec8ddb094e1c1481e903b00aa3fba022c1c7046a0534010837900ae01147ac81ed02f6117c0fd82ec80af071c1b383c500ae1b1c0f68d71064907b60e38f5905aa05ea03bc077011700b4109407783c208d403b81ed01160c84474801c83db0534066828103da0e0c49c81808583122c23042bf810605fa15ccb1305a611b40ab42af853a071a058c14d0152020c603400b801602c2025c00b009503f600580fc815b002c05641038016040a00ac00b00290006005800080a7002c029418180160602004c00b001100de00580368553002c170426d801609b2068c00b01a10a16005844e84ef002c1f0409180160242132c00b0779096e00585e084af002c20f425580161062127c00b07e1093600583e8848f002c2b7423f8016096a11ec00b072908de0058396846b002c1ba422f80160dca114c00b133d089e005836a83ff002c0ff421380160d62104c00b256d07f60058ecc83db002c97241e380160c320f0c00b0605076e005830083af002c8b541cf801616420e3c00b059d070600582f48367002c5c441b180162cb20d7c00b186106860058b08832b002c5b4418b80162d8a0c4c00b1881060e005824c82ff002c11f4171801608da0b7c00b044d05a600581b082bf002c5cc415780162c520aac00b18dd049e0058cd0824b002c63b41218016332a089c00b16ad03ce0058b2081c7002c57240df8016331206bc00b188d02be005817e8157002c0b840a3801605a2050c00b02a902760058c42812f002c5ae40958016236a043c00b11b902160058d1c80ff002c649407d80162cea039c00b197901c60058c3c80d7002c5b540698016334a033c00b010901860058c74809b002c03e403b8066049200fc299003e004c02480d300760134543863f00ce1be4142806080cf4e540db82990d561a0c8bb81b31d96018614a800b0bbe0b3a026c04d003e034c02480cf00bb053407d8028809b002c00f80d3077100ee0058299003e012406980cf00264f6c01d83d3052a07bc8a480670771008e01e802280774f6c4588f5902f6008600583b8803f007c249800b0042007c27684e9053203941dc802105320682010c01f092a007c27684e9052a0a640108493001600ec00f84e905320f6c1dc403b8c7e06da010c0d7014a028c190827703a20f5421283430c7e01841c793950df2252a00fc00b003e1ac48ff8a870c7600f40108391071a0af437c9409079e111c01d804d00ba0ff4189405d801610ac06283fd06e900ee1c882bd007a24fa010c00b003e049c358803d150e0a5414c803b0032008405280a7018a196c13b91a308a210bc5c187dd06e100ee14c801f150e1ac401e829500762f0c458803f857a24fa01dc6b10c422a1c8ff80870c4e0bdc01d8497085d00ee0058370803f00ec3e2803d0116038c0348063003d00ee01d86f9007e13b440991ff0ca2044c3a3944d1ae2088431a80e3082e0e3201dc295007613b401fc3210a3100ee00582cf11b2038c04685890862035c0f99200803f002c3e284e90c76236402686f90861003e80b90211fd600fc11d400b8016007c3c382cb003e00ec050800b12c201c422184cd00fe4ccc00783a900d602244fa86e100ba07f40af83b504ba0f2c5b282711a06343c0b683c080bb007c01d80a10016110c1d4800f092a3d640359017034a1ecc3eb8961011227d437085e300e6017423a4073803e002c22184cd087a103c03f9333001e00ec12e93df0242055c174405d803e003c005896108860ea4035808913ea1b8403b803b0142133421e840f00fe4ccc04a8e0b00e61e9c5b3805d1a2102569998b39024203cc8e540738bc6007c00584430752003c24a8f5900d601dc80b81a50f661f5c23780df12c202244fa86e1087a103c03f8e0b19c21e9c3d5807315c601745d94073876a06bc21081ed16b605b46854071803e002c22184cd087a103c03f803b12c2028413281e302de30745bc842117e501ae0c5800f85960624160801f001610f401d809700fe089422193330b1e15e42058073049201ac11484b3012a0bbc2498489066202bc00788cd1eb2))) (q (q (ReplayFast.packedGroup 6 0x20c02b4005808e0eec06680090b8a0014236805110ea071c1c2846d0b061bb4014805b046e03448dd80c70c920b7c985813f099a275c005405b870a11b42c180eb00b64f7c404884509fe18a4010816704b1016e26684d5030202740874029a81250dc266862127be248427f4005838e038423680470b8a1bb402d865108ee19b4014800501b602fc10e405b801211b40288385008e17142c183bb00b6087407580a880b711b402385c50dda0eec02d8237058e0864063809f0c9219ec145405b88da119c02385c50776039407582c5042a14a402d810e81d71bb4324883305161a5c98540e58dda08640f1828d0c920452070c02108da014400483850b06011c2e286ed07760334070864905be4cc4419828b261605240a1884b0d2e1fbc93584ab0c0e136c24240e188da014400480cd01c24f7c404884509fe188410e87c506a5038626681e3030208642948443003e002a04ec221228d025615e8046810f0e1c0104077801e01dc02081071e5901de00782bd008e01dc0438009801203dc109408781be014c043809505f6010204ac08502ce0e140a68b2b16aa086432481910dd606b45ad867b01c219b421e87a116ce2b840f44085810a0e140c5408781be059c236809d070a06c40a6846d012a021c17e89f70cda01aa04ec1950106010203bc02100ee02741bd819508da2d9206fc03708da03aa06bc435046902de26684d101bd028e2368050813b0024028846d15f9011e02380b680e3003c4594047808e3114038804708da035a038c207008f011c0768047013a011c051807101f2160c028838508ce0a1c294821904660402051c04700e203e42c181c7017603940518051070a119c143924d05761344080d30b0c92083a051c047013b11b407c4047813a011c583828f28ae30fa023c09d08da033404e86eb0b0601441c290c1041d0116022838506de011a04ec1a1013a15e40078100813b027437680a323ea0622080c1a1013a028c0c48211081903fe024806481f3028c04181a081cb0adc0418ad8819b086c10b805080e30a8c038846d187502de5e4811f0599024e59e8ae716da23f4597408d8ad2069c0df4079811a071a02fca750d3603fc19f4037801200dc1c2836f01e5012624a80b704a202dc04984070042125c066829900920ecc0628439005601e4072812b03a2017c22b80f9072103363588443005203440a681e100820df499e8144816f486409f814d016e148414080cd111e0f1c3d38741030e05b40c040b7a432024c1ff823481270084092800f0202049c24b812d092a196c2468391054a0e3414282bd012607e410083430696017c08c829b24ee02dc1484093824e04b41c8848d092a125c080800f024a008409082090126046409781dd02150466216804102322b8404182328127094432d927705c6012403c80f901260eca085c10b053504b6093812d02670af41c8412d824e071c1e88221024a073414d800f071a12540ae938d23ee22bc9c3832c824f04940808127001e008409681c7044235c424b86c3211e10340ff8d35033a495414a938c825b0494080812724a614a411a4127824e0af42468495092e003c010908f0e3a039409780490536110c0588881056212a41b04127892e003c01081c71162039402482030736291a092d1210243003c20640b18082045c058411d828a053208ac6730515042614982ad1d69037e193912e818306642368bbc80fb0e9c58640738722042452c80e680d3001c010405982ea05dc22c898c8037006c0eb402584aa00940908127049e03040af80730242086406f84d100b201540344073804a049c090824f02e2086c12a81150042047403e8083043219b4039823d029d04760128228818300940908529049d0096092846d023a04b41278255043214a401281c909a2016402a80c0825b04b408a812508da04742c1824f0042014466c866d07564c2c3248134825b0494236839e824b04b466681151672515c65d4115822a2fca08fc46d00110456004846d0591042610181c6811f0f4404740f5801e11b43e2805102f60874a2f822a813f343404f9457184503ae02289b71795032e444807e81730ca4847802081370c2c05e408b876e0082044c031068e014203fc1b7004101de010843b02d501b622b806c80df277c1d740658e1a0cbc010406182ce0082028c14d038201bc09b86f300ee01440d4806100ca064c0ea807f00420c8c0659351016a047c3c3827880ff01bc03f866d04f101fe0ea813700a2018403281a9023e37da037c06f00ef0184032805103521344102406f80de06ec13c820500a20d8c0e0806f057a08342e283bb00c201940d481d500b200840b381e70c9610fa02cc67100b24512037c2c300de09e415e820d040a01440d481c10dca0184032867b01d603840ea864903e901be0ea87c5038200f4099822280c3018411f40638cda0082030c21902990146294814c808703d422c864680430144031896f0dda08bc010816f043608642948061036605540c987ff1012203c3f6815702de05b4252804307de494c0d7406380a2049202bc00f008101464b78051004208bc10c806f05b2015c26885290499015e010805709d21a4402882db0c9208bc10c806f05b21bac03185ed00ee202442286610c421f1203bc02103be45cc12680bb0211018e324822f088a) (ReplayFast.packedGroup 6 0xde14e803680b70a7402d408d85fa023a02ac2fd0119012617e8048808f0a7402a402d853a00b2002c29d0009010e0108043008d03961018046802b005401040e3897a0082070c29d03d5037614e830881b7514401040d3853a096a00cc0190335034600c8a08819f04ec01040cd853a243a063c019162d031617e91208187281401040bf853a11ea05ec0f1008d005e010829d002d02ee13f8020816f0bf41c540b5a3da011a059d253008d02be17e90c8815b0b9c01040ab85d60082054c3190041029e0ac8020814b0c5401040a380323df2050c0191ee9027e00c8f76813b0a24023409b8486008204bc1610041020600c8f8880fb006413d407b803209d2038c0191ef501b600c8f7280bb0bf417c403980323e6a001c00f001202640038009038e042401c8299053a000c020403980323dfc7cb80390b3616e4586402f857e062a001cf2d005e3cb47f580032042405c14185371a89012e053804a809b02cc0124007801e001c036829900f6013201fcc9d08da036a003c007007e0a6404d4007800e0bf402480710926110c02e407180da0136004803f05260132036c03f013501ae0e283f4809b1d6400380410006328c459870b122e09a40178df112fe08b42cd83d711923f743d8857b0c4900fe01f804c80cf04f415982b5011d013614f8006809700647d38f8102a23e7a019c0191f4d001e010800f006600241c38007081a427c8744045806a215434d8515082900ce0048021000e43a401981c70042001c10180cf018607341c7804d00e60d541a082c08067071c010800704060acc0268349014a0edc0e38021000e080c00f801901ce0d74124802505020f1c3d3877104ea09cc1c7834106620084003848b00323e1c01981c31f4100ce01980830466097417d858302fd00ce570825d0316160c5b24019801200cc00c806705fa012a00cc045047200cc00c803d01710116004802100e200ce022800900da01140108033003208e4056829b010200f42b685bf012606dc2208479057a08941af8338809b4f140e3404580120bf402480192846015c01e826f132500ce00c823900fa0d7402680d301aa031400c82390012011417e82d7010215e401e81b70a9201ac124801b01260af4012826d071e4ccc19882530be200ac01981310251024e15081c68103025c004404d803208e4026807d817200f403e404b80960082026c04505fa0b5c11c829b015a01ac00440458042006411c8045007a0132022c0450041012e024804a80cf003c1378040808b012400c80451326302402b404d80920f6a025c019047204e401e806680770dfc1c080928033027404082390032013401d40198096027400c8133001e0fb2025c08100321014025409d810200f404e82fd062a002400c806d057a039a04ec081007a08e419784950032101492980530d62045c11b4097801e068a040c07d0102006415e8009001e08e41c4834121d1020603e80090102006415e838e810301f417e834105ae027203ec07d0092025a00cc0810092006204ec09d04c2048a04ec00f1729006600c81c7027a0204010800f0472027401e8c6b017a4a1c9368604813b00640e3813d001e08e404dd0e90011020600c82fd038e04f4004806d85ae01ae0078baa807700f407f40198102012417e801900fa45340364019838e020417e831d02ce006414a82d70472003c2a4849500d6010408b803b205901ae004800f04d500660e38239053601ac10482e300323754036c00905ae01b2035c2390a92003c6fc82410eca1ee4004926900d500ee01d8fec810308e4032803d0102025e0078021013608e45e14081807a01f6004807193de01aa036c00f0472248c88d89f880d7003c11c807c808b08e4022406784720c7c4e84045860a02f201bc18d000a087a018c037008a26dc236803080ab002400580550492019c2bc85ed00e1019e00281c70016110c2368055010210f403592d300da019a040c387021901b61ae803d286e04341c3802107620f8a035c005038e002c221846d087a0d7414d8007004201ac01e942b0a9a073c0ed8d7b246e03d41f1406b800e019e010800f081a01240368247011e124c25d4055888613341ae800b0de20334004805500d60a6c11c827500ce1dd2035c443099a0334023800b0b8a1bc4035405580120334023800b08da171437885790b0217b402a806b84fa0a9c3c080679016141202ad05100aa3c842818fc080ab003c49f402d8146002a014c20106ed002e0028009015e002c0ca402381ba0eec066819104c61cac0ec80b500ed00160148005005a003c028814d047e1bb406680090a520864071809709a21ffc0c98807101e1d2c3d69405004a01dc05a82990372008c09f8064805b0d740148051029a011c06e823f000a071c29480550432038c0358113012e4cec0b98021070e03ca014c00500120e14033802900ae003c0408269005a15e4206857512223f3411d815a805b00240078579178900a600480670af200b449f800900ce15e40028029005a1034016809d052615e4020807104d206aa04ec3ef005a15e40238eff013a438c0c1409d8af209bc1348ebb0b721d4c2ca859901d21f0c3e9845280cf071c014805b800a016c050809d0156133c26a8067084605a204ec0a1017602dc0b4405b80120e14002930b0c92060a014c0090017)) (q (ReplayFast.packedGroup 5 0x19407e856b0196002404a805700160a6404d8011088613347ac82d103fa15e43e2934112c2005c6bd83c501b207cc08d80ab220e1b8400c808302fa05e401b8689052e32840604019800a16d480b4017847e076c041841d0222023a008c0570af200240a6814503c2020c02d4001801e00040018017018a004200bc003007a000400280650196153413b81ff0cee07f400982650c9a080408140018006000400b8019013607f405382568033005c002839b0011005e0008003007a001413b801b004a002415780b901ca0b440c2808106d2036c01d4001800600f40028065018609dc10481fd000201e406b4011800a013404040058006102c002400d80be00ca002c00d000600f41ae8579012a0f4410481ff000a50ac14c80690a9a19dc0fe80fd055209dc00880130ad600240a580170a62011c0de8201179e49c405b9437003a024c00c816d01f62eca00ec05116ca0e945b3401787a2005c04680b7015e2f3ca1b84f1245d005e2198029046900160028049000a003404a8003007a021c0048021092a005c0208083006e092c03880a10146011404f4017805a23dc0364005800600340ff8209079e0f4404a803d002e0f6c033814b06860d140048027020a007406a81e1000a047200ec003002e003401e83db00ce052c04a83d1079e08240ff8343068a009c14a83db0006101401781ff003e126c00e830709e24b8402e402780060a6c027806b01c203741df83a301a6054a00bc017052a00ac0018405001a0254010803d010e033c00ec43701a1005e001802b1962003404a802106ba00f4004807f010e0f442bc829b087a011c05f80cd002e1aac1ee8027003a05942e08035003205fc064821f04e2097c37285cc806b01440e58b1f11ee067a015c003001a0254010835d0012021c2bc814d00da092c642801904610036001840b0056221c006402b801a012400182af005600341c780a52856029c04b80bd00860a5405a804100720d5401a804a8087003400182af005650ac14d809d285604fc2bc809701160d5401383dd029a010406383de80570924001802506ba15e49998009078e4f5c03d400d801a000c031833d007a0abc2028073053e0e3c03f80ad00b2010c03a84590056027414d4063853e0094001835d0af20abc20280b326660f1c3d38771108a002403e8235047e076c113806301061bbc11b93312612097a017d11925c21242005c009001600ba003c00900160212001c007001e002400180e701320022073d3cb00ad000e001800f27061032001c0950005024e07d8196811f1a24985821e80d70bf4035406785fa019a010c29d01260082005c29d0015) (ReplayFast.packedGroup 3 0x3c001803d0016012400880050002002c0018009000e09dc05486a30061001e00080950022001c004800b092a1ac4006801300a20e140e9401388da112a008c00501020a6400584950d62110c058400b8016001400181ff0002032c032854d0cee03f4149801300aa193408181f903e201ba005c00b000a000c0328277013607f4008801501760fe4029401581be02240044011801600140008003012a001c00480650412063c0a68061002a0e1401f816500b208ac67b80230181002e00280010006019407e856b053207f4104809501c600449a0800b002a0804048807701dd002e00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29386 : (runProg 6 (evenMask 217) (s29386,get4 s29386 0) p29386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h40 h84 h86 h88 h94 h98 h100 h106 h108 h118
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29386 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R (R Z7443 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z4714 u112 112) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1801 100),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2920 49),(R (R Z6408 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z155,Z3980,Z7841,Z155⟩,⟨Z1038,Z4825,Z1038,Z1038⟩,⟨(R Z2104 u42 42),(R Z5589 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),Z6600,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4160,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1291,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1291,Z1291⟩,⟨(R u40 Z2468 40),(R (R Z5824 u107 107) u112 112),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3318,(R Z6883 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨Z1412,(R Z5098 u112 112),Z1412,Z1412⟩,⟨Z2660,Z6080,Z2660,Z2660⟩,⟨Z3542,(R (R Z7191 u30 30) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R (R (R Z7641 u30 30) u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R Z4743 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1905,(R (R Z5305 u84 84) u124 124),Z1905,Z1905⟩,⟨Z2965,Z6458,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z4856,Z1142,Z1142⟩,⟨(R Z2210 u44 44),(R Z5700 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3201 u30 30),Z6715,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4212 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1329,(R Z4988 u76 76),Z1329,Z1329⟩,⟨(R u113 Z2528 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,(R Z6930 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),Z4510,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5159 u38 38) u107 107),Z1490,Z1490⟩,⟨(R u49 Z2719 49),Z6174,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R (R Z7242 u30 30) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7682,(R u1 Z45 1)⟩,⟨(R Z889 u22 22),(R Z4764 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5496 u107 107),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u106 Z3011 106),(R (R Z6512 u30 30) u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4076 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4893 u107 107),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2341,(R Z5742 u107 107),Z2341,Z2341⟩,⟨(R u63 Z3247 63),(R Z6762 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z460,Z4320,Z460,Z460⟩,⟨Z1369,(R (R Z5021 u38 38) u76 76),Z1369,Z1369⟩,⟨(R u49 Z2547 49),Z5970,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z6991 u30 30) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z702,(R Z4602 u38 38),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5191,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R Z6226 u118 118),Z2806,Z2806⟩,⟨Z3645,(R Z7305 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R (R (R Z7728 u30 30) u94 94) u118 118),(R u1 Z104 1)⟩,⟨Z973,(R Z4804 u38 38),Z973,Z973⟩,⟨(R Z2027 u104 104),(R Z5556 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3092 u44 44),(R Z6540 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4118 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1259,(R Z4916 u76 76),Z1259,Z1259⟩,⟨(R u106 Z2381 106),(R Z5795 u38 38),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3264,Z6828,Z3264,Z3264⟩⟩,⟨⟨(R u106 Z505 106),Z4376,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,(R Z5050 u76 76),Z1396,Z1396⟩,⟨(R u49 Z2609 49),Z6008,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R (R Z7119 u30 30) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),Z4646,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,Z6298,Z2855,Z2855⟩,⟨Z3697,(R Z7359 u98 98),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R (R (R Z7578 u30 30) u94 94) u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4722 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),(R (R Z5286 u84 84) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2930 49),Z6416,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3996,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1052 86),(R Z4834 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5622 u38 38),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3164 127),Z6628,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4174 u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1298,(R Z4963 u76 76),Z1298,Z1298⟩,⟨(R u49 Z2510 49),Z5836,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z6891 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z589 u44 44),Z4470,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5112,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2671 u36 36),Z6112,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3560,(R (R Z7227 u30 30) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R Z7648 u98 98),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R (R Z5309 u84 84) u112 112),Z1912,Z1912⟩,⟨Z2978,Z6470,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z4870 u38 38) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,(R (R Z5721 u38 38) u112 112),Z2300,Z2300⟩,⟨(R Z3224 u118 118),Z6727,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4234 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1336 u94 94),(R Z4997 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2532 113),Z5890,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),(R (R Z5163 u38 38) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2743 113),Z6186,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R (R Z7247 u30 30) u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R (R (R Z7689 u30 30) u94 94) u98 98),(R u65 Z66 65)⟩,⟨Z917,(R Z4769 u84 84),Z917,Z917⟩,⟨(R u40 Z1981 40),Z5510,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3024 63),(R (R Z6524 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4080 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4897,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2345,Z5746,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z6769 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨Z1376,(R (R Z5026 u38 38) u76 76),Z1376,Z1376⟩,⟨(R u49 Z2551 49),Z5982,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7040,Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z4607 u38 38) u112 112),Z710,Z710⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5218 u84 84) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u63 Z2823 63),Z6244,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3661,Z7335,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R (R (R Z7732 u30 30) u94 94) u118 118),(R u65 Z118 65)⟩,⟨Z980,(R Z4809 u112 112),Z980,Z980⟩,⟨(R u40 Z2039 40),Z5563,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3097 u44 44),(R Z6556 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1265,(R Z4920 u76 76),Z1265,Z1265⟩,⟨(R u106 Z2391 106),(R (R (R Z5805 u38 38) u107 107) u124 124),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3268 63),(R (R Z6833 u30 30) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4404,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1400,(R (R Z5054 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u113 Z2622 113),Z6026,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R (R Z7125 u30 30) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4678 u107 107) u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5256 u84 84) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u40 Z2865 40),(R (R Z6308 u30 30) u94 94),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3706,(R (R Z7412 u30 30) u94 94),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R (R Z7585 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4733 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R Z5290 u84 84) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2946 113),Z6428,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4008,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R Z4843 u107 107),Z1075,Z1075⟩,⟨(R u106 Z2172 106),(R (R Z5648 u112 112) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3177,Z6670,Z3177,Z3177⟩⟩,⟨⟨(R u88 Z385 88),Z4186,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1308,(R (R Z4970 u38 38) u76 76),Z1308,Z1308⟩,⟨(R u49 Z2516 49),(R (R Z5859 u107 107) u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,(R Z6907 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5139 u38 38),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6132 u98 98),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3578,Z7232,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,Z7652,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4753,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,Z5428,Z1920,Z1920⟩,⟨(R Z2990 u42 42),Z6492,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R (R Z4874 u38 38) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2313,(R Z5726 u107 107),Z2313,Z2313⟩,⟨(R (R Z3228 u94 94) u118 118),Z6736,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4241 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5003 u38 38) u76 76),Z1341,Z1341⟩,⟨(R u113 Z2537 113),Z5918,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6973,Z3397,Z3397⟩⟩,⟨⟨Z682,(R Z4540 u112 112),Z682,Z682⟩,⟨Z1499,(R Z5170 u124 124),Z1499,Z1499⟩,⟨Z2755,(R Z6196 u98 98),Z2755,Z2755⟩,⟨Z3632,(R Z7256 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R (R (R Z7695 u30 30) u94 94) u98 98) u118 118),Z88⟩,⟨Z941,(R (R Z4775 u38 38) u84 84),Z941,Z941⟩,⟨Z1990,(R Z5533 u38 38),Z1990,Z1990⟩,⟨(R u63 Z3036 63),(R (R Z6530 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z291,(R (R Z4098 u76 76) u107 107),Z291,Z291⟩,⟨Z1235,(R Z4901 u124 124),Z1235,Z1235⟩,⟨Z2352,(R Z5750 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6781,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4348 u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1383,(R Z5033 u76 76),Z1383,Z1383⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z5988 u30 30) u94 94),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3460,(R (R Z7071 u30 30) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z719,(R Z4617 u38 38),Z719,Z719⟩,⟨(R u88 Z1650 88),(R (R Z5226 u38 38) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2834 127),(R Z6255 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,(R (R (R Z7343 u30 30) u94 94) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R (R Z7764 u98 98) u118 118),(R u65 Z129 65)⟩,⟨Z990,Z4815,Z990,Z990⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5576 u107 107),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3127 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R (R Z4925 u76 76) u84 84),Z1280,Z1280⟩,⟨(R Z2398 u112 112),(R (R Z5809 u38 38) u124 124),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3272 63),(R (R Z6838 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4416 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,(R Z5062 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2633 113),Z6040,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,Z7176,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z743 79),(R Z4690 u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,(R Z5263 u84 84),Z1782,Z1782⟩,⟨(R u40 Z2876 40),Z6316,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3724,Z7431,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R Z7634 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4738 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5301 u84 84) u107 107) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4851,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u106 Z2181 106),(R Z5659 u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3188,Z6700,Z3188,Z3188⟩⟩,⟨⟨(R Z401 u104 104),(R Z4206 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1322,(R Z4980 u76 76),Z1322,Z1322⟩,⟨(R u49 Z2524 49),Z5867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R (R Z6921 u30 30) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z645 79),(R Z4500 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1467,Z5145,Z1467,Z1467⟩,⟨(R u49 Z2706 49),Z6156,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7237,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7665 u118 118),(R u1 Z41 1)⟩,⟨Z864,(R Z4759 u38 38),Z864,Z864⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5473 u38 38),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u106 Z3001 106),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4054 u76 76) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1168,Z4882,Z1168,Z1168⟩,⟨Z2326,(R Z5738 u107 107),Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R (R Z6753 u30 30) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4248 u84 84) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5008 u76 76) u112 112),Z1356,Z1356⟩,⟨(R u49 Z2543 49),Z5960,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z6981,Z3418,Z3418⟩⟩,⟨⟨Z693,Z4552,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5185 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6204,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3639,(R Z7292 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R (R Z7708 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z4781 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2019,(R Z5540 u124 124),Z2019,Z2019⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6535 u98 98),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4108 u76 76) u112 112),Z300,Z300⟩,⟨Z1247,(R Z4906 u76 76),Z1247,Z1247⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5791 u38 38),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),(R Z6819 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4356 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1392,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2597 49),Z5994,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7107 u30 30) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z723 u94 94),(R Z4634 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5243 u84 84) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),Z6272,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,(R (R Z7350 u30 30) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z146,Z3954,(R (R Z7768 u98 98) u118 118),Z146⟩,⟨(R Z995 u24 24),Z4821,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2095,(R (R Z5582 u112 112) u124 124),Z2095,Z2095⟩,⟨(R u63 Z3139 63),Z6588,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4148,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1286,(R (R (R Z4931 u76 76) u84 84) u107 107),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5813 u38 38) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z6862,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z567,Z4426,Z567,Z567⟩,⟨Z1408,(R (R Z5069 u84 84) u112 112),Z1408,Z1408⟩,⟨Z2647,(R (R Z6060 u30 30) u94 94),Z2647,Z2647⟩,⟨Z3524,Z7185,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z747 79),Z4706,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5267 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6348,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3738,(R (R Z7436 u30 30) u94 94),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R (R Z7567 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R (R Z4716 u112 112) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u107 107),(R (R Z5282 u38 38) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u49 Z2921 49),(R Z6410 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z158,(R Z3982 u84 84),(R Z7849 u118 118),Z158⟩,⟨(R Z1046 u22 22),(R Z4829 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),(R Z5606 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3154 127),Z6608,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4168 u107 107),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1292,(R (R Z4936 u76 76) u84 84),Z1292,Z1292⟩,⟨(R u40 Z2469 40),(R (R Z5833 u112 112) u124 124),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨Z586,(R Z4454 u112 112),Z586,Z586⟩,⟨Z1413,(R Z5106 u38 38),Z1413,Z1413⟩,⟨Z2665,Z6100,Z2665,Z2665⟩,⟨Z3543,Z7199,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R (R Z7642 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R (R Z4745 u76 76) u107 107),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1906,(R Z5306 u84 84),Z1906,Z1906⟩,⟨Z2966,Z6460,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R Z4857 u124 124),Z1145,Z1145⟩,⟨(R Z2212 u44 44),(R Z5717 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3203 u30 30),Z6719,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4218 u38 38) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,(R (R Z4989 u76 76) u124 124),Z1330,Z1330⟩,⟨(R u113 Z2529 113),(R Z5872 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,Z6931,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5160 u38 38),Z1491,Z1491⟩,⟨Z2724,Z6176,Z2724,Z2724⟩,⟨Z3614,(R (R Z7244 u30 30) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7685 u118 118),(R u65 Z62 65)⟩,⟨(R u86 Z907 86),Z4765,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5503 u112 112),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R Z3013 u124 124),(R (R Z6519 u30 30) u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4077 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 Z1216 88),(R Z4894 u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2342,(R Z5743 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6763,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z462,Z4322,Z462,Z462⟩,⟨Z1370,(R (R (R Z5023 u38 38) u76 76) u107 107),Z1370,Z1370⟩,⟨(R u49 Z2548 49),Z5972,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,(R Z6998 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z704,(R Z4604 u38 38),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5192 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R Z6228 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R (R Z7321 u30 30) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R (R Z7729 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z974,Z4805,Z974,Z974⟩,⟨(R Z2028 u104 104),(R (R Z5557 u38 38) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3094 u44 44),(R Z6547 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4120 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R (R Z4917 u76 76) u112 112),Z1260,Z1260⟩,⟨Z2382,(R (R Z5802 u38 38) u107 107),Z2382,Z2382⟩,⟨(R u63 Z3265 63),(R (R (R Z6829 u30 30) u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4388 u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1397,(R (R Z5051 u76 76) u112 112),Z1397,Z1397⟩,⟨(R u49 Z2610 49),Z6016,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R (R Z7120 u30 30) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),Z4648,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5249 u38 38) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,Z6301,Z2859,Z2859⟩,⟨Z3701,(R Z7361 u98 98),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7579 u30 30) u94 94),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),Z4726,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5287 u84 84),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2932 49),Z6418,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3998,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u86 Z1053 86),(R Z4836 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5623 u38 38) u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3165 127),Z6660,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4176 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1302,(R (R Z4964 u76 76) u124 124),Z1302,Z1302⟩,⟨(R u49 Z2511 49),(R (R Z5853 u107 107) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),Z4472,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5113 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2673 u36 36),Z6124,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3561,(R Z7228 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R Z7649 u98 98),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4749 u76 76) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z5310 u84 84) u124 124),Z1913,Z1913⟩,⟨(R Z2986 u42 42),Z6472,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z4871 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2301,(R Z5722 u38 38),Z2301,Z2301⟩,⟨(R (R Z3225 u94 94) u118 118),Z6728,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4236 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R (R Z4998 u76 76) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2533 113),Z5906,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R (R Z6960 u30 30) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z669,(R Z4532 u107 107),Z669,Z669⟩,⟨(R Z1495 u94 94),(R Z5164 u38 38),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2744 113),Z6188,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7253 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R (R (R Z7691 u30 30) u94 94) u98 98),(R u65 Z67 65)⟩,⟨Z922,(R Z4770 u84 84),Z922,Z922⟩,⟨(R u40 Z1983 40),(R Z5519 u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3025 63),(R (R (R Z6525 u30 30) u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z288,(R (R Z4086 u38 38) u76 76),Z288,Z288⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4898 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2347,(R Z5747 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6776,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4334 u38 38),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1377,(R (R (R Z5027 u38 38) u76 76) u124 124),Z1377,Z1377⟩,⟨(R u113 Z2569 113),Z5984,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7041,Z3452,Z3452⟩⟩,⟨⟨Z712,(R (R Z4608 u38 38) u112 112),Z712,Z712⟩,⟨(R Z1629 u30 30),(R (R Z5220 u84 84) u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u63 Z2824 63),Z6246,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3663,Z7340,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R Z7738 u98 98),(R u65 Z126 65)⟩,⟨Z984,Z4810,Z984,Z984⟩,⟨(R u40 Z2040 40),(R Z5564 u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3124,(R Z6558 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z4132,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1267,(R (R Z4922 u76 76) u84 84),Z1267,Z1267⟩,⟨(R u106 Z2392 106),(R (R Z5806 u38 38) u107 107),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3269 63),(R (R Z6835 u30 30) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4406 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R Z5055 u76 76),Z1401,Z1401⟩,⟨(R u113 Z2623 113),Z6028,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R (R (R Z7126 u30 30) u94 94) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4680 u107 107) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5259 u38 38) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2870,(R Z6311 u98 98),Z2870,Z2870⟩,⟨Z3716,(R (R Z7423 u30 30) u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R (R (R Z7586 u30 30) u94 94) u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z4734 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R Z5291 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),Z6438,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,(R Z4014 u38 38),Z194,Z194⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4844,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5650 u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3182,Z6672,Z3182,Z3182⟩⟩,⟨⟨(R u88 Z391 88),Z4188,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,(R (R Z4975 u76 76) u112 112),Z1316,Z1316⟩,⟨(R u49 Z2517 49),(R Z5861 u107 107),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3351,Z6913,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z5142 u107 107),Z1447,Z1447⟩,⟨Z2700,Z6136,Z2700,Z2700⟩,⟨Z3579,Z7234,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,Z7657,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4754,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,(R Z5455 u38 38),Z1922,Z1922⟩,⟨(R Z2991 u42 42),(R (R (R Z6493 u30 30) u94 94) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z244,Z4048,Z244,Z244⟩,⟨(R u88 Z1161 88),(R Z4875 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2314,(R Z5728 u112 112),Z2314,Z2314⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6737 u30 30) u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5004 u76 76),Z1343,Z1343⟩,⟨(R u113 Z2540 113),Z5922,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,Z6974,Z3412,Z3412⟩⟩,⟨⟨Z686,Z4544,Z686,Z686⟩,⟨Z1553,(R (R Z5179 u107 107) u112 112),Z1553,Z1553⟩,⟨Z2764,Z6198,Z2764,Z2764⟩,⟨Z3633,Z7287,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R (R (R Z7696 u30 30) u94 94) u98 98),(R u1 Z89 1)⟩,⟨Z960,(R Z4776 u84 84),Z960,Z960⟩,⟨Z2003,Z5534,Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R (R Z6531 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4100 u76 76) u107 107),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1236,Z4902,Z1236,Z1236⟩,⟨Z2358,Z5751,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z6782 u30 30) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4350,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1388,(R (R Z5034 u76 76) u124 124),Z1388,Z1388⟩,⟨Z2594,(R Z5990 u98 98),Z2594,Z2594⟩,⟨Z3462,Z7095,Z3462,Z3462⟩⟩,⟨⟨(R Z720 u94 94),(R Z4618 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5231 u84 84) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2837 127),(R Z6256 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R (R Z7344 u30 30) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R Z7765 u98 98),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),(R Z4817 u38 38),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5577 u112 112),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3128 63),(R Z6568 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1282,(R (R Z4926 u76 76) u84 84),Z1282,Z1282⟩,⟨Z2401,(R Z5810 u38 38),Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z6845 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4418,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R (R Z5064 u38 38) u84 84),Z1405,Z1405⟩,⟨(R u113 Z2635 113),Z6052,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3512,(R (R Z7177 u30 30) u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z744 79),(R Z4692 u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R (R Z5264 u84 84) u112 112),Z1783,Z1783⟩,⟨(R Z2881 u24 24),Z6328,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3733,(R Z7432 u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7635 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4739 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1899,(R (R Z5302 u84 84) u107 107),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R (R Z6450 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z4853 u107 107),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5661 u124 124),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3194,(R Z6702 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z406,(R Z4209 u84 84),Z406,Z406⟩,⟨Z1323,(R (R Z4982 u38 38) u76 76),Z1323,Z1323⟩,⟨(R u113 Z2525 113),(R Z5868 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z6922 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),Z4502,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1469 u30 30),(R Z5146 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2707 49),(R Z6164 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3594,(R (R (R Z7238 u30 30) u94 94) u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,Z7675,(R u1 Z42 1)⟩,⟨(R Z886 u22 22),Z4760,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5477 u38 38) u112 112),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u106 Z3008 106),(R (R Z6500 u30 30) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4056 u76 76) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,(R Z4889 u107 107),Z1181,Z1181⟩,⟨Z2329,(R (R Z5739 u107 107) u112 112),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R Z6754 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4250 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,(R Z5009 u76 76),Z1361,Z1361⟩,⟨(R u49 Z2544 49),Z5962,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R (R (R Z6982 u30 30) u94 94) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z694 u30 30),(R Z4592 u38 38),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5187 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6212,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7709 u30 30) u94 94),(R u1 Z100 1)⟩,⟨(R Z967 u84 84),(R (R Z4782 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,(R (R Z5553 u38 38) u107 107),Z2022,Z2022⟩,⟨Z3073,(R Z6536 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z305 15),(R Z4109 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,(R Z4907 u76 76),Z1248,Z1248⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5792 u38 38) u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),Z6825,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z502,(R Z4364 u124 124),Z502,Z502⟩,⟨Z1393,(R (R Z5047 u76 76) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2598 49),Z5996,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7108 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4636 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),Z6280,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3692,(R (R (R Z7351 u30 30) u94 94) u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z147,(R Z3958 u112 112),Z7791,Z147⟩,⟨(R Z996 u24 24),(R Z4822 u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2096,(R Z5584 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R Z6594 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4154 u38 38),Z349,Z349⟩,⟨Z1287,(R (R Z4932 u76 76) u84 84),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5814 u38 38) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),Z6878,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z568,(R Z4434 u38 38),Z568,Z568⟩,⟨Z1409,(R Z5070 u84 84),Z1409,Z1409⟩,⟨Z2654,(R Z6063 u98 98),Z2654,Z2654⟩,⟨Z3536,(R Z7186 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),Z4708,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R (R Z5277 u38 38) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z6404,Z2912,Z2912⟩,⟨Z3739,(R (R Z7440 u30 30) u94 94),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7568 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4718 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2927 49),(R Z6412 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z163 u36 36),(R Z3984 u84 84),(R Z7852 u118 118),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R Z4832 u107 107),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),(R (R Z5619 u38 38) u107 107),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3162 127),Z6616,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z364,Z4170,Z364,Z364⟩,⟨Z1296,(R Z4955 u76 76),Z1296,Z1296⟩,⟨(R Z2477 u44 44),(R Z5834 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R Z587 u44 44),Z4458,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1414,Z5110,Z1414,Z1414⟩,⟨(R Z2668 u36 36),Z6104,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,Z7215,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R Z7643 u98 98),(R u65 Z30 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4746 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1907,(R (R Z5307 u84 84) u112 112),Z1907,Z1907⟩,⟨Z2972,Z6462,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z225 65),(R Z4034 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,Z4858,Z1148,Z1148⟩,⟨(R Z2214 u44 44),(R (R Z5719 u38 38) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3209,(R (R Z6720 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4220 u38 38) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1334,(R Z4990 u76 76),Z1334,Z1334⟩,⟨(R u113 Z2530 113),Z5886,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z658 79),(R Z4518 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R (R Z5161 u38 38) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2738 113),Z6182,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7245 u30 30) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7686,(R u65 Z63 65)⟩,⟨(R u86 Z908 86),(R Z4766 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1977,(R (R Z5504 u112 112) u124 124),Z1977,Z1977⟩,⟨Z3018,(R (R Z6520 u30 30) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u86 Z283 86),(R Z4078 u76 76),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u88 Z1217 88),Z4895,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2343,Z5744,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z465,Z4324,Z465,Z465⟩,⟨Z1371,(R (R Z5024 u38 38) u76 76),Z1371,Z1371⟩,⟨(R u49 Z2549 49),Z5978,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7008,Z3437,Z3437⟩⟩,⟨⟨Z706,(R (R Z4605 u38 38) u112 112),Z706,Z706⟩,⟨Z1606,(R Z5211 u84 84),Z1606,Z1606⟩,⟨(R u63 Z2815 63),Z6232,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,(R (R Z7332 u30 30) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R (R (R Z7730 u30 30) u94 94) u118 118),(R u65 Z116 65)⟩,⟨Z978,(R Z4807 u107 107),Z978,Z978⟩,⟨Z2029,(R Z5558 u38 38),Z2029,Z2029⟩,⟨(R Z3095 u44 44),(R Z6548 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4122 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1262,(R Z4918 u76 76),Z1262,Z1262⟩,⟨Z2383,(R (R (R Z5803 u38 38) u107 107) u112 112),Z2383,Z2383⟩,⟨(R u63 Z3266 63),(R (R Z6830 u30 30) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,Z4392,Z512,Z512⟩,⟨Z1398,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1398,Z1398⟩,⟨Z2619,(R Z6022 u118 118),Z2619,Z2619⟩,⟨Z3495,(R (R Z7122 u30 30) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z733 15),(R Z4674 u107 107),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5254 u84 84) u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2860,Z6302,Z2860,Z2860⟩,⟨Z3703,Z7387,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7582 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4728,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R Z5288 u84 84) u112 112),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2940 113),Z6420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4002,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1057 86),(R Z4840 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5639 u107 107) u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6667 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z380,Z4180,Z380,Z380⟩,⟨Z1303,(R Z4966 u76 76),Z1303,Z1303⟩,⟨(R u49 Z2514 49),(R Z5856 u107 107),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6905,Z3325,Z3325⟩⟩,⟨⟨(R Z591 u44 44),(R Z4478 u38 38),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5134 u112 112),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u100 Z2679 100),(R (R Z6125 u30 30) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3572,Z7229,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3820,(R (R Z7650 u98 98) u118 118),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5311 u84 84),Z1918,Z1918⟩,⟨(R Z2988 u42 42),Z6482,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4042 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R (R Z4872 u38 38) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2302,(R (R Z5723 u38 38) u124 124),Z2302,Z2302⟩,⟨(R Z3226 u94 94),Z6730,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4238 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1339 u94 94),(R Z4999 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z5910 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R Z6971 u30 30) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R Z1496 u94 94),(R Z5168 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2745 113),(R (R Z6192 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7254 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R (R (R Z7693 u30 30) u94 94) u98 98),(R u65 Z69 65)⟩,⟨Z935,(R Z4771 u84 84),Z935,Z935⟩,⟨(R u40 Z1984 40),(R Z5528 u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3030 63),(R (R (R Z6527 u30 30) u94 94) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4088 u38 38) u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4899 u112 112) u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2348,(R (R Z5748 u112 112) u124 124),Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z6777 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4336 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1381,(R (R Z5028 u38 38) u76 76),Z1381,Z1381⟩,⟨(R u113 Z2571 113),(R (R Z5985 u30 30) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3456,(R (R Z7042 u30 30) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z715,(R (R Z4614 u38 38) u124 124),Z715,Z715⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5222 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u63 Z2826 63),Z6248,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7341 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R Z7745 u98 98),(R u65 Z127 65)⟩,⟨Z985,(R Z4811 u124 124),Z985,Z985⟩,⟨(R u40 Z2050 40),(R (R Z5573 u107 107) u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3125 63),(R (R Z6562 u98 98) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4136,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1268,(R (R Z4923 u76 76) u84 84),Z1268,Z1268⟩,⟨(R u106 Z2393 106),(R (R Z5807 u38 38) u112 112),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3270 63),(R (R Z6836 u30 30) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4408 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,(R (R Z5056 u76 76) u124 124),Z1402,Z1402⟩,⟨(R u113 Z2624 113),Z6032,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R (R Z7127 u30 30) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4684 u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5260 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u40 Z2871 40),(R Z6312 u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3719,(R Z7424 u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7587 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4736 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5299 u84 84) u107 107) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6442 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4016 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4848,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5652 u124 124),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3183,(R Z6695 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z393 88),(R Z4194 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R Z4976 u76 76),Z1317,Z1317⟩,⟨(R u49 Z2518 49),(R Z5863 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z633 15),Z4496,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1464,Z5143,Z1464,Z1464⟩,⟨(R u49 Z2701 49),Z6140,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3589,Z7235,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7658 u118 118),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4756,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5460 u112 112),Z1923,Z1923⟩,⟨(R u106 Z2997 106),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z247,(R Z4050 u76 76),Z247,Z247⟩,⟨(R u88 Z1162 88),(R Z4877 u107 107),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2318,Z5729,Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z6748,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4243 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R (R Z5006 u76 76) u107 107),Z1350,Z1350⟩,⟨Z2541,Z5938,Z2541,Z2541⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z4548 u124 124),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5180 u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u38 38),Z6200,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,(R Z7290 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R (R Z7702 u30 30) u94 94),(R u1 Z90 1)⟩,⟨(R Z964 u84 84),(R Z4779 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R Z5538 u112 112),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R (R Z6532 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4104 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1239,(R Z4903 u124 124),Z1239,Z1239⟩,⟨Z2364,(R Z5752 u124 124),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z6807 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z491,Z4352,Z491,Z491⟩,⟨Z1389,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1389,Z1389⟩,⟨(R u49 Z2595 49),(R Z5991 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z7096 u30 30) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z721 u94 94),(R Z4620 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1659,(R Z5232 u84 84),Z1659,Z1659⟩,⟨(R u127 Z2840 127),Z6260,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3689,(R (R Z7345 u30 30) u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z139,(R Z3938 u38 38),(R (R Z7766 u98 98) u118 118),Z139⟩,⟨(R Z992 u24 24),Z4818,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5578,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3137 63),Z6572,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4144,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1283,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5811 u38 38) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6847 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4420,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,(R (R Z5067 u84 84) u107 107),Z1406,Z1406⟩,⟨(R u113 Z2636 113),Z6054,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3514,(R Z7178 u98 98),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z745 79),(R Z4696 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z5265 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u88 Z2892 88),Z6336,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3735,Z7433,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R (R Z7639 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4740 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1900,(R (R Z5303 u84 84) u112 112),Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R (R Z6452 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4026 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨Z2203,(R (R Z5676 u38 38) u112 112),Z2203,Z2203⟩,⟨(R Z3199 u30 30),Z6706,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4210 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R (R Z4985 u76 76) u107 107),Z1324,Z1324⟩,⟨(R u113 Z2526 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6928,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),Z4504,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1470 u30 30),Z5147,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2712 49),Z6168,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,(R (R Z7239 u30 30) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R Z7676 u118 118),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),(R Z4762 u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5478 u38 38),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z3009,(R (R Z6504 u30 30) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4064 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4890 u107 107) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2330,(R Z5740 u107 107),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6760,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z455,(R Z4252 u84 84),Z455,Z455⟩,⟨Z1364,(R (R Z5010 u76 76) u124 124),Z1364,Z1364⟩,⟨(R u49 Z2545 49),Z5964,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R (R Z6989 u30 30) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4598 u38 38) u107 107),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5188 u112 112) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6220,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3642,(R (R Z7296 u30 30) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R (R Z7719 u30 30) u94 94),(R u1 Z101 1)⟩,⟨Z969,(R Z4783 u84 84),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z5554 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3082,(R Z6537 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z308 15),(R Z4111 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1251,(R Z4910 u76 76),Z1251,Z1251⟩,⟨(R u106 Z2379 106),(R Z5793 u38 38),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3262 127),Z6826,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4366,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,(R Z5048 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2606 49),Z5998,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,Z7115,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5245 u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z6288 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,(R (R Z7352 u30 30) u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z149,(R Z3959 u112 112),Z7793,Z149⟩,⟨Z1023,Z4823,Z1023,Z1023⟩,⟨Z2099,Z5585,Z2099,Z2099⟩,⟨(R u127 Z3151 127),(R Z6596 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R Z4156 u38 38),Z353,Z353⟩,⟨Z1288,(R (R (R Z4933 u76 76) u84 84) u112 112),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5815 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6879 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z576,(R Z4448 u107 107),Z576,Z576⟩,⟨Z1410,(R (R Z5071 u84 84) u124 124),Z1410,Z1410⟩,⟨Z2656,(R Z6064 u98 98),Z2656,Z2656⟩,⟨Z3539,Z7187,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z749 79),(R Z4710 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2914 49),(R (R Z6405 u30 30) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3741,(R (R Z7441 u30 30) u94 94),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7575,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4720 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5284 u38 38) u84 84),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2929 49),Z6414,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3992,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),Z4833,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2135 u107 107),(R (R Z5621 u38 38) u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3163 127),(R Z6624 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4172,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1297,(R (R Z4962 u76 76) u112 112),Z1297,Z1297⟩,⟨(R u49 Z2509 49),(R Z5835 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R (R Z6890 u30 30) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z588 u44 44),Z4466,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1421,(R Z5111 u112 112),Z1421,Z1421⟩,⟨(R Z2670 u36 36),Z6108,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3559,(R (R Z7216 u30 30) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7646 u98 98),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4747 u76 76) u112 112),Z811,Z811⟩,⟨Z1911,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1911,Z1911⟩,⟨Z2976,Z6464,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R Z4868 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,(R Z5720 u38 38),Z2295,Z2295⟩,⟨Z3215,(R Z6721 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4230 u84 84) u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1335 u94 94),(R Z4991 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2531 113),Z5887,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R Z6935 u30 30) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),(R Z4520 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R Z5162 u38 38),Z1493,Z1493⟩,⟨(R u113 Z2739 113),Z6184,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R (R Z7246 u30 30) u94 94) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R (R (R Z7688 u30 30) u94 94) u98 98),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),Z4767,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5506 u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3019 63),(R (R Z6522 u30 30) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4079 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u88 Z1218 88),(R Z4896 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,(R Z5745 u124 124),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R (R Z6768 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z470,Z4326,Z470,Z470⟩,⟨Z1375,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2550 49),Z5980,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,Z7031,Z3439,Z3439⟩⟩,⟨⟨Z708,(R (R Z4606 u38 38) u112 112),Z708,Z708⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5213 u38 38) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u63 Z2820 63),Z6236,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3651,(R Z7333 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R (R Z7731 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z979,Z4808,Z979,Z979⟩,⟨(R u40 Z2038 40),(R Z5562 u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3096 u44 44),(R Z6555 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4124 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1264,(R (R Z4919 u76 76) u124 124),Z1264,Z1264⟩,⟨Z2384,(R (R Z5804 u38 38) u107 107),Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R (R Z6831 u30 30) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4400 u107 107),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1399,(R (R Z5053 u76 76) u112 112),Z1399,Z1399⟩,⟨(R u113 Z2621 113),(R Z6024 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R (R Z7124 u30 30) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z735 15),(R Z4676 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5255 u84 84),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u40 Z2862 40),Z6304,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3704,(R Z7395 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R (R Z7584 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4732 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5289 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z6426,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4006,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1058 86),Z4841,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2168 106),(R Z5640 u107 107),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3175,(R Z6668 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z382 88),(R Z4184 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,(R Z4968 u76 76),Z1304,Z1304⟩,⟨(R u49 Z2515 49),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z6906 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z4480 u38 38),Z618,Z618⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5135,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u100 Z2685 100),(R (R Z6128 u30 30) u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3575,Z7230,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7651 u98 98),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R (R Z5312 u84 84) u124 124),Z1919,Z1919⟩,⟨(R Z2989 u42 42),(R Z6488 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4044 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z4873 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2312,(R Z5724 u38 38),Z2312,Z2312⟩,⟨(R (R Z3227 u94 94) u118 118),Z6731,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4240 u84 84) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1340 u94 94),(R (R Z5000 u76 76) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2535 113),(R Z5914 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z6972 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z676,(R Z4538 u112 112),Z676,Z676⟩,⟨(R Z1497 u94 94),Z5169,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2750 u118 118),(R Z6194 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R (R Z7255 u98 98) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,(R (R (R Z7694 u30 30) u94 94) u98 98),(R Z87 u98 98)⟩,⟨Z940,(R Z4773 u84 84),Z940,Z940⟩,⟨Z1989,Z5529,Z1989,Z1989⟩,⟨(R u63 Z3031 63),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4092 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4900 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2351,(R Z5749 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z6778,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4340,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,(R (R Z5032 u76 76) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2576 113),(R (R Z5987 u30 30) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R (R Z7057 u30 30) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4616 u38 38) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5224 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2829,(R (R Z6252 u30 30) u94 94),Z2829,Z2829⟩,⟨Z3666,Z7342,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3907 u84 84),(R Z7763 u98 98),(R u65 Z128 65)⟩,⟨Z986,Z4814,Z986,Z986⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5574 u107 107),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u63 Z3126 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4138,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R (R Z4924 u76 76) u84 84),Z1273,Z1273⟩,⟨Z2394,(R Z5808 u38 38),Z2394,Z2394⟩,⟨(R u63 Z3271 63),(R (R (R Z6837 u30 30) u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4414 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1403,(R Z5059 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2632 113),Z6036,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3508,Z7173,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4688 u107 107) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5262 u84 84) u107 107),Z1765,Z1765⟩,⟨(R u40 Z2873 40),Z6314,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3722,Z7428,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R (R (R Z7633 u30 30) u94 94) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4737 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),(R (R Z5300 u84 84) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6444 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4017,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1108 86),(R Z4850 u38 38),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5654 u38 38),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3185,(R Z6696 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u88 Z396 88),(R Z4200 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1318,(R (R Z4977 u76 76) u124 124),Z1318,Z1318⟩,⟨(R u49 Z2520 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z634 15),(R Z4498 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1465,(R Z5144 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2705 49),Z6148,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3591,(R Z7236 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,Z7664,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4757,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1959,(R Z5462 u124 124),Z1959,Z1959⟩,⟨Z2998,(R (R (R Z6495 u30 30) u94 94) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z269 u38 38),(R Z4052 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1167,(R Z4881 u124 124),Z1167,Z1167⟩,⟨Z2319,(R Z5730 u124 124),Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z6752,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4246 u84 84) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R Z5007 u76 76),Z1355,Z1355⟩,⟨(R u49 Z2542 49),Z5956,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z6980 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z692 u30 30),Z4550,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),Z6202,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,Z7291,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R (R (R Z7703 u30 30) u94 94) u118 118),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),(R (R Z4780 u84 84) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,Z5539,Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R Z6534 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z295,(R (R Z4106 u76 76) u112 112),Z295,Z295⟩,⟨Z1242,(R (R Z4904 u76 76) u84 84),Z1242,Z1242⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5790 u38 38) u107 107),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z6818 u30 30) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4354 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,(R (R Z5044 u76 76) u107 107),Z1390,Z1390⟩,⟨(R u49 Z2596 49),(R Z5992 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z7104,Z3464,Z3464⟩⟩,⟨⟨(R Z722 u94 94),(R Z4628 u107 107),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R (R Z7349 u30 30) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z3939 u38 38),(R Z7767 u98 98),Z141⟩,⟨(R Z993 u24 24),(R Z4820 u107 107),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2083,(R Z5581 u112 112),Z2083,Z2083⟩,⟨(R u63 Z3138 63),Z6580,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1285,(R (R Z4929 u76 76) u84 84),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z6855,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R Z5068 u84 84),Z1407,Z1407⟩,⟨Z2645,Z6056,Z2645,Z2645⟩,⟨Z3517,Z7184,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z746 79),(R Z4704 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5266 u84 84) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u88 Z2903 88),(R Z6344 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3737,(R (R (R Z7434 u30 30) u94 94) u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R (R Z7640 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R (R Z4742 u38 38) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,(R Z5304 u84 84),Z1901,Z1901⟩,⟨Z2961,(R Z6456 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z207 1),(R Z4028 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1141,(R Z4855 u112 112),Z1141,Z1141⟩,⟨Z2204,(R (R Z5694 u107 107) u112 112),Z2204,Z2204⟩,⟨(R Z3200 u30 30),(R Z6712 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4211 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,(R (R Z4987 u76 76) u112 112),Z1328,Z1328⟩,⟨(R u113 Z2527 113),(R Z5870 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z6929,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R Z4508 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1471 u30 30),(R Z5157 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2717 49),Z6172,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R (R Z7240 u30 30) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7677,(R u1 Z44 1)⟩,⟨Z888,Z4763,Z888,Z888⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5495 u107 107) u112 112),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u106 Z3010 106),(R (R Z6511 u30 30) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4068 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4891 u107 107),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2339,(R (R Z5741 u107 107) u124 124),Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z6761,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨Z1366,(R Z5011 u76 76),Z1366,Z1366⟩,⟨(R u49 Z2546 49),Z5968,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R (R Z6990 u30 30) u94 94) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4600 u38 38) u107 107),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5190 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6222,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3644,Z7304,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R (R Z7727 u30 30) u94 94),(R u1 Z102 1)⟩,⟨Z972,Z4799,Z972,Z972⟩,⟨(R Z2025 u104 104),(R (R Z5555 u38 38) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3086,(R Z6539 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4116 u76 76) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R (R Z4912 u38 38) u76 76),Z1254,Z1254⟩,⟨(R u106 Z2380 106),(R (R Z5794 u38 38) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3263 127),(R Z6827 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4368,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,(R (R Z5049 u76 76) u124 124),Z1395,Z1395⟩,⟨(R u49 Z2608 49),Z6000,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3489,(R (R (R Z7118 u30 30) u94 94) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),Z4640,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R Z7358 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z153,Z3978,Z7812,Z153⟩,⟨Z1037,(R Z4824 u124 124),Z1037,Z1037⟩,⟨Z2102,(R Z5586 u124 124),Z2102,Z2102⟩,⟨(R u127 Z3152 127),Z6598,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z354,Z4158,Z354,Z354⟩,⟨Z1290,(R (R Z4934 u76 76) u84 84),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5816 u38 38) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z6881 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z577,Z4450,Z577,Z577⟩,⟨Z1411,(R Z5072 u84 84),Z1411,Z1411⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z750 79),(R Z4712 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),(R (R Z5280 u38 38) u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2917 49),(R (R Z6407 u30 30) u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3745,(R (R (R Z7442 u30 30) u94 94) u118 118),Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29386 ok29386)
