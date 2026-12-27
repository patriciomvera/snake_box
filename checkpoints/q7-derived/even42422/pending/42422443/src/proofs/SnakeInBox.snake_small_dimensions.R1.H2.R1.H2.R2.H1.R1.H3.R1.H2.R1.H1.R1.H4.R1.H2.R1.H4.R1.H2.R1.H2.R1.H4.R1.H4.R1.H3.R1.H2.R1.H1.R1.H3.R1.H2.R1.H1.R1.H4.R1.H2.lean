import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 7674737348549831868472) (lf 57349)) (node (lf 10773348921001831055364) (lf 1135039060579942512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 9298276025712291807322) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835899561) (lf 8117450174931155845132) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3408225) (lf 8117513262709334491216) (lf 9597722763)) (node (lf 1417261) (lf 6715389545532692463640) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1044925280483532836) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255348851) (lf 9002920916466635718676) (lf 8255348851) (lf 8255348851))) (node (node (lf 1243008891927830532) (lf 100066497314832) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 837769598262853778) (lf 119858042454056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 1004410481660166204) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1044925280752042020) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 1008913530458210348) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1423205656064000028) (lf 8855446057362144362542) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 936852081955274800) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3506491) (lf 1098979471933669432) (lf 1204363)) (node (lf 127005338443943) (lf 11274616848) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480589) (lf 891789698409218060) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 945832894810177548) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124849165) (lf 1008889885857742872) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 990883183862710310) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1675407239156768882) (lf 8560036937906308562980) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12282175639) (lf 13087473688) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 102266124582956) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 7674674288259443916838) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939724) (lf 12214362166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17181409464) (lf 136351925076026) (lf 17181409464) (lf 17181409464)) (node (lf 7047258149) (lf 6789140486433576091660) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 936859778536783920) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1613957) (lf 3342663) (lf 8117477227315245695044) (lf 1613957)) (node (lf 31339370061861) (lf 11677319184) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 747678908379611156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 846758097833033748) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 26941189316623) (lf 10469572636) (lf 26941189316623) (lf 26941189316623)) (node (lf 2007261) (lf 122606955888682) (lf 2007261) (lf 2007261)) (node (lf 8121147447) (lf 8117369123332002562084) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 981874339434151964) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 927836086473392172) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 1098987168514957382) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 93465736511530) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826977) (lf 16913031292) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7674611223571009454092) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 7231952437086679138354) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 936857581392625734) (lf 11208417415)) (node (lf 1400875) (lf 1008919572671741968) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 122605479493652) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 7231970434992514236436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 9298140883638609985564) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 134148203995184) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 7674728330355460833316) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 9298239971626505338924) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 1044949469739343952) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 1098971775352274986) (lf 2056431) (lf 2056431))) (node (node (lf 1319069) (lf 1008919579315667022) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 1080981565829988424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273269289) (lf 9002812825677532119052) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227943) (lf 8560226096787239862322) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 7748569360841078079544) (lf 155655)) (node (lf 774711505958748292) (lf 10200743952) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053955576127045770) (lf 666609717040283660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080992019110461608) (lf 7674737324360576057356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3514795) (lf 8560280156475442823248) (lf 11476787339)) (node (lf 59926672416811) (lf 95667712540696) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429430990) (lf 1004400584578973734) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577896691) (lf 936830093601931284) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 113260637044752) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929061901273685835922) (lf 138549740404776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1044938474623066172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 801731996492890150) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 1116987276527599660) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021037) (lf 117659958689846) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892515) (lf 134148204101727) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 891820483057057840) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3350935) (lf 7748569363040101335100) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1134999473395925008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628113) (lf 936825693676232716) (lf 7315628113) (lf 7315628113)) (node (lf 68727060930605) (lf 1044912086612508684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 3408241) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915460059301) (lf 6420223628153316507676) (lf 103915460059301) (lf 103915460059301)) (node (lf 16309248211) (lf 122606687453222) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028083) (lf 6936741473815424745508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 783715955829489692) (lf 12282159239) (lf 12282159239)) (node (lf 1107986675685277862) (lf 119858310889516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839492374438441861148) (lf 122608700719172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 7674728331454972461094) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 1597512) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 15033172040) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 990906273405468720) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8117504248913009967172) (lf 11074183301)) (node (lf 10920940896786848227366) (lf 589840) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 131405666967751) (lf 1004410478975811604) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 81371108605972) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854093) (lf 3473785) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943849737030778894) (lf 123155772080156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2007189) (lf 107758515421232) (lf 2007189) (lf 2007189)) (node (lf 16712130743) (lf 7674674287159932289060) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 878296496611885096) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 7896134299634698403884) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 945866978798223434) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 8560090984400371990570) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 927843788759089210) (lf 1237135) (lf 1237135)) (node (lf 56630687899719) (lf 131956428636256) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257863) (lf 846753699786522636) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 7453367409167124955186) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11342651525) (lf 3359063) (lf 1044943972449714246) (lf 11342651525)) (node (lf 102816082665643) (lf 1135024762163740688) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434569) (lf 1004406082002976804) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991998988336) (lf 8117414150532183326740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 94569274638376) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761433) (lf 1004423675128807474) (lf 1761433) (lf 1761433)) (node (lf 136905775456441) (lf 7674737337554715590692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 13087637548) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 11677532206) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 1099000918584492112) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 990889780730806320) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1135030259721961544) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 7748461250260765179916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 8560280139982768406578) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 9002947957855609290808) (lf 1138821)) (node (lf 1026915284114751620) (lf 1116976278524854288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241787979) (lf 747674510333100044) (lf 6241787979) (lf 6241787979)) (node (lf 1925227) (lf 8117477196528920117260) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3309923) (lf 9003056057440805912656) (lf 13624500363)) (node (lf 59927477723179) (lf 113259898847256) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429430990) (lf 891803992060379174) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880275) (lf 9003001981259928535060) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 123156241842192) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 990883183661023270) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 11677319203) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 136351656640566) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 6936642381429482881036) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1044942872669356080) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 9002947960054632546364) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 837764092583575568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 990868890211549196) (lf 6241689613) (lf 6241689613)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 846771849111306380) (lf 8043555121041219354652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810643) (lf 882798991828877354) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 828752495148138532) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759301653) (lf 10469531676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1004417079401119814) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 936839989206581286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 14631329882) (lf 221199) (lf 221199)) (node (lf 680003) (lf 119860592590926) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 747674507178983436) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 1044950569250865200) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 8560280149878373056580) (lf 4764917767)) (node (lf 12416524455) (lf 15033171984) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 1004413777510744084) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 8560090972305744085012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 130853629149350) (lf 981870486714122268) (lf 130853629149350) (lf 130853629149350)) (node (lf 1098999269451923604) (lf 122609103093808) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781943) (lf 9002839860469435924516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515673) (lf 13087604776) (lf 1515673) (lf 1515673)) (node (lf 33539064487979) (lf 8855401020266358947884) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 846770195682263082) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 1135009371618508858) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 138554572243056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 936825693676109836) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 8560172053591711318066) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92369178378372) (lf 3359067) (lf 8560226109981379395658) (lf 92369178378372)) (node (lf 129205167038635) (lf 1135030259721961488) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434513) (lf 1004411579561197604) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 7674728321559367811092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 92369915805712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914660876304) (lf 8855211866882985787432) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1843353) (lf 1004411580903374904) (lf 1843353) (lf 1843353)) (node (lf 16712114361) (lf 909817291930681380) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 94568939323436) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486385306) (lf 131953073193006) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876647) (lf 115455969452114) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 846777889042399280) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351843) (lf 1008926174237950042) (lf 1351843) (lf 1351843)) (node (lf 1477237857751474246) (lf 9298167932724164952142) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 108807751488355205487820840) (lf 9002839847275296391180) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 1098976173398786098) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 990893080339775544) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 10469212176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 122604942131212) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 8117504218126684389388) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3260777) (lf 1044956067077619804) (lf 24740957921293)) (node (lf 59926672416805) (lf 131951596797976) (lf 59926672416805) (lf 59926672416805)) (node (lf 12470512453668972421186) (lf 936839988334166054) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 747687701318516772) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 774708756306296856) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 8264925065921484406828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1004417079266902084) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 7231925408891845099558) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 107214061240366) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 117660227125306) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 666609717912698892) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 990900775847247920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 1044938474891575356) (lf 4630814725)) (node (lf 57727112241189) (lf 1008900880973791248) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802430476) (lf 76973062479884) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584210991) (lf 9002758786880050085908) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3228021) (lf 5301739535) (lf 5301739535)) (node (lf 103365704188044) (lf 95667980976156) (lf 103365704188044) (lf 103365704188044)) (node (lf 14832787653) (lf 909820589593149482) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 990882084149395492) (lf 2023543) (lf 2023543))) (node (node (lf 1261038684137005078) (lf 89620667236380) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 66524279021593) (lf 9150404810258172526636) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218653) (lf 1004423676470984774) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 846770192460939306) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 138552290541646) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 747674511205515276) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 1098999263142838320) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3490127) (lf 9003056050843736145988) (lf 1368199)) (node (lf 128105521160357) (lf 113254932742160) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125265038) (lf 990873288258060308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 7674674278363839266836) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365801) (lf 8043744272225569259548) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 122610311200816) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 8117414159328276348964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 981891932425502760) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 8855446056262632734764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095471648) (lf 945870277333106768) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 8560226092389193351210) (lf 2105591) (lf 2105591))) (node (node (lf 2214797329) (lf 119859854393416) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 963883575726948424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 76973062094860) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885787659) (lf 3293533) (lf 990902975944425546) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 6346436649659320827928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7584096337) (lf 945846088077295652) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 8560181044298291658772) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182728842672787832836) (lf 286736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11289920815357025861650) (lf 8855220874082240544808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 101162318291000) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 936838889694953508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 963864889196724268) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 1008901980485648430) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 1044957723861254236) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 990893079265738800) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 1080987066810892384) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 8855446079352376918102) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 846753703007846412) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440943) (lf 7305793459875714990136) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 8560181064089500958776) (lf 155653)) (node (lf 10773348923200854310916) (lf 702645106632753168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 9298240000213807661152) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 8560172032700990390284) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3440993) (lf 8560235120479169036368) (lf 10403029131)) (node (lf 26941055131685) (lf 774702703623634968) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 90167202013220) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 7748569341049868779540) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 102265520603152) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089973376620322978) (lf 123156577386536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 1004411581171810364) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 9003056033251550101540) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 1080958479508570156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 102266795671606) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 127550597431391) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 990895278289027120) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3522875) (lf 7674728343549600366652) (lf 1335435)) (node (lf 100616656707719) (lf 92363808899088) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241787973) (lf 1004411577950584844) (lf 6241787973) (lf 6241787973)) (node (lf 1126030764498567338) (lf 9002956940865608237068) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723173) (lf 8265069170114444247064) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 1004423674323501094) (lf 14698602707) (lf 14698602707)) (node (lf 1675405039932162148) (lf 747687705345048612) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 11543314476) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 1044942872669577284) (lf 6510321693) (lf 6510321693)) (node (lf 68727732019293) (lf 8560118003799113007142) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750106329248) (lf 138550948364346) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852630117) (lf 6936714439023520940044) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 990902974870536240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 8560199085085080240196) (lf 10000375941)) (node (lf 57727649128485) (lf 1080959575597105168) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858300615) (lf 1004393986301149204) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 936830091722620948) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3375481) (lf 13892706439) (lf 13892706439)) (node (lf 91276186993368266130636814) (lf 113260167282716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810581) (lf 1098971775352168490) (lf 1810581) (lf 1810581)) (node (lf 7986667575) (lf 801730900873592868) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1008895937198424092) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 1008900880974020652) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 1098971775351783466) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269911) (lf 837769597188259894) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 131956025983066) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 765688909715030028) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 9002839868166017318962) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 9002947965552190685254) (lf 13355901063)) (node (lf 32438747504683) (lf 981902372551442448) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 1004393987374891044) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 7305757411287486660628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688721) (lf 8855446047466539712540) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 1004410480989077554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 8560172045895129923620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 11543085091) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 9298276000423524368428) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890896033) (lf 114356457824336) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056415) (lf 828760191729549360) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 1080977171206242382) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575395639430) (lf 1008926169741606984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 6936804511016068513804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260711) (lf 9002947954557074407474) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 8117504242315940200504) (lf 155659)) (node (lf 1026915284316102818) (lf 819738698689216528) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053962173196812426) (lf 1004384090159480844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117020816129425576) (lf 8560181039900245147660) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3539297) (lf 990906274479308880) (lf 13624270987)) (node (lf 33538124898341) (lf 100065759117336) (lf 33538124898341) (lf 33538124898341)) (node (lf 15034097870) (lf 1004403883113906214) (lf 15034097870) (lf 15034097870)) (node (lf 16846332147) (lf 9002947938064399990804) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537345173) (lf 117660831105040) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 1008898681950765096) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 122608163848252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 828753594659766310) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1116999921515298860) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 119858981978166) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 134155384815724) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 909834881834975280) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8117504244514963456060) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 783720896249823248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241787917) (lf 936825694683004940) (lf 6241787917) (lf 6241787917)) (node (lf 7584194605) (lf 9003056020057410568204) (lf 7584194605) (lf 7584194605))) (node (node (lf 94568470126730) (lf 3441009) (lf 94568470126730) (lf 94568470126730)) (node (lf 95119232770189) (lf 92369446043676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1098969576328912934) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 7674611236765148987428) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277846) (lf 123156845821996) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305051) (lf 1098986069003329604) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 8560172046994641551398) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 13826023502) (lf 270351) (lf 270351)) (node (lf 565315) (lf 16107044936) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 7748371178268217606156) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 1044949469739221040) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 8560226106682844512324) (lf 13221798021)) (node (lf 101716168335525) (lf 13825064976) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858267791) (lf 891794096455729172) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1098959680723877908) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 3506553) (lf 44533509398541) (lf 44533509398541)) (node (lf 96218744414351) (lf 131951865233436) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832672917) (lf 122608700391472) (lf 14832672917) (lf 14832672917)) (node (lf 16577880279) (lf 8117396144929766834212) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416458905) (lf 11274616867) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 8265069181109560524844) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 990902975072010314) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 9002812842170206535722) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 963872585778118714) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 136354475212896) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 882782497342357516) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 7674728338052042227762) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92369178378372) (lf 3424599) (lf 9003056051943247773766) (lf 92369178378372)) (node (lf 96218878664843) (lf 1008926169741606928) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523123217) (lf 882795693293994020) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991730552880) (lf 8560136008302017871892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 62125695639569) (lf 6715389554328785485864) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711950551) (lf 122607492759602) (lf 16711950551) (lf 16711950551)) (node (lf 141303956283625) (lf 8560181053094384680996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 14698111123) (lf 14698111123)) (node (lf 846779546229620890) (lf 113261375242286) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 1153058960071049438) (lf 1044932977064558640) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 8043744299713359953998) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 8117396131735627300876) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 9003001997752602951730) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8117513249515194957880) (lf 1204357)) (node (lf 1368103) (lf 1134990677302771728) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 1004393985764278284) (lf 7315529803) (lf 7315529803)) (node (lf 7315742795) (lf 8560199054298754662412) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3342691) (lf 1098992666073202768) (lf 1155085)) (node (lf 59926403964941) (lf 117657945423896) (lf 59926403964941) (lf 59926403964941)) (node (lf 16107962577) (lf 1004411579695415334) (lf 16107962577) (lf 16107962577)) (node (lf 16577880243) (lf 1044916484659019796) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 131952334995472) (lf 1677910035) (lf 1677910035)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 909834883244310596) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1044926379994775590) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 11678277678) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 138550679928886) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990819) (lf 7674512144379207122956) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 107759387836464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 8560280145480326545468) (lf 4630618117)) (node (lf 1384489) (lf 94562832187408) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 1004423672578670604) (lf 7315431437) (lf 7315431437)) (node (lf 7584211051) (lf 9002749779680795328532) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 3539313) (lf 1140973579) (lf 1140973579)) (node (lf 103365704237220) (lf 8264916049926136627228) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728709) (lf 1004410480452206634) (lf 1728709) (lf 1728709)) (node (lf 16712114405) (lf 846766893926055972) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188949) (lf 13087506460) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772715033) (lf 819749695013699628) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 945864779774967878) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 1044926380263669798) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 15033720928) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 123159127523406) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 115455969345584) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 990899677409542212) (lf 4765048839)) (node (lf 128105521160359) (lf 16107044880) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 936830092729516052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090458612408334) (lf 3375485) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 130853629149326) (lf 1008892084880998428) (lf 130853629149326) (lf 130853629149326)) (node (lf 1761367) (lf 114355585286192) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7231970443788607258660) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 878304193193394216) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8265123224305089069100) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695248) (lf 111057922941002) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 974943) (lf 7674728333653995716650) (lf 974943) (lf 974943))) (node (node (lf 2214830105) (lf 113260637044808) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 138555109113976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 945832893065068556) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 9002893911361545863218) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11275534470) (lf 3391835) (lf 936859780415881290) (lf 11275534470)) (node (lf 129204227498123) (lf 1135039055815114768) (lf 129204227498123) (lf 129204227498123)) (node (lf 6510223433) (lf 909817291058266148) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731804368) (lf 8560172037099036901396) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 107213658325008) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9150359772062875484200) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 936849883938816056) (lf 2039961) (lf 2039961)) (node (lf 17249018089) (lf 7748569349845961801764) (lf 17249018089) (lf 17249018089))) (node (node (lf 1286173) (lf 107213927022636) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 136351119769646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 122609640243282) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 882806686598234160) (lf 8658067553) (lf 8658067553))) (node (node (lf 1368227) (lf 1080983770423492698) (lf 1368227) (lf 1368227)) (node (lf 1477237857751474244) (lf 8265123247394833252438) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 108807456308923179341512744) (lf 7674692288364302270476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 8117414170323392626744) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 9003002001051137835064) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 85766739034128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033730061) (lf 1004406080392364044) (lf 5033730061) (lf 5033730061)) (node (lf 16040943787) (lf 8560226075896518934540) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946296333) (lf 3309929) (lf 9003056064037875679324) (lf 1946296333)) (node (lf 33538393350157) (lf 136349643374616) (lf 33538393350157) (lf 33538393350157)) (node (lf 12470404365078690807826) (lf 1004417077253636134) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 878296495538143256) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 8855220876281263800364) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 945863680263340100) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 8560090982201348735014) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 963877534318641198) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685090977) (lf 119859250413626) (lf 12685090977) (lf 12685090977)) (node (lf 7315726437) (lf 9002677717688710758412) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1044943972181000240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3227975) (lf 7674737355146901635140) (lf 1155205)) (node (lf 31339370061863) (lf 1080958476085461008) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 122604942622732) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 6936741465019331723284) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 3277173) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 8855220867485170778140) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 936842187357421610) (lf 14161584277) (lf 14161584277)) (node (lf 8121147507) (lf 1044925280483147812) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893333) (lf 927831143905607708) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445192728) (lf 9297978762848117375020) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353181) (lf 1044943972181205062) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 936842186350526506) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 16643981347) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 1099005867796758692) (lf 765688905688498188) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326235) (lf 127550597431344) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3539279) (lf 1098986069003436100) (lf 1630343)) (node (lf 15637749925) (lf 123151745351696) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 8117396136133673811988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (node (lf 26941189365777) (lf 8265105201110486532124) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650899) (lf 7248535600) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 8560136017098110894116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 1008913530189774888) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9150593961442522431532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 1004418179583852624) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 936842188229836842) (lf 2105583) (lf 2105583))) (node (node (lf 6509830169) (lf 123156241842248) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 1008919572671742024) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1098955282677366796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 8117477217419641045042) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033271307) (lf 3342685) (lf 1044946171472969802) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 92369177608216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223377) (lf 1004418176631062564) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731804368) (lf 9002902902068126203924) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243008891927830546) (lf 1335312) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 102816619585683) (lf 100066832859176) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 122607895412792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 9002947946860493013028) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 963877534184423468) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 1080959575597318190) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 120953527591004) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 1044936275599491120) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773096719422698307588) (lf 1080987068958376032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7181393995) (lf 8855446081551400173658) (lf 7181393995) (lf 7181393995)) (node (lf 136904835915945) (lf 9002857861673805905932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 7674728341350577111096) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 9002902921859335503928) (lf 286725)) (node (lf 95119098552453) (lf 756688302966505488) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053962173398212802) (lf 9298276029010826690656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465828) (lf 882782500026875916) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476770955) (lf 3473761) (lf 945870278205522000) (lf 11476770955)) (node (lf 33538393350187) (lf 7600833261072361553944) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 122606553235492) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 8117504222524730900500) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 10939334672) (lf 10268876947) (lf 10268876947)) (node (lf 1089971177395601554) (lf 131952670539816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 936852082962071612) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 1098968476817391652) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 1080958476085649452) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 12214403126) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 127558314983528) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 103361341259824) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3277117) (lf 8560172059089269456956) (lf 1597579)) (node (lf 100617059360903) (lf 1008898681950502928) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529797) (lf 909804096918732812) (lf 7315529797) (lf 7315529797)) (node (lf 68727060930661) (lf 8560280119092047478796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403915789) (lf 8265123213309972791320) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 1044926379995160614) (lf 16309215443) (lf 16309215443)) (node (lf 1675407238955417700) (lf 765702099828031524) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 113261241024556) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 1044957722250641476) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 828753598149492774) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615890572) (lf 12483584058) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17181409440) (lf 13825065032) (lf 17181409440) (lf 17181409440)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 111057922768944) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 909834884116725828) (lf 11074117765)) (node (lf 57728185999397) (lf 12214255632) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967755) (lf 122605479002132) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 990873288056373268) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 3424633) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 117658213859356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2007237) (lf 122607894986800) (lf 2007237) (lf 2007237)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393365) (lf 1134996726765027356) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 1080958476085690412) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 936859779543466058) (lf 778327) (lf 778327)) (node (lf 1153060609204125884) (lf 7231925411090868355114) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269903) (lf 963877534855512118) (lf 1269903) (lf 1269903)) (node (lf 56630151028807) (lf 136354072559706) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040927463) (lf 801717702841729036) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 9002857882564526833714) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 8560280150977884684358) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1008923970718318608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 122606552743972) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 7453331363877431509012) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 9150593952646429409308) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843415) (lf 1004411580500721714) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 882795694166409252) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550643867) (lf 11544059948) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 100067235512366) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821457) (lf 122609506025552) (lf 17248821457) (lf 17248821457)) (node (lf 2023663) (lf 882803388063301680) (lf 2023663) (lf 2023663))) (node (node (lf 1319065) (lf 1080977173353726030) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 1135026961187029064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 7231952416195958210572) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309863) (lf 8117513246216660074546) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 83567715745808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634058124478159274122) (lf 738667311078342668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465768) (lf 891789699281633292) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3162467) (lf 9003002014245277368400) (lf 11476885643)) (node (lf 24741897609229) (lf 102264782405656) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839694) (lf 882796792805621798) (lf 16107839694) (lf 16107839694)) (node (lf 16443662547) (lf 8560280123490093989908) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876933) (lf 119857706909712) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 1080956277062434856) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 1098981670956818492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 882796790993518630) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1135001675037114412) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 123157516910646) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 666609713886167052) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 936856480001851440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8560226102284798001212) (lf 1089541)) (node (lf 8486285992611741450374) (lf 11543085072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529741) (lf 945832893937762316) (lf 7315529741) (lf 7315529741)) (node (lf 8389500973) (lf 1098955282677858316) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907278172292) (lf 3457393) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460059277) (lf 94568469331996) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092909203) (lf 1099000915765919782) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 8560054952304818077732) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 10469269532) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685179542) (lf 131952938975276) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218715) (lf 1004413780866187334) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 8560199068592405823526) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 14362894422) (lf 778273) (lf 778273)) (node (lf 581699) (lf 16643981384) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 114356457701424) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3342667) (lf 936856481880997956) (lf 1105927)) (node (lf 11342766245) (lf 14362001424) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967695) (lf 1004411578487455764) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 7231925398996240449556) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 3539321) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971431) (lf 136349911810076) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482261) (lf 108858027065392) (lf 16443482261) (lf 16443482261)) (node (lf 16577880247) (lf 8560118002699601379364) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319065) (lf 11275624488) (lf 1319065) (lf 1319065)) (node (lf 1116994424628641944) (lf 8855364991469339918380) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 828755797172748330) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 1008908582051905594) (lf 1826959) (lf 1826959)) (node (lf 56630151012359) (lf 138553498501216) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040911047) (lf 891789696731316236) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 7748515314347014651954) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10201645188) (lf 3473751) (lf 1098987168515063878) (lf 10201645188)) (node (lf 129204361732267) (lf 1135026961187029008) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192783) (lf 1004410480049553444) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 846758101054357524) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 89620398407696) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 774711499716657192) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101255833) (lf 882806688410271800) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 891802893421166628) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 878301994438541356) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450858) (lf 117659421818926) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876645) (lf 1004423677276291154) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 97863783039024) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 8265105228598277226574) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 8560117989505461846028) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195179) (lf 1044932977333436466) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 945857084065988664) (lf 1335429)) (node (lf 30239724216359) (lf 774704900767711248) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432397) (lf 1004396184787566604) (lf 5436432397) (lf 5436432397)) (node (lf 7315742763) (lf 909804097791148044) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3178857) (lf 8560280157574954451026) (lf 15944059559947)) (node (lf 33538393350181) (lf 119856968712216) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 909818390569893926) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 9003056024455457079316) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910023) (lf 136350381572112) (lf 1677910023) (lf 1677910023)) (node (lf 65424633258023) (lf 783720897994670124) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321755) (lf 1004413780731969604) (lf 6510321755) (lf 6510321755)) (node (lf 16846315707) (lf 91266713255974) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 11677491246) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 12482838586) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 7748299120674179547148) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 1098986069003108400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 990895279363031100) (lf 2483200005)) (node (lf 26940786663461) (lf 927836086473162768) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628045) (lf 1044912086343999500) (lf 7315628045) (lf 7315628045)) (node (lf 7584211047) (lf 747678905225494548) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 3178869) (lf 1140973575) (lf 1140973575)) (node (lf 95119165653132) (lf 8855211860285916020764) (lf 95119165653132) (lf 95119165653132)) (node (lf 2007251) (lf 891806191083634730) (lf 2007251) (lf 2007251)) (node (lf 16980549861) (lf 891802890870849572) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261025489527685140) (lf 819744752848519196) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 66524279136297) (lf 7600878308063751618604) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 1004418178912763974) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792886373586534460) (lf 9003056034351061729318) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 15033983072) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 131955220676686) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 7674593209172499939340) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 1044956066809086000) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1171591) (lf 3440975) (lf 9003002007648207601732) (lf 1171591)) (node (lf 15637749927) (lf 16643981328) (lf 15637749927) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 1004417076045676564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 7231952420594004721684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090458612408332) (lf 3391869) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 130853629116558) (lf 1134992876326420508) (lf 130853629116558) (lf 130853629116558)) (node (lf 12618104422856248672278) (lf 122609505796144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 7453331372673524531236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 927848736896958504) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 8855419034664868462636) (lf 67623924949035) (lf 67623924949035)) (node (lf 12986944728738600452128) (lf 122609103372362) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457138689183988937637950) (lf 8560172049193664806954) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 113262784528456) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 990868890009862156) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 7674737345251296985138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11275534468) (lf 3178845) (lf 8560235117180634153034) (lf 11275534468)) (node (lf 102816082649227) (lf 85772107743256) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965257) (lf 936838888822538276) (lf 7583965257) (lf 7583965257)) (node (lf 140753663541480) (lf 9002893894868871446548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496403) (lf 94568939094032) (lf 15944596496403) (lf 15944596496403)) (node (lf 63225878470707) (lf 95668786282536) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354475983000) (lf 1004417078461595704) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956185273) (lf 8117504231320823922724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 927836092177694764) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1098993765584724050) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 891813885987192880) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 8117414146134136815628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 846777892263657528) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1044936275868319800) (lf 1335431)) (node (lf 100617059377319) (lf 1008892084880637968) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628107) (lf 882782499154460684) (lf 7315628107) (lf 7315628107)) (node (lf 16846250187) (lf 936825695555420172) (lf 16846250187) (lf 16846250187))) (node (node (lf 3020038157) (lf 3342697) (lf 1098999263142969436) (lf 3020038157)) (node (lf 59927477755949) (lf 138548666662936) (lf 59927477755949) (lf 59927477755949)) (node (lf 12470512451469747699730) (lf 945847187588923430) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 10939990040) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 9150368781461153497132) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 1004418178778546244) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 9002812839971183280166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 12214255651) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248526521) (lf 123157785346106) (lf 17248526521) (lf 17248526521)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 108858899480624) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1220741) (lf 3260743) (lf 9002902928456405270596) (lf 1220741)) (node (lf 57727649128487) (lf 1116987273641295888) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523139655) (lf 1098955282677751820) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 9002776801278559600660) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3309941) (lf 11745222795) (lf 11745222795)) (node (lf 26941189349415) (lf 100066027552796) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443400341) (lf 1004423674591936554) (lf 16443400341) (lf 16443400341)) (node (lf 8121147495) (lf 90167201628196) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 963859940924637212) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262908968) (lf 8855274919476792344620) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1135030266232520860) (lf 108858899685446) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 990885382684278826) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 16643981379) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 131955757547606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1099005860212703280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 8117504250012521594950) (lf 11208351879)) (node (lf 15637881001) (lf 131948912115728) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1044916484390510612) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 828743702544842772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422773267) (lf 3506557) (lf 3422773267) (lf 3422773267)) (node (lf 62125695688749) (lf 8855401011470265925660) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 14966161456) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 846766897147379748) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107389979) (lf 1080971124227833896) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 9298167914032467279916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305041) (lf 990906273606893648) (lf 15101305041) (lf 15101305041)) (node (lf 2105567) (lf 1044928579286925354) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 981902372551442504) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500755017) (lf 7674647252368028483596) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 9002920932959310135346) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033385995) (lf 3318163) (lf 9003056054142271029322) (lf 5033385995)) (node (lf 8633913990596238000266) (lf 6420241640352802766872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965201) (lf 990882084351082532) (lf 7583965201) (lf 7583965201)) (node (lf 140753663492304) (lf 7674755343157132083220) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1243006692703223812) (lf 548880) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 133603213631667) (lf 102265856147496) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1098979471933562936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 8560280132286187012132) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 981879287706239020) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 8265069182209072152622) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 122610311331932) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 101162317971504) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348923201055662114) (lf 1135030262339436640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6107521035) (lf 9150593986731289870426) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803301) (lf 7453367388276404027404) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 8560172056890246201400) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 9002920936257845018680) (lf 90119)) (node (lf 125905692598437) (lf 774702701744422928) (lf 125905692598437) (lf 125905692598437)) (node (lf 981897982089117834) (lf 122610311200831) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150666052579048063144) (lf 9002893890470824935436) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3490145) (lf 9002956978249003581520) (lf 13624254603)) (node (lf 26941055131661) (lf 9150359763266782461976) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 1098968476817285156) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 8560226080294565445652) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 13086818320) (lf 10537312403) (lf 10537312403)) (node (lf 1089973376418857106) (lf 136350717116456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 1004423675799896124) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266875) (lf 765703199339659302) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 1080971124496269356) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 113261912113206) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1099005860212703327) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 1098981670956531760) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3326269) (lf 8560199080687033729084) (lf 1335443)) (node (lf 127005875364007) (lf 1080956277062172688) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383245) (lf 1004413776973873164) (lf 5436383245) (lf 5436383245)) (node (lf 8389533805) (lf 990868891083964428) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771370446980) (lf 3375473) (lf 85771370446980) (lf 85771370446980)) (node (lf 59927477723149) (lf 9150666008041444212760) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 91266713640998) (lf 14430134419) (lf 14430134419)) (node (lf 1675407239156768868) (lf 6789167521225479897124) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14429642899) (lf 774708756574732316) (lf 14429642899) (lf 14429642899)) (node (lf 828762948696850582) (lf 117659287601196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389369885) (lf 107759388057668) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 9002839861568947552294) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 13087752250) (lf 270363) (lf 270363)) (node (lf 17181376672) (lf 14362001480) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 7305649320498383061004) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 945870276460675120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 7748569367438147846212) (lf 13221601413)) (node (lf 57728186064937) (lf 12482723856) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300559) (lf 882786897200971796) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1044916484390125588) (lf 16040943823) (lf 16040943823))) (node (node (lf 927837190347636870) (lf 3449251) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 119857237147676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1613973) (lf 103360468844592) (lf 1613973) (lf 1613973)) (node (lf 16712130775) (lf 7453313358275015016484) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253525) (lf 774711505823563816) (lf 1253525) (lf 1253525)) (node (lf 12416524441) (lf 1116987273641525292) (lf 12416524441) (lf 12416524441)) (node (lf 778319) (lf 1004417079669555274) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 8117369126630537445418) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 1080963977066709046) (lf 1826971) (lf 1826971)) (node (lf 43435608825863) (lf 138553095848026) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577798375) (lf 828739301008605196) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342651527) (lf 3342675) (lf 9003002008747719229510) (lf 11342651527)) (node (lf 90068884532266470469812234) (lf 1080981565829988368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 1004403882979688484) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225344864161882050265136) (lf 7674692292762348781588) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 9298239962830412316700) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040023) (lf 936846585403932722) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 9002893903664964468772) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698127515) (lf 11543273516) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 102266258800686) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101206689) (lf 1098992666073096272) (lf 15101206689) (lf 15101206689)) (node (lf 2023647) (lf 936846584397054000) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 1135020366734786638) (lf 1843361) (lf 1843361)) (node (lf 44535120453701) (lf 1080987063388209224) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 7674674273965792755724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 9002956961756329164850) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 936849884811231288) (lf 1106053)) (node (lf 1026913085091496068) (lf 1008889885857349648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436432453) (lf 1004392886252634124) (lf 5436432453) (lf 5436432453)) (node (lf 1117024664621449384) (lf 7674755338759085572108) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624369291) (lf 3260771) (lf 1044949470007853136) (lf 13624369291)) (node (lf 59926403964965) (lf 10201137176) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429430990) (lf 1004410480183771174) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662515) (lf 990873289130475540) (lf 16443662515) (lf 16443662515))) (node (node (lf 702645114753925252) (lf 119859854393360) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796951) (lf 9298239969427482083368) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 891820484734795844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 936839987327270950) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 1135014320024813612) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 131953610063926) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 6789068428839538032652) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 990899676335603760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 936852083834486844) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 819749693805658128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628101) (lf 1004418175020449804) (lf 7315628101) (lf 7315628101)) (node (lf 110016824881924623630630956) (lf 6936714443421567451156) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 94568470126724) (lf 3482023) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 774704902646890524) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929206034056095482002) (lf 122606955397162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 765702103854563364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 10940022812) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 136350985551916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 936857580520210502) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 8560226090190170095654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 14631067738) (lf 221207) (lf 221207)) (node (lf 614467) (lf 16912449608) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 738667311950757900) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 1098992666072973360) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 9002947964452679057476) (lf 4764852231)) (node (lf 128104447402149) (lf 14630469648) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717255) (lf 909808494965243924) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 8117369114535909539860) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 96218677297294) (lf 138548935098396) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443285653) (lf 122608834625584) (lf 16443285653) (lf 16443285653)) (node (lf 16577781975) (lf 828752498637864996) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 11274838056) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 9002839863767970807850) (lf 1007727) (lf 1007727))) (node (node (lf 999887088542466190) (lf 1116994973108994106) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 56630687883271) (lf 136355548954736) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 909804095509233676) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8117450195821876772914) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11275387012) (lf 3539287) (lf 8117504252211544850506) (lf 11275387012)) (node (lf 102815948431499) (lf 1080987063388209168) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412305) (lf 891802892548751396) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 7305793440084505690132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 89620666875920) (lf 14161436819) (lf 14161436819)) (node (lf 11216124826914795126824) (lf 8264916056523206393896) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2040033) (lf 891813887665029176) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 8560199067492894195748) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 837764099630121004) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486450842) (lf 123156980039726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 1044950569250971730) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 1098976173398310960) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 1008926169741606947) (lf 417827) (lf 417827)) (node (lf 12101532530700077023300) (lf 9298122896727891165262) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487820872) (lf 828739304498331660) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260715) (lf 9003056040948131495986) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8560280143281303289912) (lf 1597573)) (node (lf 56628540203047) (lf 783712100156669968) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 76970042195980) (lf 6241738821) (lf 6241738821)) (node (lf 7181262891) (lf 7748569336651822268428) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3211625) (lf 1098993765584830546) (lf 15944059559941)) (node (lf 26941055082509) (lf 123155503644696) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618214931) (lf 1004413778718703654) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 1098959680724369428) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 138549404860432) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 7600842279266732589100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 936856481008582724) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 1098969576328527910) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 13087653934) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 113262180548666) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 8559955859918876213260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 936857579513495600) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 9003002003250161090620) (lf 4630683653)) (node (lf 31338833174565) (lf 963864884028997648) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285802479628) (lf 1044957718492545036) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211023) (lf 6936723450620822208532) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3195253) (lf 3154255887) (lf 3154255887)) (node (lf 103365704237196) (lf 9297933718055750565916) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728661) (lf 1004411579963850794) (lf 1728661) (lf 1728661)) (node (lf 1135043461982863588) (lf 936838887815643172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428900450345598996) (lf 837759151358033948) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 7896026213243641315372) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 990900776048754758) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 1098969576329019430) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778263) (lf 16107462768) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 136353267253326) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8560036924712169029644) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 120953527566384) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3457359) (lf 1044942872938086468) (lf 1237127)) (node (lf 12416524453) (lf 16912449552) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 945837291984273428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 7453313349478921994260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 1071952929991475342) (lf 8265069172313467502620) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248573974) (lf 122609640030256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 7674692301558441803812) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 963877533915988008) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949019) (lf 9298140892434703007788) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084341976450695200) (lf 1098989367538212938) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 8560199070791429079082) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 117660831105096) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 8265069188806141919290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1044912086343614476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8117459203021131530290) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3244381) (lf 8560280153176907939914) (lf 1138699)) (node (lf 6862972516324592599178) (lf 9297861658262689251352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416017) (lf 1004417077119418404) (lf 5436416017) (lf 5436416017)) (node (lf 132507124957392) (lf 7674737328758622568468) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15944596496389) (lf 107213926793232) (lf 15944596496389) (lf 15944596496389)) (node (lf 11289920813158002606098) (lf 783718698971414568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1004418177973239864) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8560226089090658467876) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888187405) (lf 927848737165393964) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 927837185985019950) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1044956066809110620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 936849882931986480) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 8560136003903971360780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 9002857885863061717048) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 9003056044246666379320) (lf 1597575)) (node (lf 96218610196615) (lf 783718697226534928) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738765) (lf 1004410478438940684) (lf 6241738765) (lf 6241738765)) (node (lf 16846250155) (lf 9002947933666353479692) (lf 16846250155) (lf 16846250155))) (node (node (lf 3020136461) (lf 3178861) (lf 1099005860212736104) (lf 3020136461)) (node (lf 59926672416781) (lf 927825091357114392) (lf 59926672416781) (lf 59926672416781)) (node (lf 12470512453668770955282) (lf 1004418176765280294) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 7674593222366639472676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 10201096216) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 100067101294636) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 990899676537126980) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 7231952430489609371686) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 12215148598) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12617973920) (lf 131953878499386) (lf 12617973920) (lf 12617973920)) (node (lf 7047258181) (lf 738667307924226060) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 1098987168514752560) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1351813) (lf 3293511) (lf 7674755369545411149892) (lf 1351813)) (node (lf 57728185999399) (lf 1135001672419213328) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 1099000914021089292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 828743699055116308) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3342709) (lf 13892706443) (lf 13892706443)) (node (lf 26941189349391) (lf 102265050841116) (lf 26941189349391) (lf 26941189349391)) (node (lf 1810629) (lf 93465736896554) (lf 1810629) (lf 1810629)) (node (lf 8121147479) (lf 7231925407792333471780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253527) (lf 963877533110681628) (lf 1253527) (lf 1253527)) (node (lf 1405189058262794264) (lf 9150422824656682041388) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1826911) (lf 122608834936902) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 1044928579018031146) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 16912769148) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 138552827412566) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 6936741460621285212172) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 134148204101680) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 1044936279962468516) (lf 963883575726948368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465225) (lf 81371108990996) (lf 5436465225) (lf 5436465225)) (node (lf 70926084186161) (lf 9002839851673342902292) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5570453523) (lf 3539325) (lf 5570453523) (lf 5570453523)) (node (lf 26941189333009) (lf 9298122869240100470812) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 134148203733040) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 7305793448880598712356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 1116999921246863400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124557991190806554) (lf 9150666019036560490540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821469) (lf 1004423677142073424) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 9003056036550084984874) (lf 2056439) (lf 2056439))) (node (node (lf 10805813401) (lf 1008919577168183374) (lf 10805813401) (lf 10805813401)) (node (lf 963883583311200390) (lf 1008923970718318664) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 8560090967907697573900) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 8117504239017405317170) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033517067) (lf 3375457) (lf 1098989367538319434) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 94568200896536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 1004423674189283364) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 8560199058696801173524) (lf 1990771) (lf 1990771))) (node (node (lf 1243008891726479364) (lf 1597456) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 133602945163411) (lf 11274879016) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 882808887433527356) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 990882085223497764) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1008900885470511148) (lf 51131384569869) (lf 51131384569869)) (node (lf 1423205656064114732) (lf 8855419035764380090414) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1876163) (lf 1098999263142862940) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 1098979471933243440) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 9298239996915272777818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 7674728317161321299980) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522863) (lf 882806689282687032) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p29697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11562a7845488a7153c22944598a9e1162117c1f3045d08ae0f9822a846307cc118427d83ea09f2180c1f706010c160fb8304895f0ee4257422983e608a21f1c3b507c5138e2a684e2a16302f4858430983ee0c22181c1f706050c1e0fb830684ff07d413f43e5876a0f921f0c3b507c10f761da83dc87bf0ed41ef4409876e1022205c3b7081514462a585108a1b152c286450b8a96142a287c54b0a1d42a61db90a88ad315242b45199876a46d28c2c1f5230916562ca9198a2db07c48b6515183c245420d2c1f70349474602390c8a39f04dc8e6c8830f67231c3d951cb8c8a0b4a8e4c1cd0ed5471e16780c100d51f263e481b8a38b00dc1de515f81fe457c1de51c381b6467a8e0c5850d6d1fa646387e89027231c40951bf8c8a19d28dec6a3077a20cc45e51bb81b2467a8dcc1e5074946de3d688bca36b01942ea83e4a367030405e802a877b0eac1de40af802e15fc05751b19c8a3e0c0bc8dd4a35f05640c051ad83ae222c0c087c590561f128d5c71106d9156e2a0855aa353172c30551a78c8218fc2cb51a582420c9a8d1c883118b231c46251a180b200f4035519f875600dc07e915f077946763be91150ba6165a8cdc3b70c42165a8ccc587003e08ba8cbc03f232b016403551938c2a01e42bb826511261fce41487f2a323005c00f806aa31f016411745d38ba6173c3b542f783de0bda8c6c29d054e367a8c5c71106dd44563be9114a3131e041d15187876a17241f042c7816e0b1a8c2c621012209f28c1c1e1073d08460f885b7042142868c190a11b7e0a246fc50a1a1420a146e151839b7637241488dd8a1570a6c85551818b3e17d28bfc2d122fb19343248596a2f707b403c8266a2f31e2c1d35155979e2f148aa8bd29c2338448bc8e010832389a8bcce1122f2105c7025179883a384670a8e11085e37f28bbc049021d45d63b88730a2e7107c20d9052a2e307b403f8266a2df07c41579160906721f4419516d8b72012c107516b8b6e1ada8b4c0db006a43c48b3c7ab01f91eb643e87aca2cb011410448638b5607a4431885d114a233c3eb88b50402458e19c86a2a2c30114108515f906a1ebe41487aea173175485c515d8f16079c1d1515b8f021d028acc78b03ce0e928abc63907320b8c05b82c4a2ab1dc438086270a361ccc334915391aa235c4545151871e453e3c083a4a29b18e4314866880c315043bc84850ab10176050806100ba00aa8a5c8070f514526106877b0ed5451e1da854f0a9a0f92374c6e90dea1daa8a2c07f04c9450e135826d0815201e4678806a28307c4024820e9dcf3b9c2d585a720b53b9e77285a31dcd44fe89f904d0b52424a89fc5a30b4a413a89ec0ef095d0c5e1cb8316a27716cc0575139876a017c06283e485ff00ac09282ff065544de0438406a26b059c0b18406a2671534095802b02c2073a3fac8e30fe944c644087bf91ae1efa106c70d0e16165a057c1f1041902ae0558011015d08b60f9822ca25f021c20450b983e642e2896c785068a0e9a892d12b209a449481f512ba256106c20c8e1ca25741cc2198e0ea25306c4068512782b613f2892c421083237fa891c63905c219aa22bc54f018a115a890c0870815447e38984a90a19447688e904d0862387288ec42f086a37fa88dce19211610cc82448879112221a88cc38d0e7d445e384815d06b51c6638c91158c7e1daa889c54b0e361daa888c1e7074d069634c80ef0609068e0d181bb0349443e06c80fea21b168410043d78b86014c1eb510b8c8a19e2884c2a30405441e0cd80aca20b1df439e51038f1e20b2880c57f0af20f8287fc7250d4943f60f48031054a080a87dc365039d228646088a0a1f3064c05250f78e4e1a9287ac6d3025a0caa1dfc02500220efa879c0db01fd43c62d58202a1df075c0dc85570f8e238c43f50ed87621a0c06d849ea1d703fc3d5c7d70dd722943d546e38dc61bac3b550e982321afc873c13921cb1b84871c7b71112232a870c6430cf1437e0df81bd05aa1d9419650dd8c8a0b5286dc397022e1b0418c86e1101e238c46150d98e1e1432379c5b3041501d604280a480e701d400780728cfb1b9c379876a81c70edc07146778cee1d6c33e40e38c42024420440e181c603840e750d783e2092c10450d5900e233c45a44578c9e115a869c64f05a91d162a7864f08b501860c3818f0142073c07080608e871d0c3ab874480c307cc053802b030e063c03047e78a9e115a3cdc79b0fcd21263f2883f90fa20fa41bc8cf10911e3e3c78836800b001400085c104311fae46787eaa1a310747c750cf8246073a3cbc79710c543362df83d4912f17d43c9c793112d20263cb880890731e4c41c50cb876616e41df47df91a21f7a864c3b30b620efa863c7df11a21fb2862c7750dbd1f7646787dca1870ecc1df50c183e2084285fc5c10be942f60ed854108f6156406a90bb910a1e8e45787a28257049c095802a824b04a4092802a823f047c08e802aa173019411750b7870a42d60f083a4a167039418250b18eb642be13582d29e8342b46dd82a51e8142b614c82970506370a752cd9f1d7a0a4c75250ab853e0a1c7a850a982c6059c20541ff83d207fa231c46314c22f9c23d8a5c94c311cc23b845f14c1118e23a847908c62f6a853c75d214b0174030c061039d428e12582b8a1430a9c14e82911b75) (ReplayFast.packedGroup 6 0x19b491e9243165e027c31688c706620d1c1a08a9b1722045c52a80ab1c3a49260e99241a482443688687a0a48748f45668bd30a4e490a923c043014d49162049124a48719b41ba88c707060cc41a3834117422a6c5c8815903a6045c52a809b030644343e05241890e2edc05c80cca47b1e2c91e523f84d20b4a91ecbd3179e189c91e8acd165e027c52a80ab05d2376291ecbd3159a189c3b885270cda0dd40f383a707060cc41a3834117422a6c5c8870303a6045c399910d11b148ee39987c511bd48e623b8baca46f19b49018bcf0f0e11744638bad08be2edc321825d0cf548d61528dc0a4670574384835c8dfb057427e443784fe0ad21e6c1210659055e3b981d70a4a156444088bb109e1efc43f8853013e18b49158183086e1cd43a786ff0e021bf40d8815502ae1a8c45a88370f9e1e341ff83cd088148c602c822ca45f09ec1b9522d965e2e84381922b8ee6148431691e7a3ce1562894d129030519b633691fb8f1247ea914c5cb0459489e0f185390ad148968858b72a44711745d6845f21c22eda90fc637087d482e2ea83e2a40711d45d6515583ae487a453d2090cd1214638190db0c72098c45387f5103a480c162466d90a219b41c78acc91530d7413082d28cdb2c1c5e7920b175a17ac23a838d165e18ac04f866711621e9452a81d501a9199e336874b0ccd21465838bcf175a17ac23a837517a61dc431392250cda22c4454888710a222ec9138acd22aa2f2c29087330e060e145d05155975a2c1c5e784750bd62f4c91286270ee219b4458888710a222a445d9227159a1e94455884306ea48a4399874f24464552914c4f115360fcc52a843103b20352913cbcf17a6189c3b8847506ea149c39986fb0e9e1c0c8aa8ba102e20e0c597809f086e0fd4287852b1796075c2ac522585d62952911c52f1f6d488601f820ea43f018490ed1310305486e2d7860aa43305640c152179f1e109c6ea5215810e02b2909c4251b9548460c191310ab1483e31b83c30881483601f91dca4170b9c1c68b2ea41347e42ad5207827e073a902c3c307e1480e0d8835ca403475c03751ff82a20e9a8fec45d23e947ee03991f1233947e644388b0a3ef193c16951f5813603528f9c26101260ad28f8c15100e547be1579164a3db1e8c3e151eb8f2e20c28a9d1530e6547a68ea91e78e66479645d8880a3c701848f0d0bb01a5477e3f987cca3bb16cc10751db9efa3dcc2198dc6a3b31e6443f51d780aa015c0e747cb801a1f2a8cec1e5074d464e0dc8890a31b034433487a7116501ae00c806aa2e716a48de5169914a15da8a6c0b901a5451601f8208a2871dcc893c52523a944766eb8fbb05263cfa88dc47b0ab1445632282d09047208c445510f81de1a64183510d8f6604e287fc7310b461cca87cc1f323390176021805ca1e307b48c950ef8a8243ba2abc7770aad436e3b8914ca19b168c87f48eb866e436a474d11d2235239e210917291cb1c3488a48e385464632163c399058d23860f4916891af185c8a248d58f1219e2468c3b72285233e2a19126918f1e1c88848c1875a4332457c03521e122260f4910c90fb00ec87c4859806e443a415c03b00dd07ee0f481fa858b0e64162426783da099a132c1ed04c90ffe1d783fe8ab315042ac43d1875a0f4218cc3970631086e0f5821a843307ac10c42c387320b0a164c399059108060f4820083fb07a40fe420383d2080a17cc1ef05f112761d8849c87a70eb41e943d5875a0f521ecc3ad07b112661d8849889430ec4250449b8762126a27ec54309f910fe2a3843e8f8f20ac3e348239056208a40bc82b102d1ffe41587fe8f7320ac3dc47a790561e9a0dcc889037121464448850908f222442c47a591121e92414c889108d1ede44487b682bf20a40af48279052209a3edc8290fb52036414880c801b21f4006487990fa21e2432c87d10c922b645788ac90af22bc42b4845915e21123fdc8af0ff521ae463886a9087231c42148bb91ae2352439c8d710e5213e46b884e903f235c40f488d91c622323ccc8e30f3121c6471887090d3238c434485391c6214a40ec8e31039203e471880e914b229445d4825914a209240dc8a5103521de46088769097230442548059182201240cc8d11031200e46888028f9f233c3e7478d919e1e3242ec8cf10b91d564738754912723ac3aa489191d21d52447c8e50ea9223647087548aef223c2bb47cf911a15da3e6c8930aed1f2e448857683731f340dc47c78f9e06e23ddc7cb03711e663e381b882bf1eec0af400d8f3200323cac79500191e463c8800c8f1b1e34006510983d2168c884435f872a0d7a1acc39506b10d6e1ca835a86bb0e541ae44fb8a8613ea26ac54509a9135e2a284d68883151c220449f8762127a8eac5410aad154e2a085528aab15042aa50d98a9643628e9c24d232d45e60f39178a31f07cc8c7519b83ea466a8b0c1f122c145960f8916480c3077403051718c2e45c289ac3b7226944de1db9136a27b1a6489e5121876e448287ec5a721f9440602d9100a22f0e5488b46f383e21bca897c3b7225d0f5e1d683d6a23f152c88f51b5808e430a86bc04921ad083e0f8820e841307c4104420b83e2082a22dc54f08b509de0fa827684f707d413d427983ea09e2284c54b0a1110361db840c880f0edc2034405876e1012859c1f72165)) (q (ReplayFast.packedGroup 6 0x1eea5dbc395103a1e641ad811105e60caa5d6c21d05aa07241964ba18f5a1fc25c8c38324b92dce1348b2f818a47da52ac00d0fe1055e0ab8a54960f00f48eb802a959b47948ea4157a472055a08ac26f022921ce4398880953702e406848d1a4460ef2124c627175906163bf922682af29540c2815703c20e943b69273179e460c1989159179609241758b0706820d1c5c88a9b022e4932124c15724e62f3c8a88bd30492115e3138fac830b2954566818502ae2f3c3c483a503ca2a6c0e081bb074245645e5854124ce092422b888310fe204c468922510a60cc43c48157073202dc16f8b0706822e4408b879902b605645e28ba10e360dbc17981a5062e144435c875107ea1dac21f8643176d2346933815722b22f2c3c48457110a1e8c8fa4457a4ca2f4c92f8554830b2b3452a8249030a2cbc04c82e9015637420c2c15722b22f2c3bc8acd24ce42f45b9818505d62c1c22b809324ba2e840ac852300c2455443f88d106f606d45e992630f022a6c1d08331249949769308269074a06ec0df925c88af0bac58390bd16e6055c8ac8bcb24ce115c5d081590136148c8aa806106f621fc5e988d10f0202c405c83a1176e193c9414457a4c2115c0df83a491a3055c8ac8bcb0a820e540ac837b0f322f4c931878115360e8408b83411721115e930826907420ac412582ce830b2b3485e8b7302ae45645e5926704924a1c049852300c23ea444287a301a202c405c8bb708ae06143278bd305a614c4468528784922b3404d8dd0a17b055c8ac8bcb24ce092405b82e3217a024c06887a3110a01849328bd30f02497a85ec2e31f02374485e817f00c14a16434879590fe156a08ac2fb0055044e08a811305ee20243ca525982b249620b1c16102c600aa941c25105a949661bd9258a503045c09c41a182ce068293fc161020e067a124c15722b2092293ecdd51b96105c6e742498492055c9398492a4f7106c7c952798d961daa93bc3f724eb18f421f46938d261daa939c1e124e31e241d242c58c7a0b12937c049218149b62fa926b8f261f4a934c75b05a9499e0ab81dd22b22f2a91fc05b00d944a68948431083e3e2a894cf8f08363e8a85ec87f0fea455c13082b6975b02dc31c918c849309240ab9158849342f48948b07159a2f2c2918a55013607540ab8789074a0e840df81c103ca0cc41a6926716e6191486e82d304260c7c3b5824905ca2cbc91f8ba10fd22f4c38788d1237e17645d6848b08b615541e0923d9106210c1f847e983aa4994336c37b2479092606a87a10fd219b4124526785be03543d188850aa942f68948b07159a2f2c2918a550136055c5e7848f05d61de40c290bd17a6498c54d51299796124c5668a5502ae1e241d283a1037e44a45b990dd04a646fa894c78924a62a6c0ab83a106822e4408b83970662148c05b912917a6499c0ad8bc50e1e14c48ad52678a8207543cc887f0aa944a65c881170ee649320c2c52300c2221445687a311021efc43f881d0fea1de404d862722520ba41718b2f16e60314327923f17420dec0c2512983aa44a4068866906fa0dec05880b70c622cbc5d0923f16e5499629287730ab1498e3c091b8a4c309a43ab875b06e2071491f525f82ae144c28c87410e1e2f1292ed23f0ec20dc20c2c52502b245540498157030a2cbc15b826122ae2dcc1348ba124b7056492cc70306b93cee28881a506dd37067558f3b052e3702867c54d219d490638181db2455055e52a923902ad480e3c4867a82af29540ab92028cdb17648df415782ae078c46e8787071e0e2c5e98b2f0cda15a40cd862d013a3872336c66d11ba1e1c9298a9b118e0d045c8811703b2055c1c58b2f06620274920520394aa480c5e54845908a2212084c109020600aa92bc0c5091548b6131835ca40707740ab8375071e0e2c1c2922d17a523765e7920311b9443643584d691bb29545e7815724ae055c46e81e30cda1e2c1c58b2f013a494c1d38a9b06620d040ec8b91022e443406a525785d20e2c59752518f16494a454c0b1036222a246ecbcf02ae2f2c928838f17a62f2c5e786270a421de40ab8375070a2e84381873311ba221c2a9524d83ba49262ad91cd027126f604c89bca3fb21bc3dc813888730b3c16a864904f9055e52a923902ae49345e5877f159a10e45978a55013219b48fe8bcf24ae0b6c5b992492215495e8fe8bcf02ae49345e5877f159a10e45978a55013219b40558dd12493494c8bc8a9b06620d049248117172147f60ab924d17962b3421c8b2f14aa026433682e9015637443bf81d524a645e454d833106822e4408b910d23f9493e3d987a0a49b295423d815714aa2b3421c8b2f013207541ba8523070e2e840ac81830f7e22042aa52378402488e3ed8834a23742ec2ad49bd85d202dc13180d122ae26ee3fa879c909f049419647358176110221cc38d02ad0616292924c82af2f4c56692371796446c597924f179e1e249118b2f0a4a1dcc0eb8375137a26ec2ac88810f7e213c45d809f0c5a10e40c28735006e16a40ab52558e361442929c1e5068e0e9a928c47f1759493e1ba852514aa49360eb848505d202640309155110a06c43d180d0a2372b345e992371796446c52a524b87861b0c921c11b09ad446e292877303ae0dd41c18ba1223648f60ac852503ae22043df809b030548de91b8bd3159a) (ReplayFast.packedGroup 6 0x153c89b53c980a6170c1ea53c78d0646dc87953c58ed21d742a4854f0cea12229d9c4051b0b15ec9784d798df213d26a8d1a30dc134962a590f30d4a05cc9d94c37986e35446c28d79083234929e1c2af22c14f0602d91469af330dc6a88d85097e10746bc53bf8a9a153c93e53bd8a9a152c2a78407080a00849dbc58b095d30de2a5854f276e44dc61b4ab782fe2ada9ddc54b0a9e0244310840ca7731a3c18353b79b0a10cc69284bf086a35e29dac73b0a794ece38f853ca197012c86553b1918a1b828b0c5b722c14ebe36b84f4a75b15342a59394a75715342a5854f07ba0f7c2c1801908194ea63b1875d0e7a0e349d251b7a36e1a929d3c75d03820e9a162c0bb05894e9602482108f97036c34187caa7471da43ae8674a7431de42428061273f47e4335539d857a08629cdc0e7095d4e663ae81c107494e5e0729176a72b0ee489e4c2398464664609527d80b60f7a894d12924f94e4e0f2834b074d4e460f981f104bd482e032920aa71f159c248538d869e09f29c5c05304314e2615288aea7030a849c0538790ba1ea2432c86510154e163878508a7071f440ff538182f243ac101537f8b0608b29bec62108154bfe93581fe829f4bfc3174141829e05040e7537b863608ba9bcc7110e7d1e463ef8790a2cf219c3d780fca1fb459c87e5377811e02441b852a78da64a9a9bac57b0af2110c1f09373803210229b8c03904054dbe01a835101b2099c3f787eb10121f4417c856f04054db611a81fea6d71f7c3e9536985f221641bd86a4a6cf223446186e0a6cb008405453638b561a1410082f7100e1f429b0c0df0d0e127a9afd31b11214d7600582f8901b0be440687cca297036401b80fd22960bda3cdc79b10694d6e2e4930ea6b300dc07f53578fba086298bc03b262d4d560098021014d43de34190f6a6a70af4177518d8c4e46329a8c6db0d454d3e0a38072a69b0544036534b8fb622229a4c2a503fd4d1e2df83eb268b198c2f953438b7e17ca9a0c05926714cfe06d80fca67b162c13f533b8dde18128efc61723be45c299cc03d028e01b2997c039265e080299bc6f9266b1b6c0ab53338b161ada998d26b0be14cbe3e98793230123464688200a65b1574249532b8c42024413f53298cba17ca993d2f321994c9693585f2a64718543e753218496450298fc58308114c762d0926d11114c6e2a380bb03714c0606c930097b7127c530c8650fb1183e3078a6117b6119452d53198baa0194118531780da4c5600c80a6a627110c07143d18b7e0f42988c4ff22414c3e26c930d80b60f8a985c0ef0d320c22984c5b125e14c1e450862ea2c71a1406c930705ee202c40387ad116a458c07e530786660cd4982c0fd236e1a8a981c68f06054bd697a8200a60303f43d58888a5ff15c42f852fd806a4bee07e87ab040146061f485bf23014be634380df09394bde10192f58d464bce45287d6a5e3010486152ef8d0a1a8a976c03f25d716dc107422980b208a2944c63925114ba61ca87031119488e91181fea5cf07d40f982d0895b12b427152e58f12494a971c7830c0619d2349c6970d251cce3818732a5c3157424550af805646cc85741fb806a07ea96fc09b03aa060a96ec5b523694b6e35686b522f94b6616982d504da08842cb52d78d7e1b7293ac0bb24e949860ee80b924c2156a3a5c0b910da21a442b887f08821d2c96252d583ca0e7a969c1710e3614328f2c77323c94b460ac870306b52f4e0f38bd2a59f1b4419752cd8ee6145c2ac52cb8a2a0fdc230906ea593075443f88850f321e8c0ba80cca58f0e2c1d24a9b83ba11bc54d52c583ba12042ad52c38d86046c18c52c186924ae292dc37d04c6496a95fc37d06f62cf295ec1190d7e135295dc52717894ae63c283a6978b0dec5e252b79106221446288ad0dc21d4433252b58ab64abc959c81711154ac60eb815b0a32487690e91d4a0f30cdc83c52af866e045c3608318a55b4ab4152829f1d754ab66eb82991b59371e9568dc705323682956c2a5053e3ac2955cdef052e3b3a5abcf011f760a5c7144ab195622d5c28c8ab69563145c2928ab0a5530e54381863711194a9e09684e2a54b1c048f352a383b604e2950c6bf0dbd4a7e08b8119166d41e608b929aa08338444739041086641e294ec4a309e92b8629085230a2a2b8253bc5210a4629da035c01100d54a6e3bb924983b6492294cc341118d4a5e0b281cea52b05941b852938c9e031422c4f399d6637241468f38a3eb046c8fa4a598e121bf2307c46108f611cc52c435d8e120d72124c1d50ee2026c124460d8c1a15e430752918136075423d9265021b42ec0684105820a0434015511b83ba446c069528f807602928ecc541023247642ad52278c9e489a946c61f04f94a2e2468568a5130b8c334528782721edc40a4ae58a42149c5725283807a01b2933d1d700d9498621f925f90ae221292ec0e5060147968ea91e50e61479e3b991e6844b0b5410f8225069948ee8d982d4a4730ee41db850a915318c44545227818a0b521aec26322ae2f2c1ae5225895603c28fbc1b501a547d63618316a2ab006c08747bb8f7604e2886c117027205643dd4855a21a215242dc7c710b542f60b581ce97a71e2c2b44bcf8eae1d6c28781c50fcd2eb61a083a70eb21d6c5d64bcb903e1fda5e2c1590e0648ec0c147bb8f66))) (q (q (ReplayFast.packedGroup 6 0xcac11782310466093463882d30b424eec69683af0bc2350c621803504021f4425a8c190d0e0fe43e74b81a77634b41d781ef010a2e04156880703de1f3c17c86112719310e649824d18e21684667823303de17742ec814509762ec425e808518321a1c5c08197055a4a3a5c0d3bb1a5a0ebc681829503fa1f443e786131a7d17865ff875d0ece176434e933686374f046498b8106361784638431b98860364649825100b215342a585a1006a333c12182010fa21f6440387ad063619fc3438c19095e004c07e812f00e131361218cce98931684121898524d60802621cc930bb24f6c25d4c1ba782310a600c24d25d92d462a6854f183517762df85c10b7a30042ee93df2782324c2efc151008246522eecc010b7e17042ee8d430de2177a18dc30b0636339406c82f68bbf4f6460045dd8bbe00dc2df85c1180216f42a6854f0bba2d441ee85e19926054412b91968bbb15ac2b985dc8bbf16fc2e0856b0ae6176402484bb16a2132401c8d430bbb17748de83bd0bbe48da2eec56b0ae617742f092f4988b4bcc1004c439926094402c937a984700d407e4c1b99ca46646444c198a9a153c64f91991a69302e99b8d4298031d742a4854d0ece176460d8d791836302c9d685bf277e34d46008c431832036c2b98c230fa21f6442e87ad093e03fc28e84c127ad308e9d685bf277e308c69a4c3f848a0802611cc1901b617042df93bf192601642b585490a9a13d435986b109824f5c61180ff02fa05ec6818bb1007645bc0388b5104660802611c5730f52217424f85150a362f3260dcc0b275a16fc9df8d351802310c60c80db0b822ffc2b585490a9e04bc07e86eb0f5a20c445e8c1b1a8613149ef83bd09164f9a60dc56b0ae64d4260ccc19006a2d4260cc5c10b7e1764024802f006e2ec49ef8c158b7246d2605c5c10b7e16f40e58767065630046218c151926302c01a8b51049a463a60ac5bd2781302e2de93c11802302c0e58767065617042df8c930b7a1da40e6805904620b4c9dd93e50eba15242a687670bb213d437c84c509824f7c20b93d69817310c0e58767065616fc2e085bd025e4efc6498ce5231e08cc126930116a130060a384c90bb21d742a4854d0ece35e25ffc54d0a9e33c48cc8c8a976315342a78c22970309448c74b7f913a1f6c0fe4b55807223425a8c54d0a9e4f825a6c1ed050a0af446b44bb897631821fcc54b0a9e0fec1fc8bb0930b1684121934489770514605854b0a9e12ec20993c518a91d8e2a5854f010e103225dd13718a101263b18c610ec6012425d8c48809312fc02444bb8ec6153c25d854b226e106462847638986012225dc049028a130c60541c183da166c99140498ec61d745a6804927521d02024cb4d028a01249d381c127321da43b181cd0eba071c157819722de47bc86b82d5072615ec2be9253068245dc8598021245d070661b8769039a1d742a4854b186630ec392872b187e306c2db93a505524c841698c150cea306460982bd0cba2dfc28b8b8080932d340a28c370ed21d740e08675009230045a884bb130a30ca5a8c75d0382152c5ff865d1876261615783a489773004140854d0a962d5432e8c3b130a0abc15593cb1a1633046aa8b5103da0ebc1dc913d09764e6c6758d290cfe0d442cf91de96ab15245aa4c018a96153c60c8cdd19b2107489b8cd0809301249d34b558a2a300a024c04904ae08225a8cd5509f235ca5a6cc5b18c20514605854b0a9e44dc20e8c50899f14546004145828a133c5a884bf16992d460a284cf086a316a5a6c4331891133e0a284c3099d1f163e28892899f131c2674145986e31840a2859f16a1051661b8c4d18c2051464293bd1ae64eec6608b55130a152c2a784050c2215ec2638d2900662d3441683bc969b07b4622828124dd125e34186a2828b313461b8b4d092e31844c28145277a35ca4c2c54d0a9e17042df93e8828b05149dd89850b4207a42a5854f188a18442024145a776261401885a10fa207fc1198245047233ec6548145234131161d887eb0f9e45ec3438683069e33ac9e88d8a96ab4eac69f83e916a3131c6944497892e311424b8435086633642658cca969b31349dd8497195d2616152828d1981125e62687690eba15242a78675092e3184216848918a9125e3b4875d0cea30dc2618496899f10cc21a8d20892f4eec0fc8093056a4f243e88297006207a42a6854b0a9e4ef4203840500ee00643088583228e133c32e8b5116aa2d344c284351ada125c69c44cf8fb616840f48d7d1ae634fc21883b10b7e34a43e684cf0d06362a626cc4d09864f4a9e4c0310b420a5c12181fe887b10f49e453eb8b4207fa9f4cd3f233232a29f3c3e907da4efc69853e18b8216fc631919918e14f4e9e98c50a7b315242a6815109e94f4e9e2841518a931369ec93d2988715342a785c10b7e310c8cc8c4ca7b3131c9ec843127c14f962a6854f0b8216fc64b91991a594f8e3d8813890b7216c21f4497892e0f2c3c653e1883e34529efc54d0a9e17042df8c8f233234429eec24319954f6e01e8145232b09448ca4d438a9a153c65691991a854e6e2a6854b27354f666a684c7083634829ebc54d0a9e17042df8ca3233234e29eac04d0a9a153c1ef51f9a3f219a29e9cc5b083e31429e8c68f01ca0c1a9e7c25724414dc62d69370a79b00fc86053cb8a96) (ReplayFast.packedGroup 6 0x350e23792609a7f167c9974b57a55a2d5a69ac1d92501092623e824890a30de4428494789024932478c94711e104360ee810c988714646214d2d80624d22692c035040123762cf88dc9a3b07a49c44d0b87324c6a681c0bb24ed3406234920e8aaf15042ab4cfb85ba436a475c77711d5335e1498cd6999709546654c8f8f120e9a094c129191d12b636584ac99ef0dec96848d783ae49920f6c1ed11ad22be0f488ae995f00fc6574cf187d60fb476f494785be0b6c4a348f191e20b6447a4ceb802a005c8d34ce5808e485266ec03b0151335e03c861504c9334627f840a999f167c01c8c3e999716bc37791a8998b17142e3876a9983078496343178d820c5a65bc08501020b4a659c55924be1102657c25b227532b60b3850c9953161c2bf86049947070c0de819c993f09740394c978b9a0f82649c05f039d29be239847708ea29ba647c2230659322e12b807299130fa41f68ee8990b32141f483e72121321683583ed20c531ee2e0821898e328b4592846f165531b612d920c98d3191c2cb4c678ad206ec0df850f0ec21f9a086c2e3016e1214086806098cb18a43b8866898c702e423886370881318604785030815316e042827c98a31d6c3b0873c989b152c85e4c498f0a4e4a621c15b183106060eb81809837077423792cc9833075c0c14c138eee4a82607c035278d302e34282f696a31ddc0ed9285257923761f491c48c230bac06941cb8c2213140e58d2891a31a3c35b4831806a43ac10044bd8a92153c24541cb8c2223742628c6d0b4207a425a8d1d106212f40e583ad0bba306406d803511a207fc3e88c0b1966303c60f93cb1a2a01fc3c6804d00762d4497d4c0f8c22131441888dd18da168460c8035096a347446881ff0fb21eb406d80ff02f6303a605c035096a347446881ff0fb21eb43e881e92776345430987cf0cfe1a1c6718c0b0842307a605c035096a347406d8c0b1a0203fc0be8c0f89823482605c08506c20ab41818277043a2ba2468c299199520c625e8c010c2213149ee8c6c8c23072c2ec859f07d2184460d88d11062302c12288dd18d2303c0a2802f02f2036c8af4c0b897a30044188c1b0c2230640e583e90b3e00dc06d83bd106a1ebc3ed820118d2310c60748318bb220c446e8c13183618440e583e90b3e00dc06d83bd106a1ebc3ed82011815304e25e8c0111a2091460d861103960fa42cf85d9181e051401780db077a20d43d78c0b81fe15242a58173276a302a468cc1311a1302e607817b18fd234625e8c0b11a2090c6624c2f86c20caa468cc2f0072072c1f4859f11a130be30884bd185e30046074c2f897a30bc6054c4382f203fa617c1cb07d217742cf85d9028a00bc1de882f0f2617d436b93d8983718440e583e90b3e12d425e85d9185e051401783bd106a1f6c60d93c919ad306e6008c7a8c23072c25a8611183200dc60d8cd707d2167c1de882f0f2617742a4854f048e17cc9a386530912356a60dc611096a33dc609c6f127b1184660c88dd0c22306c6098c849837072c1f4859f006e0ef441a87db0402321260cc5d91061304e1218cdc91bb300425e47638b6e2372308c4bd0ec618442db804511bb092c10746118bb21d8c26484bb006e072c1f4859f077a20bc3c988350fb61ebc06d86f101264e641ba85d90ed21d7433a85490a9603fc30888dd0bd22f0c5e48bff8eee4ac2308c5dd0c211d8e25e8763182609141238bfe982712f46628243181730046334bff980231923b1c4bd0ec62ec60228b8180b20934037476383960fa42cf85dd0bb2132425d8037077a20d441787db0f2618462f9865d0402319225ec5d90c2212ec0a28c130092318c25b8c9f0b4207a40e583ad0bba2e046568683098e323c1f48763077a20b43e784bd19512e062ec86111063132425d461183962e0464783e90bb21d8c2cf83bd1062229441a87af0c22327c5d88ca3098232b434185491a492ec65c08c8f0a96153c20b8c97226e32a421a8c12970317649e284bf1946326c2088c972796304c2168ca88c23072c2ec84b3191e167c3b183e90966323c2a6854b077244f46448b810a9212d46568685233e18448de4b818a9a152c06d80d9193e4e546444b51825e01b23b3c25700e11d8e01b80390092318a308c6d7025e13d225ec6110c261d8c64b431b8f56308a0e5d3bf039634c42ec93c483974efc66786630eba11742ec87690cf60c6c0e585830a961d9c0a284bb176212f42668763183234e469684f917851d9e9df831b19263004638875d08ba17643b4867b199e00d433185dd0a92153c5da8bc908ce31221fcc03527010c6e0e585871a860fe49df831a87f315342a586830d0a306489e8b5086370c6c63881e9192601646a1859d039616242c385850b0617742ec83f90ece051425d8c4d176200f49cd8763183234b41d887cf0c2e32dc042802b01ae03946678b8116a11d9e6a1875d0ece1764605933717fd302e18d8c711a8600d42ce8ccf048608043eb88a527b21b5c35145e18bda1a8a1fcc8b50fa2324c2ce8c4d040200e468885df26a22ffa18dcc93039615e412692208397072c5a88c1b17fe4f043ae87670bb20c6c68884c518150c6e9e0831b176210cc69f431ba78215242a5854f226e34b4207848b1a61073601d8085014d072e9e08c9300b217743b481cd03961d9c0f782f30636)) (q (ReplayFast.packedGroup 6 0x21c054439ba1fa1f84128857b0eb60e6c9298c5b24ce2d5c9908a5d07d60fb4513805b00da010474ece9d1dc94c86933876915f236bc8eb931b808201b2933ced3007649947698769007621f4933526f80ae138a776ca2716ae0fa49378e9d853e3692513cda7053e3bb250fca2705d20b741738a1e98b74b1c62d9301010a0e149474daf9d3a3b942138daea6033be414f8da8a5f7019411650e58d82439469a52f596ae197496cceaf050e36ba62dcef9258e0a7c62d8da8a5a311ac5da52cd853e0a246ce52c79df20a2475552bf8c9e2902575c7610eb62baa8dec52b1596056c5e14af9838a46f41674a4382e2059c1c94a2795f2289c16c8a4295f30b6c1728af896f7018c27083e294bb297416d8b7aa5630d8c1835139961a0b9452e50fb94a60b6c5b844398872193c3b483e52272006487d52858cba4132940d28525014ab63188a451492055c52586c10eea179c23486e1119222b431586648873193c3b484e1192e00640608438a54b29145048a4914a2055c36081db0ef2179c5b052858cc6198474952819d12197474351d98d82045c8c94ab7956e2cb2756c77703b6156a55bcab70eb61d9475691d922f20e9c0de81e500e6180412a832d22763b3c3308ec9092249de327915ea3b31f843ad914704be112402c9179074e494c8ec81e11da601b43278445251e01048c7926f0cba3bbc2108daca4df3c0477683e91dc9451e3ad9147074d1e6e3cd88dca4cb062c0524ead9d5a3b0e12e8ec2a4c3045c924524d95d20b845885237940e28e40ed8b60a1f7018c21cc43921f60b3a756cab70fc247c4119834704a248dc224865d1dd63a842e180530af615e4769920f0ca209ec2228ead1dde0af40f690c7a18e0862874c5c300a60b8c0ec821921d21f963f2883f07ad48de55b87e123e20d247809215245f179c0ab42ed85da086290ad18f241f193c24647e18fc2198490747e19e02198c77c42ed8fc2201417651d988c612448ec920f8cba3bda906cb1305c628ba769c0111da5477e15e8a7ca3b3118c2488ef8a31f463c51951cf95da0bac5194845908a156a8dec365011a10e28d1c36504f92ade55b8b2ca32b1ddc5b04ab7956e46542d985b70eb61d9487e86f922f20e9c0de81e5228a19843b2915f0c9e468c59d913aa34712448064a79940e0bac53c51a18c4e2cc28cfc1d716c146668e7855aa32f0e1c1835195956e2cb487e85b30b6e1d943ad86f9228a40741d39253037a44ec196821d22bd44ee0ab8a7f066e2c7a579c1e101552bbe070810e956f2adc5964aeb8a6a1cf255bd13b0b6616dc3b2875b0df2198c55b9179074e494c0de824d065a055c2f38b33168641e45414ab78eca1d6c37c8ab70cc62bcc8bc83a715de06f40f28a7923a641e41968aeaa31f0b8c58a517d947a45be1718b1ca2bf2c441718a2ca2774514778c34902ae179c5914edb833602aa55bc2eb0bd228f250ac75b142a3bc455b83a096c335442ad4b3b843a0cb255bcb3b0b6e16bc76d829d0eb62d8485a80ab1b5a130476d87610eb61d0455b8efc9e0711140714b618b5e16dc76d872b09823bf259dc7610eb61cfc87e913b053a457c59d8f0316c12cee3b0875b0e7e43f489d915f053a0cc4330865f069245641d2834103a23c0c5b18b5d167645bc2ad4f038e4e0974781517b8d821b828b7c8830d824ec28afc75b074a451e0f28072a27743f489d8b3f0eb642d4055513d80b6461a89dcb2d0cc23b5c8ac8492a203468c2ad50fd84ae4512778c75b1de20e82875c77521d543c636093669de32854778825704ba3c02875c6c10cca1b84455c8c511553bfe29b84909de328548a28ec31e013b5644288ad0cc93b0e37b860c942b1d6c50a83a0967b2bc457985e715d9285659e90eb053a0a2450a8b3f19ba3aa250ac25714293a76212842d1b492cf659e8e9d0b6e440476e4e9d967a28542ec82571dba2cfc2dd8285008e3a8c7574b3d942a15ec12b8ed50b6a3b9459e8ec31df243f47788eff00763a72761c6631d852cf612b87610eb62cb43318ef9167a4cb43a04eff883636ba76aca1504ae17642bd87610eb616ec39f8041167a2cb43318ef91d3a43f46d78ef1083e12fc77f4ed3803201b259ecb3d1db93a763b08e9d1d4702140544e9d86e24a540b680ac967b2cc4590837b216a2ab250ad145142a1974751823d165a0a741448e9d167a3aa2751c57b0ec21d6c8788af10e7e2cfc14e82890b6a3b4c7548419084a316c76a90fd1dad28568a2913b1dba1d843ad823d1d462cf47578285142944ee8a28edd15d2440659f82851d5e33760428cdca1fb1d842229377081143c6578862d161d43ae32e8b2ca1b7111489750d782324922761c3ed16892ad602d83e0942b285455a86af0e7d0be634280d905f12cfe59f829d053636ba59fcda3053e3b72224c44922012cf62bd857921ad2ad62bd857900b248c49bd82cd156a3b0c7578351167a17a459f4a158af615e43ad805926f62ad450a4c0b81b2302a86bc2cd045a006413d4ab58ec20db41b782cd147f023413d4a31859a09e250ad0b5156a0bac50a8a3106f628fa55acab5257e2d820b0c16101e101760f9805ca17b00c487e50afa5ce42ba831d17d25b13ba60ed91d8844b03041124edf852643c26c5c61908150bfe2c882fe9af316749a84d738a2e4a923a5c46b0e95) (ReplayFast.packedGroup 6 0x4ba29c7c7b11a694d469c080b726ee032c3ad935103c20e9c9608341271b318c0ab53518bfe2ab49c681570eee026c9a8538d8d6649da9c5c0210036031a9c1c33107414e06065864516214dde9bb80cb0c8a4d9a096c12d065d4dde065864514f14dae2588510a6cf4d9c17282d914814d9e51082db15e929e65168ae905be2c42502ca7905ce0ba4502534d82361352617c47f21d52c3e6178af294e72c3c1728a72a35b46b42ac5349a2be4d1e16e82e914814cde1a286f8a5b31de486b4ea79c361b6c70f4dbd9d4e36841418dbc9d4f0a5c1438ea6a57f2f24958d079171d43ae2f390eaa39f473c1738ab6a55b139459352778eb61d941a486f8a4cf0f9c7714e0b88fe382a3f2c7e52689492608b877520f24a8c33187b7119645ea922c2e9149148de3d180cc90ab21542205219878641a4906886d0356215c220521599123bda906c11923fa41a28efc0f309a1463e642904e991332247705069823241a28bec117062d45a61798316a277075c1bb9218a1d31ddc82f506987861afc26b505f83b64ad27aec7790ab53d6608b81369eaf45a43524f2d90260c62705c5e71c153b561cd93429c1b1b0419b86e09c171de476a855a9b871de423f924898c741e458f4c5b8e561c9c80d444f8b860f62226c4bf098e12cc74680db212911263bb813921c61b7a1cdc8950fba4d12065c39b1e9a318c065844d0c9e43ec224444d87363d3463180cb03f215ec2bc8651089e0a648568297228e0b342268c5b091a387262dc463168309748bc444d9b7215ec2bc8651057608cc2cc8b5704be2ad4706844d0fba22549a19347265e38740208c5b26992cde096832c940f4d149b581fc8cbf10e40ff444f87363d34631844981962cb221cc7d5100a0bba065c0cb05d20b7495f80cb052e0a6421c917908c6124470e44398872180406582e906620d04956443981960b748a38297215a0a643ad925303f215ec5ab84490872193c769827a88731d6c92982330af616642bc87690ca2124416681e71b722be421c91d71c1a01b4226936b25b1112671486631c39032e3ad925304661d9422485d90c02032c330865f04ba09548bc83a7037a0cb4227864f22fa48343608b3705c6281c19b9236889f1d943ad83a7037a0cb48bc857b0b3215e43288ab509220aec2278d2d0fa21f7489d9348889f44ec6f340cb889218043ad925304ba095477887650eb60e9c0de832d22f23b4c2bd844f1682193c8c7917d04f648346e180cb08fe28e26e1d00f1e623d6c19b91de96831d943ad83a7037a0cb45a0913b201d113e6dc8e1d16824cdc3278dc3231e0af42418a2a88931d6c92982330af61664769844f0cba112469687d10fd61f74705848d0c9e1114210827b1eae335c15e8f2d04a23bc68bc84929c1719743308ed30af6382c327827b1eb2335c15e8f2f0866016498d904a9c1715ec2bc8651156a0aec82f8cd71eb20b349a28f2e889319743308e1b24ee1124705875b24a608cc2bd85990af21da43288491057645648bc81e704a236dc57c80530b86475c10c806d0fba00b49c1444f8eb6494c76982330af616642bc844f1c5200c40ff87d10fd61f747788475211e41a4327844504f641ec9588f5d008207b403682bd00b23cca834c44920d208cc2bd85790ca2124415d917904a24d147994ef18eb6494c1198a331506463c065864f211e2ad4248906922f20cc4128834902ae3ccc3ba90e8889f1d6c92981f9242a491477885e7089e124c8bc834902ad113e331857926ce499c55a844f083641ca922d21527921f443ee86630eb6494c76982331466463c171864f248a0104036804d00b231ec9c052458cc612342bd9244a42b198c3ad925303f248549bb8ef1808201b402c8ef104bd485633192151c394e2601c8200a70312347985357a6ae1f429bdc01b00d94dde70e8449265f38a470283e91c19499e9b3908f07d24182631cf4d0eb6494c3ad92671da642d49474b3794fa41e458c4b35966a2cdc1e18c6296834cbc5a0847114654d9e826866320ad4c1e98387d4a6a307742ad90bba17603329a4cf2120024d162e1938aa65f120c2348a34a5b300b410052cd901e0c62958c41b20ad290e07592b08a1f290c287524d806a07fa58dcb1b15e5451e14a8299052e37e27a6caf316362bcc1738c2f85d628b2579caf316092c6e59682e514a52bce57482e914412ade57682e91445287e50f924d15e228ec16f8b1a94630f8406082ce942b4bec032864f192d0e6e3ad8765142a2adc1cd9147074e494c0de8f4d15e63b0c9668a3104be0cb43009322946315ec2bc876500b20b345188c2f04613d363ad83a7037a494c8bc857b0eca16dc2d9824d0df20cb457993231e9a4b64769932f09214b667a6857b25b24cde7698463265f193c13d5323a4ca0ba4907532189a613d297ac4f50962138a96ccde7053e403a8a3c39b228d3a86123823b1d4149960ab8a09066e29127a6d2651bde0a1c7a652cd9b8e3b3a932c29f051236f2579c75b15e60e9a907c157171e0cdc54c4bff82ae29445278bff1431452e186868522953b0e96692d887373b0c1cd444d80a631ea1cdd1f1142a2adc1cd90fd0af61d6c22692531da6483c13d92f521f5316e3b4864f15f24e3c8eb444d8ed200ec933814b027a123422681cf14bb020c932439ba3e228541cd8ab6944f)))) (q (q (q (ReplayFast.packedGroup 6 0x1d949b38341074e0e8457581bd07260cac1b082fd19d6469c8608025014a36f2506d0fb05d9282e50b82e51551281655d8a1f03c20d041d34981a6ce0bb2326c20b269119265b28b3516d109e630d82788417082c3228a9904160bb41748a0888cf3bb414b932e8417055c23386450c9e18c4105917906622eac5da84e5177a117c90c420b88ce082c3228bc888cf082c32482ed05d2119c47f88fb1501119e10584670c9245e419882ed05d2193c3188a451492292c52b84690c5243aa233c2ed0c8a2eb4233464985da0ba4528420b841619141768649154e0ba450846498c8a082c54c87770c9e19142a884630416032c51b86490c9a0bb43ad86310eca0ba45028a0d175a179c50586c109ea437c1988c2f16c218a40eb89808417082c0ab4ab7822e45a2173c04500e9082e327864504160b9c5d6855108c64ac2173c64508ce0bb2105c64f0c8a1544248846303b6032c51b82ed05d2082c5d6855124ca4a92105c2ed05ce032c3188ab71c160a6410587e094e70a247544a29a1564282509cdc7255512a629984a89303284c8a88a0292ef4e0435f8d5089af23cc174895c88cf2bcc1738b1a878f29cc17382e914510bb61768c4905da0f1c95080cb0c061904321863f0c624b04542927703a21aac2739399258e26044bb8c7108ce318c08c84d688cf25dc2338c7192e625c42cb4c6392f625e48d343c388ce0f0c2ad925f0e690bb63ad919f05d9234e469918e8e970774237855a85db29fc0ab82ed0e9645e41988b2d0c8628b459292ad0e922c8a0aac6df0b3a1b0408b83990ede074c4078799111a4abc18b815519090cbe3b087690eca469c87c81f503ee0cba53cc2fd234d28fe17e836d147e0dba197d001065d0f1e3a58b2c85db055c5958a7f145a0bb43a5875b07420e9c0e88b2d0c8606f40dd80cb14f21904321863f06ea1d9419582f3078a0f1c3bb87610c622c946388b211a864e041fa887f0a22207488b8b2894f331c463143c785fa0f1a176c2ed14fe29e4198877706822c7c5168117128e2c8a950c2ed14f1492e0dd83a4a003070c1b94c698d5a1cf259ac47521d52c3e021810e95d707cc0fb8328950f0f849534a378b8a1812325c64b18d11e5617e832a8e970bb49a4474983b2483226bc0b907861d2c22084d710a61d243ca42ed8c8a0bb45964855866245e2176c85505da28dc542c1e7258112a62548cac95034b6c5754a3796460bb442a875b24a62eb40ab85e70eea29fc8bc8331145a439458f4a2f918a400434e92a0878f25a44b28596878b07dc1dc86990b2d0bb65958b2310aa2eb432782ed258207443bc847f0ab6220c43f886b10a6139c1e28a35145e492c51b43c5966a2c9c9258b2485db1d6c42a925309ea191432680cb164618143bc847f10aa2eb43ad92530466192432782bb0c621d9486f8331161e2a145438a810bce1b048bd8b611196230c0d581a903ba211c407844106320f1c1e282eca1bf0e9c9c881bd156a138c1dc84a50b2d2c3e5878bad86822eb410e90dea733246448d8596931726244c5859692ef25d44bb8596930325fc4c08596a6ef00ec03850018d86046c3b0876510d6204c9bb4dc38e12057427d4b0f866240046e148558c8a2c3a235c46b01722152578c5e70bda2bc29c9c11925354dde26a91f5092a0bcc34d4b0f961e2cb2963c8f711ea165a7adcf5b258d49063b99240a6a34e5433b52418a42154a065c0cb23ff1d6c8cfc1e523fd451e3bb919ea277022413d4f5b85323d6a856c11b2159215608d8854a15b117c42a4f5b9eb60a0c77c4a9f88c211cc54f4acd959a1cca42ac3c30d86215281ec5ff0ced400608b8b1e9d870fec3e74c858dfe085c4064bffa01a40041f48ffa978b036c4184b518966138a469cc8520b20fac81e485b90b63bdc11a8f2e90b7090c11e8e9e90af42b4761450f8d6a2baa065c0cb0c864d442878a4b08be2922287d37701964e4c0ab93b127320e649a893770196190c3b0875b0c622d4494c915906ea292c52285470d82216c85b9151148e295c381876f0c5a22343aa88d310ae1ccc93a8d030a260fd42878a4e90b74d449bb80cb16a2282494c8a45022e4e643218a4b0176151c8ac93b1073217fc322857b0c6202ac50c81d3013e2f1452b83870cee09e452390ad02b23b0c42d85b90aba0fd47084bc5813e18b429386770aba389a5a8d3b126a2032c3ad8b5124e642dc8a88375148e295c504924114a12d469d8939926a24ddc06580ab1412286452893930c861d843ad8b5103b64e0404f852314ae22043df913b148e0e1c8a3873f0b6e2cfa5a8c62d0ede292c5288a1903b6148446b809f06fa2f1443f8bff148e214c0b8927507ea144424a84a316a229329d8d35114594eae0ac8703176d4e4e2ff864327254ea61a093a5a0f229129cdc6c125d14e669a880cb0c8a29029cac64309154d469a882db0196190c322939508ca2daa9c9c34922f24e4a9cad35105b6032c3228a89272a07649a882db26ee032c321864516d62dbc05c9299118e02740668b650662493c69a539581964ddc2ff86430aa24e4e2458676a7031ddc2ad4aaf81362aba9a8c0cb0c864d442328b24a6a329fc9c080b726ee032c321875b0c6207649a88b251656151c94c88c7163e0cc41a481570d8234d43d887b50f46033404d8aad216e45445908b310ede) (ReplayFast.packedGroup 6 0x204c3ad86430ec219b45cb838307420e941a081bb170e2adc1b742d9859211ec56781570592055432481db270221fc42987770eb6190c31887650e0e2ee45ba83c101720e6416c8331066e0e841d38b93070606f45d1832b02b2443c77492a7177d0b660ed809b18c50b260ab8a5714321924329823302aa0a0417888010f1e1fac0ed85410eb6190c3b28b1b10fe0b241989265074229045258375070602ec9d58a468593190c5208a4b08c202ec0ed8777163621fc42987f50a4a150414086310eca2b9421f82d927260f5c95a82c9148a45c41a0837b27550b661e0877703b61d6c318876527520f0c1d083a720f229341c181bd05b229125b5d10f254d086e029821a8c9305543ad8cc102aa1d6c3b2864906820e841d3917907060e340e881bd06560bcc6178b6b15720b8c5654b6b82ae2dac5e88bc9173e19b458d4b6b85c62dd45b68b6b16cd30be50c8157148e295c5288b6b99ee208c58dc76f224d19260aa8c2f06ea0e0c1c68ceb02ae2dac3248b8f05c62d92324c64915962dc45cf8bd102b231443de8b1a8c930cdc17186310c9133ae5048a4519d6294a705c6270e6533ae0ab926514321dd452b8a41148e3144461917b0bce2922628c80f103a4abc15e9258985f45643ad9383185e2db46178b6b18a230be5288c2f19d52df605c80b716f92a0601d80a68a1f14d42878a81234d37b63318661213d36f6849855d213935463368b969a172af49cd8abe99d7055c9d28a08990b07749c04c7195721fa45b34c698ec21d6c157873e98c71ddc2ad929b110a06d491b4c5182ae11ec95882e324922d92617c47914a5301645d872c979742ec2ac4b9b82aa1d6c9298cc1262d2db65b782e317912dae54482e3153125de3bb8976961f4d545874b358a5a1cf2390c88d0e421b7258dc52725bd113e029844e95e700ec0364ae58ee632ca566c38d22b52aa60ee8aa89577221c3a54aa98eee12045b04aa78ec21d6c88c4aa3802a008c0534aa1874e0cb60de832c91d7198c4754a9f801e4c52543d355060d2a063b0875b18d129e654f8aa108be2a8a51fc3e9268528be2928acc94172b245b78bcd17662e345058b9c942f40746f684331ff9284612b824d0659283604689809417074c1cc81590e061b042a3935e908b21141f846498c92189c5ba44cf899e282a224c1db089119462c4858f0ca1282e5728c04899f2b942674a058c4e479a4c0c61b04fd24a60ad8159173523e6010830691e71d843ad86ad0e7d0bfe09482fe8f2b07d40f882b48e831d843ad85310e811cd635a8c508e0f2dd439a8bb884171d843b4875b04151c1630c84088c9b415484d83e920cd174e347916a8953020c04081ce82ab47fc0aa43c5a39e44e21b1c0eb06c60c0202fc05f07c10dc60a8917886b3186c13d420b8ba608c20aac15505da082c16d8a088417082c0aa8a88865f1d843ad83870e7e49c434781bb231505560aa815685b343d488784e282ab05548bc864d04160bb416c82db125243ec3218a4b148a0bf605d8a490c86292c31884e5215a293216cc20b0c9a05548bc8b710662085e3218a4116d613945b4874916d9055617683c505b62944254864302aa454438f82ed078a0b6c10586310a82076c3bb82d905fa0e1c50c9265042d0bf68a882ed05b628643ad83a106620b643bb81db0a82190c38f82ed05b618c417e821791f223f45258a47148a098c0ac8117042d0bf63ad83a50376190c31f83990ec20dc48c58a4b148a09ec04881a50176045c28882fd149d0b66321915105da0b6c16c80cb0eb618c43b2832f12520e9c1d081bd06ea0cac1968a4b1432291c17982130176098c0ac82c917960d62197c63f0ec21d6c1c383a1147e0d04479832e895319341058a0c842f1b041cc80bb1a161ff44658891059245ec36f87050e0e085c2ce8f5682ab0f140aa82ed05b629420aac155078a19341058a0d0c7e190c32082ed05b6032c3b0875b0c621e544c093670682295c3bb81db0a820b6c1cc8a19148e291452588fb11fe1c0c36081170176165c44881b9095205745274981874e0e840f083928f2b0b6c3ad90b7143105560aa83c485fb14640ad90ee82ab05cc17682db0c9a082c065875b0eca43ec0aa833124ca0e84575936711fe0e4c17e91a682ab190c3bb81db0a820bb416d80cb0c62295c9b388fb11fe292c47c88fd0a4a469c05d91d50cfe220c43f88c5103a496c52382fd148a1b040aa917a85fb1d6c3b2834105fa0e9c0de832a878b082c5b7879522a2082c1e28ab892570cdc5b243c59256190c105864d0f2a0f145b58b6508c241e2495c20b0c9a2dc23f2c52324210f165b886410c8618fc3bb80cb0eb61d944c0834102520e9c1d081bd070e0cac1e28a4116d62d9c23780b9072a05645438ee916d91e56326820b0f2a0cc419b875b07420e9c0f081bd05da032c87d8b650eca2bac195899714f20e4a3cac64d04160bb43ca87e521f62dbc5ba8a410eee1504321875b0c622ae485b8b650d822dac5b3874b25d221fa3f2c79505da032c87d8b6f26ce08cc5208b750eee190c0e986310a4a2d944c9899716d6475408b91a708de02e44418947145e417c3f28cb28f2b1d6c5088a0505da1d6c3ca81e1074e24a61a093668f2b0bb4065875b0eca24ac4948a0b234e0d041d383a1037a1e541c94a11941a05cc17680cb0eb6)) (q (ReplayFast.packedGroup 6 0x1a2e8bc825d23e245e2344c68b0d121daa856c1512157094403950a183aa0df404c8182a0cf179c82fc5550ea21b8282ac37522b141160e48458a007121c32187870cf5400690491229fff45e427a4ffd83b204e27fcc7791ff11b763ba84851ff2220c44288c5115a1b743a8866a9ff30774242855a9f1316a442c8685236d318e1da805b00d244ca50acc63142a091411f8e989ef717443b54f75998a18127abc78b19813d0612b916c9e7f05248bc4f3ba5ce00ac8d9805905a93c8e2f38b049e1708d41208f2285af07cc16b4f01890611c45d248ab8bce18e445592d68aab1dd42aa4bff97fe3a1a776c03504021eae3d580f89d6b179c370497192e225cc0154eab8b0a017a752c06f00aa016c22c4c639ef6318c75848ab915619aa235c63708d539de02d806e9c2b18742024e118a761d0a6fec7610eae19d230dc77508fe186a6f2c5fd0bee08326e0c2c524ea211c3fe41cb839630da080c5ad01b64bf207dc101000603ea6cecc8f037e43726a8c0db01b23f326a1c17b02fe39025ffce7107d239da5fdcebb1d6e0fac75a4ae397f6300c28f8ae28e932ffc3a48ffd07ce400a607c5ab181d34b62d190f684930b8c124485185ba2142146c857051929362d68a4c92531dfc4944d0b866e45f2675c5a71a592cde3698b369967175497d44ad8c32436a093c127095920360f7880c8227045c0894c979ef63dcc1f48f7498e3016c9374a159e2608dc75d45cf8b9e2852631c2391e1530be8928c2f084a10b42098dfc98a3403479082391d911c1e3838c51084a10b46f24c519bce10cc7fd4707a01e3ffc2138dee854f0a9c3834b89884610447c5428d9d4a2df47a0828d1bb12d465c48dc11c3a0a3477c42a7854e2d42617cc2f082a109c8224c2f9c0a103c70a42a7854e0a441518d9c96a32d446d1828f1b7d2d461528b5097372c3423c8b0a90b7216c5cd4bb980b6325a5d1c42b08623e325cdceb71f5608e478743c38ef20f0a5cbc5c50b6618225c4cb89051e48d25c4cda905263aaa5becea5051e3d025a8c293054e3aa2572c5a923852b0e2d58fbe956f168484f4a4d8b4a167c7804a0d8b42169c2d69056941708e498e49818d061a92498d2a709e924b6239847513f124a629a856891e7169c10048e78b4a3b9a453d3010532387414b930090473adc1528dd08fcb3aec79f828f1f751f3642b82ec88831f342208f9107ce3e6a3e6cf8d1f2e0fa47d547c596a213d23a4cbff07da0fac7fc47079bf23d441468edc8c93005401180ac8c373d742f3939e8aab179c33544618b5605ec607444187d60fb47c4443f8ef2229a1e1d1f90aa90d6e46b882324b10cbe3bb910118250bf630c8445080901f63ad925300f90b663b4861b04fe283404481ce859314c439e42b183ba0b6203ec1550eb6330403e42179c22410447384350862411203ec64900fa05545cd838d056e0b243ca86410c7e0ac44c08025042d0ac63ad838d074a06ec1d08341065e0ac48c5802906090b6604d87e485631e54320863f07120b2410bc8f30b2d01f6158864900fa085c94c915906ea05541c18a8914ea190c1cc8a9d02ae18c43b78a9115162a342a385270d821c0c0ac87c525bd0b2610382b8842f01f4324815525324564463838306620ac410b81570592190c318876f15862af42a38d351a161ec2164cacf042f1924321815500fa0ac40ab82c9118e45641c192990662190c10b8399016e0b642a3876f03b218c417e81590e0647645c2874909ca2e2217ecb950e9213945cc42d9972e2e1c628938e8593231c198915907064a640ec8b7517722e8c5c98399016e151c88642b18c92190c03e92991496291417e8a4082bf0fdc70740dd83ea07c4158407d80fa2a5c03e86490c8603740af84651765057e03e8ac90c9201f406e864316fa2f340ab81d90eb60554318876502be0cc419b83a1074e2ecc5b78b8d06ea0e0c0de854707320b220afc64900fa03745e6864316fa055c0ec81551766151c3b7875b0c621d945b7839902be0d041d083a706ea0e0c0de82c9973a0cac0ac870305e6443c1ad8821108e06e4220811907824a9c5dd415f96de0e642a387610eb618c45c6811714160e0c1d281bb06de0bcc0d2917d102a211c0dc843f02b60fd42888bc081bb294403ec64902aa01f45048a9d08f6190c53a88d71106204c292877303ba1d6c3b086310eca2a4433680b919662a341e0838307420e941988341037606f4545836f05e606948fa84e3152501f6164815705b211ec0aa86490c860f0c0ed938110fe214c3bb85410c622ae45618399016e350c22083c101ba2af419b807c81bb1d6c318876506820e841d38383037a2afc19592e9221e1afc9538ac480fb24c449681db2702220c462881310fe1ddc2a08abd1a161b0408b905f22fa45ec1a7888d0dbe1e642e0868501ba1c0437f869f00fa057c3e643c383b64e0443f8853103a1ddc3ad81550c92190c3b086310eca0f0c198833707420e9c1c181bb037a31c41cc80b71aa2350c22083f507821184383832a88c319b45c143c383b64e0443f8853103a1ddc3ad81550c921d843188765078602e46a1844107ea0f0483c846106820e841d38383037606f4638832b07321c1e179910f19ee4a9c2888b9912523ba2230c6310eee350c1fa87610cda0fdc5c18b8b070605c479d43c39106) (ReplayFast.packedGroup 6 0x15041f28453076a0f6c4ed847712210f962f084dd0abe0f9429f875b0ec2190c27384a31eea14246a784bf1a4610646c1455f8a8a15042af867389ca1d3429585430a8a2f742a285430ce51d3627285430a8a1d4c26e845d0e9a2f3c633474d89ca1d321edc4530fce13641ed81c50a221c4e38987170b2d137626e83e514f235dc49684231a4524b653c83e50bc224b426e83e514f210ac6bb4a7994f2108c214842b187247446934a7989ba29e48e88c31085a35ea56bc281115d29e626e8a5fa55a347a496d1b518691d362a3854517b215142a3847714bd158619c874c89bb13742a185450ac214ac3a9cbdd0ce711dc53145618a8a15042afcbdf08ee299226ec5e10abe19cc26e91210816004486192a089bb19cc2af856109ba023c20545618a8219cc2b0854317811d363a981ad036e1d3487344dd925a13742af853f039e022c668492d898647fc339855f125928de12d860a925b4484205808b125a109c616492d884e16a429f8c09006e073c8f584e107ce3082339c4e514f2130c339842518bd19ce1db855f14f247fc5f084e909ce2fc433985330b52140401b91eb084e0f9c4969317184124b626f8b4a8ce70f942f0854108ba24b493b8605146e2b5c3394bf189ce13a45f08a790a0213fc2af83b707ca178422e8d6f17e22fe43028a370ce717243394bf9876e2d2c5f8c54109be2b5c69983e713b52f862af8a79225e10942138c38925b24b44ed4b4b8a7e190c3c4876a95af171c365859694f312fc2998d27085a497c60e4673a08a4bd22afc5830abe13fc200867309ca47fc21684250b460f942a38541097e130c27484e70a6614c46918c1d1a36311c53c8ad717e2440495280f70e4e18b4119886719fe2d2c3ed82af040231aa339c3e523fe151c2a28d831ae212fc69385a9254a217c41c867323d600041e98ab51a7919ce1f3913d1a79157e2a1854109ca2fe21f2c5430a7e150422e85d917c2196c21292b5258e4b5c209842d1a2630741f284df0ce6187430c876b0abe183c2008bf997c611dc535467389c214fc897912108a2140c0e7819524bd0f9668985450a820f94890852b0cee2fe21f2c5470a8a15042c186190ce610041f28bed0a5e2a7a339c5430a8a15045f9867317e94b6e06b92fca5af12fc963cbe10bc24b5c5f08425258d4ad65f08425256a4b1c95a8be10bc24b5e214842d2186011c61852b597c2109495a83eb25ad4ad65f08425256a4b5e25f8d0ea56b2f848ff842507a220f43cb84b1097e4a9468d525b808e48c25f0cbe10bc24bc25f0cbe11a4e47fc2ce925b23d600dc62f8423098635ea92dc4231ae234262588d7a8c2f151c2a1807f0c2e0ffa5f0c5e107da4bc46934b7b8d064a9442e88b51af11d9e01f87668bc347fc2bc8b7b0b6216e45f085e11b06320c1f58d3d261e010402d930d1ae2131c27492a518be01c4433803504664d2a2f0c5e10b6210a425f8d768bc316e42cc8d0924b612fc2f0525b896612fc2148d6a8bc31a0c952886710ba1f6c45a84290bc249262638c588bc300d42f04d09897e10a463e4be196f634242d8924908ba19dc32d8be0a49316c422e8cdb0cee198c5f0c5450a822f842728be69a132dec2d88d09186a16c42168d829a132dec2dc85b11902360c2bd91ff249205cc21484131aee353c9888199033635bc62e8d090e4e303a924cb7b008e16c46c180a7010e104c6a74b7b8af647fc5bd92b51a4e10b42098c1d1a26021c9888d1b2492217445a857b010e4c4468d925b150119ce2af8672a58f10a468f52b596f6347c955c4291a4d2dee5bd92aaa55b10946bd52ab884a108c6bd4b7b884e47fc5bd8599255a4aac8f58037084a103c62f8d532563066492f52ab8a2615ec212840f25554ab62128c38a3d70ef48f592a4a55735ec61c8d53262235c2952c5430a8a1a0c24c5277884a360a5bdc57916f649dc1f683e71a76016c98684d91ade4a942a286830a86126443387af025e051c62e8037267d4a965798427186949de5bd8d2307d6343c93b92a1983a10b469345e18bc22222946d38721e549de2bc930d24eb13a4937c05b15e5497e01d9231810e029a5bdcb7b1a4e10b42148413183a347c9188d12a4b7066c6968cfea463021c2bd93111a36492443387db1a4e16cc6359231115e130c62352498d06150c2a284a101b6311c91bc0430332029a91ac087005548c614c8cc8989b02140154b7b87ce16042bf857b0af2109c212840f187234f46a9912f08a200ec02d8b7b2242021c0158c4d029a01b28ffd23123fe34aa918cd890852486625f8d7e87a3151c2a283d0a423091469252098a86151406d849a81cf039c01551ff884a36228fcc68705ed47d63c083a0a3cf16b49b6404b809616e486051cf8e4e168c31751c3a44215e491851b7807e2e028c7c6c90ed51ae635c87650632084c16a511781224df2032c065222d17f62fe85f70b2d45f63c386430ad206fc22c516b80264d928b4c015004602a2852d0a5046144e6263819ca24f06d40665125a23228b404f8a18a233026c04e8aac955f027455751178baa0f82886c3672519437e32290dd21be0b42880c5830af6182a87cc693060543de2d592f68d2b3edc7d184211ba91a4634a86910ed543ae3c491be88730a5c9e482430871437e05e827ca1b7054464f46f384b21bca85dc789237e))) (q (q (ReplayFast.packedGroup 6 0x13fc7e385bf0fa61e4c2f890ad00bd08b6223848a80bf3f0436d84c11fa500360e0843308423f242168fcb001a3c6421a8fcf1fa2017c2e580931eca0a7c12a82fd0032024411682d30cde2e5c6a142fd886607040068f1900b20bf2280c61d0a02102a17ec43303823f440068f1908423f2412a85cb045a08bc17e832489ff110c0324325a22e2cbc20342fd886607042108fc9086a3f3c2168fcb1fa234e40068f1900be172c726802f19c613dc27f85011aa23f3417e84450aba124c338876b063e463c7e0860b0b66348475f8683093e218c85e42fd8a0614042e580e30e0a123424582d30ce2158c852876b064a073a02fc44725c100360e084331a723934017842d1f9610d47e784211f9207ac17e808b088e35f420480e309fe160c7a28d511f9a017c03c83b11f8e014c00687f11ad90bf621981c104260bf42b58f4508423f2421a8fcf0c42024488b850118c2434c995827b07060dba2b5c433085a07047e584211f920bf4222843b1abe3f1c02985c3075a07ac69c8e4d005e3f4467184351f9e01e437486711eca33643f8883f001a0f6406b8d5109a613fc2b546e980f210cc21681c11f9610847e482fd088a10ec6af8fc700a6170c1d681eb1a7239340178fd119c610d47e78f6519b20af43f887ed107e00343ef83d901ae35449a284d309fe08cc11d84af0c1a3f0437a86908ad71a4425742fd886610b40e08fcb1abe3f1c6c084211f92038c7a280790526014c1d681eb1a7239340178fd119c610d47e78f6519b20af42b587f10fda183400687df1aa24d1427f823b05fa38543748fc09b03070421984211f92038c7a2807900a60eb40f58d391c9a00bc7e8842d1f96338c21a8fcf0cde3d9466c82bd0fe21fb400687df1aa24d1427f82330476101470a8fc10dd244026afc1c108663f442168fcb19c610d47e784211f92110c8c3801900c6101c28181cf0ac6357a6bec08b088e101a6b6ccd91ec9357e219842d0382122c7e54d4f8b0a15f43024d4385da3c0c15a4d398866070421a84c31f9d15ae03c823304aa096c78c8ebf00a60af4018856a8383070421a84c7097e393a5edd3750886430c0078011263e0f820e0c435084210b45ed80110382430c25f8d391fbd070625f8435038213147f541c1886a2f6c2108fdb01223d1c1d692f10b7216c47608fe91a3a16fc3e881c10d06350a6a6c44307c12f6e6c284bf086a2f6c6a1c4b31fc92f6e24a80db097e13148658bda9a733f6c9ba8fd697b7108421a8fdb1d823fac7f2840b0d06347427b8bda9a4316bc2d88fd29a0f1afc75a4ce9868e4b520c1c15906f6060a5b5cb6b21e910de008803b007e10da66cc2bd19ad32f61c683a498ff153493c48738b0a15f430545e18ee246320d5c1e10bc1039e34180db2609035601e80e6819f033c0d580d48e5b0e5c08b87c68d3f1a7c312872c89fb156443984fc98cf10648684c4585b602dc0684c358f120e82619c46f11ad301e388915a856311ec1584bf1871a47d25f0c7711c152f7e17186390ef23fe4242939e937b07544de4815902a38b470384251c3d2f764d48157135641a44d6442b885610a47024bd781be47e25b0c5a103f9205640a84270866424a40ad05b085a413a3e4c7c9084e10cc84747c9a0ae10b482547918bf618042cb40ff884a03fa303c42708663be229fc5890b02181a1fcc57907c50b5e0fa82d68797469c33a4219985e157410b41cb8f2208620d4c443227905160108011021d03fe1dd88e9084e108c713407b8dde486a03bc7770bda0cd410a917b16c2230c0d492cc80a331241d387890c19013e6a18d8d02fa3722024c0511a420f2c61b807b00a234840278c7f0796012401b8c370bba167c1d583bd105a01dc0e58d8117be03fc6a693bb197a07046be407780a234842a5854f07f201dc203814487f30144690804f18fe0f2c024803717ba0eac0f5878d27aa014c69c43cb809e31b463f4051809e432c63f404f80a2013c9e58d4d0a92153c6be84130912357a028d3a300a234848e8804e828b353407fc4191af901ee1f493bf1a7101462a4854f0916153c027854b00a244dc6a64051881e357a027cc33009e30d4690404f809e4c245f0404f8a96153c6228d21009e4ecc6a6404f988a348402785ab098a3602027cc33188a34849df8d3900a213140278d8080a34c240a2404f97be2fc401881ff0fae22943ec87ad0fa221743f5807b075a07a460385490a7e153c5ee800d07f24bf407f86a521ee014c028804f1a0e074c0ba87990f9206e443f881f102a2c6c957936319d233dc9d691711ada32f424e836107962f5a622cc33186b10cc6be4bf98b5631144c04bf19afa0a6466c4bdd81b603645ee4be1986e090c66c4bdf8d0a1a0c5eecce9275a35b224fc683093d15c624590bb091915b602380a68ad715c42b6856b17b3431c132457183fe2f3c3e885710fd609925e7d35703fd2d2e3c4867494f332cc062806494bf14940eb91e493b7059c0f1852f033d1ace0de83a68d571acc355859682df075c90e416b82de05aa496c03b24691d4e30592e50c0917861c5927087b70f6c26284c10bc115862f685608e9b05c438d836e8ce7172498645e194be108c955416b82d600aa2afc33721c913760e2851087cb05c492a43db8ce6150c2a08bc10ce6151c2a08bb308ba178426e86730abe) (ReplayFast.packedGroup 6 0xdec4d5854701721e643de92de837323fc77281b9017226aa0dcc2e5172223fc28981b912421644014830713460ea60f283430242360419541b99dca0ea45c881b902b2269a1d4c5410a8a151c4f0892309da27720dccb9103aa3b944a9888b124231240dc811102360ea438e8954875324944d58c33136906e61cb879903721ef441089a71382237c1cb8ee505760ea4381837b0306496467b82f51356055c3b786c11e1643fc449863b1dbd254e1cb81d50f8e044408d895312ab007c00b806e924b046c27689ac8e3b0ed41dc892513da1c74929495392420ed41dc92530eb2138c4d642e585ca25a238ec75909c50b9647f8ee50e3a42ec4aa89b502e6009400b80a50a2626ac04c81d507660edc237895305ca373c6e584191bb1254e1db83b912c20df446b88810f7e060c621895307ca25624aac71d25ca3b0238ec8ff02e6009400b80a5013226e41748dd90c5227021d2c1730a7902be0b98025002e0e94052871d12d2256c8c88343015e164401480250b1a0c144aa495b8b2200a42bf80250b1a005c5d68305218225567b2827d05191c760b98025002e029438e4949a3da310a38ec7810afe00942c6801707420e1c13e90c109af0a344b443a58f0205cc2bf8025002e0e345f883a5037e135c86e91bf04a6083c52644d782e6009400b80a709ae3b941d983b7091e30ba26bc173004a005c053831e878f0e348ac431f87660edc10c422f91fe3ad48a8822f1fbe0d1c760422f9fbe3afc2c8801f004a16342c383c70c8a1e240d590b704fa1c7486f82d3045e0c7c8e443c79d7e3b941da83b9078e0e2c6608b9122b21db43ac878509ae25544ae896112b2254c4ad895f0a8e02e431b8c1b0e020e540ae81dd10fe221c44887990d7e0444271895689af3afc1db848f09ae25244f989e5259627ea4a4c2eb1f8e115a26bc3b713d227dc96589fe878f135c4c78a01078e18ac4a444d79d7e135c1d983b71fca261c1728b9b22513f9675f84d705d6189c4a4c3b3076e3e947db84171f25135e1db83b912ba25844ac894909ae18a47d28fb309f23eda7efc1e1073e16442bf83b3076e0ee47ef86b709a2065c10b4fdf83c24ae27edc1e1071e46227ebd1bf04a6437a7e7c41920dd3ad60128017014e3ad27e6c38d0e853f261db83b927093f1e23d846513c13f061fb89b09ecb1e041c3924b23153d1e04d81829e8b122c33d4f4384c20d6a78cc19709a13c2e1bd87329e07077406987a3110a3fe2772c64f076a0edc062845a8387070c0de819e9d9b190c2294ec1803e005c0364ebf82ce48e275ac3b3076e085a54dca9b13760b1274dc0c50e892e6e012801701512c6e9dc910f01d6436257bc3450d920cac0de912c8bef15e42c285f7079529e623c862707850bf60ed8b1b2566342a028c05121720bf403981e50f1221161a183a680a3014417e87e71d36489c03987890cf213b424547e7a416489c93e42fd85fa173e3068371989201ca17ec0510da60dc41e082fd244e01cc624919f0f16118c2e742fd8da60dc417e45cf908a2c0a17ec05b00de010401d801100e6482c03285cf14f213b424987e705fa2bdc586ca6f17352bde24981e5219e140c474484594422c1457f815703ba2112369c03f1ced0dc6039837109d2482a1b8cb5500e501461b8805b00de00fc0398cb316aa01cc86d81e500a10dc60398c4902ae01cc1b88a1f086f1e248cf437180e610dc1b88b02886f288402d806f086e0f0458686d309022bda586ce9b169510de01d9101086d2bde0ee86d3108a2c12369cb0d05c62bda21bc03f05720e0c21b45d18ba21b4c9864ea18686469203bc6c100ed21163bc85e710892d560a88aae8d8f1744363930c8c3f187c1b3827e955f2abc7508b549d37190c5dc4e4f822e0cdc9514d6d8b5a35b26c0c759074d1a6e3ab869a8e0b489c3828d809c9b15ec9994e15a21a0e743b54e0b8d8604648fe92429b0b06fc3ad82d29b03038c1684a4d814e0ae2506ca0d149a3b942cd8ee29afb0e2c8c14d6d807235b26afcbc908f6294a331cd5f0cc64a126b6d2230779357e825866120ad354691380e29a871e049bc4d39855243f2144c2891a7131360fa805b076a00ec6264d39857a185463d800704c9348612b92ec99c70e3493147c98f9238a43e48ce31c352e5e2128b9699c71f242128e02972f104c82143258b160c925aacaaf1d3608f47664aaf84863c2a471c64500f9218e15c808505650d461a8935d04cd20fe2d68b54900706947b347ed80da00fc12f47df83ae14642ac46f588fe48f47ae46e98bd61de423f900085430dd41508295167d0a864718ebd054237622b1c2ed0ce904b6369812c85273efc6ed82931e850c96136917e83832abc519400d838210cc2108fc9001a022c0478ce300be073c09f8ed280bf0534769400d838210cc7b2805f1e3210847e484351f9e1404006842d1f96158c9e48ebf0ad63d1431080e318c2111c192456b847a197414f8cd90fda200c9a94563801a08f432e85c10b3610cc21681c11f96338c21a8fcf08423f243e887d30fd61e3c3c98cd90be23d1436b862101c64c4c630843b088e3f1c02983d909a6157427a814d240d0c96869932b04f60aa41b7405f801a166c210843303823f242168fcb086a3f3c7b2865d00be46dc75f405f9eca4f24121805e85fb102c192937e80bf)) (q (ReplayFast.packedGroup 6 0x1cb44d2835711190b5e18a899305ae1784238848e862b11bc4a6899325ce1d6c92986ec86270d541898315232511c60f981f5222911be4c981f303ea44544c982d70a7e1824238891308de278a304c5810b1208cc0f881f30c12216a29fc993046617840f881f303ea00544fc847110b6471c624853e88e317844c982d708e21bf448844718bc2264c16b848508e2277a37ec46d12110fde381851b07ee1bf216bc0c50c9e0b5a3cac75b251517860fa81f313260b3c97381bf01621d6c3189115244e07c43da8aa3251614d43ca828d1306249c47a82ed131a026c0ea847d0bc11ed63ad848d0a6e15a23d8c1f103ea45a414647ab83e207d4146474b94e63b72143c1f103ea1d2c3d58da3050e3aa23d5c283052e36fa3a5c1f103ea3ce238ecaa30f291c6e1c683728d670ca419387590d650dce0f881f5056505c60b883728ddb005400e806c86970d2c1a480728dcb136490546bf806e16a48b145d18dca1bb43b54591810e491a2c6cbe915a6147c5f14587a41615fe2e883cc8abf22bc01a87aa8aaf0104037453b8a762e247d1840f1f1d14ee7d08fa9082e3e321f2c92f136614644d7404f809e46c21b9c1f703ea1c6c1b943b983ae148c23d809b17950ede55180dc876b373c7c584331f490ece2d483bc86870d245f843358692180c12f4017802e3124760432f817211bc8f0874a85d33adc69f8f8c830b02641318dba82bf20643e940af8ee6475203bcfb718ce3e8a012cba101f9007e3ba855e802f055c76084e9004a26d400b801f13ae061403b890b03ba321444287a3015e266c1a183e51fb625ec174893e80ef005c01289b51d8213a44eb801f138a161c03b89dd0d82275c0c2890b03ba32140af80b9110a255c3d180d3123627ac3be88e31e8901de03b81858902242a03bcee5133601dc4ab878124a5057e2f68335155100a60ed9198804b13c47604017805213c44da815f08e61ddc0af88ff258a22143d1801703ba02746228844802f14ec47b801f030a243c3bb8029004a0ecc00b83b70a2a154c44188c5076a0cbc82081d1014e0ee41c8878107461a741988c12876b007c01484f102be009400b83b48a77057c00f802909e2009400b8557076b14ec26080a7076a1df42c3857f07660edc2458c2e8aff190c33a43b587660ed41db8ca90926234c0a887491d4e1b6c838841b2095155e0ee801f00520cbe1d983b7042e009400b80a70152077c197839106624622197c32f0d3a3f321f2c1e50f020e341d1415f8052007c1f28907190a22143d181dd030a27642788025002e0edc67189730152027462289991dca122c0af89d487cb11ec48343b987660ee4085853b09a100a60148920837347342ab41858a623f22014c185002e00a4087857f2642007c1d983b90a6a134434e89a911fe21544d58ee50372265c4dc82e307c915fe00f845d0b1a26d426bc53517a5061600f892109ae15fc22e8185136a163623d88fe8aff046400f853b09a615fc4da858d1ffa23fa2c6c9a90f621ed43db8869115a232c5ee8ee50372265c4dc88ff0eea0b8c833457f82320ecc1dc877703b60cbc8cc869d23bd135e1988fda87cb1dd4455401f803e270218fc3850e39007e0ab831f108a13c44da858d0ede13a44d6854513520f9446f801f002e11cc920887f111a18e44dc92e500dd0c7e0ab84d70b2215fc35b83b50772248418f86bf066e24c44d1431f80520ecc00b83b91eae043c2688925063d1afe4908157136a1afc27a43e5876e0ee438183e48d7f1dbc1da83b9254e268c4d48117128e23fa1f2c701134e0f944d8458d876a0ee435f86c11041135e4b4857f002e135c86080250b1a02bc13d8017015a0a323a9c33902ad135e2bf8017218200942c680af04f6164435b875309ae0ecc1dc819b1e311d4e5cd857f002e43043a980250b1a02bc13d82a712d11d4e012858d06ea02bc13d896906f20df44d38933252a1d5c85b45878afe161c3a9455f8bce157a42ac1d910aa48324aac37b235d254e602888092a31e0465e4925804a005c29b80a692470ae415a838304fd246e17180af1335237e1cc8845815e265a0e3c1c70ed520864d192a713591ef62d693888f771b24194471d82ca0daa2cac785074114e62d681fe8437170c10d43a98df21d7c39f42e981323112117caaf142906e61da83b70c86121c22940af9dca08bc28988ff015e06e42ca8933135626e431b847105d22544175871d11620ea47ab8cc1136a1e149d085e902ad0ea64dc89ab0c6e009400b896918ca270429c83a88e3b11c405c8513110e211c030921f136a14bc7e042e991fe26e477289ab08e207842899151258227040ab86c10e3a25a417486291dfe3eb238ec7711dca26ac31b854717223d5c4d389b525d221fc03043a9891e02a41d44595861624cc3c4858d03c206ac85b8c8f21be3f5c2ca461183b218420dcc0af037208ba1d4c3b3076e30ba0dcc1b912660ea44d1834312410ea66be857f002e43042c88029004a16348c1819b070a09f4183828d12da0ea448d44ed83ca2112172c1e1258106e609789a3175a4642057c22f11fe02bc1728b91037213b44d1859100520c1c77283b507724a9c5d68af703aa26ac4d389ad12a2055c2a380b9072a056408c83390f7518ee049818289db06e41728b9111fe3b944e089a7022e0e5c0ea851302b2) (q (ReplayFast.packedGroup 6 0x24f46808938804f007409680dd11de009c1c78916804f037416b838b070a257c47a401d91f604b40b882a7004605cc00a80a5003a009c4ba897f0136075416b80b705c618e42c985810b1e1624068879d0f4a214c4588d010aaa25e4275898a804f075416b80b705c618e404c89bd188a27344e4879d0f4a214c4588d010aaa272c27589ce803b009c00e8023002a1eac4b842a781ba0e3409689bf030b092416b417181ba0e0c0c280dd02e20e1c4c64171830a0a9c0ea82d702e20264622879d10a60c544f38d0313e90c561c380dc854f03741c38916830b04b40b882d7030a09243b880dd06ea0b5c48688f50e02147c314915319f504b609682a701ba0e0c4d242a791f604b418a896101ba0b5c193897f139a250c04c8171070e075462289f113fa1e7c0ad82a70f7e4282193c023062a005405282d711f604b406e837503e207d40ee8327124e24dc16d8171070e25044a28b7d1ae50c9e0ee82d7064e0cd416d8099188a1e8c44288d70c7a27241ae8a9a8c7b03740b8838713e90cd64b7817112f90c9e4b281dd01ba0dd416b8099129231120c2c38301b904b618a8961125e26cc47d812d0e361fa44df412d862a26dc4b081f1004607d400a80a5030a2154096885711e904b616b839903ee07c40f980b705b6249c4ba897f03aa05642a3833525ca262448c87771d5a3ba40964185830a0c544b080dd06ea0b5c4778909122223d40eb815904c60b143fe87f7110e207c91687470ab5061618a896105ae06144ef897f1286098c0ea8099058a26ec622418580460c5400a80a5069e0b5c0c2892f06ba259404c8a9a830b0b5c0fa893b030a25d218ac96101ba0b5c18a838b070a0e3c1938917131a27444f389fd04c6027454d432781ba0e141c5831512c218f44d980dd070a0e2c4d281dd01ba0dd43818327245625d2193c2d711da1ff419382c491db1dcc55d463d81ba0dd416b8909122223d448187730e06098c16287fd0fee221c40f922d034e156a18ac9b712c2037416b81f103e607841c58385071e1e2442a9253074e0cd41a0896505b6242448b891111da245448080bb0c7a1dcc0ed831492c325ac2c080230b1e005438e80a5081225824b5c0dd0716008c2c78969881245a42c0801512c3430c10c495f90a2240a4aec8511399018e0318c9292b70244310827a8187030c015410d8a66059c086495980b6155a4abc48503ba478a12cc259228124fe2d582451af24bcc0fe49358002002407e45178eba1d6c0e790a70242047c65b8230815f1c0428b888d10fe02ba499c7650eb61be2472c59711ca1812424c52114f117362e68f7a8bef170c02982bd07b221249a24017802e17da498c01724750c9600b832481ab005c06a4791802e1e42355c0170d5524b600b892c8e27005c38943cb802e0f2a0b5c01702d5249600b8f3a82c7005c0b14921802e3792427c017109d17f600b85fc8a1f005c2874115802e0452325c0170c95247600b90ae9237005c8314109802e0422082c0170209244e00b8b06921f005c8d3490b802e45fa02ec01700b9241e00b91488f9b005c899420d802e0832092c0170249047e00b811e8257005c095402b802e00aa2cbc0170b2d0b3616682b50f9923fe14b82991c09203606c8685101907be0eb81ee81ff117407f48f78eea341a374c1db0dd10b2638782c891e3168461f48df8072479a17fc59305fd14e601c8538919f1e2488548ab8b424842434c24d2385216e243917c90ab23c416b43db87b6314a422c3db19a520861ed8d1690330f6c6b0481787b635723fdc3db19311ede1ed8ce68f6b0f6c679475587b632ea37dc3db18e919261ed8c2a8bc30f6c6b1453f87b63512237c3db1ab10f961ed8d66878b0f6c69743b7802e0aec16b91b287470e5c8ec437d83ae46b21bcc1dd179507be3b98a2e822707bc08942ff8d9a0bfa1bbc28107890dce6788c8885170a2c9b7436d866e34d21b5c38b01b90d7616b89a5064f098c4b2428782ba0d72096c979111604b4396896a81bb03748a88373050e259218fc519119d0a1e0fb81f501ba46ac1bb8649050d0a9e18f8525054d0c7e4a0851712850a9e28f89f083670f6c682410d83be042c0cf40dd85ae07dc0fa85e1064e26fc06e810d138e06cc18f89c306e625ac314837904c63d420d9c9bf01ba178419381f103ea0acc49a81f1004607d400a80a512d60df4153410d864e49cc1db8935074625aa06ec5e101ba30d44df89b70ee20b5c31c915d11f626cc05b81dd090a0e843c28157021a33a448e410d821a0c5206ec9bf0bc20b5c1cc8347069214fc31c877111f6055c48e80b70d82076406e810d134a1c0c1b581b30eaa224c3fd881722ae0d4c685436b85ae18e405b81d905c60e6466391d8821b0b5c1cc81f703ea05c41b6836b0df626ba06ec8fb137e0b5c237892f06fa0dec4b289a502e203748ac83e5012604344d9446f83ee07c40fa831f056611ba29fc9b724e60edc497896507470df429f432783ee07cc1a08329064e1d640de83a28df71bec0a9854323b11bf61a48594834307840d0460983ee07cc75045e1802a007403743b78f1233041db453f8502008c00a9273014a0a1a238c1e523110cbe3bc832e86ef25944d28377125d11be4b289a506f226fa1aac2cf0eb606fc1d343159d5a220c409888b10fe15041cb86c11a16) (ReplayFast.packedGroup 6 0x38c617485392664b8a14ec78526450a6e429829d053637ba429cde3053e3fd214bc56707550a0e14b8853050523b600d892491cb071442ac1bf033d1d2e3af87570df10a160ca818d00e10a0e14182850e950a5e1418b3e852b1e248dc4283852a0a641418f51052e37e4429c28119b90a16142829d1d5d21460a5813d0951211e09f814d00e1208e25480a88fef0a048c180aa8fdb017c769813f00e1058e0b180708f63039401547ab8e4a1cac7c347a982ae24ac544431b863607ea3d2c8a710463eb23cdc16b0a191dae38985088ed31d643b286788ebb05f43958ace8e3b0c2c10d471194261c4238dd01302f637a238cc5ab1a491c466e38f7c8e034b4c99540e981d201c2376c02112611b8e7648f77046a3c82182cc490c1905b611d82411d3d05a621f8304827705b40b4802a8213010c09d8143095204240538187075510566e58f8d082a3e2a349cbb90881155631c82e30aa90486090807089bb077c867806902c51006200871709ba116a084c0150952010c08480a68d23071489a90a90c8e1162344c2ab22c119f634180988ca300bc0bd90f28c7b167485f46298b524712304c7771c1a438c72745ef811a01c22eec6c9266d101e381837b14bd018e20484070c3a1432024c04900c5174602488e48b2701242e8458f809243e22a7c0491c291536024867c828301240a0454b80923dd2254c04909511526024869089b7012434444bd8092480225dc049198910fe0248692880b012494b43c98092244a1d5c04923ad0176024805c874b0124483436b80921b8a197c0490e31038602480e0839f01243b540718092073a035c049030e2bba024c58f009210942138c3b081e4f2c6aa40498b2612f4035804918a901ae03884bd00d60a046578c7706d633d41208cd480930cbc02484b1097a356c06d858f006e01c40358281195e31dc21f8d6917f21c7c1d240718b1e12ec61b93c527cd01ae2c9854f0a9a12ec93e858f07560cbc02485490a9612f46988c55087e00dc6b485a90962356c34180db080a13d436b90f70d4631dc45a803f0b66096c42e807100d6026424f8c9b079207ac3e7840707f6351a202c4bd0b26315419780490962356c06d843f1ad21a0c2c785a9006e0eac2a5854f025e13cc47080fd18ee1ea401f85b304b6217403891010c16127c64d84050b7a07ac7618d46874b163c2d6832f009215242a583a5106112ee2c783bb065e01242a4854d097612f427a8147098212c409784da897713cc9d383310dae163c19780490dee130c61b84bb0bba167c01b83bd105e1e4c2f785490a9a2e9c5d492d9151d173602c82552451163e2c7832f097e01222c9c32f098601222c7c7690eba15242a7858f17522e9425e8d1908da19e45d5458fa77e34442c78c3707d612f468c458f86d64e9a296c7d30f264d0a275c5a92375136e62a8d691ab62b9468c44898d0a0c3460590d51af111963cd821a88bf003c8aa443f865e1304024407180b209548d484f300e1107e1868bd6882300f408743bfa76e10321b5c1510a92153437b84f486bb00d45054027910a1e8c0134351807602a419ac01900dd046608c8028865f0cd42a5854f065e101219ac3350a92153c244835c866b1da43ae8675077e153c2a58351080a0cd48e8836b1aa90efe2a7854b06a2101420e841727460cd48e88d2886a31d74197833506a20dac6aa84171a510dae217841d1a290d761ae8429083a351a1aecd55082235921a8c57b0b1e162c8e883ca866b0cd461d841f1aa90cd621a841d184d0cbe2bd854b0a9e44dc20383bf065e34a421a8c1e865f10bc2188c3a862b1d9497142dd8a921dfc38885cc854f1dcc4a342598d864d3210ac151192d01d6156819300e906163f6807281a316cc12c40a58d0a168c39386150d4a22d43f5880706a1026606d849c8047148428d8bc0803b149c564401583ea07cc0f882d7002a23ec16f82dd12ca00744cf82151e0e3a641478f14803b1824376401591f6007406e802303ea00540c280d112ca26fc1c3838f06ba24bc05280991b75034600e80d0830b0b5c16d896501a31c6c4df401d929a007416b88fb05c60c544db401d91f625340c282a7003a0344193c78921c103468b481f103ea034423e8b5112c90a9e1538315a5ca1bb2153c9b706d60a9a0c2c18522d207c40fa828d12c9061600e845d11f6061424382d7016e03744d99291071624ba0c2c9b705ae0b740c2892f062a259442889a4862b0e1406e42dd86d61c72153c2d7049224ba131c4351f2505c61a3806c81a31ec44c1402783ba034200ec01d004e119423b89d2825b07542938f46804f242400e845f12090076096802704c60a9c0b8801c854f037416b89e7071a0e3c1c38975127626f44e44263804e04b400e80dd05ae242448b838f071a0e1c47788f51206075c16e8263058a1ff44438f5c804f23ec096801d05ae18e417181dd087e009c16b8525050f02dc1718956804f18a4013817185ae0b8c0ee832e804f037449d838b12e90076013801d025a05c406e82d713fa250c1c5838512ba25fa0b8c01d004603742c78171071625a20b8c71d03e2008c0fa8015014a0a34493402785ae009c05b812d05c6007415d86530ca203741ba838f071a0e1c3c089431276249c49b8549050e098c4a08dc122ae1c3c29683f50ffa1dac284884709b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc5ca835b158124c60d18aac925f2bb45a385e9168924ae2d0926d03fd249e1c682b886d3290c1838369056d246e2ae826281d303ac07445ed82ae17b457f85e9175517b62f68f229217186420542639216372c1318f8e9217242c21784311bb1242e7db84331ba90d86146836105410ed648583b48c0f3b843038da891d7256c1c1932a8c33186447549098502242248cc4bf081612cc286427784ee0a3248bc24704823bda37cc3e71cf11b262d092fe88ab1be476442e18f0a330216fc2df160a28841718af485bf0b8416f82eb16e10b8652982e11481114e22a8453252606fc0e482d8868b1e143648344922b110c98f8ab492274a4c477474d8e0a1d32485c90b24f63762485c4190842372a35fc90b1f223ef472386bf1ed524461b4933d0611243659791851d35242e11f8f091e1a38d435f8f168ecf016c3b348a382ca09fa3a6d1170e9a4caa224c6c1022e1122413c827114524264ad828c920f089437b465f8b42090c32f4345868a2a82482caad16620dec5904279828e09e23f2c09f0fc9240e31591a09203027c9a94555813e4472241c4830aa923e697389308ac7027c2b143258af60c92476c0151235239e00a890a85e3027c17842ef813e0bba367c7750d9d137615584dc8c8f075c8a144018c8e100246fc09f11bd229e1b0857d055215ec47c827c83d7077c63141cb83d6072a3a9c775256d197e04f865e8d3f1d4c58244158eea1a7a08ac1f702290bb604f82ec86bb17041ae429b853610547d0841b1ba121963c4919c90af00ec053833580220cd2078c68f01e1214e3378671038d213e2178fa88fef4d844328bd6824b0cac57581248e2b1c546ec92131ba11c5638a8f8d08663eb238ac42d084e3e4a37cc24320191bde575884e8de71e0c37c427f811a09fa29ed36b0a791bb63b989530ab11b8e83c8b328a9315240e740178f06005a0f7c37b03dd153e53f938d165503c634680f082db1b8c0b6854e8dcf37c421a901a8d97134c9d7458d8ee647a2197c6cb065d08be0a8822e8a9f3adc78782371eed152e047816b08190e96830904d07d2423a1bbc409185d0c167b88eb105463df2152c5b521850a8604f82a11d6637241528f8485b72b842c6429b882a109c2078dce8527027c14941558b4e2b0a062cdc5001a3db205ec1d91439027e06280bd05b60c1404f829b05b6312406280bd050205543c48679220207941d383772176495a1bbc141239602348d142db817a01ca14dd367017b031405e86f7018a02f430085fb06ee0b6c00a809f05021c542a588570dce45e417289010c9e15341d2829a8a9702f417286ec817b1fdc3c580c506ee027c14088530a9e215c0aa917904a60b5405e910d0976152a2a7c281018a1fdc37991788a97153c5d682db0a9615f427286d48fef0ddc16d80c50e2a1fdc429c28102aa0ddc062825512051fde12a922712011c561408caf01890dde1bb82db818a0b6c12a825d1b39032e27486d509b6032a16dc281018a1c54657825d10ae284c062825d04aa180c04f828125ca3b4c13b83610d660b6a3a2c1e1191d0b6e93282db0f511c56140809f08ce04fc37681930076208a376c28101551b463ba86e08d9f1ddc3b78c028d9b16a42d688e71e091b1e2d784db0d6d0cbe0e7832f0d8d1b1643292f88423079425e40c5842203141408a1f00e61e2462481550ce9084604f82810422119c01d8a5d108e0204054446780761b121b2cffb0db6413a13cc45f2671084636680c5013e0a041088857169618fc13c835922760d943f642118d9a0a0412b803f0422214c23346cd818a0dda362ca5d1da62bcc43e83aa86e70dcc90a92671dd517763be867488cf05545a54377a68e43ea14fc7850bb90a665708ae2818b0a0414f8c4902aa0b9c5a580c500a201bc1bb8557007600fc14c42e780321b1214fc0c500e50a66233829f05320b9c6d240e181c20f22363c7150b2d1b1600788ec8a9331fc36785968a2f2a5c19b8b8c877306c41dc436782a2097a173cda707d236b2062d0eb01890a760ab8a9d255e2e4a14dc3670725032e2a484d0818b0a04062829b007e093416880cb21810a6e062809f05020a6c1c2803f049a0a7214dc0c5013e0a04025851722f21b149138af9007e0a6c14e83b7039203041b082e7030a1244231814701e212c447446c5849a031228bc09f1a72031226ec0451d450a7615d82d7218215ec06586ed04f90a6e01f824d0536430213ace070db6380a112c6d10d9a165a062c2bb05ae027c140822504be45e4110821f018a0a7442b82cd120209d462487851da601b48868041039e1b1436387450c42466c35585ba84eb45e44808a1310ae2eb415d82d7013e0a04991925303ca01a43c082750726461426e87e70e8909d615d82d704ea0d9408f8070853b00ec5798a5d24a6079428b422585020d241a38155044a0944913890500da01043fb8b57053a0fb42b888a6920b0a040aa890399ba0b42480c49108c6229a47fc737039d031606282cb0922118c7ad48eb8c3a073a3fbc8ff1d390a769228baa850723ac874409f85060a0404f91448537032c16a409f8502027c3fb8a29050600fc860857b04f633a4769409f813e30d404f88f5013e1fdc14d821d19d20a741d047f78fee027e12b8282813b027c04e8a1a91f73a9c6f348f5873e0e840df926891df) (ReplayFast.packedGroup 6 0x13404281cd07f23134253806c8f233fc420c8fd3083a3fac1958ec50b4e12ac78e8235013e49342658e528e9b10847f844ff9fe221542558f1d057a3d2c15d84ff1fba1d34156895a89ff3fc420c8fd3083a2782255c9531fde3dbc3c88ff109fe010402c81f3001a4bc46f0857b09563f7420e89e2894f04ac253810289ff0cac7628f6f12a63fbc12185a1013e3f4c29c87d30f26106451f8fdd1fb2109427f8fe28957021c496912115e6497c255811f0205254e9848fd3120a37842198ff0920b0954300c059105514b62d0852d24990cae19586011fe20abc42ac00d1bc118066578fef1ede3fc404f82ed0cba2d2c596432b8656117c7e28f6f013e0e7c1d0918323ea06ec3ab836f12090cae22f8fc30c0237841558f6f1e960cac7f78953049e3c7415e859525aa271435987a88657117c7e18f6f1fe2197461a839f0b2a0e8496a81bd0eb20cac90747918cba3fc23a5cce900d918060068ff088bf095c8f84391a6123f4a035c45f00aa003c035818f0755023e04787ec841b13141c88e1082c303743bd85fb0c020832081c10302c11c3642a912e8bd7169c2f5470b8e7a1d2c386870b0f2127ce12f80728e971d2c39e49f1846601ca4f6c03f04b639da174c3b905d127ae12a9226854f1dcc15389e9836a446a0dcc12f00e504de0ed81b9026d099e30a8266875b170c1d649e7a09a40fc20e904893cb10bc7e749e3898a278625f8fea93bf17246a649dd806207fa4ecc013003601ba063c055018d275e28d8ad48637035c18d469b8eb21a6a28dc5270a362b423d5c75123290fe61fc90c28e531ca43d58fbe93ab3edc3938fb8875b0af40298bd883970eb415e80530395274e0a88d7c8b7703742dd820c8a0f0abc96a41c7888a023c28381c68d9b1b3477349d1a2ce43b24dbc08f0811141e283840a931f2d642f38b5a89c71524271492f8fce263a38bc5e7228d007600e8716867f2cf44978af1067d251e4a385058842410a1dfc3bf1c0638a42178e24877f0efc82b843121310efe21a843320a103b6076808f0a0a0efa38bcacf0a462f32284c9b713a109f6969918504fa1c5c284408d80e203a404649c79562271a4e8cac90a3a2f024b4c1d312d102967c18fb91f6e3da40528f3c92ff0664587442388463e4a174cfab05d23e5a411c0ab032a208a10ec21d244d245e51e809f22de2d7a05dc0b7017628d2011c02312fd11562a085450a8e2fb21dcc3b9122e11521dccfab1d6e09147bb42b187720ac24e7ca77152d175e0ec80cc8a2b1d642eb4023804614545e349cd82b20d7a4e5c9cb14d6146c538401d8a42007202ec10700b9272e290851514d908fe11f8ef6939322242d093249293036c18d45f58b422dfc2fa4289847a0a2231ec23f0c7924462d08948811b023448840a5852202923d8c3871a851d9e0a88766802f162400b4325802a0c920fbc1f70f61032e3ac80ca86270e5418947218ede1c82057c543015d01ae0dd806a938f2d745a9851f156527161d08d85073d270e04f915f165927063d4920f05c649924b2c1db12c926fe6a8895a88f726fc23c847b147526fe51c847d16b118f636d863c937b1cdc247436586ca412a332c7750cc926ee07483009373338c1a649b78a2a148c56349b580b2155a234c4691e024b424d9c5e7159511a6525846914a526c67d787291f5126be4d7802f006a36a24d7ce310062364a48ec21f123926b652489ab97560b8c5b441919f2a3e7c1f48fbc831306440c483aa85b30b6422d46f987da1be24d4c01326f5269e05f8458934b09ac1db49a385c6007c5b2499f953228241718a889337151c954498d85aa06fc4a84065965e26340328579146126661718b6e92d7063c4b54453a656114a42ac4590d2221524cbd11708b50f0e3a783c291cf2af453a90e91591049e4738127076f0edc167499397522a3c0ab90e91709154e5c18a8d21d22e72013c0270aa51b7e3bb86de931f2cbc88b8e9a931b2cbc03288e71d560b3a4c5c98b242e3ea24c5cba31b96108c6e840c38c72224205fc0bf0185175e3ad85d68e6f318439b498983c615a234bd25d21661a5c94a45498eb215224c3c5e90ccd260e2f4912292ff008c5e6450b82ce142a4bec5e90ea51d960198da88a931d7c3b2854892f73b64717817b1b4525e65658bd106f62e7a474c8e91abd251e20d843320f514f63218dfd0cea1df429e473f928e01ea2f7c62d0d490836106873e87bb02242f741c187ba0f7c2c19372813b02740e04975a6a219d239bc44700e1164e39b859292e7316c8108729203125c67c38f850e4a3e0a3a6c0910e9925be33b9395169525b6045840a88e711dc2398a2492d7041c0c3804900550cbe00a932b065e466a4b4c1d5141d25960ee81d71405258635686b50b2d257e25480a684e709cc053495d96062c24555835b15f909ce04382730c45254e02291dc8bd74c1c0ff433f8bd62d7a0afc33f02be0802353c4171f4919b633686468d4302dc8f04329944611ec5854225844a0ca22b7c6a70ade1a824a6c51f14d50cce53f8ae906662c7a182c09f060923a623e847914a110ae7ea8fcb07d23f8207fc8e901fe10ac829842d1c01252611c81fc8c0f36bc30349478e6e12ea4a2c65b1c91250e0c9818b00e125062bc91c0927b029c6be80a88def1bdc49dc759074124e60718216926f)) (q (ReplayFast.packedGroup 6 0x41643098291169a46dc795429189ba3d5414887eb113e473c329932c8a7b14f4709843520ee12fc4a3453d8c76410c21790770a7a410c31184c120f9188e0cd902702e6130c73f80370b4a1c9c9e3867a8a7b18ec821842f20ee188c8388661098639fc055853d050204bc260907d11c219ee25890748a7b3bbc02280a701061574970853d0925198631d9043085e042c83b406b80d64a0a31dc63b098e39fa31dc63b21963bba31dd2dd20fa12fc259907720ea1c942f7851d181d188e5cb8429097e41da2f7c5a30d0643b4433885d0fb622d42f788ae8be70abc76d45398b3e28fa295c42513c914563bf8514823b010491f4103823a040a1b4c387180d0d4e0eb8968819713cc065431386a60c4a139c27301550afe39c873e81d703ac1b440af8ee602ba0f7c1590ee20e640f790ef0cc20afc1ad45158e1e2cd2288c8d706b6220413087bf0c760ad2250c677207a17e42cb427b87ba09ea235cdfd002a1df439e86ad079510fe49b8ba8887b190c30743ed89be1f9a1f1c4bf17a50f861f08ef70b3e3b821f0c5a10b5a412a14ad2c100e5006600c8e8b021a11ac73a4019821a39d474b8019087906a622192e0828b110c93e412388862ad2086c019021a366c74b8123236a124c2bd84bf09e2159c7488af3262e0eac854841d1d01048e7458e97097e10a4748410d821a3a5a00cc0191cea14440918e7b046639dc1f0843e80333a5c00c8d9b021b10d40a24019a5e215ec74b81a9021a006402a8057153e0a14748841d1d0242a46fe8918821b4bc42bd8e9700822bcc0868145897e3a42086c015083a10a47408e8b010e496c8979121088e047c4a1810c824706a474a82951c6616841dd85111cf6016c1f08d9b00762bcc0a28e9102460fb474592e1029a04fc225828512bd048e0918d9b07c310cc74b4123852a38cc01c81a91d2a016c00a865300762bcc44487d30f2617cc2de83e107c6048c2508e8b029a112c25487cd12bd144614a8e331cea06a474a86531c96141e01c85a1013e090c9f5926b147d13fe04380150076497c085811f0509128622e81a90ced0a560d48e951c960a5425091b709fe39d41f48e7b0ece014402d92e50309129e02d8184894312842538207052a06a474a850707da4bc473a45078942095c7788e8a89ff129c250820725e1128614a8e4b03523a5402884a0894f13fc725809f094e2cb227fc29503523a548db914504ae13fc0c2805b094339ec1f484a089ff4b948a244ab85ce01ba14ace4b052a0bb404f81a9094e2d2c5a244a79c9606a474a865d1d2d0a5672582950466093471c8e9703523a542e0859b0cba17cc44a87eb0fba0a2471e82ab094d0a5674b8295055e129e6cd843309410a5674b807325aa48840f2829522b204f48b6857b1cea109420c842f1d163a044de8e908943432c73a41a9a61239d40d48e8b08d7109474b443f8076366a0d4c1a9261239d20d4ce97035210f6996842f1d2106a674b9309035224146cd84331ce906a6338866f1c963a5c9848e75035239ec71c91fb0b86014c04f823304b609742fc85ff1c66397c29c84190fa23a043ee821b273a0c3471e8001087e466a0d4ce970352106474041498076289a0a2c42f1d2d04462e089c882172bcc98b805500ae0a12068c67b0c861a4a021c0ab008602a40858ed2814b14944a6406392e21ca44ea402d885e1a9a014c02922ca00b40cb8257230500b60558029805a12dc014402d855e0524674897e8053010c1578149005a1324014402d99d20d048c18145272e0172014c2af05560524674802d005101761a0893b024900a615782ab0e8605246749159040e10f400a804301e62c3c0c3818f014235f4235927f12d642d402e833101a214543b687570eb61a6c25085970c46018c05f89a700e211740888023014a267c01484a396da2942250c0150e261444958850c88d7063c0cc804300ba49fc1db4451a3060b841a6414980e60524283443d887a0abc61a443d82920abc9398b0e85ff0bfc183440f810e24521f3c9731fee3fcc3928ff487ab2bcc1c8c05913e50d9e5918b25145a2c7c596846b164d0cae0238a2685af1f9c949416582ca0e140cf41eb8b521a92070c607048a1f22063c4a30a564b4a016c697272d001e1f68984800b16bc99d4001865612ac0f58fef000e3f8c00083ed07d63f4c7ec804112b20d9c91f40019fe20cac76282d70062378401a8e5300723f4c000802d002a12ac78e81eb1fde170411c85a1000e3f8c32d85f3112a1e3c3ee800505760e4491f8fd9087a0f547ee843b010e496c0638691031e03821c8c2d706563b140188de1006a042472942d789563c740f58fef0b820cac7628239000e3f8c7b7809f0d9226120f5cf6f05ae001c7f193091fa6103c2138fdd1bc2016c339913d00a21144043925f15e600540f542d786563b140038fe309563c747ec8f6f013e08d41c883e71ad9070611b8d24800f3dbc2558f1d06563b1404f82351fe2169c00387d111be49347e984c71ca5001e16b8fdd09fe0cac7628ff10b4e12ac78e8235013e1fac3ee885d268a3f645ed931308863f4c7a580390c2a335c1328de1000e002c89b8bcf09ee07042b984d3094213647f342d789fe0b5c1958ec51fe212ac78e8235013e1d346f084191fa647440238fef0f221f443f587dd03da4d1463d8f4b1fb2) (ReplayFast.packedGroup 6 0xf42086c3e907a1023e6c4808f021a321c4f6808f021a321c1f2827d008a3054695805b00da053409f84a9083224546ab427d987a361c047810d190e07c41f2803f00b601bc12b824d19c232ac2b58cc30842355c22181a90122188493e840d0a961364286827d0eae061415491b8811f04346438d41077a023c6c383e9051d023e6a0810d190e151c2a285b3011e30f46708caf120a4f3c1558cab19fa330c11d85f6811f4c2404743bd87a64c2469583bd086630f21e9c10d190e0f4c3c788950b4a32ac2e18d8719c208f62cd823d2651169608691b7190d0f4e01f85470a8a0f4c1eb83d1009a32ac6c3824f00dd0ef60868c870a8e15140148019077a20b43c783d307ae0f440268cab1b0e093c41543bd806e16941de428fa19634aa086c10d187a0a3c047c4331a55022e045808e851f043461e84352431043601d828f0d4e34ac035810d0d7e34343528d570d8e10746bf46c78d4e12fc69546a58d4a497a35fc0350b4e150c2a082030fa21f6442e8879241235d425c8d7f0e5605f429446a780760a3c20c8d57010e10bc6bf9237096200646ba93710fa22174904428f85020a3c7518cc28d4b0f948e8819b236a15ec07c469b8a56493c09a410982120b1a34bc903165a18b45e8469380be423a33dc6db266223c216cce9b05b112f601d818d097919e63c3867482c70054034806702c5198600a844b00b6058a31dc8e30cf108be292822e8c470cc46be461b8ee24aea113c227259d0b9e173806c847f08fc62846138c26109c2198f308c2736e42128db4847f08fc11b82451e5d08fe11f8e9e8be736dc2198f3281c3038438345f18d3a1d0a2f1c52503ae235c89881828abf027c58a8a3305c62d12295c1d901a513ae48d871489bb4bfc2f8447f83a63d6217dc61b0bce11fc3d5401180220bea266c81d115108be44087bf10fe207411781828737230c2f38e0c85fb007481b416383be058a17dc02113490a0e48e88f8826f0d045f840c38c8e220c4628639110e21fc29285410eea0cdc17e86c1022e0a0c70692e9218a030c09b85c10bc61bfc406412580260bec092422fa3e64962027c2a1009e24c2108c23300e608bc075d0cb046645141198073028e09c41cd82af09ba00fc1198073099a083c2be80eb04210b6699582d889bb08cc97644cd847a08cc039812f0d7e3dfc7b98e3f1ec613ac73b821488770ed439b8714847b08cc039815104790b7e18581a4851310dc16f423d955e432c144823d0876285c11e823b1e5610cc6db443ba03a08ec7994289955e08cc21d423d846601cc0a8823300e62d54144823d048e36cc21dc07323de4b521cdc23300e609c496a4289846601cc5aa823d048e09c479290cb08663c7a138c23323e107d60fa802b04de4302111c115044609c2091c52b20e6105c8454007824639ac00393091cc1048e0038e611cda12fc7348123086a3642091ce6d000e398409192f1097e39a420e8e650af6176407c4123800e39847368e67097e10a473440079cda133400391b71c5e390426e8e6b000e39b432e85071cc6175409184191cc9001e71b8e6d1c82137473585c10736398c21d8e2f11be10643e887d31cca1fac3ee87930512001c71d93131ccd14f63f587dd051110ee7208e3709ba39ac1cd8e6300a200fc02d874a873739b432e823d07d2014c1cd8539057a225471d878f1182106421d853c89bb436c26e453d81c6399226ec4dd1cda10947338c3526591376736842f1cd113362128e6687370e6c29c427184e209bc48340c38732030a09dc06700d204ea236c86315020ae2226cfab1eee4cd47d74413a72a124a1fec8ab0fae229436d87250add0fe636d8018875f1f5c4528496864319d42464309861a2d9214bc06700d200aa0bfc17f155909964718b4a82ff09947368d9902fe3a3a148d2eb00264ee2145c6710cde1b1a133c39721e10996132817d02f2389a132cdf902f640d2118c0db13a108a639688cd1c1907a62d480d90d0a4da20e6c151021504862368eac82133cb43fc40f9a25e44842598041088e496c8548cad108e37f40368297092501fe2d3886710ba1f6c45a83af0405017e29e84190842017c0f48e0280bf00ec29e8419052207a41fc90590212169c1fe80f91eaa01fc30981cd00be1334739405f83f2169c1fe80f901560acc7c88f55006a080c3e887eb04ca0aec15e8f2b0e762a040408083153e048402f8070824306f4090822904624b044a04121837a048408541cd9f223d5403f85a703f2184c0cc819b1ce6409415980350516208c8b582031fa21f4434787eb04ce2d341a78f2b06420c2207cc015010a073491b8173031a065473983ab006a00ac10180d70fb21eb407c812f02150ff604f8f9087f314f420c81e90826042414883f91ce6412c00a810b025e04fc0a692e11046257c1408173050a157c06b80be87f3130c08440ad810a066c15680ac879f029c43180aa875f18b44c041e9897e042614885a703d214f42108419083a184c1d790511c4a011c26e84c7096613142268e8d212a426c01a88af0bde1a0c3e883fd0f9e21743c6849d009a134c1e783f920c901ae084806a89bb027c7da4351806a03f497e86eb04661f5c56b8350852314f420c841d052241448658efc852314f420c84bf1dc6130429e84190842380c209904b0be63e4481284dd1eaa))) (q (q (ReplayFast.packedGroup 6 0xa601985b7015a00a48da8c46811f02b48da8d2281070054937803b0105021641080ad002a49bc01d80850107047c54084f10cc2122a014c0290159002601984b501f2023c00480ad1a3635c420c8d49085e03bc6b540818102020c3f640f98012002c237407184661804108400b896a00ca004c0ad0012011c152803280130024019800b0992311a005c0092412219c42f87af10720f7c64685470a8a01c4691800b0b7e04bc49a83d880e3332c019400b87be323405691d3215a0f52004c5470a86151403892090936126400580090aea15cc1ec883b10960ffc05680f907b6313c0778c5f085e316207cc4c9006501c642f883900e204341ef803301f2332c2648c4081f331749a08ca480e301c442f883907be00cc07c87fb1996206207cc07110be20e41ef88670fb602b407c8ca5236e0164640882b0b5a08cc69240f987be02b44828ca7083210bc64a80ef00660f7c6658ca0815b012405640ed8a8e150c2a2854117e6121c5f540ad81da02b421983bc81db00cc26280ad0092347c21a8d26815b023c60e80490255023e262803280e30fa413e88dc80931304019c03300e201241e9803300e202b4604808f1872150c07685ef181903b6865804880e3012425984bf015a023c2a1854100e2317c62b8c59254a1c9420e886101da313a038c071009212cc86584bf011e150c2a08c79190631f49528725083a218463980ed90ee496c0b9852880e3012425984bf011e03b46b880711ad503b601a854301da08c40b9812f262d01c60388049096646d42bd84bf23a2023c20e810701f23522083c5430bdd02b62638049802a02b40388033011e150c2a08049183a349c68f8725083a344c0438149122a497c1408d0f02e6041c2948c4710ea21ec3c787db07be22bc64691b718d5041e2a1854102e6061c0c78529075621d441b885d010a4a9406a8d1a8093063400a80ad009235ec0ca8c590832352c0438591030e063c08383c8832b02b46bd8071011e00dc20c8d4b010e052448a82811a6e0a3c6bb890519420f7c42087db115e31b463e4049831a06b4047842f0092360c4828ca701e616a486d8cf9032a34f41ef88410fb607046368c82832b02b49ad84d0809300ec0478037085e01c41478d3d00b601b40a88cf916f635c40248194835b0634217806b18bd065620b8d52831b02b4019812b987210bc6184085810e02141f240ad815a01c4996810b039a2192077c10b09fe13c411640ad806630742618c09006630e40478419184a01c42a181a9184212c461690ed10be17bc41c8c0d07be46dc608407180e200cc32485e1011e03bc4108047025611bc952886710c221743ed884b116a132c1ed8d2d036602b40cd87550c2e14fc6728281055e22bc37d412b80e203bc25c882081df01c404785e101de1bec09584b108dd04ae01c845481df00cc32481f100e2023c2f0812b07b606b423781b702e606540c6819b075606cc3938f890f6e03bc49684190a7d06de20c925f0a7d06b602292a510ba106445a853f1a5a021c0d982af220d04ae01980290c9101c62f0881700e210bc41040718bc2023c0198649098e0f6c2a191b50b721bec2f783d0806700cc2f08433104210d425f8816806700cc2198071096601c42278033011e04ac6a492a510ce1f6c21a8d4b0996432c6278d1d18e504ae0388033011e150c5ed90cb036e06b410681f3086a04ac6b58c7d0bde4922095c5450a8214cc09541f38916100486581f3254a219c3ed8435097e131c63e8d1d18b107ce27484e71a660f7c64e81f3045635bc2d885cb0a921c4c30284bf10a61432115c5470a8a16fc1ec804d263508362728515219600cc04985470a8a08340718bef0c5a0ad45a4420d97b6024c2a28401090e08341158a690c4e299a115c54501362b7c3138adc841b14bc85481e3227106b62a385430a8a15040d68bf317d6121c5fa8a630c56189c04d8b4f17ee083456c41ad97b613940d641b7a196210441e87db0f2e4a9421a840d1ad634742658c56835b4a9c86585430a822f8c5ea843509ce2ff42748aa50ac206dc0d68841107a1f6c3cb8ceb254a31e20dbc4bf1a6d06b619b81ad036e0f7c94392ae80e3113c04780330b46150c2a285411a2612ec2a58d1b07621a0c952886710be1e5c3f988390b4a122c2218d0f07be3234038911713de2fcc65892a70c2a335c2bb82bb0b7a16fc115824f1a4501c62278d130b4a023c019854b0916110c22384351a3e12ec2818401080610d468f85450a8214cc038812b95b6026c53240719a364a9442e88b50d0607c495384e700e206f427184e90b66348c6bc8ced04ae0d32038c1f100e200fc09545a5806610d42ae8d1e8a9700cc25884351a3d12ee019808f18d610d468f84bb0962346a25dc03108ab01fc952444f884200ca1efc5470a8a113a019c0331a4e023c25f8d7b098e317c017817b01da12cc6b840eda51a4a92024c4d908860f7c22a80ed0ace0122019c0331a7a106c6a981a9077b10c46bd4033811e00cc6c190db19f2152c6b8841b254a354c433808b0fb610c46bd855d0a02124c209854d0ce212ec66d809f077a320c2d98a368a9710c4684403380660a3c047440d98fa12e463c43e59962185c68943d3896630b21e8c4b308dd0ece2d483b322e620bc2b98896877b16ac12089dc851f0fa41d9827da206) (ReplayFast.packedGroup 6 0x12cc18292f10b32432c98480e900f627c48bc807f20320624767407f93e20cbc80b8ecb1bd63de401a80db279201fc3eb88a503bd0cbe0c484351b410c166f49015086a404a0efc8310e361a0c24b86cb09390706074807b038212fc0e790cb23a20f5409791b50b0216640208081027e13c4540802b0916250c06b844706a23b2c763841d1d9d070686591d1097e0c141ea874307ce2cc423681c100e22c22074c07b097e406c81080e91fee1d0c1f38f7f03be474486583d5203e3b44121875d03822c220efc4bf0dce4082074d021097e406c8658041083a401c98492f10af61604373912f22420f54043925f039e24b4223816b023e077c0749224863b08cc4da821080f70c7403d84bf1ca901ee72e84331b1e01ec72c831d083203bc72b431d9cba0cbc18e8d8e865f396c1978e55085e3972197c07b1cb24744197407b8712395422e807a8713109472e43818b920012197ce5d25e2432c2bd8081097e2a0472d841d1cae44bc22390a9108e0f52191c0110e090c7621a8e5a80f7397472c8429097e396a002c00501e201ea0b2c1e102c90c4e8ac81e7070e139449487e7121a15c2183d1fb1e990b3e08693e2857f027c59642a5948e2864528835b14ad093e1d383a1037e093a147cbab05d62922145cfbf0db63eea13ec0f100e509de07885dd0e6a11aa139c0f10ced099e7c98c671f1507ee12081fa849f0aa416741cf953e015c0e741ab8356040a116c05508b505fe04f82b9034605fa115c7250bd5085e00988d0831300d40c441939b2a36ac71187190fae22946e98e210e4a43342ba809f0bd5062638c87d90f5a1f4442e8bf921da147c87940f1a5ca064c3b485ff0c0600540c48b4109ea03c4252890f11a906260c987890c0618ec9848714821f00f499c8189021d064e9728192839f01544a1419384ba180c7ff81cf08ba095412e8603166e231c0c9854e839f095412e92e50c06096c10b82b522f213d415c8ed30cde19c42ff85f90916489c197861f039e137c22d81bf191d085e97281ab262d064e984825504b60a0404f8193051a26fc1da41938502040a091c12313cd04ae5918a2d258a2caa065d0db019630d2081c03b0255032e25a86ef0b5e032c0408a81007600540c9818b22a20eac4688af3020600aa078cc7115e5032e11584c101961bbc262825b056a17e42d7826301fe085c471867109b6466a065d0db22f21bbc1158ccb21b6032c59b92e509e9032e2d786ef099208ac07885f904b6130466590db098a005411689610d5a174431f876901961174769854f1b3a0e1c13b422d8b5e1bbc26480f10982131414580fe81e3005401d808114ba4a3c43e83ab22a22bcc015813f01e21ada115c6ef0b5e21cc35b90db00e60afc238422981022a02106ca2d16562c440ee86a1190907ce17584850eee0ce44f4929a839b0d040394013802607340f9873b0e721a3c1c3919716360084106831d1216085a106c229041a07cc8bc822b166e0d1427a422b83e60c8c20980ac845307cc39c84ec841b1cec00981cd01fd07ce1c3930280271a3c1c3830700260a920e6d151039a0e2405541cd8d1e454454341c3802a243a0e0c1c311ca058a004c00904cd06de00482288367002418941ad80121c820cac0090e59063600483a282970024964414580124ba20a0c009176d04f6004888e821b00243cc410780121f1a07dc009112503b6004889081d7002444640ad8e7223fa047c08f1f5a108c7db408f811e3e342148f8e811f10944274085a682097a024c1df033a328c0e2816280671dec3854029890a261a005ce1b0cba3872004c033005216bc00485c90016131437788210c0a0124338866f1a4e347c00a84db0b2e1074689861909be0512005c00901d6002c01984c1102d002e289800b085e1782005c029001200cc2d785c90dde181400a80ad001619c433784db0b2e02143b5871313be32b40078272810b00a400480330b5e17243778605015a49d40764009801200cc04284c11a6d021600480291a7a02b48e8842f1a1d020e2258140805300a4042808f006603ec08380830219041e07d8009006612d469940fb801200cc0838c6f215a13246488c4b01f63332083c0ad0066016c04186fb02a24ddc264825107b621143fd80fba412298446f4083815a49bc0a5813d0952020a047c009015a023c3da810719dd023e0478029001200cc07d83c50df6016c99c83db11561f4442e9209021b12d423740fb801200cc07580fb0992312a07dc08f005200240758c6f015a020445587d90f5a00a4056803b014e05cc07d80f9825e0f52075c1070159023e0428029001202b469d8c8100b600ec2d68e77267201b400a80810466317409792db005502160148009015a00cc2628d0f18d6016c9378085267205444268c4719da1f6c4558d22805300cc2db810d01d6023c0568033278603e467f80290092347c0be8cc9013e06341558cb11a4e18542cd865d0e5618bc4138380831b460c55640eb801202b40758d3b020e2062075c0eb015a2ec400480ad19221fec653840f08323252095c081015103ae01980ad02561a24075412b801202b44228107199903ae00480ad01d61d5465a8cbf081e106465c40eb801202b40758d3d0bc2041e040808281d7084c075853d020d04366908032820f200432e890081f300cc05680450549)) (q (ReplayFast.packedGroup 6 0x34610681568027069c009815104e2436c03982571d6e03cc0d78f8d1f56390c7d780d1088220fa079c4b3002609c40d3815100e6095c26283b1097e3ea2009c0132612004c2628faf01e63adc2d581a71c863ddc7d588ab0db61f5c452849709663e9a079d0cb00273ddc0d38e431f1a05b40c28fab007e004c7b380f31f5e12245c08f0e81e73ddc0d38e43002605b47c681850b6e00fc1078c0101e5004e0d38e4302da3e340c2817d1f5e004c976417d9f1a069c721816d1f5605f40c241a78986131c035898a830b0eec0c284c3011d06161dc81e51c8505f67bb933500260dc2079c17d1e1d03468568f8d006e17642d48211030a034407987671d6d03ce44487d7114a4bbc24b81a681a306142ec82111f1a00dc02d83c10b521a7436b876702a23adc44480d1107e1f443ec87d71f02179c40387ad114a07a47b380f302f22bcc6e840f39f0203cc5e288311f4e035c987869909b24c2c27a927d095e12c480182dd13b626c457340d19f1a00e444487d90f5a16a40688bc510b2069e4018fa681a3023c7c6883f0bce00e444487d110ba17640a88331073a034454c8b8f03a612c47058224830b1764108818503ca05440e641858bb208447878f8d061611947cb876700b6176459b8587030905b67c6803721b605b47d381af1f5e16a411586d701ce04bc03982330bf6096c0d3422b82da3e9c0d78faf1f1a00dc0b2822b00e60cd4097814d046213dc205853b053612f442b422b9f1a3ebc2d48fa70466096c75b8bc5020205cc09793170e2906be260808e82db31b486d81af046605b43008714835f3adc7c690db1eee4d6c7cb87bd034e1f442e587dd1e1e06bc10d82df1ecd069e75b8f8d0f7a1f4442e8f77000a3ebc1158f97034e3e9c258808e834f1ef43eb88a50fa21f742d68bc5092e04040b9812f066e4c5c0d3821b0c2508ae339935b09a6089633e8fa683cb079475b8f8d0f7a1f5c45282251f5e3e343de87d110ba16b441f8441261e4c347d384d301b62f1424d851d09823ea2112cfab1eee3e3475b85ad0db6125c174930f1f4d07967d58f771d6e3e343de87d7114a16b401b85bd03ca3ebc36d867b08ae15ba0f2ceb71f1a07942ea89f3025e040425a8fa683cb3eac75b8f8d0f7a1f6441988dd1f2d05f67b3830d04260cc406c823302fa097c75b803526c63ebc26281af861a3e343de87d10fba201c10d8bd71f2e4d6c7d3417d84b63eac7b3817d0bb20cc4109825f0982095c7bb825b1f5609347878f6702fa16dc7d4830d03e24f345f881af0f762e4c2778521171906be7878f771ece0c3406c8e4d0d6e089433f868d17260bdc7d384c510161fdc7c687ad0a3e4d620bec4891f5d004e12d8fab04ae07940d7801318921132009cfa90b6e0c5c468915104ee004c7c0817d02ae26cc56041e584b6095c11584c10dae096c7d58faf0b3a12c47d380db092e22f43d690cb03ca3e34097803701f906be12d825705e606bc18bc6fd278637447d68433098a3e32179c44d0ba6004c8fa41e584b6095c0f2822b898211320f2c4c1035f096c7d590cb1f1a00dc36b8233007e3ebc1d9923f088106060d781310301078e2ca88f51381069e12a8072833b0bb42a641759012176c2bb41658b0615ec1d1415383ca4b02063c22b17a608ac2788a9902a62b2c0638bbd02b62f0c0ac8b9f25a6125495e886f0f7221b43d1845d14a6069c0d781b1019a05d409a4153845613c454c81e309ca2eac2b48bbd14a6054c66081c482a745445e8876f08ba078c1158153034e06bc0d8852b0d361e843cf80f310d622ec0ce8165033e4af40238b9f06ea0e2c24a87030d2e134434e872e845714dc8de40c782b2056c5cf80c71785071604f89c3060e2cb453f8bad003e2c7a0d5c0b90219046e3bd82c8822347c46e693091bae3d046cf8dd9046609446d884c51bb612fc6ea81111b8a1a1408d84c71b19046e9938718822337643928d9f06620bcc2638d8d0e321f443eb87dd114a086c18581110236179c2b7411b9b3e1c643eb88a5006a376486681890aea374c11583612615044638c87d10fba086c3eb88a50f1e00d460b811106ba196432a86d907ae046c18b8813097e04f46ea8681219904760d583b5097e12cc08e864310b611640e283bd0802447c33b81c50a1a1d7c0e48015023a17f421b87c4877b04741da864308b23b344b685830af618741de854d07450ef633b83b587c623a21d8cfa71f5e3adc0c48e4283570f8c30740478356011c04080a6835706ac8da857d0af6166425990cb097e131c02391d1023a020408183b1127a054498d89a900aa015c0e782b3076a078c4ed83ab080a448445182d90f2a24921d8d151236a15ec2cc84b3219612fc26391d1023a26d4039882b042213c40e783b0876b45441198015056623941d884a11bfa104c2458cad132d0ec60b9849311d20ed401183b0876b32b428587610e190ec677a8e85178a42021d3c3a70a3a275a1d3c51b17c9047608e84e925e215e4986432988e60ca21d1c60b01e218121c4c047079d0d469498452865f168c2b786a30e4a1a0c84043058d8a2f5a121c03b007e0ae2117c22f0c8d077e12185a109b9070654c8627153903a66c98e7108663a2203fc07f098a03a203fc4bf0d3a0704074807b21961c44259830500fe04bc4708ecb1b4210d4767407f8382) (ReplayFast.packedGroup 6 0x1d61eb807280830c9c307401b886e09f2007c9a9021d000601f8041236e006c12b8d7d22f22fc400792d5073e1bf447a83a100da3b4c0dd81bd0eb21d5c02d86f709ea4bd463881a506de00040ab81e30946267c1de83e71725003e020801b04ae2fc48bc8d7d18da46dc00782af05520e0c03a80bf01da23a4079865d072103ce5e48b9f1596294c3f48bd081db003c0208c6d236e006c12b82af055201d405f838317e245e46be8211007e03cc32e819101da3d3a079c257236e00fc000cf171efe45e476989a901e60c04000830d1726059c55e84071705064630a865d00da3b4c4d4805b01e6483c7938df1200a01e41d640f385fe1aca076c4f5166e483a05fc2111f7a3cd47158f5f00f218541d684a720d501d6865804100360abc12b835d1029006e63691b7042200fc039916d00de006c02d91f125aa0aa41db828903222bfa026c65d057d01068db8caf21fa00fc8bc804125aa16541cf88f5074247d48c1806d09ea06f43ac805b25ea31c43e2929d009a3ef40d78fb8809b027c2af89c70c99010687e9179195e46dc108803f001e0104026809f05da2cb4173865d1e6a01d47af895b00bd01d632e809f0c2a0af458a8a7d1632076c37a83ad00f2119c715404d808243f48bc91b7007e01b4769846705d2489c026829308f60b72026c95b06b203ca020d0fd22f246dc657800f027e0534624919f0eda1d643c083cd0082337c7de8f7f1e2e0ba4913804d02060a4c596847b00ea28cc58a8b431ff2077435040758caa263c2f38b1d16c628f459c80b71ff20c444ab88870e4603b2026c27b0af64f32020d179013e2cb423d865d2122124491389c2801f003c78291b7007e3cdc020909f1f7e084404f804d028e05440a6801920424b548bc8c49086e467c03a8759244e0f3405f8127965a08ac2f3855e817f10dc7df81f1055e0aa41c18e2d1ec200bc15e80bf13760c2400040bf9c5a01e405f80d7039641b422588e9212501d62488463212501367df8041009a0bb45a5809f165a37b4849800f1e0a01cc12b8ef0809b003c782807304ae01048db82111f7e3cdc01f804d12661bf46be8785068a01b44d482af05520e0c8bb858f00b638b47b08019000241b403c802f01b2072a026c00f1e0a01cc12b8041236e00fc10390211f7e3cdc8bc826509ea2cdc0f182a91ec20af43d48065024d01060078c6d1e09003e007804d008201bc11984c7263600647df84b3025e027c4a49096809b01d40a38019025e416c0cf8101212e01347168431096242720cfc07502a240841208fbe80eb013440a804d20b60c9484e855d00e638b47df807520da124c32980f10a0e427a03ac1a9083641fa026c00f15e6003c4158233007607e4366812f028e04fc0a680150102006401580d71dda05cc4af400f83f2003c026805b00ae015402c906d1e6e170c11a80190792067c86d9021046e4c243668d250fa21f7410d830b061a00041ec807301e23efc9ce81a11ec201d40f1419f879208d400c80591e6e016c836909f033e08e47df809f249a1f64419804711ba416a1ecc3c9046a016479b805b20da04bc02383d8879308d402c8f3700b641b41e4812f02a2408411b83db07b3408411b801903f21b3482d8d2502021f4484b87dd04360c2c18681a500010f264f88e2d046a00641e483d920b50f6e11a80191c5a0f661ec817b046a006400790c9033e12cc5e2909687b312fc84e43c99c5a08d400c805b20da0eec2d683251a4a1f6441988dd084e205484f8dbd00e603c42494325886238b211ac4c3213a08d4263905a846b10c40358e2c834300d411a85c3013e2f3c92682bb057a1f447b087dd0e3a02320cfc5a7156d06668fb929a832f0cdc23f418fa36e08420c3c013056a0c1a0b3c51702ad03760ea809b0649010e0f081670342010c0cf40ad8dde00144a085c70b8a02b2050c701222d010e0c78197033249fc06e8187008602841e443d78512004a1e9c0d7135204bc97e43d18056087c47c43c58db63bea1dec337089107ee3ba898282371ac408d4125813e07ea010c02102490ed60fc828c87670e2c22842a789020a9a0e5c5c30395071e30c81c6875b027c1d643b19c62091474343af80a2004a1d1c52114090e4654282dc86c345e4474435da2f210dc24943258c4e186a18bcf29043640ea17ec19511150ba624882e885e7122c307801285d3118c00942df91d20b762498012854324e415a429b972209844ae42998c4230ba117c325244e12441bb422d8b82077a115c09f122d08960d3855e841f03c41b84031841e00e40188dfe841f1d947704085810a4d3a106c391263507a63228643271507960788264838b0c1c04f8349068e2c8c0d3c157013e071451641a3813e2c8a0c9c8d911b6231445686d10ea219920bfd2410c4e1d4a08ecacb173e08bc5e8404f88ba0472003c4c7008e001c97885b5097e1d0c0f281a7034613c4279815100fe4cd417e4007808e432c15081e5097e01cc11992f10b6a166486584c70572001c0d1804f155a12cc0bf865d12f600d40f48df5032606246fd41e9a49a1f54402865d22320bc20f2c4bf261240e40239033086a37da0d7c29905b6179c26741a7808e432c25f92f10b6a131c259811d000e40bc8158df320623b5c814872508c1061604f801282fb16fc495416d875e1c62079c05b0459)))) (q (q (q (ReplayFast.packedGroup 6 0x39c2092c3311ffd014e81d800f209600dc034833104660044009809f0dfa0e841cf89c10eb206f45088ee107c204940fe400f80d20cc4008903b0026173479485c300a6003c1d0839f015a078a007c25b1dc203042e68f29066245e40448d7d17e208cc00983830286003c7384143813e00d40798bcf05c60af41524069866245e40448d7d17e208cc00880150026027c03392d524a6312403483830eb21d5c08f8ee1028617346a780c11e520f3418181fd1f961f4418687dd062d050e198803702ae0d9426084b520921e6c16d411f8112004c434825b055e0aa4794904d209637fc2b58f5281ab0c0c7e540118022035412b91f101ab03540088013007e047c8ee817c823f3fec009823b236e3ca206ac01104b60352087c2ab055e271206ad03b0576004401b904b0b7e08cc009824d1e524d143ee8895047a4132008d03b1dc2072411981f100ce004401b80d5267239c206ad04b0026027c331852c80230724008825d1ff500460e481f100ce043c81d83310021021e15d80890026027c135808703d9004677080c104660aec00a80890026027c01d82551e5200442e18053023e2f3c06a8035028639c20f8c1c90466043c77082bb2076004c04f81f107aa030412a8a071e5107b67a981ed207d07c6119904d0b4e40ec0098c9f2156412c01b86631daa3ca20e4c10f0076072432284aa83933b8400991f11ff60904582807d0cc5043e949810f011105f633b80e0824b1f4c3c986632685039681d904b006e05f2044c1f100260c1c12a80888183169c826408980260c1c17681f104b607dc16882d5037e0724060808904ba035691382bb002a3b84794823300263fec89e903b268a1f8c3ee88090fa20494738803d01ca03547e5841f208d07de009830703e203c44e141f1a09a004c8258677009907ae14986db0aa907a60b08e8683ab46fc13f40e581ca07dc1ee83b683970e2415c41bb960a2bd45108bdf1605048e10b91f511a1032e1aa82d0815b1d641964005815a456400280cb092500160e580050b8a162437781650982172c1c084c5019623a409180ff01564d540dd9227134e011415984b50141072e00286ef22a225020ddc463225e048a0d7c6390eea19aa0d6c299056906a600a892106d5069e37e83708343079c14a419f869645e2013c523004d067636083370dbd06463a3874f0cd501be01d81cf00dd058677b909121060624844412b94a229145298a4914321b0438b411d803e055a076c1891c2d02f61a989650179038e3bd81610751031e016912f04c502fe0a683dd052d01de078807c805b00b403b407d8d1601f44748493002602fc039830713a6215a05fc03b04ba038a054c0d71dd901f647484930b9e096c12a825d002601f498480ff185e16546248ed30e0a140447582b5033901f624988e90b9e004c12e8255261230bc383807d1da61c1427a8b37138101f62499309185e022c2e7930904b6124c30380ff11d208cc00a8297028e1304074913f07a500b6016826680e302fc2c7403780fa1d240c8803700e601c408e92d480e300dc039812f00fa1d240c880a906e60f84018807102be110433b80c701c3198c58240c786e602a403e8749032200c41d2807111e61f4c3c9842f018e179c36d853911a6130482e40c781521f22038c07d0152038201bc0490dae08cc03e8749032216541728279018e04741b983e10882027c076803704061f5c40d833d0616097c02c92c1037e19dc054812b08b2139c038836682570b34105404983521e043b6807d22f211040cf80a9034235f48c1838506ea027c5968157034e270c5168b2b166204ac59085e7028e01249498bad03ba220c43f83950e06144c5928b1f118a163431b86c1035906860d4876d0882027c03e9179033e0684674807106ea2ab451682b1165506a68cf8441033e068603881a6833f1e2431d844080fb47c41a4807c83230cc40c89179087a480a0c8c33106c101f603e8440818f2ffc37c80c682d3180411f40a9810200ec054807108810476220811d02cf0abc081411d80e219dc1d2804d0f9103b61148dff00e24492063cbff1cde0fac7394071818e117c0388749185e022c06391b70cee00fc07686f725aa078a076c0710f9219dc8bc8d7d17e20e0c47483a50cba03ca063c071185e0ad404586211226248a038c0c701da01c41a5807c81db117c01d80e3810224f2063c03b0102029c4e98af280e300ec04080a700aa015c142805900e227cc12f884709e21a44194812280fb01f4949815100e6095c76980c705da038c07682b481c70544856807d252619dc06382ed01c61d6c08589890451038e76989a908c608bc01d80e3076d031e0a88ed3135201f4949801500e642b41e882d1007603b203ec15100e601f446a815100e6095c0b389a9002a01f4198834102ae06440b48cc1033e0e341c1811d17a6130446980c708d20d444d3803b0569031e0a889a9082209c40398257141a027c1b981fd0fae22943e88807133e0cc41d2842b17fe0be46058685072a045c0d08a5316e22b2c0ea80b7018e0b3a0d0c6630c4e07aa08ec99f02ae29bc36784a312ca047493089a31489067e0a8807304ae11b20c8c1511352005403982570f160e74537824305720acc4d380e282cf0544112410f91de0ad2071c10b01c6048a076c29906ed02fe18081e91375) (ReplayFast.packedGroup 6 0x16602884e70fcd014600982bb00f2002c6d485ad077600c404f80511c120164119809183fe1f443ee93451b6a02f403c83bb04aa00da02cc079077602f4306803680a3014404f8079001636a42d683bb006201dc11981ff0fa221741f680650fce134c27084d91c2e024459d809904be016499c81011b25026670b80051a9e387c33e92f91b2642cc6ee409180f20eec61780910132094c382409980f20eec6178e1d1c360384026400b813231b4009809f0cee002c596409980f231b470d8115077600dc04c8257029609342bf8db51bce081c06693351c3e055c2f381231bba0c341398b8e819b026403c8c6d022a0eec12b8c490295026600980bd18da01e41dd86d3006d01de03b81b904ae06e404c800500ee04bc03c83bb029d026603b809904ae096c47d4077837201dc03c8da90b5a0eec018809901da379c19c82010faa20143e8885d1852001470d81250026016405e93390bce00dc25a8d9305e2197c9058e17026204cc05b80cd09a6036c5e2879d0936056c086412580ee0014076812f13e501de04c80ed00ee23ea076c1b91c3a01e41dd825d04a2386c0098677185e013415a81ad01220c8c4914099824a03b40928005025e01e41dd8099029f052c08a4099830a379c09280051c3636a41228079077600c42cf812f03fe1f4c3c991811c12053c6c98de71b5201e40028e1b048a167c1dd803103fe1f4c3c991811c121f4442e801313e61b949058e1709a602642b9800b03bd053e02d9338824b04bc092807700e504960978125191601cc03c83bb006236a470d825100261e946da800b0459049670d80791c3e16a409783bb1bce050c6d491b71b6a052c31e889b113220cc45286291b2612dc092414ba36e129c01b414380f2387c2d483bb007223c43eb88a5024a12c407f41259c3e125c70b40ed8de2055a03cc1251bfe01e48658da880f3387c03c8d9300d237fc25f84b301da3862092c4c51bfd04861dd80fe823f18d476f4115817a004a087c0b701722dda06ac5ab02d903062ac88810f7e220c3d98181018204d4064814a817b035405e91fa81e7157415040d5817a0a3c57f404597e20e348a782b7037e0acc16980450ec631a2060c3790362306205ec0bd0182005e1a4801501e20c54379801725c618fc35540c183ca02f606080f301aa045405e40c181e62eb41a091790181035604f80d522b20e0c59140d5813e03045c88b42817b03cc5d480bd01e6035404f8ba5164629245d58b9502ae043c5c280b9078e076431b877515822ebc0ac8703031902f605e8a8e81e7047c07980d5017a26b45478b9103b604941cb8117174a29245d58b9502ae02e409086370ef21b04441887f102603ac08683571a1504965d68b84823f03cc06a855108c602f404f855f15062d1c5d686e281e7027c59180bd151e0d242ca92c103a20b9406a855108c626b41a18383174a29245ca8ac1175a2ebc05c8159170a0bf446b40d5813e2c8c07980d5022b2a145d440d581e626b45978261244e084c5b9821d017a043c5d48b85151e2e540ab8ac1078e4abc5d780d51021043e7ab8ba881e726b45978261244e084c5b9821d017a1544474899305c20d0c49b40d5903e496205ec09f164602f4929878119d249441a38d7d070626b4597826111d210fa05ed25324a233a462481a3017a26b2060cbe714b60b8c5bc40bd88c60d1c6be87810706055c3b68bad15822ea45d781d7170a156c43f86c1174a2eac4cd8b94815b0f0c3764089802619dc15c804c810f004c04f865d029d01e6263800e80d3003c865806880eb0ec403d4069801e4c2413883b8802301e452a8cd6801f003c009805100d2003c00889eb227901a6007801300a2043c0568089010e0cc48bc8d7d17e200442ec800f0782004c07885cd00d20e0c03a812f017a03cc37a899880eb02240098087002203c42e6806907060cc400780750ce62cdc7948ee10482027c06081fd0fae206c4cf833b18920c346a780d4821f02b40448087066245e46be8bf10022176400783c114ae286452888d71106210c1f740ad9492003c00980510022004c07889aa810f00447fd825d010d01d600789ed002101a61988068802319dc009866300ea00440568c2f0112021c070c251064502b6008800f209601d46ff8065010e0aec00980ad08723b82056c08905523fec5d6859519d2483a03ac00f00ea021c02d803b02e1021e1d7800e80eb0224008810f0026412c7fd82470022198c15d8ee100ea39c445587d5100a0bba03ac03d1dc2004c8258ffb048e004404f8b610fa21fac043893c802301d400986630022003c04480ad04a24c645f88d7d22f2038415a82b301260e0c5cf8acb17a2178c5e440e1801e016c04480e52046090c431805d022a25e2056c0750022004c331904d0466412c0448f2904be02b41a38f5301c2039647582ad185d0386007805b0112090c03640758022095c03a40ad920214f440040759ff6004c434811f00d333a437e83a1073e02b44e04011801e004c659821101c1003e007801100e9014e1448072801f09cc119903b0026027c0078ffb04ae097412886631dc2412c01b83e11e524d0c44e87db1221003e0348233002240ec0448013013e003c82580370b7e014c1c1811f1dc203944e086d70be903961988013013e2dac09286d7053e2bdc07293d1006a)) (q (ReplayFast.packedGroup 6 0x3c0a043c00104bd019694080891c8d00de0298065119e2c3401b83070536014a032c30700a600dc134826108ba257201bc05301220cd40298b2f010e0dc418380bd0c1a019424780370ada0ad2043d16d00a62cbc1b880bd0c1a0194247803680f745644b740758bd21822018cafd16122aac2f18b028033124c949400f806201f2001c001000607a405480cb017d000e0008003001e3bd477d8ef31dee167424b88bd116e22e43d68793114219440058ef90e4a021c000823302d1003e0008003001e0ee40b0400f8002000c01a85a1001e08cc12280732012404409780e6801f16840008003018e00d444487d7114a03541979084800701ec00c8e851d0e3a0c71880750b3a1a0c24b893f116a22fc140885d0fb622246678003135e003c24f832b09f239f2054c0a91ded032e00081e90b42031c36d90090312402a063c001210e42345e280db02f64bf407c800a817f0fe403d40a9878a3b22053d3a514a1029695f8a9881430e6405b8106811325140094083802e02241c58307069207940e240178142005c86d80a1008e02240c580990cee0cc4278821501060132050c2df013b13c404cc1cf15e5022654f8a8110a22bca042c9a3133d00fe23b847514a5005600a803e8103005405f4079802a0a5a019c015006501de00a822280db00544b04067802a192a02dc0150209015e00a87cc80570054015404b8a66010a01fc783079500960008084801b000401d8081014e0f543a284f105bd0016262804b043200940d080050aba39343b084b51da6362c22289b70a19001602584c5043215940028675007e015c006922680af15940028320807f012c25a855d000a13140d080011212028415a803e809712d42ae89a900e6000401d8af3009612b40a48283039e0284159404b800a159c57983ab00aa015c937856500024c5c08181cf080a0acc16c848d0cf218fc0ea40259da645445408024807f098c09383be804b157400284c5034201cc0008277078e0c4c10c8263077e08ac48480bd0bce2cb2006d0ad22f100060008c8b00ee003416f8001191645e2006c03f000201b402d807304b602f400690cb006d00360008c8b00ee3bc2000c151013233a40b38001098a13041ae80fe800302649728001004a02648db815119d2003402582a90196494c3ac83cd07060c049c583030b1616140d2816718da051c8658151027e053427484d1261a10ec05e835d006d012e0a891b701324b9492888e9029a4b040ab803f19d2059c636804b00f2032c4e191db03d60342006c02521960264972925111d20534960815702a233a40b38c6d028e04bc8db80670db600347438d971d26124422384211cfd003636d809d0112377c0068fec813b0d9413a90570922111c282406781320544674816721960d74383402582a2026492892e5004a23a41ae8012804b053405480d701324b940a8813f02c633a49298781002a211c09d839300020aa48db8759079a0d8c01f806702d61d6c16a81670eda0dd492892c118da051c09784a302ae031c36d809d1bbe3c6c7f68e511e9200bc0128cd8813b0294565809d14a502960668a57148a291c50c80a514820c3c0f740cd97be0ac455c40c781324b9492891b702a231b467492530eb20f34423814d027e058c3c08015027623a496081570eb60b5425180bd02ce432c09580c50bce285a062c09d159502a604c8ce924a6211c09f81630f02005409d8393040e00fc861809919d200540a882970116059c1ae8c2e813b2e7c3368bd08133054401f91b713b2082421b917901322c1496a82a918920edc57f922f03750266636818e80e319cc905825e8037006c00280150bba190431f89608037006c2ee86431bfa44149708676802f10dc00b807280b33ab444287a30331005e04c801701e202f487592e50f1219dc5a586310c8618fc02c91792532079c8ac833125c202a4023809d149201c408780c502ae2e945b48b85175e2a3c5ca83990d82045c084876f03b21c0c0d980fb0ffe0b1204ec047017a0e141c1809d0966375496983a6815302f497080c6813303c43be85dd12ea00542874007a072001c05484bf000e40e421a9032800f37dc003804701324092054c4332049001e8168007204a02a42138df68153011c81c902d084a409204cd03900be10bc077903281232cbc0264089a29617ca03cc8a7218101de039806fa2f20166026864300a303c45a5404d8c1e122c018c6770062436c61a4031806209cc037403d82e602a2018c67701e201cc097820f02ca0cd402693090062003c002800b086644ac07f88150812334420586431d4a421427b803d046203a2026cc6d0ced002e00580591c3d002e34e804d00f2002c6d485ad077600c4028809101e24d3c6c9812100ee1bac3eb87a5040501de0058da900ee308c06d84b11c2d014602690db0ced013600580790776014470e80991c36004c044804d185e23ac15a4099819a379c12e8098819b01e40058da90b5a0eec018809904660164198807702be01f447d409980b2387c0288079001636a41dd80311c3a026415191090e4e1f5c41284191c1e0dfc1a7932b030d0266028800b00f20eec6f98dd1060e03940c340919bce002c6d48e1b11f6050a02cc0790776130407f405180b20dc4028405985760164704823300f2002c6d485ad077600c4009809f0121) (ReplayFast.packedGroup 6 0x1ec02382611d5a21fc02c8213004e022c6be9151066200b415380cc804f01540ee802700e22e445d6922700fe0204034839502b2045c0d54027804e015202ccead10fe1fd402a90e901022eb403880b70585013e01e81a702ae1ddc00d800301760154027804713a6022c02c8071004f02dc04d802680b3274c04580551722338c03f87e90059006e00180bb007a016401680cb014a1bf400d8156814b01541c1838b00fe1fa4045401b807a000c05d8059005a032c02a8ce9008e3ab444287a301ae006c05580a481af00f400180bb00b200b40658ce91afa0d0405240cb80aa014c5c8807f0fd2022c4e98072815701ec02a8b9100e2014c05b83410bae0e840498759057204a40108207040a07d2047c70f0a622b3202cc003017600cc0ab8ce317e20734052400f8916003a027c1dd011e016201ec0ab009e0cc401e8bf1179900f60658ac9007a294412480dd16de2e445ce40cb8c46013a031c39702ae1b043ba922704264abc4078813118604f432b86e0809f018c02782711605013e5d48063019600f4528804f175a0d1c1a48b8d023a2a5a065cba900c600f404f8a51068e0d2454b809502ad018e031815701962ea401e809f14a22a5c039801f012a2e345d6804e819729440ab803d1752179c04f84e9177623dc46588c9105222b41f8920509060f045d98b6f00d64a4a031c015007a027c031806b201d02ae0018b2a813f11f401f8a488077032c006400589e2135c002853509ae1dfc8a8803b01560b24272802501a224bc05a403b8a6a3f3201ac7c90d2600ec0cd92308007027c0068003050202e2001c003006a027c8a882810156098a001c09f000500d601a9151013e0a0405580030e29006e00d803c81ab2cbc17940d38bb2084c04340d18006098a062c0b90019006e00d80c4807f006c01f408580360212052c01b0149033600d8baa8197006c0e040c780360afa05dc01b165902e600d8696816b006c4e140998036267a047c01b0d3d023600d860c8117006c565408180362e3a03fc01b173d01c600d8b7080d3006c5da40558036294a023c01b153100f600d8bc8805b006c5e8402580361232001c00d097e4c2402384c5004a37542148013083a373c5ed81110005009686584351d7213140478003004a00b47224025886a10b40098d1d0fa2006c3ee869517b63e6416f848d0aca159c2ef827102a24c6c978807f04360eac27284ef0af215f418586d5038d000e00680250006011c6c68435097e3912001c0470036015401e807103f208342798003010217b2001c01b00aa01c41dd8003007a07e410684f3001a0ed415a8b2d067e026403c801301164cb434a83fd011d0156038806902aa0f4a01ec07103f20834097802500d205547238055011a0a045ab87e5015600f4040408d80e207e41068fbd004a391c09788e109663ec202ac0691f7a01c40128e470e321f443ee81f9041a053409f812f0776000c2ab89b512b201547898f9b04364d14186830b05763dac04687e511c206947d840998cb60032038d0cb003602d40098099001a196c5d58069041a2fec58284e900e102d600d90cb008e4cb46cf8eb9086a003204cd0cb1d75023e6ed84351f7101fe6d884351e2101f63c082c880df0e34037407b80020aca037c03b22a200041e7406b8036124a031c01b179a189c5e4404f8036128a018c01b161a00c201cc01b05bd00d600d932c805b130c263806b04c5003600680011d7a051c0398233098e130c26484b71f263efc7d9803917f2098c04c8062801b006c03e800d00e608cc7248fbb00023af401a802d269620d2016c01b001a3b4c7dd8e49009e01bc7c982df0aba00b446e89151f3901be0008ebd001a01cc1198e49098a12fc7df8fb7031212cc7d9404f8026013c00687150216023a006c01b00de054403e82df001a13aa037d30902a23df4262828b09e6055a034d3090639014600d807c809b02d4069401ba3f601bc00d808301e201ea00dc01b01e243aa00dc0510c86013407886790c7e006c03490cb086e3b4c4914069803603c41399003000203ca00dc0f104e6400c3c3801b00fe432c034828d145a432c21b8069051a29fc13980f1219645e41a09003017201a414680bb06621e1c00d845d0a561e843d98ffd09ca4a7a05cc787003603c4139900308ba031c865806922f20a3421b8b17145629f405c852b0f421ecc1a48341163a0db458940c78f0e006c0788273200601fe970826280d303c421b86791da60d62001c07f096612fc26384c52612013c034800280ff131c03f404188ba01044744089816e0222050c1350f96135204ac5e70eea025445988cd20bd02563d387b90a5606d47fe40118a4a018444088bb0f7e21fc40e888b090a1dcc1ca8f0b19ee05640c1870306b60254398868502260284008810c80370c1c0788562802302d40084015802a027c00d82de802b00541b84033871a019a00ac34322a22cac556806706ea005400d838706922cb459080330ef20564289912502dd019e1a5837101c6005600a85930de2165200ac0150d5e1aa403386f1018e45e417440c786e20d0c17640158d521abc0e181a90029020609f8080817f11e40bf40a988f20e8a014c2eb005102464e983b280330c1c1a38437013e45e41838091175a0062048c30725ca270a00cc4e906ce1f9c00c4089890a))) (q (q (ReplayFast.packedGroup 6 0x41e443f8881103a1efc03482e3132226545b28ab90a4a00ac5b3837b005d00ae00c838300f60e8413780218eb204a40108243005500a600c80271afa1c7c007801b007a2a244e78286804f1c7c0078341004e026401d4027807a00742908022803b006c00e803c8047003c00d803d004e2d9200ec2e30111003e00780190a2600441c591510086008a008c51300320074284870f1599003e014837100322e440208029001e0c2c01e801b00c2220445d887f10e220740ab8049129e252c57e8b090e06105402c803714f600446be838b0662012c03d8b0104c205746e1804d14b100465848afd1296253c01e801b00c222043df81dd00622aac04b895506f6004201bc9d3006d016602480410052006c02b8b08802303d4008404980360bac01c4041803200a4037800f17220e343c0892700f6453c8b6826d037a0104164911700d630ba020c06d0522089a014cbad001f0064007802917264544019838d0f02338c5f8914f069a06fc0208aa7131a0884125825321460e242dd40418d6a1ab44764029801e0064024802913a62af2014c049003200f400d8061001e00a44d0888111761efc43f82bb03ba1de404f8b91189233a45c1815706ea1c0c02081831e160d6c87f8058809300f400d8061001e268444088bb0f7e21fc438881d0576077400c8779013e2a2c024815717222e0c3818415009e2af402081831e160d6c02cc6bd0d763b7a027c01917222e0c381803d02ae26844ce801b0ef2027c6be838b0662012c03d8b8b04c2057427e84fb009b0d7c34380df07f602fc0ba82f6809300f400d8061001e00a402482e51579012601e801b00c2003c01489a1133a22043df81dd00322e4437e8b8306ea255407a8050805322143d1803d03ba006400d809f15f60bac0148a8b03e618440ab914d01622e1c5c882e10c9e2e0c1698f43157900a600d8afb110a22b401e8c4902ae189c014400f8032003c024804d006626e45f8404d8036027c58482eb00b5012600c800f0122006c0268049155501360078019172200f400d82bb013e011457e804985d6015a022c061110222ec3df887f103a07743bc870303063c2c4aa835b19ee0dec87f9175012e036466b82f50fe21fbc3d688a501fa009c351400f80322e4401e801b00c2220445d87bf1106204c43f81dd013e013c0078049008a055c1a182e109ce01343618bbf158a2e648db8510809b00f400d80611106204c0278019172201240ee887f11021efc45d800f008a055c1a182e10dfa0dd4273804d022e0c641cb8779013e016456780c100b701ac0094059807a006c0308881117601645f08abe80b300f40ee801b0ef2027c06080578c4e0032028c06111021efc0ee801101ee2552026c03d0036018444088bb0f7e220c43581dd0ef22a3454e8a7515261ccc0c1870312aa0964312809701ce297a022c21f0032006c04f803d0d8243a448f804503c20e2c6be8cc100f60cc485190b105964b0c05180571525011600d809f0dae00645c8855304420aec01e88e700820a741c6878117e20114125825304da01b40e585ba808320743bc81830e0633dc785814506f60102024c00f00322e4401e801b00c2220c421809f0006274c671815324a6055c85884e924160134130843f0bce012403582d68093122c12a804907760fca026c21f00b604bc1198b2f01aa122c03c800104aa019418d87e080830d6c20a91750d0a047a007c04f007a006c030887f009a006400d809f0082003c0ab4041872e006c04f803d0d8243a4020400fa44e003a027c0190036027c1099227009e003e3c28349049e003c12f404f84260e5c01e801b00c221fc0ab86c1004e0104026c34700a2021a020c019244e2e4401e801b0ef22a345488637028a03ac54e8709071a26343a08a94804f018444187b31c9d0066001801b007a28b400c8a7f004e055c0f98ae90082027c143854f175a2c42013c003004e2cc405c804c805f33dc4aa80d9030600bc00840278006009c556803d145a006c020806111021efc08d806716520dd48928c42809b000c01e8a2d003601040308885115a027c3bc92891622009c5568785003229fc44088bb1106204c0ee8f0b1642013437e92c1175a0dd40df800d163e35cc1768397022e2ca488980c10d7101360018027155a006453f803d145a006c0208061110a22b43d1888310d61ecc0ee896312ce1de404f830715d219a433380ad009a184406787510c6a18cc2f281b50166025c27380a1164d009e001801914fe00f4516801b0082018444288ad03ba1de404f817303c201640138b31258202e433380ad0bb21a7414f84e70666435c5934019989200640018a2d003600f40ab804f16522c8c2f386dd0d3a01f400c80c4809f055c02780710f02000c5568019001a00f4516801b0082018444288ad10fe21c404f925315d217a40c8831f07ea023402f40718032000c5988069801a189c00d404f807a000c516801b03ba027c8a88b31009e0dd405c8d72809f4b548a88157007a000c516801b0082018444288ad068e2ba405c802880830104001803d22a2013a02cc01b013e000c00c8307016a0b9402c40418006010401e4059975a153a027c521166101062918aac804f019c019838f1559006e0208003017600f400d838d014a00b200dc01b007a015400180bb034e055c3bb804f19d2) (ReplayFast.packedGroup 5 0x45640004015a0aa0002003c00120aa00040ab8055001e004450c81d31412494451085e9011a001c0e98a0900aa00040028a571e7e189c7498177013a38a2008cf570001003e0018a2c800300e4000833100322fc400a40018022000400c803d00361de404f800f14320054019838d011e338c0ab807b149e282413085190fbe220c43f87b3103a21c400e8a470e1248cc4e68dc302f2065c08c8304803b1ec42608368802b00040078a190022024c47e8019003600f452b801517220e0c52080530dfa33a403d82b9040e08140ab8a0904de030c522834100ee017200ac00114ae006c01e8a1903ae291c381837b0151004600e80190002005452b801102ae00f40078a1903ae006c5f8833105f6292200ec03d00361de404f8001001e286400c801514ae023c52787df10fe21c440e8519071a00440ab81d719c62fc403d8a090662098400e8b91148e1c246e189cd0042288403a85e912ee0c12010c0010032005452b801b013e00746718a090022055c5d680a6803b000400a8a570032338c504803d00361de404f800f1432023c52787df1116056c008815703ae29040298137148a43a41608194802b00440ab803d0002003c50c88fd0032006c04f88d70bc6221452388ad17220e0c52081fb144201ec674826f141200540618a45068200841d04015803618e4000800f143200f40eb8848802300f4000800f1432006400d809f002a295c2f18a4709e628245c883830dfa290451086e91491003e00782e10031003e00c89d30036027c01e8157000228247568881117621fc438881d03b6003c00c8b91071635f452391510662012c52b89cb149e1c0c20a862707ee25f40068a4b14420874031804e801f055c00080190036027c01e8a41073218e40078a0903b63ab444288ad03f628840f08d7d071625441a0804b14ae291452786c1015d003e4e9801880030074000800f0032006c04f803d16ea00cc1c6815700222a240f98ead15ea220c09b88c516ca008c0ce85130be1004600c800f0002338c5ba40018036003c000805300ad00060078019007a006c3bc809f0002055c62482e10dfa0dd41c18011132226545448ab916ce14940ac805101ea0df2008c00102ae0d2400c82e1007a006c3bc809f00220b8c31c87fd11620b1c069866a8003006400d809f004e274c674834724a60dd41c187590052000431c80110ffa22c416380d3035d004600d803d110e00440304001801e00f40ee80190036027c55c8b670a4a00042884029801e00f40ee801b013e0b8c55c8b670a4a235c381804502b2178c43f8b6501920502013c019001e00f40ee801b013e009c6be80291d5a)) (q (ReplayFast.packedGroup 3 0x2a745c9801f175d001e0038013000600048ac91790106002c04d8bd3033e055c29b83e3017a022c2f390db0069001e04f803f0199000e000819f000600040028a57000e149c50c400780023d5c0074003800245640ab8055000e28842f480150002027c0028a57003a0cc40018a2d0706291c313819317c1001e00a800700021e2c0ab8055000a295c3b88019003629140108a412222494c0018331141228b400883831432291c38181591492179c7068009036e1334461402182ae006c52286c100320154000800514ae1dc431c801d068e000c5048a2d0706291c0a2839b149100768bc8000803700041a091788033) (q (ReplayFast.packedGroup 2 0x1174063915922f23d5c1c18331011601fc04d812d0f821f0c3d987a3224e04e2004c00109e200143138007004a00040cf8157000645e400680bd00e60d040428251244d0016003845d0002067c0ab8003000a00b48bc833100122c241758baf012a13c454e4009800200148bc802d033e055c00192510682) (ReplayFast.packedGroup 1 0x84f1001200040038047000645648bc80170aba0342001c0030012000400381d9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29697 : (runProg 6 (evenMask 217) (s29697,get4 s29697 0) p29697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h72 h88 h90 h96 h100 h102 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7653,(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z4728,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1911,Z5868,Z1911,Z1911⟩,⟨Z2688,Z6997,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7819,(R u65 Z221 65)⟩,⟨Z1076,Z4939,Z1076,Z1076⟩,⟨Z2048,Z6223,Z2048,Z2048⟩,⟨(R u49 Z2917 49),Z7151,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z3998 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1282 u90 90),(R (R Z5230 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,Z6496,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7290 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4300,Z694,Z694⟩,⟨(R (R Z1526 u26 26) u32 32),Z5503,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7515 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7687 u118 118),(R u65 Z28 65)⟩,⟨Z950,(R (R (R Z4770 u26 26) u72 72) u90 90),Z950,Z950⟩,⟨(R u38 Z1934 38),Z6067,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2745 113),(R Z7025 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3813,Z281,Z281⟩,⟨Z1093,(R Z5017 u100 100),Z1093,Z1093⟩,⟨Z2109,Z6279,Z2109,Z2109⟩,⟨(R (R Z2988 u26 26) u42 42),Z7185,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4068 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R (R Z5328 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u38 Z2362 38),Z6556,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3182,Z7336,Z3182,Z3182⟩⟩,⟨⟨Z721,(R (R Z4371 u26 26) u90 90),Z721,Z721⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5530 u26 26) u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2545 49),Z6905,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R Z7539 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,Z7744,(R u68 (R u65 Z65 65) 68)⟩,⟨Z981,(R (R (R Z4799 u26 26) u72 72) u90 90),Z981,Z981⟩,⟨Z2002,Z6107,Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z7084 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1135,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1135,Z1135⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6344 u118 118),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3025 63),Z7223,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4170,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1425 96),(R Z5374 u100 100),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u118 118),(R (R Z7409 u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4420 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5577 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6939,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z7568,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7780 u118 118),(R u65 Z128 65)⟩,⟨Z1023,(R Z4879 u72 72),Z1023,Z1023⟩,⟨(R u38 Z2032 38),(R Z6164 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2875,Z7118,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1189,Z5186,Z1189,Z1189⟩,⟨(R u108 Z2224 108),(R Z6399 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),Z7250,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4252,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,Z5416,Z1478,Z1478⟩,⟨(R u108 Z2493 108),Z6643,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3254 127),(R Z7488 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4636,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1814 u100 100),(R Z5776 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,Z6970,Z2657,Z2657⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,Z7667,(R u1 Z9 1)⟩,⟨(R Z911 u90 90),(R (R (R Z4737 u26 26) u72 72) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1920 u102 102),Z6031,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2696 u100 100),Z7002,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7827,(R u65 Z232 65)⟩,⟨Z1080,(R (R Z4952 u26 26) u90 90),Z1080,Z1080⟩,⟨(R (R Z2077 u100 100) u102 102),Z6244,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),(R Z7156 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,(R Z4018 u72 72),Z496,Z496⟩,⟨Z1287,(R (R Z5234 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2342,Z6523,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z7307 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4306,Z703,Z703⟩,⟨Z1535,(R (R Z5515 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u113 Z2533 113),(R Z6711 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7522 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7712,(R u65 Z32 65)⟩,⟨Z964,(R Z4783 u72 72),Z964,Z964⟩,⟨(R u38 Z1938 38),Z6073,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2768,(R Z7034 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3827,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1107,Z5058,Z1107,Z1107⟩,⟨(R u106 Z2115 106),(R Z6288 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2992,Z7191,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4130,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1389 u95 95),(R (R Z5335 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2371 u42 42),(R Z6564 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3196,Z7355,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6910,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R Z7548 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7750,(R u65 Z69 65)⟩,⟨(R Z995 u4 4),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2009,Z6132,Z2009,Z2009⟩,⟨(R u127 Z2847 127),(R (R Z7093 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z356,Z3862,Z356,Z356⟩,⟨Z1155,(R (R Z5111 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6363 u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3051 127),Z7231,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4192,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1438 96),Z5391,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6607,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z7420,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4482,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1773,(R (R Z5581 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2623 113),(R Z6948 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3716,(R Z7794 u118 118),(R u68 Z181 68)⟩,⟨Z1051,(R Z4893 u72 72),Z1051,Z1051⟩,⟨Z2036,Z6192,Z2036,Z2036⟩,⟨Z2883,Z7124,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1198,(R (R Z5194 u26 26) u90 90),Z1198,Z1198⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6436,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3106,Z7258,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4260 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1490,Z1490⟩,⟨Z2504,Z6652,Z2504,Z2504⟩,⟨(R u127 Z3260 127),(R Z7497 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,(R Z5785 u100 100),Z1821,Z1821⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,⟨Z3510,Z7627,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7672,(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z4749 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1926 38),Z6039,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2700,Z7012,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7831,(R u65 Z239 65)⟩,⟨Z1085,(R (R Z4971 u26 26) u90 90),Z1085,Z1085⟩,⟨(R (R Z2081 u72 72) u100 100),Z6259,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2952 113),Z7169,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R Z4034 u72 72),Z512,Z512⟩,⟨Z1350,(R (R Z5313 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z7316 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,(R (R Z4313 u26 26) u90 90),Z709,Z709⟩,⟨Z1546,(R (R Z5519 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z6890,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7528 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7717,(R u1 Z41 1)⟩,⟨Z969,(R Z4787 u72 72),Z969,Z969⟩,⟨(R u38 Z1942 38),Z6087,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2806,Z7046,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨(R Z1123 u88 88),Z5083,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6311,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3003 106),(R Z7203 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z568,(R (R Z4135 u26 26) u90 90),Z568,Z568⟩,⟨Z1394,(R (R Z5339 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u106 Z2380 106),Z6576,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,(R Z7381 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4404 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5561 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6918 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,(R Z7554 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,Z7763,(R u1 Z103 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2016,Z6140,Z2016,Z2016⟩,⟨Z2855,Z7104,Z2855,Z2855⟩⟩,⟨⟨Z377,Z3868,Z377,Z377⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5152 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u106 Z2187 106),(R Z6372 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3062 127),Z7237,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z4200 u26 26) u90 90),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1452,Z5405,Z1452,Z1452⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z7442 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨Z1786,(R (R Z5585 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2634 113),(R Z6952 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z7594,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3733,Z7800,(R (R u68 Z191 68) u100 100)⟩,⟨Z1058,(R Z4900 u72 72),Z1058,Z1058⟩,⟨Z2040,Z6200,Z2040,Z2040⟩,⟨Z2902,Z7130,Z2902,Z2902⟩⟩,⟨⟨Z455,(R Z3982 u72 72),Z455,Z455⟩,⟨(R Z1208 u32 32),Z5205,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6460,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3113 108),(R Z7270 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4274 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u95 95),(R (R Z5428 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6667 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7501 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4694,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5834,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2669,Z6981,Z2669,Z2669⟩,⟨Z3524,(R Z7632 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R Z7683 u118 118),(R u65 Z24 65)⟩,⟨Z940,(R (R (R Z4754 u26 26) u72 72) u90 90),Z940,Z940⟩,⟨(R u38 Z1930 38),(R Z6048 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2738 113),Z7018,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3797,(R Z7849 u118 118),Z261⟩,⟨Z1089,(R (R Z4976 u26 26) u90 90),Z1089,Z1089⟩,⟨(R Z2104 u42 42),Z6267,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R Z7174 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4058,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z5323,Z1366,Z1366⟩,⟨Z2352,Z6544,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z7322,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R Z4332 u100 100),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5526 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R Z6899 u118 118),Z2541,Z2541⟩,⟨Z3325,(R Z7535 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7730 u118 118),(R u1 Z45 1)⟩,⟨Z974,(R Z4795 u72 72),Z974,Z974⟩,⟨(R u38 Z1950 38),(R Z6095 u118 118),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2815 63),Z7067,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3845,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5088 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u106 Z2167 106),Z6319,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3018,(R Z7211 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4150 u100 100),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1414,Z5350,Z1414,Z1414⟩,⟨Z2390,Z6588,Z2390,Z2390⟩,⟨Z3216,(R Z7400 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4412 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5565 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6930 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3439,(R Z7563 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,Z7767,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1011,(R (R Z4860 u72 72) u100 100),Z1011,Z1011⟩,⟨Z2028,Z6155,Z2028,Z2028⟩,⟨Z2870,Z7111,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1183,Z5178,Z1183,Z1183⟩,⟨(R u108 Z2217 108),(R Z6388 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,Z7244,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),Z4236,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,Z5412,Z1468,Z1468⟩,⟨Z2478,Z6631,Z2478,Z2478⟩,⟨(R u127 Z3249 127),Z7471,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4572 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,(R Z5762 u100 100),Z1791,Z1791⟩,⟨Z2647,(R (R Z6957 u88 88) u118 118),Z2647,Z2647⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3747,(R Z7813 u118 118),(R u1 Z200 1)⟩,⟨Z1071,Z4921,Z1071,Z1071⟩,⟨(R u38 Z2044 38),Z6211,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7142,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z3993 u26 26) u72 72) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1260 u26 26),Z5219,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z6487 u118 118),Z2300,Z2300⟩,⟨Z3119,(R Z7276 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z688,Z4290,Z688,Z688⟩,⟨Z1509,(R Z5469 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z6692,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7508 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,Z4710,Z864,Z864⟩,⟨(R u38 Z1874 38),Z5857,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2680,(R Z6990 u118 118),Z2680,Z2680⟩,⟨Z3539,Z7643,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z7657,(R u1 Z5 1)⟩,⟨(R Z889 u26 26),(R Z4733 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1912,Z5870,Z1912,Z1912⟩,⟨Z2691,Z6998,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z225 65),Z3760,Z7820,(R u65 Z225 65)⟩,⟨Z1077,(R Z4942 u100 100),Z1077,Z1077⟩,⟨Z2049,(R Z6227 u118 118),Z2049,Z2049⟩,⟨(R u49 Z2920 49),Z7152,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,(R Z4002 u72 72),Z486,Z486⟩,⟨(R Z1283 u90 90),(R (R Z5231 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z6500,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z7291,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4302,Z695,Z695⟩,⟨(R u96 Z1528 96),(R (R Z5509 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2530 113),(R Z6703 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7518 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7690,(R u65 Z29 65)⟩,⟨Z951,(R (R Z4774 u72 72) u100 100),Z951,Z951⟩,⟨(R u38 Z1935 38),Z6068,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2750 u118 118),Z7026,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,⟨Z1094,Z5032,Z1094,Z1094⟩,⟨(R u106 Z2110 106),Z6280,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7186 u118 118),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1382,Z1382⟩,⟨(R u38 Z2363 38),Z6559,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3185,Z7340,Z3185,Z3185⟩⟩,⟨⟨Z722,(R (R Z4372 u26 26) u90 90),Z722,Z722⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5531 u26 26) u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2546 49),Z6906,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7542 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7745,(R u65 Z66 65)⟩,⟨Z983,(R Z4810 u72 72),Z983,Z983⟩,⟨Z2004,Z6108,Z2004,Z2004⟩,⟨(R u127 Z2840 127),(R Z7088 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1150,(R (R Z5107 u26 26) u90 90),Z1150,Z1150⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6347,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3037 63),(R Z7225 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u68 Z602 68),Z4174,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u96 Z1426 96),(R Z5378 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7410 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4422,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R (R Z5578 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2610 49),(R Z6944 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z7577,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7781,(R u65 Z129 65)⟩,⟨Z1025,(R Z4889 u72 72),Z1025,Z1025⟩,⟨(R u38 Z2033 38),Z6172,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2878,Z7119,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1192,Z5187,Z1192,Z1192⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨Z3099,Z7254,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4257 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,Z5417,Z1479,Z1479⟩,⟨Z2495,(R Z6647 u118 118),Z2495,Z2495⟩,⟨(R u127 Z3255 127),(R Z7489 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4638,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R Z5779 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2658,Z6971,Z2658,Z2658⟩,⟨Z3503,Z7617,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,Z7669,(R u1 Z12 1)⟩,⟨(R Z912 u90 90),(R Z4738 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1922 u102 102),Z6032,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2697 u100 100),Z7006,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7828 u118 118),(R u65 Z233 65)⟩,⟨Z1081,(R (R Z4966 u26 26) u90 90),Z1081,Z1081⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6248,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z7157,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4028 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,(R Z5273 u100 100),Z1341,Z1341⟩,⟨Z2343,(R Z6528 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z7308 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4308,Z705,Z705⟩,⟨(R u96 Z1540 96),(R (R Z5516 u26 26) u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2534 113),(R Z6712 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7523 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7714,(R u65 Z34 65)⟩,⟨Z965,(R Z4784 u72 72),Z965,Z965⟩,⟨(R u38 Z1939 38),Z6075,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2769 38),Z7035,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3828,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1108,(R (R Z5059 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u106 Z2116 106),Z6291,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),Z7195,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4132,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1390 u95 95),(R (R Z5336 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2375 106),Z6567,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3197,Z7359,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4392 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6911,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z7549 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7751,(R u65 Z71 65)⟩,⟨Z998,(R (R (R Z4818 u26 26) u72 72) u90 90),Z998,Z998⟩,⟨Z2010,Z6135,Z2010,Z2010⟩,⟨(R u127 Z2849 127),(R Z7094 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z3863,Z369,Z369⟩,⟨Z1167,(R (R Z5112 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u106 Z2180 106),(R Z6364 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3056 127),Z7234,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4197 u26 26) u90 90),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u96 Z1439 96),Z5393,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6615,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z7422,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4490,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R (R Z5582 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R Z6949 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,Z7590,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3719,Z7795,(R (R u68 Z188 68) u72 72)⟩,⟨Z1052,(R Z4894 u72 72),Z1052,Z1052⟩,⟨Z2037,Z6195,Z2037,Z2037⟩,⟨Z2884,Z7125,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1201,Z5195,Z1201,Z1201⟩,⟨(R u108 Z2274 108),(R Z6444 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3108,Z7262,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4262,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1494 u95 95),(R (R Z5423 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7498 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,Z5823,Z1824,Z1824⟩,⟨Z2666,Z6978,Z2666,Z2666⟩,⟨Z3517,Z7629,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7674,(R u65 Z21 65)⟩,⟨Z917,(R Z4750 u72 72),Z917,Z917⟩,⟨(R u38 Z1927 38),Z6040,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2706 49),Z7013,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3774,(R Z7832 u118 118),Z247⟩,⟨Z1086,(R (R Z4973 u26 26) u90 90),Z1086,Z1086⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6260,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z7170 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4038 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨Z2348,Z6539,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z7317 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R (R Z4314 u26 26) u90 90),Z711,Z711⟩,⟨(R Z1551 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2538 113),Z6894,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R (R Z7529 u88 88) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7727,(R u1 Z42 1)⟩,⟨Z970,(R (R Z4789 u72 72) u100 100),Z970,Z970⟩,⟨(R u38 Z1943 38),Z6088,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2808 63),Z7052,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3832,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5084,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6312,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3005 106),(R Z7204 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z577,(R (R Z4136 u26 26) u90 90),Z577,Z577⟩,⟨Z1402,(R Z5342 u100 100),Z1402,Z1402⟩,⟨(R u106 Z2381 106),Z6579,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3201,(R Z7395 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4406 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5562 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),Z6920,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3434,(R (R Z7555 u88 88) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7764 u118 118),(R u1 Z104 1)⟩,⟨Z1005,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1005,Z1005⟩,⟨Z2024,Z6143,Z2024,Z2024⟩,⟨Z2859,Z7106,Z2859,Z2859⟩⟩,⟨⟨(R Z378 u4 4),Z3873,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5153 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2189,(R Z6375 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z7238,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,Z4208,Z618,Z618⟩,⟨Z1464,Z5408,Z1464,Z1464⟩,⟨(R Z2475 u44 44),(R Z6623 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3242 63),Z7446,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4558 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,(R (R Z5586 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2635 113),(R Z6953 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7596,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3735,(R Z7801 u118 118),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z1059,(R Z4902 u72 72),Z1059,Z1059⟩,⟨(R u38 Z2041 38),Z6203,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2906 u118 118),Z7134,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z459,(R Z3984 u72 72),Z459,Z459⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6467,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3114 108),Z7272,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z671,(R Z4276 u100 100),Z671,Z671⟩,⟨(R Z1499 u95 95),(R (R Z5429 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),(R Z6668 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7502 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4700,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5853,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2670,Z6985,Z2670,Z2670⟩,⟨Z3525,Z7639,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7684,(R u65 Z25 65)⟩,⟨Z941,(R (R Z4758 u72 72) u100 100),Z941,Z941⟩,⟨(R u38 Z1931 38),Z6060,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2739 113),Z7019,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3799,Z7850,(R u38 Z262 38)⟩,⟨Z1090,(R (R Z4977 u26 26) u90 90),Z1090,Z1090⟩,⟨(R Z2105 u42 42),Z6268,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,Z7176,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z4060,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z5324,Z1369,Z1369⟩,⟨(R u38 Z2356 38),Z6547,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3166 127),Z7329,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,Z4348,Z717,Z717⟩,⟨(R u96 Z1644 96),(R (R Z5527 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2542 49),Z6900,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7536 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,Z7734,(R u68 (R u65 Z62 65) 68)⟩,⟨Z975,(R Z4796 u72 72),Z975,Z975⟩,⟨Z1977,(R Z6096 u118 118),Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z7071,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,Z5099,Z1129,Z1129⟩,⟨(R u106 Z2171 106),Z6323,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3019 63),(R Z7212 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u68 Z593 68),Z4158,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5351,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2393 106),Z6591,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3222,(R Z7404 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4413 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R Z5573 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2593 u118 118),(R Z6932 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3449,(R (R Z7564 u88 88) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3688,(R Z7768 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4864 u72 72) u100 100),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨Z2871,Z7114,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z3877,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1185,Z5179,Z1185,Z1185⟩,⟨(R u108 Z2218 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z7245,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4240,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5413,Z1470,Z1470⟩,⟨(R Z2479 u44 44),Z6632,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7472 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4574 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,(R Z5764 u100 100),Z1808,Z1808⟩,⟨Z2652,(R Z6958 u88 88),Z2652,Z2652⟩,⟨Z3496,Z7608,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3749,(R Z7815 u118 118),(R u1 Z201 1)⟩,⟨Z1072,(R (R Z4923 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u38 Z2045 38),Z6212,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2910 u88 88),Z7144,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1273,(R (R Z5222 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2318,(R Z6488 u118 118),Z2318,Z2318⟩,⟨Z3124,Z7277,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4292,Z689,Z689⟩,⟨Z1510,(R Z5470 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6695 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7509 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4712,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1879 38),Z5863,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2682,Z6991,Z2682,Z2682⟩,⟨Z3540,Z7645,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z7659,(R u1 Z6 1)⟩,⟨Z902,(R Z4734 u72 72),Z902,Z902⟩,⟨(R Z1918 u102 102),Z5871,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6999 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7821 u118 118),(R u65 Z226 65)⟩,⟨Z1078,Z4944,Z1078,Z1078⟩,⟨Z2050,(R Z6228 u118 118),Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z7154,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4010 u72 72) u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1285 u90 90),(R (R Z5232 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z6507,Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R Z7292 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,Z4303,Z697,Z697⟩,⟨(R u96 Z1529 96),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2531 113),(R Z6704 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7520 u88 88) u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7694,(R u65 Z30 65)⟩,⟨Z960,(R Z4780 u72 72),Z960,Z960⟩,⟨(R u38 Z1936 38),Z6071,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2764,Z7031,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u72 72),Z3823,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1095,Z5047,Z1095,Z1095⟩,⟨(R u106 Z2112 106),Z6283,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7188 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4120,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,(R (R Z5332 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2364,Z6560,Z2364,Z2364⟩,⟨Z3194,(R Z7341 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z723,(R (R Z4374 u26 26) u90 90),Z723,Z723⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2547 49),Z6907,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R (R Z7544 u88 88) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7746 u118 118),(R u65 Z67 65)⟩,⟨Z985,(R (R (R Z4813 u26 26) u72 72) u90 90),Z985,Z985⟩,⟨Z2006,(R Z6116 u88 88),Z2006,Z2006⟩,⟨(R u127 Z2841 127),(R Z7091 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1153,(R (R Z5109 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6356 u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3045 127),Z7226,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4186,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1427 96),(R Z5379 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u118 118),Z7413,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4448,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1771,(R (R Z5579 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2621 113),(R Z6946 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7587,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z7791,(R u65 Z130 65)⟩,⟨Z1046,(R Z4890 u72 72),Z1046,Z1046⟩,⟨(R u38 Z2034 38),(R Z6180 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2880,Z7120,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1194,Z5188,Z1194,Z1194⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6416,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3100 108),(R Z7255 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4258 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5418 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u108 Z2497 108),(R Z6648 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3257 127),(R Z7491 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4640,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1817,(R Z5782 u100 100),Z1817,Z1817⟩,⟨Z2660,Z6972,Z2660,Z2660⟩,⟨Z3505,Z7619,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,Z7670,(R u1 Z18 1)⟩,⟨Z913,(R (R Z4741 u72 72) u100 100),Z913,Z913⟩,⟨Z1923,Z6035,Z1923,Z1923⟩,⟨(R Z2698 u100 100),(R Z7007 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7829,(R u65 Z237 65)⟩,⟨Z1082,(R (R Z4967 u26 26) u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6255,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2946 113),Z7167,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4030 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1343,(R Z5274 u100 100),Z1343,Z1343⟩,⟨Z2344,Z6531,Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z7310 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,Z4310,Z706,Z706⟩,⟨(R u96 Z1541 96),(R (R Z5517 u26 26) u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2535 113),(R Z6887 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7524 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7715,Z35⟩,⟨Z966,(R (R (R Z4785 u26 26) u72 72) u90 90),Z966,Z966⟩,⟨(R u38 Z1940 38),Z6079,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2773 38),(R Z7036 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3829,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1110,(R (R Z5074 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2125,Z6292,Z2125,Z2125⟩,⟨(R u106 Z2997 106),Z7199,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4133 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1392 u95 95),(R (R Z5337 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2377,Z6572,Z2377,Z2377⟩,⟨Z3198,Z7374,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4400 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6914,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R (R Z7550 u88 88) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7752 u118 118),Z88⟩,⟨(R u68 Z999 68),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2013,Z6136,Z2013,Z2013⟩,⟨(R u127 Z2850 127),Z7097,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z375 u4 4),Z3864,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1168,(R (R Z5113 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u106 Z2181 106),(R Z6367 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3057 127),Z7235,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R Z4198 u26 26) u90 90),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1444 u90 90),Z5394,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7432 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4498,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1784,(R (R Z5583 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2632 113),(R Z6950 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7591,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3721,(R Z7796 u118 118),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1053,(R Z4897 u72 72),Z1053,Z1053⟩,⟨Z2038,Z6196,Z2038,Z2038⟩,⟨Z2885,(R Z7126 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z450 65),(R Z3974 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1203 u32 32),(R Z5198 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2275 108),Z6455,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),(R Z7263 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4264,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1495 u95 95),(R (R Z5425 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2510 49),Z6660,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z7499 u88 88) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4692,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1830,Z5824,Z1830,Z1830⟩,⟨Z2667,Z6979,Z2667,Z2667⟩,⟨Z3519,(R Z7630 u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7676 u118 118),(R u65 Z22 65)⟩,⟨Z922,(R Z4752 u72 72),Z922,Z922⟩,⟨(R u38 Z1928 38),Z6044,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2707 49),(R Z7014 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z249,Z3793,Z7837,Z249⟩,⟨Z1087,(R (R Z4974 u26 26) u90 90),Z1087,Z1087⟩,⟨Z2083,Z6263,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z7171,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4042 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1356,(R Z5317 u100 100),Z1356,Z1356⟩,⟨(R u38 Z2350 38),Z6540,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3163 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,(R (R Z4315 u26 26) u90 90),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6895,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,(R Z7530 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7728 u118 118),(R u1 Z43 1)⟩,⟨Z971,(R Z4791 u72 72),Z971,Z971⟩,⟨(R u38 Z1944 38),Z6091,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2811 63),(R Z7054 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3842,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5085,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6315,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3008 106),(R Z7206 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4138,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1403,Z5344,Z1403,Z1403⟩,⟨(R u106 Z2386 106),Z6580,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3203,Z7396,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4408 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5563 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6925,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,(R Z7561 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,Z7765,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2025,Z6144,Z2025,Z2025⟩,⟨Z2860,Z7108,Z2860,Z2860⟩⟩,⟨⟨(R Z379 u4 4),Z3874,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5156 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2212 u44 44),(R Z6376 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z7240,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),Z4224,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1465,Z5409,Z1465,Z1465⟩,⟨(R Z2476 u44 44),(R Z6624 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3247 63),Z7450,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4560 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5643,Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R Z6955 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z7598,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3742,Z7805,(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z1063,(R (R Z4907 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u38 Z2042 38),Z6207,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7136,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z460,(R Z3986 u72 72),Z460,Z460⟩,⟨Z1248,(R (R Z5208 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6468,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3115,Z7274,Z3115,Z3115⟩⟩,⟨⟨Z676,Z4282,Z676,Z676⟩,⟨Z1500,(R (R Z5430 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6671,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7503 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨Z2671,Z6988,Z2671,Z2671⟩,⟨Z3536,(R Z7641 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7685 u118 118),(R u65 Z26 65)⟩,⟨Z948,(R Z4764 u72 72),Z948,Z948⟩,⟨(R u38 Z1932 38),Z6063,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2743 113),(R Z7020 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3800,(R Z7851 u118 118),(R u38 Z263 38)⟩,⟨Z1091,(R (R Z4978 u26 26) u90 90),Z1091,Z1091⟩,⟨(R Z2107 u42 42),Z6271,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,Z7177,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4066 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1371,Z5325,Z1371,Z1371⟩,⟨(R u38 Z2357 38),Z6548,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3175,Z7331,Z3175,Z3175⟩⟩,⟨⟨Z719,(R (R Z4369 u26 26) u90 90),Z719,Z719⟩,⟨(R u96 Z1645 96),(R (R Z5528 u26 26) u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2543 49),Z6902,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R (R Z7537 u88 88) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,Z7740,(R u68 (R u65 Z63 65) 68)⟩,⟨Z977,(R Z4797 u72 72),Z977,Z977⟩,⟨Z1978,Z6099,Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z7081,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1130,(R (R Z5102 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u106 Z2172 106),Z6336,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3023 63),(R (R Z7213 u88 88) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u68 Z599 68),Z4166,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R (R Z1416 u26 26) u32 32),Z5360,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2398 u102 102),(R Z6595 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7407 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4415 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R Z5574 u26 26) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,⟨Z3451,(R Z7565 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7778,(R u65 Z126 65)⟩,⟨(R u68 Z1016 68),(R (R Z4865 u72 72) u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z6159,Z2030,Z2030⟩,⟨Z2872,(R Z7116 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z423 1),Z3878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1186,Z5180,Z1186,Z1186⟩,⟨(R u108 Z2219 108),(R (R Z6396 u88 88) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),(R Z7246 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4244,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5414,Z1471,Z1471⟩,⟨(R u108 Z2491 108),Z6639,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3251 127),(R Z7486 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4628,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5774 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2655,Z6964,Z2655,Z2655⟩,⟨Z3498,Z7611,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3756,Z7816,(R u1 Z212 1)⟩,⟨Z1074,Z4937,Z1074,Z1074⟩,⟨(R u38 Z2046 38),Z6219,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7145,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z3995 u26 26) u72 72) u90 90),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1274,(R (R Z5223 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2319,Z6491,Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z7287,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4294,Z690,Z690⟩,⟨Z1520,Z5484,Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z6696 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4718,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1880 38),Z5864,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2684,Z6993,Z2684,Z2684⟩,⟨Z3542,Z7649,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,Z7666,(R u1 Z8 1)⟩,⟨Z903,(R Z4735 u72 72),Z903,Z903⟩,⟨(R Z1919 u102 102),Z5938,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2695,Z7000,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7822,(R u65 Z227 65)⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨Z2064,Z6231,Z2064,Z2064⟩,⟨(R u49 Z2932 49),Z7155,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4012 u72 72) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1286 u90 90),(R (R Z5233 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,Z6520,Z2341,Z2341⟩,⟨(R u63 Z3139 63),(R Z7293 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,Z4304,Z702,Z702⟩,⟨(R u96 Z1530 96),(R (R Z5513 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2532 113),Z6707,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7521 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,Z7709,(R u65 Z31 65)⟩,⟨Z961,(R Z4781 u72 72),Z961,Z961⟩,⟨(R u38 Z1937 38),Z6072,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2767 38),(R Z7032 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3826,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1096,Z5054,Z1096,Z1096⟩,⟨(R u106 Z2113 106),(R Z6287 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7190,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4126,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1388 u95 95),(R (R Z5334 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2368 38),(R Z6563 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3195,Z7342,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4376 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z6908,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R Z7546 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7748,(R u65 Z68 65)⟩,⟨Z988,(R (R (R Z4814 u26 26) u72 72) u90 90),Z988,Z988⟩,⟨Z2007,Z6131,Z2007,Z2007⟩,⟨(R u127 Z2846 127),(R Z7092 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3861,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1154,(R (R Z5110 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6359 u88 88),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3050 127),Z7230,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4190,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u96 Z1437 96),(R Z5380 u100 100),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6604,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z7419,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4458,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1772,(R (R Z5580 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2622 113),(R Z6947 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3706,Z7793,(R u68 Z175 68)⟩,⟨Z1048,(R Z4891 u72 72),Z1048,Z1048⟩,⟨Z2035,Z6188,Z2035,Z2035⟩,⟨Z2882,Z7121,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,Z5191,Z1195,Z1195⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6423,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3105 108),Z7256,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4259 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,(R (R Z5419 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u108 Z2498 108),Z6651,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3258 127),(R Z7494 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4646,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1819,(R Z5783 u100 100),Z1819,Z1819⟩,⟨Z2664,Z6975,Z2664,Z2664⟩,⟨Z3506,Z7622,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7671 u118 118),(R u65 Z19 65)⟩,⟨(R Z914 u90 90),(R Z4747 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1925 38),Z6036,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2699 u100 100),Z7009,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R Z7830 u118 118),(R u65 Z238 65)⟩,⟨Z1083,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1083,Z1083⟩,⟨(R (R Z2080 u72 72) u102 102),Z6256,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2947 113),(R Z7168 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4032 u72 72),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1344,Z5311,Z1344,Z1344⟩,⟨Z2345,Z6535,Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z7313 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,Z4312,Z708,Z708⟩,⟨(R u96 Z1542 96),(R (R Z5518 u26 26) u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2536 113),Z6889,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7527 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7716 u118 118),(R u1 Z40 1)⟩,⟨Z967,(R Z4786 u72 72),Z967,Z967⟩,⟨(R u38 Z1941 38),Z6080,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2775,Z7042,Z2775,Z2775⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3830,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1119,(R Z5078 u100 100),Z1119,Z1119⟩,⟨Z2135,(R Z6296 u88 88),Z2135,Z2135⟩,⟨Z3002,(R Z7200 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z565,(R (R Z4134 u26 26) u90 90),Z565,Z565⟩,⟨(R Z1393 u95 95),(R (R Z5338 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,Z6575,Z2378,Z2378⟩,⟨Z3199,Z7380,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4402 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6915 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R Z7551 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,Z7753,(R u1 Z101 1)⟩,⟨Z1000,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1000,Z1000⟩,⟨Z2015,Z6139,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z7103,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z376 u4 4),Z3866,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5114 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u106 Z2182 106),(R Z6368 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3061 127),(R Z7236 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4199 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z7433,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4506,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1785,(R (R Z5584 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u113 Z2633 113),(R Z6951 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7593,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3724,Z7799,(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1057,(R Z4898 u72 72),Z1057,Z1057⟩,⟨Z2039,Z6199,Z2039,Z2039⟩,⟨Z2891,Z7128,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),(R Z3978 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1204 u32 32),Z5204,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6459,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3111 108),Z7269,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4266,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u95 95),(R (R Z5427 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),Z6663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z7500 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4693,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1839 u44 44),Z5827,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2668,(R Z6980 u118 118),Z2668,Z2668⟩,⟨Z3522,Z7631,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7682,(R u65 Z23 65)⟩,⟨Z935,(R Z4753 u72 72),Z935,Z935⟩,⟨(R u38 Z1929 38),(R Z6045 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2719 49),Z7016,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3794,(R Z7842 u118 118),Z258⟩,⟨Z1088,(R (R Z4975 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2096,Z6264,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z7172 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4046 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z5319,Z1364,Z1364⟩,⟨Z2351,Z6543,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z7319 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R (R Z4316 u26 26) u90 90),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5524 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6898,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7532 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7729,(R u1 Z44 1)⟩,⟨Z972,(R Z4793 u72 72),Z972,Z972⟩,⟨(R u38 Z1948 38),Z6092,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2814 63),Z7057,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5087,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6316,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3013 u90 90),(R Z7208 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4142,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,Z5346,Z1404,Z1404⟩,⟨(R u106 Z2387 106),Z6587,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3210,(R Z7397 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4410 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5564 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6929,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,(R (R Z7562 u88 88) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z7766 u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2027,Z6147,Z2027,Z2027⟩,⟨Z2866,Z7110,Z2866,Z2866⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨(R Z1181 u95 95),Z5168,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2214 u44 44),(R Z6380 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z7241,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),Z4232,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1466,Z5411,Z1466,Z1466⟩,⟨(R Z2477 u44 44),Z6627,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),Z7465,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4568 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,Z5683,Z1789,Z1789⟩,⟨Z2645,(R Z6956 u88 88),Z2645,Z2645⟩,⟨Z3493,Z7601,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3745,Z7812,Z194⟩,⟨Z1070,Z4920,Z1070,Z1070⟩,⟨(R u38 Z2043 38),Z6208,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7138,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z470,(R Z3988 u72 72),Z470,Z470⟩,⟨(R Z1259 u26 26),(R Z5212 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6472,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z7275,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z682,Z4284,Z682,Z682⟩,⟨Z1508,(R Z5465 u100 100),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6691,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7505 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5856,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2678,Z6989,Z2678,Z2678⟩,⟨Z3538,Z7642,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7686,(R u65 Z27 65)⟩,⟨Z949,(R Z4769 u72 72),Z949,Z949⟩,⟨(R u38 Z1933 38),Z6064,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2744 113),Z7021,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3810,(R Z7852 u118 118),(R u38 Z267 38)⟩,⟨Z1092,(R Z5013 u100 100),Z1092,Z1092⟩,⟨(R Z2108 u42 42),Z6272,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z7181,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4067 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,(R (R Z5327 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2358,Z6555,Z2358,Z2358⟩,⟨Z3177,Z7333,Z3177,Z3177⟩⟩,⟨⟨Z720,(R (R Z4370 u26 26) u90 90),Z720,Z720⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5529 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2544 49),(R Z6903 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R Z7538 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,Z7741,(R u68 (R u65 Z64 65) 68)⟩,⟨Z979,(R Z4798 u72 72),Z979,Z979⟩,⟨Z2001,Z6100,Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R Z7083 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1132,(R (R Z5103 u26 26) u90 90),Z1132,Z1132⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6343 u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3024 63),Z7217,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4168,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5361,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2401,(R Z6596 u118 118),Z2401,Z2401⟩,⟨(R Z3225 u118 118),(R Z7408 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4418 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5576 u26 26) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),Z6935,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R Z7566 u88 88) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7779,(R u65 Z127 65)⟩,⟨(R Z1018 u88 88),(R Z4877 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z2031 38),(R Z6163 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2874,Z7117,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1188,Z5182,Z1188,Z1188⟩,⟨(R u108 Z2223 108),(R Z6397 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z7248,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z643,Z4248,Z643,Z643⟩,⟨Z1473,Z5415,Z1473,Z1473⟩,⟨(R u108 Z2492 108),Z6640,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3253 127),Z7487,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4634,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1813 u100 100),(R Z5775 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,Z6968,Z2656,Z2656⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3758,(R Z7817 u118 118),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4938 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2047,Z6220,Z2047,Z2047⟩,⟨Z2912,Z7149,Z2912,Z2912⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1277,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1277,Z1277⟩,⟨Z2326,Z6495,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z7288 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,Z4298,Z691,Z691⟩,⟨(R (R Z1522 u26 26) u32 32),Z5500,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2528 113),Z6699,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7511 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z887,Z4720,Z887,Z887⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨Z2686,Z6994,Z2686,Z2686⟩,⟨Z3543,(R Z7650 u118 118),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29697 ok29697)
