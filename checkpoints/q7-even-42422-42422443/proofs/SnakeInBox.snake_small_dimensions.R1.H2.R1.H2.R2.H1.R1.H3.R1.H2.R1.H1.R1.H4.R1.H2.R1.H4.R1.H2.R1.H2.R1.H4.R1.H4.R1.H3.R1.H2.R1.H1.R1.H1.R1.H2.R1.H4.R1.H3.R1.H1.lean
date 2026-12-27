import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s12736 : Store4 := (node (node (node (node (node (lf 57349) (lf 1378164161762451474) (lf 16846332147) (lf 1966192)) (node (lf 9731940491) (lf 35738222010417) (lf 8658067569) (lf 860288694903832612)) (node (lf 12550627475) (lf 14832787605) (lf 3211591) (lf 1062957271447494724)) (node (lf 1384489) (lf 16443613413) (lf 7084306414808068325404) (lf 936838887815643172))) (node (node (lf 1409392645) (lf 101717107859607) (lf 2023655) (lf 630578720997998600)) (node (lf 26939175854093) (lf 179227241070663) (lf 3178761) (lf 882810541734133802)) (node (lf 8117288054694580748428) (lf 16510402710) (lf 3318163) (lf 666607514862911496)) (node (lf 12416524453) (lf 1974501) (lf 8043708243428550230044) (lf 891813885987192880))) (node (node (lf 4765048839) (lf 12886417576) (lf 68727329366109) (lf 1062924286098661384)) (node (lf 1204243) (lf 1486237360290619402) (lf 3490079) (lf 129755190755376)) (node (lf 270365) (lf 1810589) (lf 3391869) (lf 9002812823478508863496)) (node (lf 12684976269) (lf 1639378441399517284) (lf 138549740404776) (lf 8707755013380910923826))) (node (node (lf 5033271307) (lf 12953559227) (lf 9445872513900345131196) (lf 1098983321835044876)) (node (lf 450583) (lf 16174948559) (lf 3227955) (lf 882810542942093372)) (node (lf 160535408844804) (lf 1892581) (lf 7084333429808762830864) (lf 8707709956493916209164)) (node (lf 1071961176664260774) (lf 16040714415) (lf 131953073193006) (lf 1071961176664260774)))) (node (node (node (lf 1161938600137375748) (lf 133603213598867) (lf 16577880243) (lf 105565330604086)) (node (lf 10537246853) (lf 106115557171361) (lf 17249050865) (lf 936838888822538276)) (node (lf 33537050976269) (lf 16443482309) (lf 3244363) (lf 990900776048754758)) (node (lf 31339370061863) (lf 15369543845) (lf 7084333436405832597532) (lf 846767993437683750))) (node (node (lf 4630683653) (lf 9076653868811560468630) (lf 958521) (lf 105012487651336)) (node (lf 44533509398537) (lf 1695943) (lf 3178765) (lf 990896932791222314)) (node (lf 86441664369572614215221262) (lf 1126020867820241050) (lf 3260781) (lf 6789140484234552836104)) (node (lf 1400875) (lf 7315742795) (lf 95668786282536) (lf 990893079265738800))) (node (node (lf 11208351879) (lf 138001260109995) (lf 114852675792889672121417788) (lf 860280996711710732)) (node (lf 10134659219) (lf 119860593516682) (lf 3227941) (lf 860288695843356722)) (node (lf 532513) (lf 778319) (lf 3539325) (lf 8707745983091911983112)) (node (lf 15906349221) (lf 16980517101) (lf 1425454) (lf 8707809056576439468082))) (node (node (lf 9597722763) (lf 12953559197) (lf 2105595) (lf 860288693830090772)) (node (lf 1237127) (lf 1712273) (lf 3408193) (lf 1098983325056270396)) (node (lf 1368103) (lf 1990887) (lf 105562780467216) (lf 8707628896098669903892)) (node (lf 26941189333009) (lf 13577380161132323012656) (lf 105565330604086) (lf 26941189333009)))) (node (node (node (lf 1138823) (lf 133053390676114) (lf 9224480056519836713138) (lf 113262583201856)) (node (lf 9731956875) (lf 1153027620231119008) (lf 17248952513) (lf 1062939679261450276)) (node (lf 86322065875085) (lf 134155184259268) (lf 3277139) (lf 990902975072010314)) (node (lf 26940786647049) (lf 1958119) (lf 1277980) (lf 882798990016774186))) (node (node (lf 11074084997) (lf 466999) (lf 16980599019) (lf 882810539452432392)) (node (lf 88520417976457) (lf 14027382921) (lf 3490065) (lf 105015708942384)) (node (lf 1564833) (lf 68725718605853) (lf 3457393) (lf 8707628889501600137224)) (node (lf 12550791339) (lf 16846266603) (lf 1376296) (lf 936856480001851440))) (node (node (lf 2751602697) (lf 9224227824150619963546) (lf 139105067180221) (lf 860290892316508172)) (node (lf 14161207443) (lf 44535523139655) (lf 3211559) (lf 990896933328093234)) (node (lf 1319069) (lf 17181671584) (lf 7084252365015470014480) (lf 8707529812508821061644)) (node (lf 129754989936804) (lf 7584211023) (lf 7084369475098456277038) (lf 7748479288848530505784))) (node (node (lf 13624500363) (lf 532543) (lf 2056439) (lf 882786897200971796)) (node (lf 466965) (lf 185825116184594) (lf 3547567) (lf 909834883244310596)) (node (lf 10847144912193109426215) (lf 7315693637) (lf 8855256889685120040976) (lf 6936804515414115024916)) (node (lf 62125695688721) (lf 16175177937) (lf 105565599039546) (lf 62125695688721)))) (node (node (node (lf 1089541) (lf 30239992635415) (lf 138554908754148) (lf 131956025983066)) (node (lf 11745222795) (lf 178127595151364) (lf 3219847) (lf 105014769352746)) (node (lf 103914386137229) (lf 134155184144532) (lf 3244381) (lf 1062964968028889170)) (node (lf 11342766245) (lf 16577781927) (lf 105563585773596) (lf 1062947375842476080))) (node (node (lf 11074183301) (lf 105565532897448) (lf 16846315707) (lf 936823495659749384)) (node (lf 936828446616682632) (lf 1613961) (lf 3293461) (lf 111063492804656)) (node (lf 1237135) (lf 191323345494044) (lf 3309941) (lf 936823494652854280)) (node (lf 1053944579064422538) (lf 9224444023324234301610) (lf 7084369471799921393704) (lf 8707709977384637136946))) (node (node (lf 9731907717) (lf 68723839311931) (lf 139104664527069) (lf 945832893937762316)) (node (lf 1243008891726479364) (lf 1071971074416623758) (lf 3309867) (lf 936849883938816056)) (node (lf 160531382312964) (lf 942181) (lf 7084306408210998558736) (lf 8707664920497642422284)) (node (lf 1433647) (lf 16175194343) (lf 9297996778346138517550) (lf 9003074060844199149628))) (node (node (lf 1206973497100812292) (lf 1564859) (lf 2023615) (lf 945837291984273428)) (node (lf 10537361555) (lf 1990867) (lf 3260741) (lf 945863680263340100)) (node (lf 127005875364007) (lf 6778560549) (lf 131951059927056) (lf 765702099828031524)) (node (lf 62126769446929) (lf 7852679251) (lf 131954281152576) (lf 62126769446929))))) (node (node (node (node (lf 90117) (lf 1378164162030886930) (lf 16443662547) (lf 2064508)) (node (lf 10537246859) (lf 96718788228421268288241696) (lf 8658067521) (lf 860290893927120932)) (node (lf 14698111123) (lf 16443400389) (lf 3227975) (lf 1098986074036666436)) (node (lf 26940786663461) (lf 15906676933) (lf 8855193845887406506012) (lf 1098968476816900132))) (node (node (lf 2483134469) (lf 7010591510958326464662) (lf 16577781943) (lf 666607518017028104)) (node (lf 26939175837705) (lf 179225630400518) (lf 3211529) (lf 882798991828877354)) (node (lf 8117414157133615939732) (lf 51133398278219) (lf 3514795) (lf 8707529810309797806088)) (node (lf 11342749833) (lf 1876137) (lf 95668786282536) (lf 909828284765110320))) (node (node (lf 9597689991) (lf 33539064487979) (lf 68727329366077) (lf 860268902083624972)) (node (lf 3422724115) (lf 1486246156383641610) (lf 3522847) (lf 129749620613168)) (node (lf 2214830097) (lf 16980353181) (lf 3416479) (lf 6936804508817045258248)) (node (lf 15906349227) (lf 16175177963) (lf 100067235512366) (lf 9002902918560800620594))) (node (node (lf 2885804043) (lf 139101174472891) (lf 9445872513900345000124) (lf 860277698713649172)) (node (lf 12282159251) (lf 14027448465) (lf 3522871) (lf 945860937725395004)) (node (lf 11342749829) (lf 1925349) (lf 95667175669776) (lf 8707854071681992327180)) (node (lf 1071961176664260750) (lf 8855513644349823500462) (lf 138550143057966) (lf 1071961176664260750)))) (node (node (node (lf 1106053) (lf 102266796662930) (lf 16846315731) (lf 8855301946572114755638)) (node (lf 702640716170477700) (lf 869299194305118368) (lf 2105597) (lf 990896932388569124)) (node (lf 51129237020685) (lf 14832672917) (lf 3162451) (lf 1062958370959122502)) (node (lf 26940786663433) (lf 7449927719) (lf 8855220867485170778140) (lf 882796790993518630))) (node (node (lf 4630814725) (lf 1515577) (lf 8389615707) (lf 74773166424072)) (node (lf 82209907429036952849072136) (lf 1892551) (lf 3244301) (lf 1062954526829281322)) (node (lf 1319067) (lf 1126020867820175514) (lf 3309933) (lf 747672308155727880)) (node (lf 1342130966965370923) (lf 7315742763) (lf 8855220874082240544808) (lf 1062950674377408560))) (node (node (lf 11208417415) (lf 7010609527555859234970) (lf 139105067245805) (lf 105012756086796)) (node (lf 10403094675) (lf 128656686538890) (lf 3309861) (lf 860290894866645042)) (node (lf 4362346513) (lf 17248788689) (lf 3506559) (lf 8707754990291166740488)) (node (lf 15906152589) (lf 16980484325) (lf 131953073193006) (lf 8707854092572713254962))) (node (node (lf 10403029131) (lf 16980123837) (lf 2105591) (lf 828743701672427540)) (node (lf 1499287) (lf 1728595) (lf 3473729) (lf 891820491177246788)) (node (lf 30239724216359) (lf 1990891) (lf 1179664) (lf 828743699055116308)) (node (lf 62125695688745) (lf 16175194349) (lf 1490998) (lf 62125695688745)))) (node (node (node (lf 1204359) (lf 1089973376620322962) (lf 1675407238955417700) (lf 131954281152576)) (node (lf 9731956871) (lf 21744091205) (lf 2105537) (lf 1098983323445657636)) (node (lf 121506572230797) (lf 120960373522580) (lf 3342675) (lf 945870277333106768)) (node (lf 31338833158153) (lf 2023655) (lf 131951865233436) (lf 8707664936990316838954))) (node (node (lf 10000375941) (lf 532537) (lf 16980599003) (lf 882780300131205128)) (node (lf 114908697043081) (lf 1630345) (lf 3522833) (lf 105015977410608)) (node (lf 1269911) (lf 191323345494106) (lf 3482023) (lf 828737101985349640)) (node (lf 11745452171) (lf 15906726091) (lf 119858042454056) (lf 1098986069003108400))) (node (node (lf 9740061023700435124228) (lf 9224227823600260169882) (lf 141304224719085) (lf 882810539720867852)) (node (lf 14161240211) (lf 114912858300615) (lf 3162411) (lf 860290895269298232)) (node (lf 12953329809) (lf 17181573280) (lf 85771570872336) (lf 738667307924226060)) (node (lf 129753781928076) (lf 7584210991) (lf 100067235512366) (lf 8117414170323392626744))) (node (node (lf 7453250302387237781643) (lf 516151) (lf 2056431) (lf 891794096455729172)) (node (lf 466953) (lf 1522279352254488594) (lf 3178821) (lf 936856487451033668)) (node (lf 10847144907794660253702) (lf 7315693605) (lf 105562780467216) (lf 8707745989688981749780)) (node (lf 35737416572945) (lf 17248952529) (lf 1523770) (lf 35737416572945)))) (node (node (node (lf 872488965) (lf 93696104730989123407757334) (lf 974903) (lf 138554572243056)) (node (lf 11745222791) (lf 178127595151364) (lf 3285391) (lf 860285396771553322)) (node (lf 121506572181645) (lf 16510501062) (lf 3277149) (lf 1099008064269221996)) (node (lf 12416524455) (lf 15503777959) (lf 8855301932278463594524) (lf 1098976173398310960))) (node (node (lf 13221798021) (lf 105565532897448) (lf 16846250203) (lf 945830694914506760)) (node (lf 936836693155233932) (lf 1712265) (lf 3326229) (lf 114355585286192)) (node (lf 1564823) (lf 1810651) (lf 3252619) (lf 1062924286098276360)) (node (lf 12684976293) (lf 1941613) (lf 105564391079976) (lf 9002857882564526833714))) (node (node (lf 11342585993) (lf 68723570860061) (lf 139104664395965) (lf 990868890211549196)) (node (lf 10537312403) (lf 1712209) (lf 3244337) (lf 1062954527768805432)) (node (lf 160535408869413) (lf 876647) (lf 8855193839290336739344) (lf 9002812825677532119052)) (node (lf 26941189349415) (lf 16175194287) (lf 105564793733166) (lf 26941189349415))) (node (node (lf 1206980094371930122) (lf 1564855) (lf 1958079) (lf 1062930883168428052)) (node (lf 10537361547) (lf 1728659) (lf 3293509) (lf 990899682979577924)) (node (lf 1035923583082487942) (lf 1941733) (lf 138548129792016) (lf 828752495148138532)) (node (lf 11215908654132681310224) (lf 7852679219) (lf 138551351017536) (lf 11215908654132681310224))))) (node (node (node (node (lf 155653) (lf 102816619585683) (lf 16443662515) (lf 138554572243056)) (node (lf 9731940485) (lf 96718788228421268288176160) (lf 1056881) (lf 882810541331480612)) (node (lf 14698111115) (lf 14161584277) (lf 3342663) (lf 909835982755938374)) (node (lf 31338833174565) (lf 15906676901) (lf 95667980976156) (lf 9002812838871671652388))) (node (node (lf 4630618117) (lf 9076653869361651925142) (lf 2023607) (lf 860277697908342792)) (node (lf 44531361882121) (lf 1468229558850871302) (lf 3293449) (lf 945860936517435434)) (node (lf 8117414155484147122316) (lf 104576584825608357357961242) (lf 3178861) (lf 6125057697579801018376)) (node (lf 12416524425) (lf 1974441) (lf 6862972514117985091624) (lf 936849882931986480))) (node (node (lf 10134560903) (lf 67623924949035) (lf 68727329235005) (lf 666609717040283660)) (node (lf 5570207763) (lf 12175328519692063694858) (lf 3178789) (lf 134153237332016)) (node (lf 4362346525) (lf 16980353181) (lf 3473789) (lf 7674674271766769500168)) (node (lf 15906201741) (lf 16980484331) (lf 102266258800686) (lf 8707800049377184710706))) (node (node (lf 2885902347) (lf 12685107357) (lf 9445872513899808129212) (lf 860280997248581652)) (node (lf 1237139) (lf 16174948559) (lf 3244349) (lf 990896933999181884)) (node (lf 15369314469) (lf 1990885) (lf 8855220860888101011472) (lf 9003074034455920082956)) (node (lf 1071961176664227982) (lf 70926084186161) (lf 9298239972726016966702) (lf 1071961176664227982)))) (node (node (node (lf 1138821) (lf 133053390700723) (lf 16846315699) (lf 9298023804341949300790)) (node (lf 5301739535) (lf 1153027620231151800) (lf 17249050817) (lf 990882084351082532)) (node (lf 51131384569877) (lf 16443482261) (lf 3195219) (lf 936859779543466058)) (node (lf 31338833174537) (lf 7986798631) (lf 102265050841116) (lf 9002812839971183280166))) (node (node (lf 9463472261) (lf 4362543159) (lf 8389615675) (lf 828737104602660872)) (node (lf 79724190736521) (lf 1630405) (lf 3293453) (lf 1098983323848310826)) (node (lf 1319063) (lf 1126020317460381850) (lf 3342701) (lf 6789149491433807593480)) (node (lf 1342130966160039946) (lf 7181262891) (lf 102265856147496) (lf 1098979471933243440))) (node (node (lf 13356032135) (lf 9224227824150620029098) (lf 139105067245789) (lf 76972189679628)) (node (lf 12013707411) (lf 128657491845258) (lf 3326245) (lf 882810542271004722)) (node (lf 10805813393) (lf 17181671632) (lf 3539327) (lf 8707800026287440527368)) (node (lf 15906349197) (lf 1135039063399416036) (lf 138550143057966) (lf 9003074055346641010738))) (node (node (lf 11476770955) (lf 1135012671898730652) (lf 2105583) (lf 860290892853379092)) (node (lf 3825475605) (lf 185825116242003) (lf 3506497) (lf 891820484734795844)) (node (lf 30239724199943) (lf 133056612319460) (lf 131951059927056) (lf 1062930883168043028)) (node (lf 35737416622097) (lf 16175194321) (lf 131953610063926) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 1499191) (lf 16980549875) (lf 9298239982621621616704)) (node (lf 11745239183) (lf 21743837188) (lf 3162371) (lf 860288695038050342)) (node (lf 88521223348365) (lf 134154513055892) (lf 3391835) (lf 990906273606893648)) (node (lf 31339370061833) (lf 1892519) (lf 138548935098396) (lf 9002812842170206535722))) (node (node (lf 11074117765) (lf 466985) (lf 16980598971) (lf 891787499385962504)) (node (lf 114909770817677) (lf 1712325) (lf 3178773) (lf 107764957872176)) (node (lf 1269903) (lf 191321265094684) (lf 3539313) (lf 846751500763267080)) (node (lf 15772016811) (lf 15906726059) (lf 131952670539816) (lf 6936804531906789441586))) (node (node (lf 9731907719) (lf 1548349) (lf 141304224719069) (lf 882782499154460684)) (node (lf 14161436819) (lf 131405666967755) (lf 3195179) (lf 882810542673657912)) (node (lf 1319057) (lf 843877) (lf 6420223621556246741008) (lf 828739301008605196)) (node (lf 129754989936780) (lf 7449731119) (lf 8855256906177794457646) (lf 9002857885863061717048))) (node (node (lf 1155085) (lf 516143) (lf 2056383) (lf 909808494965243924)) (node (lf 3959660571) (lf 1522279352254488594) (lf 3195205) (lf 936856481008582724)) (node (lf 100617059377319) (lf 7852564549) (lf 8855301925681393827856) (lf 747687701318516772)) (node (lf 62126769446953) (lf 1153054011731837136) (lf 138550948364346) (lf 62126769446953)))) (node (node (node (lf 2483101701) (lf 101717107957927) (lf 2023667) (lf 107764958093380)) (node (lf 13892968591) (lf 1613957) (lf 3293443) (lf 860288695306485802)) (node (lf 121508719730829) (lf 14094483606) (lf 3293533) (lf 6789032397843495747592)) (node (lf 11342766217) (lf 1974503) (lf 113260167282716) (lf 846777889042399280))) (node (node (lf 2617319431) (lf 12886417590) (lf 16846250171) (lf 990866691188293640)) (node (lf 936836693155233928) (lf 114362498449544) (lf 3490077) (lf 115461539381296)) (node (lf 1564815) (lf 14832853149) (lf 3187075) (lf 1098953083654111240)) (node (lf 11476967565) (lf 13429788193594314408036) (lf 8855301938875533361192) (lf 8707746006181656166450))) (node (node (lf 756683911430455428) (lf 68723839311901) (lf 139104127525053) (lf 1062954524816015372)) (node (lf 10537312389) (lf 62127843434513) (lf 3162419) (lf 1062950674377728056)) (node (lf 1315106069458231300) (lf 942183) (lf 95667175669776) (lf 6936804511016068513804)) (node (lf 61026049810471) (lf 16040943791) (lf 8855301942174068244526) (lf 61026049810471))) (node (node (lf 1206980094170578948) (lf 1564847) (lf 1153058960071049406) (lf 860280998322323492)) (node (lf 12550643867) (lf 14832787653) (lf 3342661) (lf 990899676537126980)) (node (lf 1035927981128999046) (lf 2007269) (lf 6420223628153316507676) (lf 846766893926055972)) (node (lf 1466419) (lf 7718199347) (lf 1687630) (lf 1466419))))) (node (node (node (node (lf 155655) (lf 133602945163411) (lf 16577880275) (lf 9297996782744185028662)) (node (lf 10537279629) (lf 96718788228421268019740704) (lf 8657969217) (lf 882795693293994020)) (node (lf 1286173) (lf 16443400341) (lf 3162443) (lf 945864779774967878)) (node (lf 22542605918217) (lf 16443547813) (lf 6862972507520915324956) (lf 828753594659766310))) (node (node (lf 2483200005) (lf 9076653869361651826838) (lf 1056885) (lf 747672311309844488)) (node (lf 44533509398541) (lf 179227241013254) (lf 3326217) (lf 945849386612178986)) (node (lf 8117414157133615890572) (lf 121510733439179) (lf 3244397) (lf 738665108900970504)) (node (lf 828755251310133384) (lf 131956832239784) (lf 7084333443002902364200) (lf 945857082320945200))) (node (node (lf 11208302727) (lf 138001394393267) (lf 68726792364093) (lf 860277698176778252)) (node (lf 5570453523) (lf 128657491869899) (lf 3195173) (lf 134148203995184)) (node (lf 270353) (lf 778331) (lf 3506557) (lf 8707709954294892953608)) (node (lf 12684927117) (lf 16175177957) (lf 105564793733166) (lf 9002947954557074407474))) (node (node (lf 5033517067) (lf 16980091067) (lf 115457138689183988937637950) (lf 105013292957716)) (node (lf 12282159239) (lf 1974481) (lf 3350935) (lf 1062954528037240892)) (node (lf 125355601207428) (lf 1925351) (lf 100065222246416) (lf 8707610881700160389140)) (node (lf 35737416622121) (lf 111225898279995991998988336) (lf 102266795671606) (lf 35737416622121)))) (node (node (node (lf 1204357) (lf 133053122240658) (lf 16309182643) (lf 105565599039546)) (node (lf 5301985295) (lf 1153027620231151776) (lf 2105585) (lf 1062954526426628132)) (node (lf 85837127663781805736280076) (lf 16443285653) (lf 3227987) (lf 945866978798223434)) (node (lf 31339370061861) (lf 6912794663) (lf 105563585773596) (lf 828755793683021866))) (node (node (lf 10000343173) (lf 4362543159) (lf 16980599027) (lf 860290892048072712)) (node (lf 114908697059469) (lf 1712327) (lf 3326221) (lf 105015306240048)) (node (lf 1319055) (lf 1810525) (lf 3285391) (lf 8707610875103090622472)) (node (lf 1342130966965346314) (lf 16040960235) (lf 105564391079976) (lf 882808885621522480))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 139105067180253) (lf 860288693293219852)) (node (lf 14161191059) (lf 1695823) (lf 3162407) (lf 882803389875388466)) (node (lf 12953329821) (lf 14765654176) (lf 85771570872336) (lf 9003074032256896827400)) (node (lf 103365502861452) (lf 1957999) (lf 6863008546213539004462) (lf 7231970454783723536440))) (node (node (lf 13624254603) (lf 1564735) (lf 2105535) (lf 882810540257738772)) (node (lf 172041) (lf 185823505571858) (lf 3522881) (lf 909834889686761540)) (node (lf 10846928735012546469894) (lf 7852630117) (lf 7084369458605781860368) (lf 9002812830075578630164)) (node (lf 62126769446959) (lf 17248952557) (lf 138550679928886) (lf 62126769446959)))) (node (node (node (lf 80273610948740) (lf 31339772796967) (lf 16980549861) (lf 119860592590926)) (node (lf 13892722831) (lf 178127595151364) (lf 3187075) (lf 882796792805621798)) (node (lf 121506840682637) (lf 1098999269451923604) (lf 3178845) (lf 1062963868517261392)) (node (lf 92919941079177) (lf 16040911015) (lf 7084369465202851627036) (lf 828760191729549360))) (node (node (lf 13221601413) (lf 106115288719529) (lf 16846315739) (lf 909801897895477256)) (node (lf 720655664502898824) (lf 14027366537) (lf 3227925) (lf 107758515421232)) (node (lf 1564827) (lf 1567320846287716380) (lf 3277173) (lf 882780298319101960)) (node (lf 15772115115) (lf 15772246187) (lf 138549740404776) (lf 9002839868166017318962))) (node (node (lf 92918464454789) (lf 35738222026781) (lf 141304224653501) (lf 891789698409218060)) (node (lf 1220629) (lf 1071971074416656526) (lf 3244331) (lf 882806688410271800)) (node (lf 1581217) (lf 876645) (lf 92368640737296) (lf 882782497342357516)) (node (lf 129754989887628) (lf 16175194347) (lf 102266258800686) (lf 8707854098070271393852))) (node (node (lf 9887580933094851559428) (lf 1581247) (lf 2023663) (lf 936830092729516052)) (node (lf 6107144219) (lf 1794259) (lf 3227973) (lf 945863686705791044)) (node (lf 100616656707719) (lf 7852564517) (lf 119856431841296) (lf 6789149506826970382372)) (node (lf 62125695639569) (lf 1990771) (lf 1572928) (lf 62125695639569)))) (node (node (node (lf 4630585349) (lf 135802102669491) (lf 16577880247) (lf 860264503768612872)) (node (lf 1187857) (lf 1630279) (lf 3326211) (lf 860290894329774122)) (node (lf 6936696433977169445004) (lf 16510501014) (lf 3342685) (lf 8707493781512778776584)) (node (lf 101716168319113) (lf 1892521) (lf 131951865233436) (lf 882806686598234160))) (node (node (lf 4764803079) (lf 12416630952) (lf 2072701) (lf 1062954524547579912)) (node (lf 936836693155217544) (lf 1486246157188972619) (lf 3522845) (lf 120959097602096)) (node (lf 855771900466610318) (lf 2072797) (lf 3219847) (lf 8707664918298619166728)) (node (lf 15906201765) (lf 1639371844329750628) (lf 131952670539816) (lf 9002893911361545863218))) (node (node (lf 2885787659) (lf 1423205656265465884) (lf 9445872513900345131228) (lf 1062926485121916940)) (node (lf 85771907383428) (lf 1712335) (lf 3195187) (lf 1098983324787834936)) (node (lf 1315106069458231300) (lf 942187) (lf 6715398548333900709904) (lf 7674674273965792755724)) (node (lf 855780147877691534) (lf 16040911023) (lf 9298023799943902789678) (lf 855780147877691534))) (node (node (lf 1206980094371930116) (lf 1581121) (lf 1056893) (lf 105014366699556)) (node (lf 14698127515) (lf 16443482323) (lf 3162439) (lf 1062957277017636932)) (node (lf 1035927981531652230) (lf 1876133) (lf 92369446043676) (lf 882795691481890852)) (node (lf 32439284424723) (lf 16577896691) (lf 1785946) (lf 32439284424723))))))
set_option maxRecDepth 524288 in
private def p12736 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13613d827d073601340bf48818022022a42ac85502c10b3619382cc90ff018403e440f84f209ec109c0d5081e084a43ec3b30799172e2fc81ed0b9521ee202820c90f3095c2fa487780be01f2255c4ab09911a5634a859584f609dc11e458d8b1e163412c85948d2b1a5443ac27b04ee20a2439c43f020e09b2438c27904f608341058365001e059a11cc27b04ee08e2437c02b10970a4c425815c88131034204485f802e026442f44a389460a52049c0910126005a258c4b1050d21b6134828e8fbb11b43ee81e484630de414c421b81ca0c82069c23101c2106c10d40d181a6034409f486b82a20d041a7452184f608dc29043e181fa094204ec3e1013a0b62434c2f7063d219e249835090cb09a441248638856112207cc0f901b60482430c0cd04152176075832089c7138c233480f8026037a1ecc237101e11ac236885c821f0f64087485f8366078a42dc17503c2077c23b885a90bb05d40f2885b8272089a426c26110991fee04e87fa90b301e442bc4af09f913d6021805c89db016c27a44bd82aa122c1a94285850a043c25e84ec90ab212c14c484f825e0d4a426c84f03620a3c095812f10990d0e2458342903f054c40f4409881211f2429c491051d214623681e4887b10f4128484f836211a42368251026a20da426c83708e60942297c4490a5e13a2425c4cd09f90f6e17383da810b122c418405780ae021405c484981c6089a423c3c706d921160428081002d210e019808a9083024c05e483f85ce13722a4c3d303de152241bc1b103c5152641b84e707cd0f661ec8548907b0b9c247882c907705441a9483988ee0c8241bc1451013121c14244b1896213b229ac09503c50d0e1a18808806300c40b344e789ce14d2418c2e9105b05541a9480982a20d423ffc3d107d11fee1f081e2896702ac25983e88fe7126c27c432588560c92148c2770521011601c85408087010c022813e8fdf0dec1d347db82521302259c4b30a691586008805c8a9b0aa4190454b8efe0dd43c14543806215061bf8166809300cc024420784f6081a1eec27d07b914f61b787fa8a770dbc3ff453784f220c2299c1f70ac109c613887da8a4704c43f74521891e2022278c0270fe50a1e1388286843709cc10d428384e20a0a277c0290529127e278849e89cf13c427744e389e2138a259c4f1096504a62918128897b148c25e44b18a4612c2004c4e70011133627384cc895f139c25744a789ce129a24ec52109391476290851c895b148425645318a6614c2297c5430a8114562a185148a3714bc29b45198a5e146a285c53b0a31142629d850889cb14ec27244db8a76136a255c53b0955125629e8494898714f428544678a9a119a260c54b08cd04a62608128893f130c0944009893e002224ec49d0011125624a8008864b0d1c1924197832e20b2148c1570521129613c84a4835f0eb40d7482182a620823fcc3730ff1202e0a8880a8fdb09f43f647e784f21f9a0f0c27d03c1089e13d8226845309ec114425384f2094a126c2790499092e13c824a844709ec111428d84ee0a321c3c387103112d60618201096a036241ac39502f520ce1be83a706d21062418c1b1049520be084871e8867041421940998136026400b44bf867e0d421ecc4f1097d0f5e1ec83d706d916e611a8233046216e222fc395074d1086235847108bd03ee07d8083023d0aae21082ab0641093e13c824e905b00c4023805c894b10d412743df8a421292128c27904a1079613e81e4851709dc0a7828a87bb07841ef83dd06d920ae173848f06a50a4624982908e3b1c7439980a50ea91c7605380a90e391dae3b580ef0e6520a611882330bd113ee01c80de835f019c0d7431388060c4a1c4c52109f500ee1c4803b02cd12e629084b8897713f427384ba8fc70e6c3f14827891a1192412c4931047055c1474821812a02ea40fc48d051d1f6e24182828093021c04187db0092005a40ec371052d206e1b7801d02c1204e1b78443078112d605f84b489eb055440944dd892613d205fc53d09b902e605f812f0171206601c81668ac307ac0fa856089eb055c1a944a3894613d2112c01f052d081e00b80e3040e089240bc06f059110be218842f06d920560a98813812a02f2408c06f0595203e13b8290901b0df41d342cd80de0b32405c34106a120260ab8290824f054c05b4125824a04ac0934807871e0104153453f82ba131e02984c7094714fc25143db87b60fd2402c03301bd200e0aa849305d20d4a400c52709911ffe22083c08ffb125c27947fb8882104a3fcc02302c1149e29d85268fef110c20945078a0e14f4279429b86ea00a414d47f5818a03623f9c37702c11fc621280eb063d1fbe097812d03ca11dc11347ed87b60792219c433065108861ca819b0442012e025817c8fd71f9406f47e9876e01c416547e7887a09323f2c0cb019204fa0f1c27d03c51f6e0888115010604fc064808b002e044408a87da89a71f9426944ff8a7a141a24bc49709fd144629e84d28a03000c26fc3ab0359126e24d85108933126428044d189a214fc26f47e58a7a1492270c53f09a1077e13e81de89af134429f84d4899f14f426740e989c214ec26b40e581ca03a400b40e381ce038c00b428f84ee0a3a3f1c04d02f90a1613882848fc3033410747df819a101410747dd88de01243edc04b027d) (ReplayFast.packedGroup 6 0x79c2f0417b808e05ea437c1330651142e19984f78a1613da404c2e90171139e40484e710dd1cae0338884886710cc2954397846616ea0c9c1930e5505ee1cb817a8a97152c1bb83790f65104e1fc8412850f121c143486f890e0f9a3b8c0ef0ee121b62738808836706cc04081d28ebf01d40e745e5819e10422b7c5e503f215ba3a2c75f01461d1241cc3a51072218e2b588630c01219e09683508ae30cfc231455f8ae2157a30ac2e70699154619f8464828305240a085508bcb15bc0f685e48c170ebc1e645d587960db22b8c57103f217522efc899100915c6433860a8adf18540f885de8abf15bc2af857090cf07c42e845d583da17522afc1ef0abd172e44185ca90c707c42e4485d8dc608f242ac00b1101212e1c083cc907311b4418453f855e0c82263c01d0a7d081e00e84c702b105360a68087016d039e07382068fb704b43ed4725825a1c9240fc33f02ad0f8e1b4836b07c51f6e09c80bc8e4b04e405d42f985f20c7a291c12b051d0e461c883a689db0ba427643d9825a20e20bac23707b205d429140eb81d608a22fac12b0651149607582268a2b223c26245018a4a14b428884cd0a0205721c7c38f0be909c60a2825d04e113a628a84e88957008c44584ab02b9043e07b810f10c506562368350831306540c4872489af106c07087da82e7135c0b942a7892e0a9a03fc4ad09a101ee03f800300f520060958135016d1fde0a6811e8cdb030c33647f586e6200225cc36f09711f761bc886e8a93121c2a4468f87221a3a38dc02302b905de01282988137026c3ee40e781ce05da25fc48b097d137e02f84de8dd30dd414c46e3884a2172355c391072611f2352c14f10d901a6036806903c51a4e0a8834e8d1f0ebc1bd836c82ef05dc113468b8346150a340c04d030e060c314450f8a16143a33ec26b103d055e0ab88668cdb0fec1004669880a106225dc4bb01b11996000829881bf005406f4663895e222a191c85700f90bce19182f28cc30334108465d801a005408380de854b01041c782a48ca31014108464f870a2062324c0cd09f5191e1c28030858f0ecc163464386aa0a622fac04102e517be1ca821c8baf0fe406288a109e114ae1d982ca89a3018403c42c380c20ea416144b98fee042429c84b90fe9087610e817c89830874107446186f200ac0ae42318fe60a620b8c02b0461057e1bc802b11360132013c34506ba0d14060804d04f609dc36686530cde009c10b823d0da9009e02688a50186009c0af870302e21b840ac80c3098a132c05f84b9040203641fe810d0dee0bfc37d4171804e030c02684610239057e1bb83fb02be080405f84c4823b0474262815f06b20d5410084d102e1047626780bf023911860e08896850b0514142435d86f200ac42a42f3818e0ff4179408f811e13021a2c8750b2a1a0211dc2d300de0c9c164411d82e20d7410040c184761c6c060811d0c8d0c5e13c827d04ee176c12c85d6823b103c342827904f609f413b820b10c2083400a866306d610140dc86930cfa0c5c230826d023a07341a2868b08821a3a230c6930d0a198c21f8345839a1a3c1d583450a560f021a2c38905350c5e13c836b04fa06e433e804d0d060c5c0ed867e862f09e413e82770b8a171c18b825904ae17341a285848183013413c827b04fa1274105820d10e200541b581b90182198435681c70dd21b140ed822f03421b7a117c27d04ee212a060c27904f6082c106836b04fa00540dc804d0c9e03040e386490c96076c11740c1913a1274328827b04f208341b5827d041600540dc864f0c8603041dd871b081e11d423784610bde1a8435285f50d3d17be02685ef088608bc0ed86b2845f09ec13e82770b8608bc2e345ef84f609dc2fd822f0bdd190e1dd804d08ea11bc13e86430cca071c230866d0d56199a327c871113a193c0d086688c9f09e413d820b041a0dac13e80150372030443886510776127438d840f009a11d4237864f0ca61a840e384610dc21aac35a464f8776013423a846f04fa193c0e384610cba1af437186a50d57076c22185cc8c9f0684327465d877611d423784610bea068436945f5805209e413b84430fee17d42fd853904ae221a328c6510cba227c36d804d04f209ec13e8277041a0dac44681c70d561b9c43d86c08ca3072c328864f113f0684438488f899e05ca328c1c9037e1924026827d04ee1944325887b83b6212e14085c68e3708ec38d837506de1a1432981cb0dfd1c6e11d827904f6227c1b8887b0d2619840e5871a847707f411d837906ee223a11dc8a30476212c4374899801e0054045484b9132013211dc27b04ee08ec015884a914f1fcc17848a3913a103c02686f70cde009c44f88a302be22960c186b491470fe406288a1898a130c17847f787f21fda44fc1fd111d227613c827b10c1226e0af889983060614358488d84f209f444648978d42076c35a480182b60efe40083be8c3f187c00f801b0ca5187e31880250c3d212e0c0884a9113017c03086a111121bba44ac367079920461d988109127028c029489186d61062447c27904f61c0c43d86cc911b01b40dc488b80be01e2444c27904fa01c61db80710371221e25c80d8910b0eb4161488383f207c42ed46958ae6158c0f78578809b1a54026813b08f20c8224ec27904f621ea047c349011e04a21cdc49d0995)) (q (ReplayFast.packedGroup 6 0xc4e0aa80ba85e307cc2da4285804a029c445420186d60802137c533050a09ba14bc1f303ce158a0f2c12f03c90a160f481e70ae909be2b281f30bb9091604b80910595089e20182c480f3009402f8079095212bc28884fd035a0d5c14b4219805212ec14b421388b2212a075c42501d508060da83dc801300fc004851305e107fe1e084d3035d043e198810e83f70c4c20c41ab86f60fc41e64193837a009a0c2c365079905ee0fc82dd09cd053e0a7838082e700bc2d5416f809a18940c5867e82db120c07b8331050905ae21a882682b706140c38732828b064c3c3411d88e611b408cc6ab101903ee063820080ff11dc0bd822680ef01dc2dd85db03d6184a03bc39710e216fa032c37b079a018e1b38363074d0086026827904f609f435a80210d42214c03f865301821b3407d86310316018c0e386e10486173c2d2821703421b52031c6b5009a03ec318818b007a01fc06086cd0ca601dc37f80210d420eac429861d04f209bc13e82770d0a009c0e883730a02007408c817302ba0ca4136806500c613141c6838b087e144426783bd035605bc1f282450432119c2c285c7028a127a07dc0fb02b6069408e415b804201fc06086cd0d6a214c026827b04fa1b540acc2170b85047601086b510a609f42d140fb8d6a01340c1811c80ff008403b86b5009a01d40e9807f03161a2c318407f80421a8403b86ff0d6a214c26f84d907be01d4026807f0c62187c01e889280ff008435080770dfe1ad442984df09aa13840ad804c80431ad407d86530042028c318811d0d6a03ec3298021014618c40ac807f00ee1bfc02685a9098a133c0adc38f10b1008601081598d6a01340c58183023a18c203fc6b5009a09ec13b807f03ce05ac304407f81f6194c35a802103e2028c31880770dfe03ec329827d04f201c437783a900fe0476345868480ff0dcc1df85a8804303ec329827d04f201c437780770dfe008434285a9004601fc265402184fa09e403886ef00ee1bfc07d8653075206ec37080210d9a1a2c30f811d09a21c0c257852d1025008613c827b0426127444e86f70e060084337411d84fa09e403886ef01f6194c444804d0c62187c01e84d10952125406380c30dee0c1c33740fb80ee1bfc13e827900e21bbc1d48075038206f43708685004e03ec35a804d030601dc37f837302b61324293827904ee1fd41e081ef088e1bec08d859904b6183a07dc6b5009a06f4342818303821b8403b86ff06e6056c264852704fa09e403886ef07520c5c1e0407786b6095435a8131026e09f403b81bf03961a84429865301f61b3444e866f023e04242c240fb8ca609540268279026204dc13d827d0486173c10b86d503420114337811f0212161a03bc35b0d6a09e413e811d10a60ed40e281b90ca61a140118015009a060c0ac84c5099612b40ff86cd00ee1974342802304fa09e4429807110fe1bba03bc27d04f2214c03886ef00c20954026813104f609dc33780fb0212030c03b849503da05b42cb411d8d0a0d6c13c827d10f61a8403883b5038a1bbc0dc865300c2194c01180150d6a01340c181ff0d9a07ec0ac811d098a001c267816e83ff09e413d820a83f7194c35a827904fa171402681830046056426284cf071e1bac0ff839b0c621bcc26484db099612b40fd825700ed21ee12a827904fa06a40e7807501821b3443ac2430b890d6e35a804d0dc2070c350885310ea18c401e818b039a0724329861f06b61a1243ac6b50dc2070c02681cd0392194c3428889004621d2379c0a705621bca43ac1730082216615986ea82e71a840268853030605ca429c04d03b61a823f9c8570529145642c822487070e0c43e435b80be05ce1ad835706aa05cc0d6435b82ba0ca4262835b0a2206b2194c51502b904161a7812b06060ca4234834c8207041408147b1805a1ec21c0c26910a50b161c082c48a5f1fcc16d852f06760d32297c2db0fe611ac19d8869025a0d3a258c46d08d612c2081c103002d037e00680de850714bc14148478692211a2a6c48b0a991fce1a482db0fe60aa4423c3470c2d1fce1a483470fe60d4c235846d108e0c823f9c349068e04b4097832108ee1fca423c1390fe70b6430b443b86021c3a21bc43708760db220ec09705b10eb61ba87f287270e4c20e836c806f00dc037808a82cf00d40b3400386920d1c00142c587660db2033c349068e019c1d682c48b7b0afc2de833285831c64180867a8007140c24b850909e60b0400182968bab0d241a385d48fe70a643f983f987f20d1c176450f868e0fe4199850f05d90cce1a383328f6301bc00b4695868e0fe434a881c8667110419946958fe60bb215fc349068e0ea415f45d580c20b022e5c347018a0bba2dec4ff0a2d16ae06780168b4f00fc151440b892e13cc112420187fa0802146c48d0519101e1e188468803102c203847c87ff10041ff847c8ab70f142ea40ab829602aa2a6c33f069912c6154854d02720b62055c4b101550a1e0fc82868aab15542d5855b03da16f22c1c19f007515662e586948aab15640fc81ef0aa915662d381f10ab1160600b8099008e07921cdc187007a0e6c0ac457d832216a225cc57d0b0607bc2c04021804212e20a0c14702810be620e82f88e37007c37445a986e61c6a292c4250a490e5e0fa81ef0b5108d611a83968f031e041ae87b090e3) (q (ReplayFast.packedGroup 6 0x44e41e81b681e31cbc0ed873081a309dc02c4073827201ca058c415082e0db2056c2e70742123c1fa8353025a0be41eb40ab85560db41c9824e813f00d42a0409d81b6217a04bc0f10ed502060c6818f028a062203fc71d0e8a1e9202ec6ab06d901460288147071d012e3f887e306360c741cc804a80ab0b7405540318ae60b74308402d8bee164412e860280230aec008813108de0d4a008c031005a01541be805d0576004415980630975017604084b280ab00c401680550162017403f8031005a02c402e82b90632045c42a405580620ae4016809701a2015402e84f5013a044442a409d806200b415c809701a2015402e83190226215204bc135015a129203fc855005a044408a84f480630aec0184059846a1ac2023c77d0fba1eba018c2b900b200c426c8091012e0914232807f006201644108245008e136202cc245006201fc259868b056601640e9407f848a0ecc01881e70966191c018848306f6117c2424059813a1002023c09103a500c604f848303661224018809f00b2150439282cf0566027420e804700fe16e410141b385660c4a04fc2cb0d16027c018824509060ca40d980768597120c018872505561fba04fc031013e122412282350f3e1d5401283630f56207427e84af0f3e1d54012809f05950d8e3aa80250c8e1dec277817085971fa4445878e80631224241854300620b3c1b182b3013a011c11a82038f3e1dec3d0878709d205c20e9c1d3076e080a018c2450fd212cc01882ca86c70acc04e826e806314ac1b1803103a5122615986e3047d025e04b84d886531fa429581d28627027403b42c38652212a122c483048a0c4c26e809500ee1374120848905720b0a244c245105a122c2418064848b150c122848309ba0bc20f8c4890b6a155c0f885a2891312242b681eb0ab9121613b806306ca1fbc032868f091a09ac35581cf03ca10d40dc424585720912161c23505660b0a122c4dd048208d401741e7848a13620dac1e7090a07d425c4179836a05e2277c7e909fa198c3c7427184e2167a0f3c1e70b3513a63fe82a486cb0da41b244e1839e0ed414344d78262047a26ac78306ba1eca244c1e903ee17820f3c4b903ce162a242c4b903d616220bcc17906d90dae1958848830b0dac0c242718c36184c138861889070aec008446585960d8c01843e387d60f8a100c363040110e60cd84e08643007c28a408f84ea023a14bc4850ffd044e08b81130949004626e8241057213741908647064220f411a83ef07d60e742038011036e00be3bd835d0f3d004613e801100ba00bc12941b7852e0a3a080c101036d0b0e3aa87a50f3e1e843d582c30f450c8615984d7105604b4190401384f6004a200c7e903a50cb6149885705090826215820885070e742034251865a0bf426a424f88020c7a0dbc1b704a1015602a88448413120c14141b7836e0824127425b84b617c2072c0e5063d063e0a2877b0e52062c3bb415b891211920a2c14502b606440c7872c830f11cc2324133809a18bc0c3868281c7061c3c44073826601cc071402b8f3e1e8c3d487970f4e00ac3bd40d18fca034418a40f181e203cc390442380aa210220fc37d07fe1062129c3ff08020c5209ec43904a502de098813d016d091e2388247045104fe05a80af027d004e195847c8023004400580128657108c20f836c820710dc081832a89cf20043fb44e38ee21d0a009c0130b01048e09a812f024513861bd83ef08bd0826104836c89bf12340f244db88a60ffa26cc15301750f8e1f1868e89af11ac23b83f48757102410741ff875607fa140c2810c19135621b832a89a706443ee44c586f621f225dc39304350e9e00f84ba808f011c0ce8834825304a4262436586ca0e9a268c4f909dd133e0d0803a8993066c2f743958016203a0bec39502f912ee0528514846708cc2fb44b3801a1582252c02d09e912561bf8494893f0df4334432581d608f2138c33101ee0c942748270892b068440c43d386760d44096886886cf0d743c541af87a606ba161c371058509fe13f8366852b009414a416d84ba05b20adc18302b5047623d811c840b0404102416f8d0205ba233c37502ed11262978676888f14bc35d43e98a5e1bd21f3c52f0c710f96297871487bf14bc36c43d58a5e1a221e0c52f0e2d0efe297870c877b14bc38943af84e6135a073c41f01cd06360a287750ef6063439340d389c6034a1cdc2db10d50de6247880a81570234055417b829605ea102c20504a50dce08d82f380de210a12dc25b0bf509be1378554850f0dec1e64149906e04d429b414582b60512094c4ff0e55023e1a4808e821f08cc0a48286814303dc2158347021e11242a38545025214c405083e6811f0f54047417b87a205ea118c77b0fba1e7a074c3fd01d1080e0eb81d304c206e20d7c48703de0fa2015c02b06f208c417940e9818e090c10180e9035d0b0e16881770a0e0b0a07ec0fd04950bd61a382f486cf0dcc1b3417d833205f21cbc7fd05310e3e242808d05ba0f440fb84b2871b1234131852309490e2e09583508703123c30a437384ba16321b3c8790b190a5e14b85db03d215ca1b0c3af076211f2147c5af0aae07b42d141e583ca0a3a1adc36111290bc61ad85f905e215b21adc35b0ad207dc2d7435b83ea07e42ab432986c6224206ac0eb01aa1fc218bc2690515) (ReplayFast.packedGroup 6 0x1f6c0cd84bd0382021c11e826d048e0814422407f86e20c82035c1f50b1d01962e6860503de17ea02dc10b0671005600a805985f6039201bc05b075500be017801308ae117402c834c8047026c2b54013802600dc1614013805e07240e6801303020164035807f055a019404080370706070c01187ad01e60ae439e402388521d543c787a10ef61e8c1bb802305a204a2040c7a501e60ae439c407f805e0724032806b0026060412d84290461019601b807f0ab200bc0e187fb00c901fe148806b80b200dc26e80a080b3016414882df006e00bc032c255077605ea02cc0e3006f0e94009c02f038600dc02c83c904d60f1422b845106f6033c1c881e704de004c09c405980b200dc017829100ca070c1f783eb050620ac41d812b026209b4204813c80b30fc4032403983d2172201bc037047e0ab43714037805e0904144882b005900be0178037007200dc02c827d005e114c22583c903cd01660178037007200dc02c828d005e114c22583c904de03440f34059806e0f240168825047a00bc18187f080730f1420a8038806f02b4161802f806e0f240174037904a022c008809d011600bc1e3824100fe01d40e581c510aa22642ef839d07de0fac20380e9053a00dc00b820300d620d402c8081051e045a074c13304a502761bc802e80ff022c11a8241005e0fc403f856a8093036c024409b8bee07b42e4408b874a00ba044c12302ed011e42a804680d30dd41964059886e094201cc37b00e500be0178825014100be02c802f037e040c1c283cd07620f8443e81cb030a04fc32780390cc201a41458559011208cc04540898516156418082330f4e1e743c787a301d21e5a034c19903c101260b4804d009100be081805900d204d4017808909c204440a8835108da026c04e408b8f3a022c3d6402f851615643ce87ad005e022e3d484450c05022608d84e0805f0c2c017406980b204d40a8808b027e07140448341032a01a209fc3410249022e14585590736022a09ac059051608ca097c6030bee09642f9408b811600ba091c0250645040e1a18058819f117c1b283dc81170ad43d24073873e0db202cc82500b2019403980a100b206141ad808b02ca06fc1e683b1019e066429240cf82ca20a406787e7049e068c271410188d6219a045c08b0142016414383b502020ae442d82330ab200ba080c059050e0ed404580a100e6216c2ac80968117028403980591052022c0c283a3050e0ae40ce83b5005e0f74431408b814206141ad82870d1e0ed404540cf841e0404106408b834e073c44c8855041e05fc0a4824f09c501ce02c806500e601642ef81a309c101ce06785df014201641d1828710fa0ed4039887d072a177c050818506b61f84414818d049e1f4c0e7814502c6040c04540cf80b20a1c1da84c50bbe02840678073839e058c324819900e6088a067c287076a0ec4180830b030a1f84414824d049e1ed43e887d50f9e1d741fd80c7114e0a5202cc48b104608cc05083cb0916057400882f100b21e7422f81e7089e10d41a68189056a033c0c740f98c0215ac0fc85f6811715ec2a983310aed01a603481e30246022a071c2b50059028601682ad10b900b601681a50021024e26083690439016e13c820a808f22643d8403180b60042016c229005a21940188265039a06140a8806503360d0407c8211064900c60168229050e0ed403281a1039e0224041880b10d611ac157821a805b00b401881cd101100c6016882502aa08a441882e90872019402b80bd0126035411e402d84520b0c114806503360a1c1008031039a20940d08559005a011a018c22900ca06840cd8181077600c411b882509ba055c12a81c305b606ac19782010676218c13f80a101c217aa050c56b0b9218042ff86030b220acc26a8427028609d40ee80a081970d5415384a08063038c114837b077621f4305803104aa2174157834f025e0b5c0bd4031845201940cd82870402038c0e18255034206041dd822b065e04fc1a582cb067600c42a5878104fe04d402f80ca80630c5417581410962097412582710366082401842cb86021fc411e413f84520a1c1658353026204fa165c2af10b904fe09f836081c708a40718064845308a440f824082bb0dec1cf842f02b908a640f839f0ab6066c24583c506f608f419582cb08b2101443382288597153424583c506f60e7c217801305be0f8c0ae81c308ba077c097835082bb122c2b8413382ba04ca071c1a109c1011e3be873501c6011a163c0210fba0d12065c0cb058e1dfa065c7dd019612aa163c3a70e4d026604c81de85670d9c3ba427f8f221f743bc417b8bfa18042b5817b0bed092e13888830496154a12ec56f0af5033e18c8311019e13ea09fc425047903761ec83528197029439b409d81ba0272064c8050bbe0324065813e84b71e0c3ee87b2826b1d4c3ee8756823f04d4097811e83c307841ee81df08ee11cc04c80cd0bc9080e04c81e282bb09dc13c824e826704cc101412982520572127c27f04b61632125c5790ae615242b1424588660b1a101c0210fba1a0a0f3c6ab0fdd074e43087e1081a0f820d9c6170c320b742bb418d849a092c234838a831316b42bf82570b5d05b6051879a828b1e743a180a30eb904e62dc86b0822f16bc2db857f02da16ca056c0ad01570dec1f5848f10560f0c09681310155)))) (q (q (ReplayFast.packedGroup 6 0x199c12a804d04f6006403a801d0082012c357803b007a1ac434582170c5202b400680a50acd00ee01d80208097008413c8277081e127435e86c5018a0dd414d84f90a36086443984128083008401d8667007a03b4358403d834208e200cc0190c9500de230867e801f008401b800f007719fc09187dc801f019401b864b113a1abc00e82550042013413d827703921254360868b0d6206ec05683710c52085c34c805f074e17a40078566806f0194011c01d04fa09dc011401d806202da00cc1c7004d003e0a5800d84f609f413b85c30bd203542f6400b84ee0954081802c8013068401d80090d16012c3a440098d16068404f804b0e3e0024095801900161cec00681bb0e62017c43b808909520d5c28881ad03b220d4078400d8d16012c39d81a1013e1c7c0048495001a1d3c007801d0afe00dc01e854f014e07a40f981f70e9a16142c7859307da0fcc0f2403d907a02542c981eb0b0900de01b854f107a049c0358592806f07a40fb85850fda164a00ec4e7023e007417881f110a21a9200ec14f0fda06da007c03d001204ac00c800b0d1605f4264821501921cfa006c1a1013e0754025868b0e8e1cec38f863f007a00240958019001e12541bf80370e7e030c06c84b709ca0034074801d0afd00360d0809f03aa04ac006803b092a0dfc22f804100b9007631f883d0a9e029c0f9874d04be10fc00e4037806e194424f812503620924039815b036901760fd80a10482209c04e838d022d012e077803d801206840958019013e00ec24a868b0e461dcc3a8876d01461fcc03d40098342027c24a868b00121c8c3a8803d01461db2020c37f0342017201ec4950012068401d868b0e4604ac00c876d00961d9c01e818b00821dca025c1a106fe1254095800b0012012c3b4822102fa20d417c81788097068404f804b03520752025c1a1013e1254004875100761dcc34587230256002c0dd876d0ed2028c03c81d903b620d43b34009834200ec3458009009603bc3a4829b09e602fc04c823e8097012c034405d90660474031805c80d30684345809f01de20bc3a3404b801207f434580d10342012c135824080970dfc0d084190806012c075823e803b0fcc1f6841e801304ac00c81a1013e00ec1bf868b00d2024c00e873f0f7a1d64065810b03761f2c3cc879308b6017c20c82ff07ee1f2406280090f820abc3e287f30509024e0d0868b047204ac007809f06fe024c06680d181de1d3a066c65104ce127a049c0cd006e1f640848764806f00dc202849f08aa113423e83d7023101a60d0809f0d1601a408480ef0e3d01a6345806901de1d1a034c68b00d203bc39f406983760684345812b001e002c04f803b012603bc3a4871f0e761cc4397829b00d213cc3a68497055e201c3a540cd819a04340848762819b1d8408587d681971ee4084875881930fec25a4099842a19b2041c065019100560078014806f11dc01b407384c605aa009c2e90025012605583f4808b01142ef8495062d011624a85df00920d0c0978049037a071c02280fc809301cc0e382330f3901160668045006601244308211049e020c0734049808a05940de81c700661924088808303a6012421e836a80e701cc2ac85df006606f402480db013101ce1bf83a502cd019603a827704fa11e423d8475019602b40718021018203441a281bd038e0194094837303960ee4098830104de10440b2807282631acc36286af0d321b0435c83750486110c0ff412988de20c2068c59501c600840af84cb071205c2032c0e302520b1c09881bd00ea038c06080ad0196013423a827908de09f424a81c708c6019435886df0da61a74364844503b6090c2ec4065837a013413c827b00ca1b1435786990d66085c12184450c0d01960de804d04f609dc032821701a2076c356869f088a0a02032c27d04ee0074365844500c9034613d827d04ee03442e84131837a01d407180c1009a09e413e86a90da21afc0ed81c710ea1b92094c181008a048e0c0801102dd038e2378131056a0d4a065c13b08f20c1c18f40a984fa09dc2ac86b280ff025407140418946014a01bc46b043e00da016c5f70b22095c2f9401d8f3600743c6802d0f0a060c03f82ad005a1e1406587c7003a1e343e180410f36060c3ee87bf05721d04054820681971e6c06582b50f7d032e00e878d005a1e140c187dc80ff1f743df401d803a1d0401ac19d002100763cd801d006a1efa00ec02d0f0a064400e82b50f8e0ab405487c3007e131c0658052806b1e6c01684d30f0900b6016868b0e8100b601680f30f6d00b601a81a1007602ac0164035892a048c3a087cd006a1eec0e3875b034206ec01d87950f361efc02f80a300fd00d60948035025706842a041298ede048c3a087cd0eb6042426787bf06e2089427e84af02da01ea091c19f0021046e018802e822f10c40dc4103826e135a02ec455089a0ffc02e40e9829e0902045c3d10115039627b829881bb03740724055890e0152072c2df055212c442782d881bb0b7c154846d01b9038e00880bc8193046c06440d583de21b40d740d1845a174a067c8290d6102862368186813b09ac26f409b86760bdc1e9835108e217d2045c08d075d0206040808b017220f40714081811602040d081d681170204412819b047a0ba40aa842301aa2112040c80905d213740aa82e90846) (q (ReplayFast.packedGroup 6 0x168200cc019003e0f92010c3030779007e184800080370ae41f34019865e1a4a005c00100320024157800100160c3c376400b8002002c00cc30f07d1002e000801f06fa009c28284cd00361c0401083f10de20ecc43e82130896114c00c8227058a091416a800a804f01340168697006a18ca00dc01f00ae007c000801b007e00b428284a70d6e028c2be80530d0e06041c340218a0614242ea401f861e000200ec3fd018e0bd2004c0110c99000600082b5007500060008021003a007c0308009007a01141ae8037004e1a3402f8690804300e432a8027006e1c0400086fd0b7a1bc42208009068e008419b810705e600f2010c027006e1c0401c8655003a002428f84cd007a0114031401d8012000401d8039006e009c1a3801d0caa1c0437e8633088216f437882b1008e1bb40838021066e19c428b851f092e133402684f10d2e065c3434021868e041c0888115066e008428b84ff098600a41fc81730df10076000801d009218f200ec03b006e007415d8640803b009c1ba83330a3213e414940098012007402d803a803b00e4018862080130174000803b0072013c00486550ce202d40578033029a0072031c81b0d0d0026031800880bf0dd402f40638076009c38d84f309f2125c28c802d06660abc3844009806e009c361871b09fa03cc26686dd00121a440c8846080b702cc02d4061804e0dd401c80370cbe196c02fc0e50665017606b803d80020c62014c06f00da00f2000c00100520174338808300750176014803b00b303bc02bc2bb0c6500a602480010076016404180570052017431b80ef0ce900a600f80290c45017641e8027075a10a402e80ef0cf219ac166808100c50166024800100ae016431b837300bb188c013802900760a6c1d684f30c76125c19382cd102e10a4169862d0c6a0134313819b05c2018a02cc03b004e007c38d80ef09e60eb424b802d00b2017433a823b0cf101761b9843a80af009c01b805b003e03bc02b83ad0581016e008862a80b31c141b98672800300e432a80010c8a03bc024862080af0afc283881c800300e400083010cb1012615d803a800300e401d802705d6000201cc049004e00dc1e08057077a01641f2844100720fa402d83050891016e220805b0a3214a428e85390a7a0d7c29d40598092009c01b83c100b201741ea405980b20fa4012836f053213f426687f880bb10a41ef868b092a0f9c077844880b3015c17e83bc80af015c1f4850f07ca0c2c22485d707aa03bc1f384290b060f7a02bc0250d2901361a482a4809300dc02482b50e020094157870b006e009c37484f30576125c0264049856a009c1b7834905760abc02486330dda00fc1518505099a006c21480ef0dae19c424a81610d0d0126024805585be012a026c02d0c81012e1a4834705ee185a024c027004a0eb401b8719103a13cc24b8043055e1c1a021c02d00830aec31d4001869219641d683f90002007c286862109320ac41518656807b1a8c03386f0807700442234039868e142c2334037802200bc17484468047008c408402d8692169a013c0110d8d008e171802e8017002c26d40218016010a00ec00b0fd5005e43482f710dd004600e801109da005a00ec01d0042005c33e801102ea21342f586030be610b441e86010902009c0118824804f106c1398017012a1fec29a81df0bfa0f3c0b4834901a5008e010801702a602540e082e90175008600b884d104a09a4135856b0c0617cc216859101ea050c008801702ea17ac23f883f0c02055c19d84dd0bfe0b7c1a3808b0bf9007600e80f88023004400e801705220bc40aa82e900fd00461208011002e00841748814804316c400e860103ee15aa00ec83d002e123c01783da802f005c40f80230042007441e857b0bc607a42e04023874a0072010c017003a124441e80210ad617240a78147104a14842c8883904c217ac024847f0be6106c07082e5085a03d404785fc8043007441e856b007216c200ec8631006005e010855905d2008400e855900ae055401880bd0122108c00b882d08d60162010c3a5003b044c03b401980161aaa007c5f70c0217f402a856a801b0ba4017400b81c60034005800f0032008c03a80650325006634f8021039e00740ea8019113a0172010c27904ee01d403280c1004e0064043802c801f002c006869904fa09e403886b90d660084026800f00ca192c01280610076041c03e84a9095e12b405f852d099600dc44e803d037e1abc35886c1042e0ea440980fb0d8a0c1c35e40378042048c01b403b8d6609e413b802c801f1acc13c8277005a040c03a81928017003413c800f0076010402586b300161b02025c04b008200ec007804d03b600f402e822f0db5017613c800b8396002a025c041001e003437381cb003a02ac0544041807606a4006875f004d00ee0d4800d00ca073c006803b00ca06a40ea806504fa09dc00e804080772274026827904f61acc357803d04861ac410b85e6801f0eec0d4800d03a200f41dd81a9001a013413d827d0076076c00780750182012c36981590d95012e02681db04f209f411788750d9100ee13d8277019d003e0ea800d801e003401d81c70045006601e869b00321a72020c0ab0ab100ee0138075003a09f413b855904fa009c03a801d04ee0e940db4019809a09ec13e8277042e02b42af400d801e) (ReplayFast.packedGroup 4 0x11a00cc2bb0017001c002800100161be4319830701de19c2005c00b000a0dc414984f3092e0154021400b800e0fa41f38371081600b2001c34906e20afc00184ff054613cc33240078002001400382b70041001e0008005061e0c0c33c80ef0c7500160028007001600641f480590ce1006615a800700161124077801a8017143424c800500020c3c0134007800a172c00e80070ce20ad4224400780020c3c36780190fbd00161a4834700160bbc1768005000d002e1a4850d0936126427c82a105460d5433240098052007c01a8009001600941a4834700660bbc1768007800e0d641cb82a28067002c00f8035001200941a4850d0936126427c8643054100a6000803b00520bfc019867901de010201ac0330ce600ec15d80ef0c6900a601a803b05be012c0144035801200d42ea84ff09e60a540054035806a00cc0058009068e1c4433a810b066a14642684035867600ec1a4834705be185a019c03b05be00041868017108d00a61a4834700520b4c30b8017813611ac00b40298636040418e401f855e00ea00cc001060e1fc200bc469002d002e004800b003200a41a4834701ba007c30b40298ce20d241a380dd0b3a185c085833b0df9007e19e80ff02a2048200cc2b500160fa42248019003e00241f2810b00020d241a380dd020a))) (q (ReplayFast.packedGroup 3 0xe00884bf025a0aac17c833f103e0d0c00480dd000a037c164800b0fc2003420b8307061e02c4217831f000611dc1dc81bb046608f4015400d897e04b42a6833f000a108429f400b8a9a0abc37140098676005a002c00908d6122c017801302aa00c405c842300090026418802e800f00c44188155084602e42358005802a2112001c48b0aa100061d7801f006a001c14f800300020f0408d82bc8003001400182bb001a190400080ef0cf500061838000800b000c0028009077a1c64005863b005a140c28480190e1e019c0e286a68033008c004400b800a0aec1de4003801600c4003800900320fa400183bf10d6) (q (ReplayFast.packedGroup 2 0x3600485f70926202c2c8400b801600260048007021e0012004c4eb0a62001400381f90012037414b85fc8007000c301400980120012005c4dd0bed002616e80dd0bf9001e0568600800b15ac17480068007000c19f8381000a037440f808504660044004804f001d0026371823d0022025a002c2af0a99) (ReplayFast.packedGroup 1 0x70016001416f85fd000201442d8400180160014001800d001217dc0ab833b0bfe03dc21582df0bfa0f44046814308fe0a4400082370bd5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12736 : (runProg 6 (evenMask 217) (s12736,get4 s12736 0) p12736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u60 := (R (R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102) u124 124)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u106 := (R (R (R (R (R Z5552 u26 26) u38 38) u42 42) u90 90) u102 102)
  have u107 := (R (R (R (R (R Z5553 u26 26) u38 38) u43 43) u90 90) u102 102)
  have u112 := (R (R (R (R (R Z5555 u26 26) u38 38) u48 48) u90 90) u102 102)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s12736 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1259 u17 17) u26 26),(R u113 Z2943 113),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u86 Z276 86),Z1617,(R u63 Z3266 63),Z6186⟩,⟨(R u79 Z656 79),(R u106 Z2169 106),Z3644,Z6563⟩,⟨Z970,(R u113 Z2572 113),Z5062,(R Z7208 u88 88)⟩⟩,⟨⟨(R u1 Z40 1),Z1375,(R u127 (R u107 Z3061 107) 127),Z5955⟩,⟨Z356,(R (R (R Z1786 u33 33) u36 36) u43 43),Z3351,Z6310⟩,⟨Z719,(R (R (R u107 Z2240 107) u108 108) u111 111),Z3756,(R Z6734 u88 88)⟩,⟨(R u116 Z1011 116),(R u116 (R u100 Z2685 100) 116),Z5167,(R Z7503 u88 88)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1446 u76 76) u90 90) u124 124),Z3194,Z6023⟩,⟨Z406,(R (R Z1893 u33 33) u38 38),Z3465,(R Z6394 u88 88)⟩,⟨(R u15 (R u12 Z759 12) 15),(R u112 (R u106 Z2387 106) 112),Z3874,Z6817⟩,⟨(R u86 Z1110 86),(R (R Z2778 u22 22) u38 38),(R (R Z5284 u38 38) u102 102),Z7603⟩⟩,⟨⟨(R u1 Z201 1),(R u86 Z1528 86),Z3225,Z6098⟩,⟨(R u15 (R u12 Z518 12) 15),(R u100 Z2062 100),Z3557,Z6494⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R u113 Z2525 113),Z4802,Z6990⟩,⟨(R Z1177 u88 88),(R u127 Z2852 127),(R (R Z5478 u38 38) u102 102),(R Z1177 u88 88)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1280,(R u113 Z2953 113),(R (R Z5599 u38 38) u102 102)⟩,⟨(R u86 Z290 86),Z1644,(R u127 Z3292 127),Z6207⟩,⟨Z688,(R u106 Z2179 106),Z3665,Z6587⟩,⟨Z975,(R u113 Z2577 113),Z5091,(R Z7309 u88 88)⟩⟩,⟨⟨(R u1 Z44 1),Z1393,(R u60 (R u44 Z3087 44) 60),(R Z5974 u88 88)⟩,⟨Z372,(R u107 (R u100 Z1796 100) 107),Z3372,Z6334⟩,⟨(R u15 Z741 15),(R Z2344 u111 111),Z3814,Z6752⟩,⟨Z1023,(R u49 Z2706 49),(R (R Z5213 u38 38) u102 102),(R Z7508 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),Z1491,Z3201,Z6042⟩,⟨(R u65 Z434 65),(R (R Z1919 u97 97) u102 102),Z3491,Z6402⟩,⟨(R u15 (R u12 Z764 12) 15),(R u63 (R u15 Z2421 15) 63),Z3879,Z6846⟩,⟨(R u86 Z1120 86),(R u86 Z2794 86),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),Z7621⟩⟩,⟨⟨(R u65 Z221 65),(R u86 Z1540 86),(R u127 Z3248 127),Z6122⟩,⟨(R u107 (R u79 Z556 79) 107),(R u112 (R u100 Z2074 100) 112),Z3615,Z6530⟩,⟨Z917,(R u113 Z2531 113),(R (R Z4815 u26 26) u90 90),Z7080⟩,⟨Z1188,(R Z2884 u52 52),(R (R Z5510 u26 26) u90 90),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1286 u81 81) u90 90),Z2961,(R (R Z5717 u38 38) u102 102)⟩,⟨(R u79 Z328 79),(R Z1657 u88 88),(R u127 Z3299 127),Z6227⟩,⟨Z702,(R (R u106 Z2183 106) u108 108),Z3703,Z6615⟩,⟨Z982,(R u116 (R u113 Z2621 113) 116),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z7401 u88 88)⟩⟩,⟨⟨(R u65 Z64 65),(R u60 (R u12 Z1404 12) 60),(R u127 Z3152 127),Z5990⟩,⟨Z390,(R u100 Z1851 100),Z3397,(R Z6354 u88 88)⟩,⟨(R u79 Z745 79),Z2358,Z3829,Z6791⟩,⟨(R u86 Z1051 86),(R u113 Z2731 113),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R Z7524 u88 88)⟩⟩,⟨⟨(R u12 Z158 12),Z1497,Z3212,Z6058⟩,⟨(R u65 Z447 65),Z1978,Z3500,Z6434⟩,⟨(R u112 (R u79 Z788 79) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112),Z4757,Z6899⟩,⟨(R (R u86 Z1124 86) u88 88),(R u63 Z2814 63),Z5432,Z7637⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u15 Z1563 15) 63),(R u127 Z3253 127),Z6131⟩,⟨(R u44 (R u12 Z581 12) 44),(R (R (R Z2107 u33 33) u42 42) u43 43),Z3620,Z6539⟩,⟨(R Z939 u17 17),(R u49 Z2547 49),Z4835,Z7107⟩,⟨Z1192,(R u116 Z2897 116),(R (R Z5521 u26 26) u90 90),Z1192⟩⟩⟩,⟨⟨⟨Z35,Z1355,(R (R Z3013 u90 90) u124 124),(R (R Z5808 u38 38) u102 102)⟩,⟨(R u79 Z340 79),(R (R (R Z1736 u33 33) u36 36) u42 42),Z3320,(R Z6294 u88 88)⟩,⟨Z714,(R (R u106 Z2188 106) u108 108),Z3745,Z6667⟩,⟨(R u116 Z1000 116),(R u113 Z2635 113),(R (R Z5139 u38 38) u102 102),(R Z7499 u88 88)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1441 u76 76) u90 90),(R u127 Z3163 127),Z6003⟩,⟨(R Z402 u88 88),(R u116 (R u100 Z1860 100) 116),Z3418,(R Z6370 u88 88)⟩,⟨(R u79 Z751 79),(R (R (R Z2374 u38 38) u42 42) u48 48),Z3848,(R Z6799 u88 88)⟩,⟨(R Z1075 u81 81),Z2750,Z5236,Z7586⟩⟩,⟨⟨(R u100 Z180 100),Z1504,Z3220,Z6079⟩,⟨(R (R Z484 u26 26) u42 42),(R Z2028 u111 111),Z3524,Z6467⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R u49 Z2511 49),Z4773,Z6969⟩,⟨Z1129,(R u127 Z2837 127),Z5453,Z7732⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 Z3259 127),Z6147⟩,⟨(R u79 Z645 79),(R u107 (R u106 Z2112 106) 107),Z3637,Z6547⟩,⟨Z961,(R u49 Z2551 49),(R (R Z4873 u38 38) u102 102),(R Z7188 u88 88)⟩,⟨Z1202,(R u49 Z2920 49),(R (R Z5539 u26 26) u90 90),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1260 u17 17) u26 26),(R u113 Z2946 113),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102)⟩,⟨(R u86 Z281 86),Z1629,(R u63 Z3268 63),Z6190⟩,⟨(R u79 Z657 79),(R u106 Z2170 106),Z3645,Z6566⟩,⟨Z971,(R u113 Z2573 113),Z5070,(R Z7214 u88 88)⟩⟩,⟨⟨(R u1 Z41 1),Z1388,(R u127 Z3062 127),Z5959⟩,⟨Z365,(R (R (R Z1787 u33 33) u36 36) u43 43),Z3352,Z6311⟩,⟨Z720,Z2300,Z3763,Z6746⟩,⟨(R u116 Z1012 116),(R u116 (R u100 Z2689 100) 116),(R (R Z5208 u26 26) u90 90),(R Z7504 u88 88)⟩⟩,⟨⟨(R u65 Z115 65),Z1452,Z3195,Z6030⟩,⟨(R u1 Z414 1),(R (R Z1894 u33 33) u38 38),Z3467,(R Z6395 u88 88)⟩,⟨(R u15 Z760 15),(R u112 Z2390 112),Z3875,Z6818⟩,⟨(R u86 Z1111 86),(R u86 Z2783 86),(R (R Z5418 u26 26) u90 90),Z7604⟩⟩,⟨⟨(R u1 Z206 1),Z1530,Z3226,Z6102⟩,⟨(R u79 Z550 79),(R u100 Z2063 100),Z3579,Z6510⟩,⟨(R u86 Z902 86),(R u113 Z2526 113),(R (R Z4804 u38 38) u102 102),Z7032⟩,⟨(R Z1179 u88 88),Z2855,(R (R Z5480 u38 38) u102 102),(R Z1179 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1282 u81 81) u90 90),(R u113 Z2955 113),Z5605⟩,⟨(R Z295 u102 102),(R Z1653 u88 88),(R u127 (R u112 Z3293 112) 127),Z6218⟩,⟨Z689,(R u106 Z2180 106),Z3697,Z6595⟩,⟨Z976,(R u49 Z2607 49),Z5099,(R Z7310 u88 88)⟩⟩,⟨⟨(R u1 Z45 1),Z1394,(R u63 Z3127 63),(R Z5975 u88 88)⟩,⟨Z378,(R u107 (R u100 Z1799 100) 107),Z3375,Z6342⟩,⟨(R u79 Z742 79),(R Z2345 u111 111),Z3816,(R Z6765 u88 88)⟩,⟨(R (R Z1045 u17 17) u22 22),(R u49 Z2707 49),Z5219,(R Z7510 u88 88)⟩⟩,⟨⟨(R u65 Z128 65),Z1494,Z3208,(R Z6046 u88 88)⟩,⟨(R u65 Z437 65),(R (R Z1920 u97 97) u102 102),Z3495,Z6406⟩,⟨(R u15 Z766 15),(R u112 Z2494 112),Z3885,Z6854⟩,⟨(R u86 Z1121 86),(R u86 Z2797 86),(R (R Z5428 u26 26) u90 90),Z7628⟩⟩,⟨⟨(R u65 Z225 65),(R u86 Z1541 86),(R u127 Z3249 127),Z6123⟩,⟨(R u107 (R u79 Z557 79) 107),Z2083,Z3617,Z6534⟩,⟨Z922,(R u113 Z2534 113),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R Z7083 u88 88)⟩,⟨Z1189,(R u116 Z2886 116),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1287 u81 81),(R (R Z2990 u26 26) u42 42),(R (R Z5722 u38 38) u102 102)⟩,⟨(R u79 Z331 79),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R u127 (R u112 Z3300 112) 127),Z6230⟩,⟨Z706,(R (R u106 Z2184 106) u108 108),Z3706,Z6631⟩,⟨Z984,(R u116 (R u113 Z2622 113) 116),(R (R Z5112 u26 26) u90 90),Z7421⟩⟩,⟨⟨(R u65 Z66 65),(R u60 (R u12 Z1413 12) 60),(R u127 Z3153 127),Z5991⟩,⟨Z392,(R u116 (R u100 Z1854 100) 116),Z3399,(R Z6358 u88 88)⟩,⟨(R u79 Z747 79),(R (R (R Z2369 u38 38) u42 42) u48 48),Z3830,(R Z6794 u88 88)⟩,⟨(R u86 Z1052 86),(R u113 Z2732 113),(R (R Z5230 u26 26) u90 90),(R Z7530 u88 88)⟩⟩,⟨⟨(R Z164 u36 36),Z1499,Z3214,Z6062⟩,⟨(R u65 Z450 65),Z2004,Z3517,Z6450⟩,⟨(R u79 Z792 79),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R (R Z4759 u38 38) u102 102),(R Z6903 u88 88)⟩,⟨(R (R u86 Z1125 86) u88 88),(R u63 Z2815 63),(R (R Z5434 u38 38) u102 102),Z7639⟩⟩,⟨⟨Z244,(R u63 (R u15 Z1572 15) 63),(R u127 Z3254 127),Z6135⟩,⟨(R u44 (R u12 Z585 12) 44),(R (R Z2108 u33 33) u42 42),Z3632,Z6542⟩,⟨(R Z940 u17 17),(R u49 Z2548 49),(R (R Z4850 u38 38) u102 102),Z7135⟩,⟨Z1199,(R u116 Z2902 116),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1366,(R u63 (R u60 Z3025 60) 63),(R (R Z5815 u38 38) u102 102)⟩,⟨(R u79 Z343 79),(R (R (R Z1737 u33 33) u38 38) u42 42),Z3324,Z6298⟩,⟨Z715,(R (R (R u107 Z2236 107) u108 108) u111 111),Z3746,Z6710⟩,⟨(R u116 Z1005 116),(R u113 Z2636 113),Z5145,(R Z7500 u88 88)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1442 u90 90) u124 124),(R u127 Z3164 127),Z6007⟩,⟨(R Z403 u88 88),(R u116 (R u100 Z1863 100) 116),Z3420,(R Z6375 u88 88)⟩,⟨(R u79 Z752 79),(R u112 (R u106 Z2375 106) 112),Z3854,(R Z6804 u88 88)⟩,⟨(R u86 Z1107 86),Z2753,(R (R Z5259 u38 38) u102 102),Z7587⟩⟩,⟨⟨(R u100 Z186 100),Z1510,Z3222,Z6087⟩,⟨(R u106 Z492 106),Z2030,Z3547,Z6486⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R u49 Z2514 49),Z4781,Z6970⟩,⟨Z1130,(R u127 Z2841 127),(R (R Z5455 u38 38) u102 102),Z1130⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 Z3261 127),Z6163⟩,⟨(R u79 Z646 79),(R u107 (R u106 Z2113 106) 107),Z3639,Z6554⟩,⟨(R Z966 u81 81),(R u116 (R u113 Z2568 113) 116),(R (R Z4875 u38 38) u102 102),(R Z7203 u88 88)⟩,⟨(R Z1203 u22 22),(R u49 Z2921 49),(R (R Z5541 u26 26) u90 90),(R Z1203 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1273,(R u113 Z2947 113),(R (R Z5585 u26 26) u90 90)⟩,⟨(R u86 Z285 86),Z1630,(R u63 (R u60 Z3269 60) 63),Z6194⟩,⟨(R u79 Z659 79),(R u106 Z2171 106),Z3651,Z6571⟩,⟨Z972,(R u113 Z2574 113),(R (R Z5088 u26 26) u90 90),Z7226⟩⟩,⟨⟨(R u1 Z42 1),Z1390,(R u127 (R u107 Z3063 107) 127),Z5962⟩,⟨Z366,(R (R Z1788 u33 33) u36 36),Z3357,Z6326⟩,⟨Z722,Z2318,Z3810,Z6748⟩,⟨(R u116 Z1016 116),(R u116 (R u100 Z2692 100) 116),Z5210,(R Z7505 u88 88)⟩⟩,⟨⟨(R u65 Z116 65),Z1465,Z3196,Z6031⟩,⟨(R u1 Z415 1),(R Z1897 u33 33),Z3488,(R Z6398 u88 88)⟩,⟨(R u15 Z761 15),(R u106 Z2393 106),Z3877,Z6822⟩,⟨(R u86 Z1112 86),(R u86 Z2788 86),(R (R Z5419 u26 26) u90 90),Z7616⟩⟩,⟨⟨(R u1 Z211 1),(R u86 Z1534 86),Z3227,Z6110⟩,⟨(R u107 (R u79 Z551 79) 107),(R u112 Z2064 112),Z3601,Z6518⟩,⟨(R u86 Z903 86),(R u113 Z2527 113),Z4810,Z7036⟩,⟨(R Z1180 u88 88),Z2874,Z5507,(R Z1180 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R Z1283 u81 81) u90 90),(R u113 Z2956 113),Z5607⟩,⟨(R u15 Z309 15),(R Z1654 u88 88),(R u127 Z3294 127),Z6219⟩,⟨Z690,(R u106 Z2181 106),Z3699,Z6603⟩,⟨Z978,(R u49 Z2609 49),(R (R Z5103 u26 26) u90 90),Z7331⟩⟩,⟨⟨(R u65 Z62 65),(R u12 Z1400 12),(R u63 Z3128 63),Z5983⟩,⟨Z380,(R u116 (R u100 Z1847 100) 116),Z3378,Z6346⟩,⟨(R u79 Z743 79),(R Z2347 u111 111),Z3817,Z6767⟩,⟨(R (R Z1046 u17 17) u22 22),(R u49 Z2719 49),(R (R Z5223 u26 26) u90 90),(R Z7511 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1495,Z3209,(R Z6047 u88 88)⟩,⟨(R u65 Z440 65),(R (R Z1922 u97 97) u102 102),Z3496,Z6410⟩,⟨(R u79 Z786 79),(R u112 (R (R Z2501 u108 108) u111 111) 112),Z3886,Z6867⟩,⟨(R u86 Z1122 86),(R Z2800 u102 102),(R (R Z5430 u26 26) u90 90),Z7632⟩⟩,⟨⟨(R u65 Z226 65),(R Z1549 u90 90),(R u127 Z3250 127),Z6126⟩,⟨(R u12 Z577 12),(R (R (R Z2104 u33 33) u42 42) u43 43),Z3618,Z6535⟩,⟨Z934,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z4823 u26 26) u90 90),(R Z7093 u88 88)⟩,⟨Z1190,(R u116 Z2891 116),(R (R Z5518 u26 26) u90 90),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R u106 Z2997 106),Z5751⟩,⟨(R u79 Z334 79),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z3317,Z6246⟩,⟨Z708,(R (R u106 Z2186 106) u108 108),Z3735,Z6639⟩,⟨Z987,(R u116 (R u113 Z2624 113) 116),(R (R Z5114 u26 26) u90 90),Z7422⟩⟩,⟨⟨(R u65 Z67 65),(R u60 (R u12 Z1414 12) 60),(R u127 Z3154 127),Z5995⟩,⟨Z394,(R u116 (R u100 Z1856 100) 116),Z3412,(R Z6362 u88 88)⟩,⟨(R u79 Z748 79),(R (R (R Z2370 u38 38) u42 42) u48 48),Z3832,(R Z6795 u88 88)⟩,⟨(R u86 Z1053 86),(R u113 Z2733 113),(R (R Z5232 u26 26) u90 90),Z7567⟩⟩,⟨⟨(R u100 Z174 100),Z1500,Z3215,Z6063⟩,⟨(R u65 Z452 65),Z2006,Z3519,Z6454⟩,⟨(R u112 (R u79 Z793 79) 112),(R u49 Z2509 49),Z4769,(R Z6947 u88 88)⟩,⟨(R (R u86 Z1126 86) u88 88),(R u63 Z2826 63),Z5440,Z7642⟩⟩,⟨⟨Z247,(R u63 (R u15 Z1573 15) 63),(R u127 Z3256 127),Z6139⟩,⟨(R u15 Z621 15),(R (R Z2109 u33 33) u43 43),Z3633,Z6543⟩,⟨Z948,(R u49 Z2549 49),Z4856,(R Z7174 u88 88)⟩,⟨Z1200,(R Z2909 u88 88),(R (R Z5531 u26 26) u90 90),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1369,(R u127 (R u107 Z3056 107) 127),Z5915⟩,⟨(R u79 Z346 79),(R u106 (R u100 Z1753 100) 106),Z3325,Z6302⟩,⟨Z717,(R (R (R u107 Z2237 107) u108 108) u111 111),Z3747,Z6719⟩,⟨(R u116 Z1006 116),(R u116 (R u100 Z2679 100) 116),(R (R Z5157 u38 38) u102 102),(R Z7501 u88 88)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1443 u76 76) u90 90) u124 124),(R u127 Z3165 127),Z6015⟩,⟨(R Z404 u88 88),(R (R u100 Z1866 100) u108 108),Z3456,(R Z6378 u88 88)⟩,⟨(R u79 Z754 79),(R u112 Z2378 112),Z3866,(R Z6805 u88 88)⟩,⟨(R u86 Z1108 86),(R Z2775 u22 22),Z5265,Z7595⟩⟩,⟨⟨(R Z188 u76 76),Z1516,Z3223,Z6094⟩,⟨(R u106 Z503 106),Z2040,Z3553,Z6487⟩,⟨(R (R Z887 u17 17) u22 22),(R u49 Z2515 49),(R (R Z4799 u26 26) u90 90),Z6971⟩,⟨Z1142,(R u127 Z2847 127),Z5461,Z1142⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R Z3263 u111 111) 127),Z6174⟩,⟨(R u79 Z647 79),(R u106 Z2167 106),Z3641,Z6555⟩,⟨(R Z967 u81 81),(R u116 (R u113 Z2569 113) 116),Z5058,(R Z7204 u88 88)⟩,⟨Z1235,(R u49 Z2932 49),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1277,(R u113 Z2952 113),Z5597⟩,⟨(R u86 Z287 86),Z1631,(R u63 Z3273 63),Z6195⟩,⟨Z671,(R u106 Z2172 106),Z3661,Z6579⟩,⟨Z973,(R u113 Z2576 113),Z5090,(R Z7308 u88 88)⟩⟩,⟨⟨(R u1 Z43 1),Z1392,(R u60 (R u44 Z3083 44) 60),Z5967⟩,⟨Z369,(R (R (R Z1789 u33 33) u36 36) u43 43),Z3359,Z6327⟩,⟨Z723,Z2326,Z3813,(R Z6750 u88 88)⟩,⟨(R Z1017 u88 88),(R (R u116 Z2695 116) u124 124),Z5211,(R Z7506 u88 88)⟩⟩,⟨⟨(R u65 Z117 65),Z1480,Z3197,Z6034⟩,⟨(R u1 Z426 1),(R (R Z1918 u97 97) u102 102),Z3489,(R Z6399 u88 88)⟩,⟨(R u15 (R u12 Z763 12) 15),(R u63 (R u15 Z2417 15) 63),Z3878,Z6837⟩,⟨(R u86 Z1119 86),(R u86 Z2792 86),(R (R Z5420 u26 26) u90 90),Z7617⟩⟩,⟨⟨(R u1 Z213 1),(R u86 Z1535 86),(R u63 Z3247 63),(R Z6114 u88 88)⟩,⟨(R u79 Z555 79),(R u112 (R u100 Z2073 100) 112),Z3613,Z6526⟩,⟨(R (R Z914 u81 81) u90 90),(R u113 Z2530 113),(R (R Z4813 u26 26) u90 90),Z7066⟩,⟨Z1187,Z2883,(R (R Z5509 u26 26) u90 90),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1285 u81 81) u90 90),(R u113 Z2958 113),(R (R Z5654 u38 38) u102 102)⟩,⟨(R u15 Z320 15),(R Z1656 u88 88),(R u127 (R u112 Z3298 112) 127),Z6226⟩,⟨Z695,(R u106 Z2182 106),Z3701,Z6607⟩,⟨Z981,(R u49 Z2610 49),(R (R Z5104 u26 26) u90 90),(R Z7399 u88 88)⟩⟩,⟨⟨(R u65 Z63 65),(R u60 Z1401 60),(R u127 Z3151 127),Z5986⟩,⟨Z383,(R u116 (R u100 Z1850 100) 116),Z3380,(R Z6350 u88 88)⟩,⟨(R u79 Z744 79),Z2348,Z3823,Z6777⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2727 113),(R (R Z5224 u26 26) u90 90),(R Z7512 u88 88)⟩⟩,⟨⟨Z141,Z1496,Z3211,Z6054⟩,⟨(R u65 Z441 65),Z1977,Z3498,Z6411⟩,⟨(R u79 Z787 79),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R (R Z4754 u26 26) u90 90),Z6883⟩,⟨(R (R u86 Z1123 86) u88 88),Z2806,Z5431,Z7633⟩⟩,⟨⟨(R u65 Z227 65),Z1553,(R u127 Z3252 127),Z6130⟩,⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z2105 u33 33) u42 42) u43 43),Z3619,Z6538⟩,⟨(R Z938 u17 17),(R u49 Z2546 49),Z4827,Z7106⟩,⟨Z1191,(R u116 Z2896 116),(R (R Z5520 u26 26) u90 90),Z1191⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1343,(R u106 Z3008 106),(R (R Z5791 u38 38) u102 102)⟩,⟨(R u79 Z335 79),(R (R (R Z1735 u33 33) u36 36) u38 38),Z3318,Z6255⟩,⟨Z712,(R u106 Z2187 106),Z3742,Z6647⟩,⟨Z999,(R u113 Z2633 113),Z5116,(R Z7489 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),Z1425,(R u127 Z3162 127),Z5999⟩,⟨(R Z400 u88 88),(R u100 Z1857 100),Z3415,(R Z6363 u88 88)⟩,⟨(R u79 Z749 79),(R (R Z2371 u42 42) u48 48),Z3847,(R Z6796 u88 88)⟩,⟨(R u86 Z1058 86),(R u113 Z2745 113),(R (R Z5234 u26 26) u90 90),Z7577⟩⟩,⟨⟨Z179,Z1503,Z3218,Z6067⟩,⟨Z459,(R Z2027 u111 111),Z3521,Z6455⟩,⟨(R u112 (R u79 Z794 79) 112),(R u49 Z2510 49),(R (R Z4770 u26 26) u90 90),(R Z6949 u88 88)⟩,⟨(R (R u86 Z1128 86) u88 88),(R u127 Z2834 127),(R (R Z5445 u38 38) u102 102),Z7728⟩⟩,⟨⟨(R Z268 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 Z3257 127),Z6143⟩,⟨(R u15 Z622 15),(R u107 (R u106 Z2110 106) 107),Z3635,Z6546⟩,⟨Z951,(R u49 Z2550 49),(R (R Z4871 u38 38) u102 102),Z7176⟩,⟨Z1201,Z2912,(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1371,(R u127 Z3057 127),Z5954⟩,⟨Z353,Z1765,Z3327,Z6306⟩,⟨Z718,(R (R (R u107 Z2238 107) u108 108) u111 111),Z3749,Z6729⟩,⟨Z1010,(R u116 (R u100 Z2683 100) 116),(R (R Z5162 u38 38) u102 102),(R Z7502 u88 88)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1444 u76 76) u90 90) u124 124),Z3177,Z6022⟩,⟨(R Z405 u88 88),(R (R Z1892 u33 33) u38 38),Z3458,(R Z6386 u88 88)⟩,⟨(R (R u79 Z757 79) u111 111),(R u112 (R u106 Z2386 106) 112),Z3868,Z6816⟩,⟨(R u86 Z1109 86),(R (R Z2776 u22 22) u38 38),(R (R Z5282 u38 38) u102 102),Z7596⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1526 u22 22) u26 26),Z3224,Z6095⟩,⟨(R (R Z506 u76 76) u90 90),(R u112 (R u100 Z2061 100) 112),Z3555,Z6490⟩,⟨(R (R Z888 u17 17) u26 26),(R u49 Z2518 49),Z4800,Z6975⟩,⟨(R Z1176 u88 88),(R u127 Z2850 127),Z5463,(R Z1176 u88 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z1606,(R u63 (R u60 Z3265 60) 63),(R Z6178 u88 88)⟩,⟨(R u79 Z648 79),(R u106 Z2168 106),Z3642,Z6562⟩,⟨(R Z969 u81 81),(R u116 (R u113 Z2571 113) 116),(R (R Z5059 u26 26) u90 90),(R Z7205 u88 88)⟩,⟨Z1247,(R u113 Z2940 113),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12736 ok12736)
