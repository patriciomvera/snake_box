import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 1098997068951617596) (lf 90117)) (node (lf 12953329817) (lf 109961632350236) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 122610311200776) (lf 1695889) (lf 1695889)) (node (lf 1693419988264583224) (lf 882786895388639240) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 105565330604086) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 1062954525352886292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 891789696731381772) (lf 1007711) (lf 1007711))) (node (node (lf 83418980840616371454885892) (lf 138551552344148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 9298276001523035996206) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 1004423674591936554) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 972892978165727252) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 7895909108658213191704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1116998268757999680) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 1062972120760156228) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 7453331375972059414570) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 878304191582781456) (lf 990910678565617734) (lf 1335435)) (node (lf 10846928735012479320070) (lf 85769423585308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1089988771729391762) (lf 122604942196748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332443) (lf 1098976173398310920) (lf 8255332443) (lf 8255332443))) (node (node (lf 702640716170477700) (lf 107214061076526) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299813) (lf 109964048269376) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398294557) (lf 122608700391460) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 8707854071681992327180) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 6715299469142098378768) (lf 10268893319) (lf 10268893319)) (node (lf 138551351550138) (lf 105558753935412) (lf 138551351550138) (lf 138551351550138)) (node (lf 7449927751) (lf 1062954527366152242) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 909820588183601188) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 136349643374616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646789) (lf 1135020364117311566) (lf 1646789) (lf 1646789)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 990889780730855474) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 963877532842246168) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 981870487116922908) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 990868890211549196) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 118760409694216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143082815497) (lf 138551552344116) (lf 18143082815497) (lf 18143082815497)) (node (lf 135252682399894) (lf 13825114190) (lf 135252682399894) (lf 135252682399894)) (node (lf 794719) (lf 129749620613156) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 972870987932844052) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345582600) (lf 100065222246416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705601592) (lf 1135026961187029044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 129749620613176) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 990895278289027108) (lf 3195187) (lf 3195187))) (node (node (lf 778255) (lf 7084369463003828371480) (lf 778255) (lf 778255)) (node (lf 1663173) (lf 136347495825504) (lf 1663173) (lf 1663173)) (node (lf 68727329169461) (lf 1004423677276291154) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539297) (lf 882808885621522488) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852274697) (lf 1335348) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284424723) (lf 11677859886) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 1004406080929234964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10403094675) (lf 107215269396544) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 134153237332006) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 1062930883168108564) (lf 3260681) (lf 3260681))) (node (node (lf 10537361547) (lf 7084369458605781860368) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 100063075106870) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 1062954528037240892) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 1098999263142838308) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 83569326850072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 105014769303560) (lf 15906414733) (lf 15906414733)) (node (lf 8121147479) (lf 1098999268176199772) (lf 8121147479) (lf 8121147479)) (node (lf 3277173) (lf 118761349333048) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 548871) (lf 3473791) (lf 972888583340376132) (lf 548871)) (node (lf 319523) (lf 119857237147676) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 134148203995144) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554777) (lf 97859890610184) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944059559941) (lf 1335392) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661834773) (lf 12214599734) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 12818104356) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 1098955282677432332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 702645114753925252) (lf 119857706958938) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570860085) (lf 100062001020980) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 860290894866645042) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 990910675210174484) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 95667712540696) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 109957605916744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 909835989198389318) (lf 16040714415) (lf 16040714415)) (node (lf 3440975) (lf 7748542331546732412970) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 963877532305375248) (lf 990910678834053194) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 837755299040804892) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045651) (lf 1004410478438940684) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 115454224302088) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239499) (lf 963877534318641198) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 111063492804644) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 846758097832935444) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 7895891089861657165840) (lf 14429642899) (lf 14429642899)) (node (lf 138551351550108) (lf 1116998268757737524) (lf 138551351550108) (lf 138551351550108)) (node (lf 1958119) (lf 122608163455032) (lf 1958119) (lf 1958119)) (node (lf 3162407) (lf 891810587452260388) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 7084333434206809341976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063694914) (lf 119854284357716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 990902975072010314) (lf 16577880243) (lf 16577880243)) (node (lf 3178845) (lf 9002857882564526833714) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 1116999920173121560) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 1134992876326617116) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748167) (lf 1098955282677751820) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 118760812396552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956877) (lf 963877534855512118) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 14362001492) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 134155384815652) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075))) (node (node (lf 972865490711134356) (lf 9664364560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953559201) (lf 864791189650931766) (lf 12953559201) (lf 12953559201)) (node (lf 7181262891) (lf 882810542942093372) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 990899676335603748) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 9150404799263056248856) (lf 1319055) (lf 1319055)) (node (lf 14832722117) (lf 107764958093380) (lf 14832722117) (lf 14832722117)) (node (lf 112434528969722038816768052) (lf 1098993770618060882) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3178861) (lf 990895278289027128) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740205143287027277828) (lf 13087719478) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 92487031301390908245950482) (lf 12482723892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136903761928345) (lf 891817739512496148) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445872513900345131228) (lf 882782497342259212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161207443) (lf 113262784577614) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 16643981424) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 122606955462698) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7453331363877431509012) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 7600923328666862616592) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1135009369001033786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441399517284) (lf 909834889686761540) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227973) (lf 1098976173398310950) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 981868288093667352) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 107764957872136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791)) (node (lf 3375481) (lf 129756868476984) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 119859854393379) (lf 990910678431400004) (lf 1138821)) (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 102157552558725185994768402) (lf 105012755988492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114393) (lf 14495809544) (lf 16712114393) (lf 16712114393))) (node (node (lf 1206980094371930122) (lf 917571) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64324987412501) (lf 105565599039546) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 105015306240036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 9002893890470824935436) (lf 2105567) (lf 2105567))) (node (node (lf 85772108734596) (lf 136352529055840) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723839311901) (lf 864793387331960884) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 1004410480989077554) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 105563317338136) (lf 103914654638229) (lf 103914654638229)) (node (lf 40136939708425) (lf 1135017065582428232) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730371182) (lf 1004418178912763974) (lf 202318730371182) (lf 202318730371182)) (node (lf 3195219) (lf 9002920928561263624234) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 1062968273408983122) (lf 2483101701)) (node (lf 102816082649227) (lf 927827290783072284) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 909804096918732812) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 134148203675656) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 107214866432052) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 138551351017536) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492374438441861148) (lf 122609640030244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067553) (lf 118757188206612) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 9297843639466133225488) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 1135017065582231604) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 108864469516344) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 103358120001572) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 9297942723055982067736) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 136347495694420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 1062972121162809418) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342685) (lf 9002902918560800620594) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2617434119) (lf 878301993364799516) (lf 2617434119) (lf 2617434119)) (node (lf 1581231) (lf 102266258800686) (lf 1581231) (lf 1581231)) (node (lf 119311441649815) (lf 105013292875796) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 120960775323656) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 107214866645050) (lf 1319057) (lf 1319057)) (node (lf 66524816023605) (lf 16643981396) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 107764957872166) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3252619) (lf 9002812830075578630164) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 9664593936) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 900819987475267638) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 909832140706365500) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 1098987168514752548) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 7896071238244798824472) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 105013292728328) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 120960775348316) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 990899676335603768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033287691) (lf 13422362659) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 688180) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117012018962432152) (lf 945860935041040404) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 846753699786440716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 113262784675918) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 837765192095268910) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 891817740988891178) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 9002857866071852417044) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 927820694518611984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9150512907644345892928) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 945863680263340100) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162439) (lf 118760543928358) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 1134990677303361560) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 111057050353672) (lf 13893197967) (lf 13893197967)) (node (lf 16577880247) (lf 846753699786227720) (lf 16577880247) (lf 16577880247)) (node (lf 3539321) (lf 1099008059235991608) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 9003002007648207601732) (lf 1138823)) (node (lf 10773348927598900822020) (lf 864776894657495068) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 133605361377491) (lf 765688908842614796) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 909820588183601160) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537246859) (lf 16912449571) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 12483035194) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 105015977410596) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 972892977628856332) (lf 2056415) (lf 2056415))) (node (node (lf 5838659603) (lf 1135043458626453624) (lf 5838659603) (lf 5838659603)) (node (lf 139101174472891) (lf 102262098051124) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 118760075051058) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 103358119854116) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 117657945423896) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564270279) (lf 963883576398102606) (lf 14564270279) (lf 14564270279)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219)) (node (lf 3391829) (lf 846774590507515954) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 864780748853870616) (lf 1098999269853921372) (lf 4630618117)) (node (lf 1053937981793255562) (lf 85768350105628) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135043605) (lf 118760074739724) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 990895278289027080) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 117660831105076) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418967) (lf 13422559304) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 120959097602084) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 1098959680723795988) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330320810210796666888) (lf 702640712344371216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 6443139124) (lf 1564855) (lf 1564855)) (node (lf 2040037) (lf 14967046200) (lf 2040037) (lf 2040037)) (node (lf 3359023) (lf 120952453529636) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 83568521281560) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 119854284406874) (lf 15772377291) (lf 15772377291)) (node (lf 68727597867093) (lf 118761349439570) (lf 68727597867093) (lf 68727597867093)) (node (lf 3440993) (lf 1062968271261499442) (lf 3440993) (lf 3440993)))) (node (node (node (lf 108861718642823) (lf 981891931620196380) (lf 108861718642823) (lf 108861718642823)) (node (lf 1466419) (lf 11677630510) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 105013293023252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 666609713080860684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422740499) (lf 927848738507571264) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 115461539381286) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 909808493555810324) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 837748699420852240) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 100063075008566) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 118760075132988) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 1098993765584617508) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 9150449835259330035736) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 6375637000) (lf 1810573) (lf 1810573)) (node (lf 136355885498596) (lf 134154915668084) (lf 136355885498596) (lf 136355885498596)) (node (lf 3457393) (lf 1098987168514752568) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 917556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978123) (lf 122610043224084) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 801717703244398604) (lf 1056879) (lf 1056879))) (node (node (lf 46731190542357) (lf 119859854393428) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 1135002771930906670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 945860936517435434) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 9002893894868871446548) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569877) (lf 85772107743256) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 882798990016839722) (lf 3342663) (lf 3342663))) (node (node (lf 10805813401) (lf 10469408796) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717199) (lf 14497079304) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 81366276538376) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3375485) (lf 972886383780216892) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8707854098070271393852) (lf 155653)) (node (lf 12953329809) (lf 113260167282716) (lf 12953329809) (lf 12953329809)) (node (lf 1646737) (lf 129755190755336) (lf 1646737) (lf 1646737)) (node (lf 1693423836756623416) (lf 945837291111350280) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 109963377180726) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 1062930883168428052) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 118756651499532) (lf 974959) (lf 974959))) (node (node (lf 86321931657363) (lf 981902379597906006) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 837769590141796404) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1098983323848310826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663780156267462668) (lf 8043483061248158040088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 1135012667535917120) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 7453367404769078444074) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1062968272603676742) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1134992876326256668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970752647314) (lf 860290892316508172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 103358120001544) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 878301994572759086) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 113262583201856) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 108864469516324) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 6862873421732043227152) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898730652) (lf 963875879145439284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449927719) (lf 1098983324385181746) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 97860293378084) (lf 3260709) (lf 3260709))) (node (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564270277) (lf 117654187327572) (lf 14564270277) (lf 14564270277)) (node (lf 16443662547) (lf 945866978798223434) (lf 16443662547) (lf 16443662547)) (node (lf 3359067) (lf 1062947375842525234) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 981891931351760920) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 981870488190664732) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672326) (lf 1004423672578670604) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366077) (lf 990899676335603720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971784716) (lf 878304194132918326) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 13825212494) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 129757338239012) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 9002776801278559600660) (lf 17249050817) (lf 17249050817))) (node (node (lf 119307280507029) (lf 102264245534736) (lf 119307280507029) (lf 119307280507029)) (node (lf 96718788228421268288241696) (lf 7516979252) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 129757338239032) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 1098981670956531748) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614215221262) (lf 819738700702728216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810635) (lf 138546787516512) (lf 1810635) (lf 1810635)) (node (lf 112434676557187077582389332) (lf 1062964973599031378) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3162467) (lf 909830483788398648) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 548916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878470707) (lf 136351119769646) (lf 63225878470707) (lf 63225878470707)) (node (lf 136903762043081) (lf 882810540257738772) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664527037) (lf 9002677717688710758412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013707411) (lf 107215269527616) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 917600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 134155384815654) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1098959680723943444) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 7379517363785671557136) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 1116992771199991862) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 1098983325056270396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 1099008059235991588) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 83570400591896) (lf 1318945) (lf 1318945)) (node (lf 15906611341) (lf 105015306240008) (lf 15906611341) (lf 15906611341)) (node (lf 8121147447) (lf 1098999263142862940) (lf 8121147447) (lf 8121147447)) (node (lf 3309941) (lf 990907372917112888) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 972892981386952772) (lf 155659)) (node (lf 352291) (lf 10469769244) (lf 352291) (lf 352291)) (node (lf 47834460741651) (lf 134155384815624) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130777) (lf 3758391304) (lf 16712130777) (lf 16712130777))) (node (node (lf 9887580933094851559428) (lf 1597536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 12214730806) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 14965588004) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 972880883000770572) (lf 2105595) (lf 2105595))) (node (node (lf 85772108734610) (lf 119859854442586) (lf 85772108734610) (lf 85772108734610)) (node (lf 68723570860061) (lf 100063074762804) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 1004406082942500914) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 1062968269248233492) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 10200973336) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 109958679658568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1076488969238724782) (lf 909835982755938374) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3457359) (lf 972888581595545642) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 107212048171024) (lf 1062968272872112202) (lf 1089541)) (node (lf 58827831894059) (lf 864776895999770652) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 891817738975625228) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 14495973384) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 107214061436974) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 12885688384) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 111057050353700) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 882786895388770324) (lf 2105473) (lf 2105473))) (node (node (lf 12282159239) (lf 8043465042451602014224) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1135012667535654964) (lf 1564735) (lf 1564735)) (node (lf 2023655) (lf 107764957872184) (lf 2023655) (lf 2023655)) (node (lf 3211559) (lf 118759201587236) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 7600842268271616311320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175256455500754599946) (lf 1117012562409111636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731)) (node (lf 3244381) (lf 972885283597484082) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (node (lf 16040452267) (lf 1134992876326748188) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 105013292859412) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 118761349333000) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187983) (lf 981891933365026870) (lf 1187983) (lf 1187983)) (node (lf 66524816023607) (lf 14630469716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 105015306240038) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 7305712375291212873748) (lf 3195139) (lf 3195139))) (node (node (lf 118757524684948) (lf 117657408552976) (lf 118757524684948) (lf 118757524684948)) (node (lf 17248559293) (lf 864791190456238134) (lf 17248559293) (lf 17248559293)) (node (lf 16040960235) (lf 882808887433527356) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 1062957271447273508) (lf 3277113) (lf 3277113))) (node (node (lf 1564833) (lf 9297978751853001097240) (lf 1564833) (lf 1564833)) (node (lf 15906463941) (lf 14497079391) (lf 15906463941) (lf 15906463941)) (node (lf 112434676543674628493180980) (lf 1098993765584724050) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3244397) (lf 1098981670956531768) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 12885426228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354006221000) (lf 891794096455729172) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345131196) (lf 118756651335692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013756563) (lf 963883583041880142) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 16912449648) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 860290894329774122) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 972880883537641492) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 864770298930003984) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 900825485033406528) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868452) (lf 909834883244310596) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260741) (lf 103358120001574) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 981868289167409176) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 107758515421192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130775) (lf 666609712007053320) (lf 16712130775) (lf 16712130775)) (node (lf 3424633) (lf 134154915053624) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 878287698908119056) (lf 1062968272469459012) (lf 1204357)) (node (lf 1315079680977813508) (lf 9150368772665060474908) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 102158438002440724053245970) (lf 76972189581324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249018073) (lf 134148203511816) (lf 17249018073) (lf 17249018073))) (node (node (lf 1206980094170578948) (lf 1597552) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 122607492284452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 972886380558991372) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 138551552344160) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 900822184887795764) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941733) (lf 891817741525762098) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682645) (lf 109961363914776) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490512069) (lf 981897974504915022) (lf 13490512069) (lf 13490512069)) (node (lf 202318730371180) (lf 118760544133190) (lf 202318730371180) (lf 202318730371180)) (node (lf 3227987) (lf 990910676686569514) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630585349) (lf 107212584681496) (lf 1098997070428012626) (lf 4630585349)) (node (lf 129205167055019) (lf 927827291588378652) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 1004413776973873164) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 882808885621522440) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 105557613084724) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 13422461000) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043740) (lf 14497079332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067521) (lf 990873288056274964) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 85771570872336) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 113255335444532) (lf 516143) (lf 516143)) (node (lf 16711999689) (lf 111063492804664) (lf 16711999689) (lf 16711999689)) (node (lf 3195179) (lf 107756703383588) (lf 3195179) (lf 3195179))) (node (node (lf 778273) (lf 819738698689445912) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 138546787385428) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 9002920932959310135346) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 878304192388087836) (lf 4765048839) (lf 4765048839)) (node (lf 1433745) (lf 105564793733166) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 129756868476936) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 16912449620) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 107758515421222) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 846758097833099284) (lf 3285391) (lf 3285391))) (node (node (lf 1946378259) (lf 136349106503696) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 9150485880549023481910) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 909830485197799484) (lf 16040943819) (lf 16040943819)) (node (lf 3277117) (lf 118760812396580) (lf 3277117) (lf 3277117))) (node (node (lf 1564827) (lf 8043645190834743672856) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 81370235961352) (lf 1941701) (lf 1941701)) (node (lf 1135043461982863588) (lf 129756869156972) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375473) (lf 1098986069003108408) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2885902347) (lf 13423108168) (lf 2885902347) (lf 2885902347)) (node (lf 133602945163411) (lf 14362001460) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006106264) (lf 1004418175557320724) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445872510601273245884) (lf 118756651352076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 29139004465171) (lf 113262784806990) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260044443) (lf 864786790262145070) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 909832139498405930) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7748515297854340235284) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 79171280338960) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 981890277923520576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 1004418178778546244) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 129756868476966) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 1116976278525575192) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 115461539381256) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 882782497342062600) (lf 16577781975) (lf 16577781975)) (node (lf 3187075) (lf 7748515319844572790844) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 9003074065242245660740) (lf 1204359)) (node (lf 30239724199943) (lf 900805692213329948) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615723) (lf 118758664650760) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731940485) (lf 16912769148) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864357) (lf 12483166266) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 122608163455012) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 990910674673303564) (lf 2056383) (lf 2056383))) (node (node (lf 5838659591) (lf 5756068777307456864272) (lf 5838659591) (lf 5838659591)) (node (lf 139100906021021) (lf 1135009369000722484) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 990896933328093234) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 108856349081636) (lf 3522847) (lf 3522847))) (node (node (lf 121506572181645) (lf 119856968712216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646791) (lf 981897974907617358) (lf 1646791) (lf 1646791)) (node (lf 7986896947) (lf 1062958376529264710) (lf 7986896947) (lf 7986896947)) (node (lf 3424597) (lf 882803388063350834) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 878307490654584856) (lf 1099008065946943596) (lf 2483200005)) (node (lf 1053944578863022218) (lf 85769423847452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509879364) (lf 118756651819020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727732084845) (lf 1062952873400696840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7600842263877932630150) (lf 119859854393396) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104465887019158) (lf 13422690376) (lf 104465887019158) (lf 104465887019158)) (node (lf 16980353181) (lf 120952655151140) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 765693304271880212) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598996) (lf 702640713149677584) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 7516880948) (lf 1564847) (lf 1564847)) (node (lf 1876169) (lf 120959097602104) (lf 1876169) (lf 1876169)) (node (lf 3457327) (lf 129749620293668) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 83569326587928) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 1117012562409160794) (lf 14698504331) (lf 14698504331)) (node (lf 68727597867061) (lf 122610043732050) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473761) (lf 1098997068280528946) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133315338247) (lf 107212853477404) (lf 40133315338247) (lf 40133315338247)) (node (lf 32439284441139) (lf 117659421818926) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 122605479067668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719037) (lf 666609714423037964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422773267) (lf 107215269298240) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 14630518874) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 14497079334) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 945837291111645204) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 864770297587728400) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 1116992771199762486) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 118759873044540) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 120960775323684) (lf 3440961) (lf 3440961))) (node (node (lf 1826967) (lf 9298023787849274884120) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 14965571592) (lf 1941645) (lf 1941645)) (node (lf 138554908754148) (lf 134154915053663) (lf 138554908754148) (lf 138554908754148)) (node (lf 3482023) (lf 118760812396600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 13826023502) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 16643981364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398212635) (lf 990896931314827284) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 6936777489418304241676) (lf 1056863) (lf 1056863))) (node (node (lf 46732801155093) (lf 13087014996) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 7379517380278345973806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 118760074985514) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 972886381095862292) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 6715317487938654404632) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 963875879816708160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 1004423676336767044) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 891806189405798442) (lf 3162443) (lf 3162443))) (node (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 131405532684431) (lf 14496292872) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 801722100888010760) (lf 2039929) (lf 2039929)) (node (lf 3391869) (lf 8117513251714218213436) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 9003002003250161090620) (lf 90119)) (node (lf 864779649611399312) (lf 10469670940) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13826064528) (lf 129749620613128) (lf 13826064528) (lf 13826064528)) (node (lf 1693423836756607032) (lf 118757188075528) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1155085) (lf 14630469699) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 12214501430) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 1098983322371915796) (lf 138003542139091) (lf 138003542139091)) (node (lf 974943) (lf 990868890009927692) (lf 974943) (lf 974943))) (node (node (lf 86321931657349) (lf 117660831187030) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311931) (lf 864791188308672564) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 8707809040083765051412) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736230924) (lf 702645111196188696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 1116998268758130752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 1098986069003329604) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 972885283060613162) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 927848735286345744) (lf 1098997069622706246) (lf 1335443)) (node (lf 10847144912192639614982) (lf 819740899725983772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114248065300118170422165562) (lf 107756703383560) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3154255887) (lf 927848737299611694) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 12885590080) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057749) (lf 108858027065380) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 801722100888141844) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 7084234350616960499728) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730652) (lf 105559559241780) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798631) (lf 1099000916571226162) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 846774590507466788) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939732) (lf 783709901536215064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1777865) (lf 117655261069396) (lf 1777865) (lf 1777865)) (node (lf 16443662515) (lf 118760813355082) (lf 16443662515) (lf 16443662515)) (node (lf 3391835) (lf 1098976173398360114) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 89620398997528) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 9298140883638609985564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 1062926485121916940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 1098986069003108360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224996691971784712) (lf 927848737836482614) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772813337) (lf 13825343566) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 134153237332004) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 801722101290909716) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394325) (lf 105562780467216) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705601568) (lf 138546787385396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 134153237332024) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 945863679390810148) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 819738701508034584) (lf 1319067) (lf 1319067)) (node (lf 1941707) (lf 1135043453861691488) (lf 1941707) (lf 1941707)) (node (lf 112434676557187077582389300) (lf 1062964968028889170) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3228003) (lf 945859281344233528) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740205138888510980100) (lf 1597492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92484965266054652776169490) (lf 138550143057966) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441666201) (lf 882786897200971796) (lf 119311441666201) (lf 119311441666201)) (node (lf 139104664395965) (lf 801717702841630732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161191059) (lf 1116999922857476160) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 16643981408) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 860285396771553322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 7231970434992514236436) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 7896026197850478526480) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910847266882) (lf 864793389479493690) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639371844329750628) (lf 1099000917242314812) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178821) (lf 909820588183601190) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 1116976278525345816) (lf 2214830105) (lf 2214830105)) (node (lf 1062970471896088716) (lf 12818251784) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986667575) (lf 1099000919389798492) (lf 7986667575) (lf 7986667575)) (node (lf 3342709) (lf 1098993765584617528) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269134371) (lf 8117513256112264724548) (lf 77978150488493595035746308)) (node (lf 417827) (lf 10469900316) (lf 417827) (lf 417827)) (node (lf 50033483997203) (lf 860268902083624972) (lf 50033483997203) (lf 50033483997203)) (node (lf 17249018101) (lf 103358119837704) (lf 17249018101) (lf 17249018101))) (node (node (lf 9887580933094851559428) (lf 917539) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 105014769303588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 8707709956493916209164) (lf 2105591) (lf 2105591))) (node (node (lf 83572884127876) (lf 119859854573658) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738221977629) (lf 1116992771199516724) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 882810542271004722) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1098997066267262996) (lf 3473693) (lf 3473693))) (node (node (lf 121508719730843) (lf 100065759117336) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489704943750) (lf 963880277863219272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713644) (lf 945864786217418822) (lf 202317723713644) (lf 202317723713644)) (node (lf 3490127) (lf 8117477213021594533930) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 1098997069891141706) (lf 872488965)) (node (lf 10994736874783047434250) (lf 864776896805077020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 891789698409218060) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 120952453529608) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 107214061568046) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 12885819456) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441861204) (lf 115461539381284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 891794094777729044) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642887) (lf 684626314640162832) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 109956800512052) (lf 532543) (lf 532543)) (node (lf 1892551) (lf 107758515421240) (lf 1892551) (lf 1892551)) (node (lf 3309863) (lf 990889780730806308) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 783709904489005080) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 1135026961187029076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 1062960575552520266) (lf 16846315699) (lf 16846315699)) (node (lf 3277149) (lf 9002893911361545863218) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 16040452239) (lf 11677368366) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748119) (lf 81370236092436) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 990907372917112840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805715085) (lf 107214598307894) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 786516) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 12818251814) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7748434233061047418900) (lf 3219847) (lf 3219847))) (node (node (lf 118757994471574) (lf 119856431841296) (lf 118757994471574) (lf 118757994471574)) (node (lf 17248559265) (lf 864791191529979958) (lf 17248559265) (lf 17248559265)) (node (lf 16846266603) (lf 1004410481660166204) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 1098986069003108388) (lf 3359035) (lf 3359035))) (node (node (lf 1826977) (lf 7600923333064909127704) (lf 1826977) (lf 1826977)) (node (lf 14832722061) (lf 105012755791880) (lf 14832722061) (lf 14832722061)) (node (lf 112434676557187076642734132) (lf 1099000918718709842) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3309933) (lf 945863679390810168) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406267060242) (lf 13422362676) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311374549144) (lf 909832138022010900) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345000124) (lf 990868890009763852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161240211) (lf 981897981551394894) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 138555109113976) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 8117414150532183326740) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 864770299735310352) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 9150485886046581620800) (lf 13490495621) (lf 13490495621)) (node (lf 16980484331) (lf 1004413780731969604) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 14495973414) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 83570400690200) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 122608700391432) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 76968229961736) (lf 16712130743) (lf 16712130743)) (node (lf 3449251) (lf 1062970465587003448) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1098997069488488516) (lf 1335429)) (node (lf 1315106070263537698) (lf 819740897712701468) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 102158438020455122562727954) (lf 122604942032908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315284696) (lf 14495825928) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1206980094371930116) (lf 16644333688) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286613) (lf 12482936890) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 12818251812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 136352529055856) (lf 3691192343) (lf 3691192343)) (node (lf 11658900734477227950108) (lf 102260219002932) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 2007269) (lf 891810589130145842) (lf 2007269) (lf 2007269)) (node (lf 3408159) (lf 97859890626596) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638221) (lf 113259898847256) (lf 103914654638221) (lf 103914654638221)) (node (lf 119310502125765) (lf 113256140800078) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990771) (lf 122610043633734) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 1062968270724628522) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 878301993096364056) (lf 9003002015344788996178) (lf 1409392645)) (node (lf 837765199679471754) (lf 963856087936303132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995510293) (lf 945860934504169484) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 909830483788398600) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 107215269134388) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 117661166649416) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 14496292900) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 1098959680723779604) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759285257) (lf 702640710196887568) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 113256140750900) (lf 1581247) (lf 1581247)) (node (lf 2040039) (lf 122609640030264) (lf 2040039) (lf 2040039)) (node (lf 3244331) (lf 108856349229092) (lf 3244331) (lf 3244331))) (node (node (lf 221207) (lf 837753097467363352) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 981902372954128470) (lf 15772278987) (lf 15772278987)) (node (lf 66528306159701) (lf 1099000918181838922) (lf 66528306159701) (lf 66528306159701)) (node (lf 3375457) (lf 9002956961756329164850) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 107212853379100) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 109962840309806) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180221) (lf 134154915053576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 14362083414) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 108864469516326) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 882786895388934164) (lf 3293443) (lf 3293443))) (node (node (lf 1946378251) (lf 138548129792016) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 927841585239539766) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 945860937725395004) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 118761349333028) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 864774697781821464) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 122605478772744) (lf 1613965) (lf 1613965)) (node (lf 1135043461982863588) (lf 129756868477023) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408241) (lf 909835981346619448) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033517067) (lf 13422362691) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 14630469684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 118760074805268) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 7453250294686092181516) (lf 1056891) (lf 1056891))) (node (node (lf 46731190509587) (lf 1135020368882270286) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 95663149187118) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 909820589593149482) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 972885281584218132) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 981863890047156240) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 105559559405632) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 118760409915460) (lf 7584211051) (lf 7584211051)) (node (lf 3227975) (lf 7453286339975785627690) (lf 3227975) (lf 3227975))) (node (node (lf 6509830161) (lf 1134990677303492632) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 115455096930312) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 118756651139080) (lf 16577781943) (lf 16577781943)) (node (lf 3219847) (lf 972885284268572732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 878297594512916496) (lf 972888583474593862) (lf 1335431)) (node (lf 56628540203047) (lf 981870486713958428) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954113218) (lf 105012756152332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 97860293378056) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537279629) (lf 16912449603) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864341) (lf 136351925076026) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 107764957872164) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 1062968268711362572) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 83572547584016) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472861) (lf 900825483422728244) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 990889780932476978) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 14495825956) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730837) (lf 10201333784) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564270279) (lf 113257214640206) (lf 14564270279) (lf 14564270279)) (node (lf 7718199347) (lf 1062958370959122502) (lf 7718199347) (lf 7718199347)) (node (lf 3408215) (lf 891810587452309554) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 107212584943640) (lf 9003074078436385194076) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1116978477548601372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 122610043158540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727732019293) (lf 1098981670956531720) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1187857) (lf 13087014964) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 136352864600136) (lf 135252682399922) (lf 135252682399922)) (node (lf 138553297944732) (lf 122610311200804) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 6936741465019331723284) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428896601853558792) (lf 95667175669776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 138546787287092) (lf 1581121) (lf 1581121)) (node (lf 2040009) (lf 120952655151160) (lf 2040009) (lf 2040009)) (node (lf 3506479) (lf 134148203675684) (lf 3506479) (lf 3506479))) (node (node (lf 516119) (lf 83570400329752) (lf 516119) (lf 516119)) (node (lf 129207314800843) (lf 1135026961187078234) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528306045013) (lf 990907379560972370) (lf 66528306045013) (lf 66528306045013)) (node (lf 3490145) (lf 9003001997752602951730) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852209159) (lf 11678277678) (lf 40133852209159) (lf 40133852209159)) (node (lf 32439150206995) (lf 119858445107246) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798002144061571222) (lf 860290892853379092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 6936642381429482881036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570453523) (lf 963877535526600768) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 14630649946) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 120959097602086) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 118757188370452) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 79170474770448) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 963870382258569270) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 990896933999181884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 129756868476964) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 927825092565123096) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 12818104328) (lf 15906611397) (lf 15906611397)) (node (lf 138555110105316) (lf 134155385634932) (lf 138555110105316) (lf 138555110105316)) (node (lf 3506545) (lf 1062960569982206008) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11476787339) (lf 1597524) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 16912449588) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 990873288258060308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 9002812825677532119052) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 13087146068) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 118758665084970) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 9002902902068126203924) (lf 3293461) (lf 3293461))) (node (node (lf 85837127537679366701088780) (lf 7084252369413516525592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 981890278326222912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 1062957277017636932) (lf 7449927727) (lf 7449927727)) (node (lf 3195211) (lf 909820588183715882) (lf 3195211) (lf 3195211))) (node (node (lf 12953329821) (lf 102265050841116) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 14967046152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693423836756623476) (lf 81367618715656) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 3416479) (lf 990910677894529084) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 972886384317087812) (lf 155655)) (node (lf 303139) (lf 117658213859356) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 134153237331976) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 1098959680723648520) (lf 16712130805) (lf 16712130805))) (node (node (lf 15944059559947) (lf 14631329882) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834789) (lf 117659958689846) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 909407) (lf 1062926485121597452) (lf 909407) (lf 909407))) (node (node (lf 702645114753925252) (lf 117660831318102) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064504349) (lf 100061195714612) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 122607492333618) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 9002956945263654748180) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 702645112269930520) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 927851480844189768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 7453376411968333201450) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 107212048072720) (lf 9003002008747719229510) (lf 1597587)) (node (lf 1400875) (lf 837755298235498524) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 882782499154460684) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 111055640920072) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 107214061338670) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025196665124454420) (lf 117660629778496) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332555767837) (lf 122608834625572) (lf 53332555767837) (lf 53332555767837)) (node (lf 1827007) (lf 81367618846740) (lf 1827007) (lf 1827007))) (node (node (lf 12282159251) (lf 684626313834856464) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198940) (lf 105560632983604) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 105015977410616) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 882803388063301668) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939724) (lf 6715398552731947221016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 119853210615892) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 118760812568650) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 972880885550907442) (lf 3490139) (lf 3490139)))) (node (node (node (lf 107762072780933) (lf 107212585041944) (lf 107762072780933) (lf 107762072780933)) (node (lf 11142328850567594819598) (lf 85769423945756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 1098983321835044876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 118760543928328) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1224996691971768328) (lf 107214598209590) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136309) (lf 138552290541646) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 134148203995172) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371))) (node (node (lf 87971199107220) (lf 109960827043856) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806492703664705568800) (lf 7379562420672666271798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 134155384815672) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 118760409694244) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 819738702581776408) (lf 1319063) (lf 1319063)) (node (lf 1663117) (lf 12818571302) (lf 1663117) (lf 1663117)) (node (lf 112434676557187077582258228) (lf 1062972121699680338) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3342691) (lf 118759872757816) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92487031319406406334308386) (lf 12214255668) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 136903762043033) (lf 1004410478975811604) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104127525053) (lf 76969572335628) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013723795) (lf 109962102308936) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 16912449632) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 105014769418282) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 9150404794865009737744) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 927843784262795322) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441600868458) (lf 891820484734795844) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195205) (lf 846774590507466790) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 963853890657894424) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 105015977410568) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 1099008059235991647) (lf 16712130803) (lf 16712130803)) (node (lf 3252619) (lf 120960775323704) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 13086916643) (lf 9002956971651933814852) (lf 1106053)) (node (lf 1400995) (lf 136349911810076) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 666609717040283660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956283609) (lf 107756703219720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1206973497100812292) (lf 1335408) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64324987412517) (lf 138550679928886) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 122606955348004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 972885281047347212) (lf 2105583) (lf 2105583))) (node (node (lf 85771907383428) (lf 13087146080) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311925) (lf 1135007169977434164) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 882803389875388466) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 102264782405656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 981894676372734024) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723052) (lf 945864779774967878) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162451) (lf 8707773023381373927466) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409359877) (lf 10939990040) (lf 990910679370924114) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 900805693824106524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 909832137485139980) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 129749620293640) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 1135014320159031342) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839366271999406669852) (lf 115455096930340) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067569) (lf 945837291111481364) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 9150269686876188377104) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 109957605818420) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 122608700391480) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1098976173398310948) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 9150368770466037219352) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 7516979284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 1062960569982378058) (lf 16309182643) (lf 16309182643)) (node (lf 3293533) (lf 972886383109128242) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4764803079) (lf 107212853116956) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 122605478903828) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245805) (lf 1098993765584617480) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1187981) (lf 927848738104918074) (lf 1187981) (lf 1187981)) (node (lf 35737953542169) (lf 917588) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922204) (lf 105015977410598) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3227907) (lf 972875385979420692) (lf 3227907) (lf 3227907))) (node (node (lf 118757994471572) (lf 9664462864) (lf 118757994471572) (lf 118757994471572)) (node (lf 1153027620231151776) (lf 9150449851752004452406) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 891817742196850748) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 118760543928356) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 864774696976515096) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 76972189384712) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 120960776134748) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342701) (lf 118760409694264) (lf 3342701) (lf 3342701)))) (node (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 13825065012) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354006220952) (lf 909808494965243924) (lf 136354006220952) (lf 136354006220952)) (node (lf 9445872513899808129212) (lf 1098955282677268492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161436819) (lf 113260637192270) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 819750793317351470) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1004410480452206634) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 8707709960891962720276) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 9150449830861283524624) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 927847082797678656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 945863686705791044) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 118760409694246) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 1116976278525444120) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 108864469516296) (lf 16040714443) (lf 16040714443)) (node (lf 16577880279) (lf 76969572139016) (lf 16577880279) (lf 16577880279)) (node (lf 3506553) (lf 1098999263142838328) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 8707854102468317904964) (lf 1597573)) (node (lf 1315106069256880132) (lf 837755296490618908) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 860280996711710732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 93462246801416) (lf 2056315) (lf 2056315))) (node (node (lf 9731940491) (lf 16644595832) (lf 9731940491) (lf 9731940491)) (node (lf 64325524332597) (lf 117660227125306) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 14965735460) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 972888579582279692) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 138551552344176) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 102261024309300) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876165) (lf 1004418177570586674) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 3758407716) (lf 3473695) (lf 3473695))) (node (node (lf 121508719763613) (lf 10201235480) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490512069) (lf 113257214541902) (lf 13490512069) (lf 13490512069)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 9003001993354556440618) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 878304192119652376) (lf 1062970472834891868) (lf 2483134469)) (node (lf 1053944579064422562) (lf 981870486714220572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045589) (lf 945832893937762316) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 118759872757768) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 13086916660) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 119860189937736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 14967046180) (lf 14832853149) (lf 14832853149)) (node (lf 8658034785) (lf 846758097832951828) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338296188937) (lf 7084252365015470014480) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564859) (lf 119852807913524) (lf 1564859) (lf 1564859)) (node (lf 1892553) (lf 14497079352) (lf 1892553) (lf 1892553)) (node (lf 3309867) (lf 14495973412) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 864774695634239512) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 1135024762163822678) (lf 13893197963) (lf 13893197963)) (node (lf 68727329415253) (lf 118761350226002) (lf 68727329415253) (lf 68727329415253)) (node (lf 3408225) (lf 990910677223440434) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 12886327440) (lf 113261375242286) (lf 12886327440) (lf 12886327440)) (node (lf 135804116066455) (lf 1004400583371014164) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 1098999263142838280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 107214866743354) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 14362214486) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1585337444088922144) (lf 111057050353702) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3318163) (lf 891794094777892884) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 819734300642934800) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 100062001266742) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 1004418178241675324) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 990907372917112868) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 864774698855563288) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 12818087944) (lf 1941725) (lf 1941725)) (node (lf 138555110105330) (lf 129757339123820) (lf 138555110105330) (lf 138555110105330)) (node (lf 3441009) (lf 118760543928376) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 786484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 118757188689940) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 972870987395973132) (lf 1056887) (lf 1056887))) (node (node (lf 29139004497941) (lf 117660831105108) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 95663954493486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1004413778987139114) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 8117450179329202356244) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 1134986279256850448) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 105560633147456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 122610043617348) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 9002812842170206535722) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 95667980976156) (lf 6510092321) (lf 6510092321)) (node (lf 16040714383) (lf 122609640030216) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 1098955282677071880) (lf 16577650871) (lf 16577650871)) (node (lf 3244411) (lf 8117450201319434911804) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1204363) (lf 878301992559493136) (lf 972892981521170502) (lf 1204363)) (node (lf 56628003266567) (lf 85768349843484) (lf 56628003266567) (lf 56628003266567)) (node (lf 981902380672499858) (lf 76972189745164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 118759201587208) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 16913031292) (lf 10537246853) (lf 10537246853)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605909) (lf 107758515421220) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 1098997065730392076) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 684626311687372816) (lf 10268893331) (lf 10268893331)) (node (lf 105565801365660) (lf 927847081589604404) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 801734195516096548) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 10201464856) (lf 121508719730829) (lf 121508719730829)) (node (lf 14564270277) (lf 1117005965339394126) (lf 14564270277) (lf 14564270277)) (node (lf 16577896691) (lf 1098987168514957382) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 118759201636402) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 963859940656201752) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1134992876326518812) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 990896930777956364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926889558125) (lf 945863679390810120) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9346855575561) (lf 138546787147828) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 129755190755364) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 7453250299084138692628) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428900450345598984) (lf 9664102416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806208975238779568160) (lf 119853210615860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136354878750920) (lf 129755190755384) (lf 136354878750920) (lf 136354878750920)) (node (lf 3162419) (lf 118759872757796) (lf 3162419) (lf 3162419))) (node (node (lf 778263) (lf 1116976278525083672) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 1135026961187209306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528305913909) (lf 990907373118521426) (lf 66528305913909) (lf 66528305913909)) (node (lf 3514795) (lf 9003074055346641010738) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 13087653934) (lf 40133852209157) (lf 40133852209157)) (node (lf 63225878454323) (lf 11677728814) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061472918) (lf 846758100181942292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224522429) (lf 972858892767887372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 105564055797824) (lf 10134659219) (lf 10134659219)) (node (lf 67623924883483) (lf 136354072559706) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 122610311200806) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 990873288056438804) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 1134986279256490000) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 981884780768084022) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 990895278490615868) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 134154915053604) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 9298086838244058185752) (lf 1826959) (lf 1826959)) (node (lf 14832672909) (lf 6375653384) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 1062970465587028060) (lf 2023543) (lf 2023543)) (node (lf 3539313) (lf 1098989367538040888) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 102266795671606) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 882782497342423052) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840614172431630340) (lf 136352529055828) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 9150449847353957941294) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 990896932791222314) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 9002920916466635718676) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280084) (lf 7600761203478323494936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 105560633245760) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 1062957271447494724) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 118758664765482) (lf 3244363) (lf 3244363))) (node (node (lf 10805780625) (lf 105563585773596) (lf 10805780625) (lf 10805780625)) (node (lf 1695945) (lf 120952655151112) (lf 1695945) (lf 1695945)) (node (lf 13872528070710259515448) (lf 846758097832804360) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3506557) (lf 1062968271932588092) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p28233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c15f514d89821afc269514ba29610c42168ef4a2973c0421c900a88430d842105149894e44ea8a3c15702fd4036218900ca28b1adc262913908121e8c3d288050ffa1ed43ce84d3035e11128a1c6b72283129c81a913f83d644f63e0817f0e231d8c388513b83ee44a289cc15d0c46102423f513783fe051a89ac62d05ed135e26084d6a267132c23551318672048c15d512f89821adc26985fd225b1ee43f5c7ed0fd540d626081eb094e134a80ccf11203210bc81a512b8d1a1a5433444218b5e03bc210512989821afc26990bd0689449e020907885f30cdc17c5125838a073c0a35123839a076c0a35121a22e07e40e781a4a23f0394211511d899611ba88dc4c909961072134c20d04d144662178e40a22f07e40a3511586c2039421051138c5a0be2888ce510856392a887c6c3069d44361b084208dc71ecc371510b83fe0532837c35d073a14b41c44739a0de1ce2884c0a5048d441e0fd831b0976440a17dc33705f5441619b862d05f5440e0b181a6a203156c040823aa1ff1ab42dd86489393272487d50fd8b0e160c28150fb841601b41174b299d0604d472f4b0d87de0efa4e4d06b0dcd26fe4e489bf16522c1416a8b0c96530b241668b28937f27244df89b3059626da87cc6af0c9143de01c90eca1eb0714879c1cf029143c619b85a10b4a0bda877c20b00ea08ba876c50906d51cc6284854506a6082c0368039045e1cc41b5476d8f661db2875c1c5039e053237ec7b30df943a628c86630ba9393633285d68f970d4c0bb908d0f961dbc37fc7550dfd390e7268e57085a390a873c0fd02fd4396361866ea1c71aec2bd90e18f76437e3ed87d90b2143762bd8333014a09123eac7fb0ffa1f5286dc4c10d761352857c507215d406e86386c10d513d2e03a822c8e7f1fcc39f414f829e143c285901a829f3d2c2838f4c8297052c0e3814ea1b303bc21242b786620ada3b3c6c90ecd42ee19690baa1af00cc1b350d5900a1ce2869c4c109aa05f4868c7b7219f1ff438450cd8402432e092814ca19316448378786a18f18a43138502a18b154c2c550c38c5612e433750c182b2120285fc57b0b2142f63af87bd8f7e1ef285dc1f7068d42e609190b784020532856c62302ba0b82853c4c9066e18dc35450958b5e03bc13c41ab8b3e140c2f485d8835306a40e281aa8feb139485685688f970a4421c80d502010dee293805306f51dee0ff83a502991b7e10b86d780ca1b4638f86c98fea1b7a282c77b0e4a1b5c3b685050d923f1a282c7250dae1db439086d10f96145c7e783531e6e00fc28a8feb0a263fa4282864306d615a484a85431fb51b2628b8fcf0a2a144c7f486c91d060d4c79b803f1fd614148468edd00820664853810ea16b01040cc810e8ef7145c7e7877b1e6d42ce84f8720a12b10e4219842d1dba3f9c7f080e5212942c63b88764a12b13b4275842d212942be3218568a15b1f243f987c2842b081c10a50ab840e00dc10c50a98a861592853c353211a0dac76e842d01ca3f82852c5450ac9428e1b3856921431da484fc7e70f95424632185ca8ef700fc3bd4731a1221cc284ec76d0dae426e39282168da71b4c3f085ca8ef7141410b46c99e6e00dc7f582070a0a13bc27583530ef6426c84382191f3e3b7415080e304f63f1c16c82e51efe01b42a2822f0e621b243b287c906d617042b4477b86a6141427684eb0e3a1c9436486d70ef61db41b5908d086610b476e8fe71fc20394211847509063f6c0378543075d426e10685050a2a3cdc7f5828f043142662fb812f057d425e3bd86c90e3a085a84acfe10906108a849c77b21231fcc3b2508f8ef61fcc38e436f804600441b7508d8a1a00f421c836aa11716b431b827aa11310c406b8100a10f143c1528218a10b17dc097845ca10707ac0e184d30e2620143da50818e461bee3e886faa0ff1dec3f986e6a0fb181c30686a8a0f7045c2f0813f0c06044638387bf0fdd042e0888013021541e603d80a0a0ef0e9429f856b8c16184c35445678ad6136c2b350758a8615a2839c35b07460dba826c0e101be0782339c4cd0b120ff2338c6710d1619ca397c21120991b6e36d872e8eef1ecc3bb50718d121644401906f900a1f4a836c7f30ef51dc63648770a0d71fcc3985069803e043a3cac12503c11dce36987948d9b1b343b9506786b60dba82ec033006200b4015905d1cd241961ad83a106dd418e2b4877b0fe61f22830c6af0b211cae3fa872aa0bf038c08747838dae1e0a399c72b0fea1cca82ec5171cd11ca63f987288e871d0c39ac7e70e69416e072810ea0b31eec379c7db0de5415e094812d0051415609581270051414e090811f00514146315816509212d3e05280c4868b0cb41a245dd81c609e22ebc5dd09d6175a4e4c9c9169e0b4c16389c0969f27245a782c513b1272616882c3059e2722827cfcf084e3f821c6c38b07fe0e32826c0e30b4a09e2825c1c7039e069a824c1f902460532822c1c903a2069a821c433084e3f9210bc207042d41068219041208a3d0c1408fa8a087410c14b827f05263cba823c6930d16058c17c5045850a0a6c7925041a082410e821828b05423c8a821cf3d050e3e92820cf311f320a3c7e54849859e0b444244e598082043a6f5d0411bd600b40188e589bd741046fc80371bd541060178035007637b281fc1f70685) (q (ReplayFast.packedGroup 6 0x421c324464b8d62192a8fdc36106be123a1ddc3bb02da124a8fcc01b020d46a62e080fd1e211e268d48788a3ef1c3c3a851a18af246828fac0410141135625484d4a3e7096415f51f182b211fa8f7c1d10925464e117804d0daa1cda079c0f3232547b616291a2a3d7421c8b351e98156089c8dd51e78e061d6c1a351e58a620e2a8f1c4e909f217628f0c79f0f71477e28a85d8a3bb1e943db51db8e1e1d7a8ecc0a701850b8e0ab82e2a3af057c0b0802885c70c2c17151d5822a04fa8e9c5a3222947463798712a39f1e1c8e6c7d30b1d472e0b19104a39307d426b51c78d1a1a5433751c58126470e2b486ef0f9d47062f786a8a37f15fc1f451bd8b521aa28ddc57f048946e60fe9102a36f00e4049518b8622462a8dac69d049d46ce358916685c7187c17151b18aa208da8d7c51d20cd1e562658794a35b04140818028a3571e343e251a98f3e111a8d3c061018946163158165230946960fb82ff2251455e8ab858ea34707d403084d722ba04fa8d0c3a707d11bc638186f0a33f1c9c3b740c780c2031c8ced05909ad466e0eb8146a3334154160519781560faa8cac6370929464e0a9817ea323179408e8446a2e315e48b846f5868a1bd4061518fa2d2163a388c711100145e686a874d22f209128c6c1230581462e3598344a313059424951878af20fa28c2c3b30925460e2859181a15645fe85985688cf30ecc2c9c16f0c6e124a2c6c5930cf216328bec1e922f71af41a251798cfe0b8a37ac6f50ebd45de0fb86bf068a45d63af87bd09ad45ce35f8344a2e3029c1f4516f8de603120c0c18121a2459a8b6c62b092545ae2bc837307d545a63b087dea2af442426b47078e0e1d7a8a2c1590c3a44e6204847ea2131ef43ee50ed8dee031286bc57f048d434e3b9876aa183187423f50a383ae0532325d1670c96421e3e887b6a107459482c80c4a07f02740d14f4b8e361ed25a7c1c30f892c36061858f0def1bdc3ef480b8a1a455a404c6b10952459a403c0ef0b5e09ea402c00f0036043a401c35f16191ff626090828ff70d4c85147f78bc245123f9c1eb21a51b7e01886de89a71adc26947ed898644e23f3c33322111f861a990ec8fb70d4c86b47cb807a1f2a3dfc5491e951ece26190c08f4f00ec8434265841a0992109c20704250d1e1968346848b0ccc122422f841608ba116c20b04590ec61ab83b08ec707cc5a7422584120892111c209044508861048220848f0ccc12343ad86ae0eb210cc207043109b6106826c84d708341354267841a099a209c32d207d0d0e196834286830cb41a0433f865a0cfa1c6c35d07190d9e1a9836686cb0d4c1b2436b86a60daa1bbc35908250d561aa837686f30d541bc437d86aa0df2207c359081d105e1ac841688230d64208447d898611f2240c4c309010fa626383e88e131d8c38447618ec61d8237bc7630ded070e3df81c28e1f1efc387478d8f7e1e323aac7bf0f4d1bd63df86f48e0f1efc383400d8eaa0032393c7550e4d1bbe3aa86ee8dcb1d5437246d58f661b523d7c7b30f5d1bb63d986ec8f2f1ecc3cb47d98fb61f623c5c7db0f151cee3ed873a8f371fb43cd47458fda1d123cfc7ed0f3d1f463fe87fa8f4b1ff43d247998ffa1e623a7c7fd0e9d1c6e402871a8db3201436c47a3900a1e8a3c3c8050f0d1d36402874c8e8f20143a347c78fa21f823d6c7d10f591d4e3e887528e971f443a546258fce18923d5c7e70f551dfe3f3877e8dd71f9c37547198fe61c62363c7f30d8d1e3e3f9878e8d13202434447c590161a223e1c8070d111c6e40186888c4b1fdc31244e58f8a139238cc7c309c91c5e3e384e483871c640e147138e2e070a384c71b03851b6638981c2801b1b6400646d58daa0032367c6cf00191b2e365800c8d8f1b1c00644d583d6130426a87b70ffa1c240ab817f0ff6187c32487b5100a1d3414882e1865e0b82171c32f05c511fe261847e888713142214445898a1112223c4c5088d0fae26383ea87570d5c1d543af86ae0eba1d4c357075110561ac8414a2cf130426944cf8982133a268c4c109a1454e1079152a29b07dc8a65135866e44d2887c335221d444e19b9112a20f0274883511f86c2447a8b2c1f521b542ee35f90baa1df152487750d98b5e4362846c353211942ae28590aaa117084484550ad865e42b21bdc35506f5458e28b9072a0a312e4828424f8676093a1fec4cd07f908d610782348473083c11c4237841e08da246c4c909190efe1af83be8bbb08442ee42bd86720af2160c339058110761b0841c85fb0cdc17e42f7866e0bda17ac33705e908ee107823a84eb084413a4279842209e2212c3610849107e1b0841e87170d741c544618996118222fc4cb08bd1176265845c85770ce415d42bf86720afa13ec21104f909de108827684f7084413d423d841e08f21c4c35d07110e161ae8384870f0d741c3442386c2108a22cc4cb08b1116e265845a869f0cd41a7449589921252248c4c90921123e264848e89271324249511b86c2446a880c20f220142162659084a12b084484a5099867242628b0c19d0215457e09d915d8f721c0e3f687028e2b1c540e1515b831207823d0c7bf0f411d263f68748a2ab45542e4515982c606828abc5c906d245563b687e2a2a7092403e8238a2a31bf43f140b1816a02c4014436986a60da28a7c3390bda) (ReplayFast.packedGroup 6 0x32b464e8c4b085e1a6c19b86a70d260cd418f819f20a232e433483cf195211dc5654a23873614fa3f1ccc5195a327462581cb03a632641518b2b0fc632fc1f18cb9034a19140bc8a2296571a6c349866b07c619b23f1c439007a0cdc19a82a30c86424458d8b2b0fc60c0c93a4dc98e52088a5b6c07116da143464e4b6d80e20cdc19c8cdb198901c612c80710a22143c940407180e24aac5b69255211210bc21c83771b91422601f9089054a0864392876d2119422601f907b066e0ce414c82770b4a35125b6d255066e0ce466d8c71007e32145b6842d20f74a8c10c4bc9859a0b545a446fd8a5a14fa240c5130a7d0dde19b833919b501c6955925504b22f246b78c6300764ab445992b3256208642cb843101ae0d64054820906561c7439287230f1e1bf43e38377082a422407f85c90b96178408b861d094605640f286ad0c0641ec3f7804d0eaa070c363807109014ac605e803b256202a2959c25925014ac610c87250dc62fa4957c04d026a018a956c2a525014246218859721214aae19b833924094aa610e822b0e314a9e0268066a54b085c951c7250eda0daa93fc3370676154493f52a1819e22ca93dc477075d42ce85985648f9f159493d87cea53f00c410b474385b61d0a94ed29d006600b4612529d97d200e45e6529b982e49e46174c59801e419a5b6c29b054a31625a3cb47059a2db294cc4f904794a5e308853ea52b035406b8c9124aa32b26b4c06d00de33b493c8d68a5270a6c10c529181ba1b1a947c3370672038c13e4111822204ea946c4f90ba94a2e6869289850234aa943c66317b94a16007801b02194a0e33185daa5030cdc19c8d8319b6343293fc07b047949f6036808ea4f71c9c10b5279866e0cec93bc55b010208f293ac6fd020149ce2a483aca4e31b1c38e82188da31b4410b526f898e02ac0e1526d8daa1c92935c0cf04ad08563938214a3b7476c0bf526980de499e39286ed0125499603a8549075d498e0378092a4c3067c192525f833e0cdc19a925d8cca0c9292dc7230f8e171292cc5a30ba5495619b833924a703bc2d7827ca49318e41925163808a458a2b1d09f0ac545461098c5198a2023a3a1c001000608bc3a1826a8d430cdc19d86a0a1030cdc19d91b099c30b2c16480ff22a2172266ec199063d336e2d2827699130c0c53440a98152322266cc337066a0c7a66ac06d0125333616d8ccb8a8a43ea628c6eb0e4102a66288ccb01520a046664cd183363962667c5a30cc2176a50bc1a102ea286450b830514452f7619b8335064126ce33383228d4301ec11a40a981521a8466881d9039626cc1d1814c978f00ec07f89b5a10208624d9c51703b2072c92946a1815207640e586a1028d22ce19d833504ad1a8601f851104321c7439f8ccd18a2332c19a8cdb0d423384308851514f617642ca85a319b2037413482cb14d51a860548c511996144401f82190e3a1c943b6872319b62f743e3873f026233342cc86a1071e0e4466a852d116617ec23385c9071610b4219800f0036336466e905b096e107a459c52d14f614fc2758599066a1cec66c80dd085a09a41658b208e77112488a46a1807e14441b49249085a01240278cd919aa1a26224839d055b14b41c540a9999a0ce419a89bf0152184466d41b181ca0432054c339066a33344df86930d421854054802b007e458c66840a9999a338419c8335137e06c429e8c511996166428785fb04321c7439187c70b8a18e46668c511996081c5e3833706720cd45ee80a916062c141828321199d02a619b832b06760cd415682c915e622cc5888b1d164e098430f805d0af61abc34486c70e7602a412341b186720cd44df8c511996166428785fb178e0cdc195833b136e26cc4da89a5137a0ab42bd86bd17ba00c410c87230f8e171430f8305249e1a243ab873b068a06c41234c51866e0ce419a827704ea425490285a501a633646288ce108620a9401d850f04321c9439186fd0f8e03fc92a81310bf626fc66652578f8e1c8a92ac337067209dc2ca85a50b923382929d067008a051a928c5a3223d493e197861f0e351bd635e81f30de9106e2798389083611828dec5ad237949362f085fca37f02ac8df48098936187435881eb10120c4c8fe520983ea029c90484d6a49702740fd81a6a49300c4287829b00ce491e3688218a48b07c409d87030f72135a921c16f0c6e12428ffc6b123fd49060ab923f8c3e0b828ecc1f523b148f608b85e1088948ee843864c8e1b1f64386418183d6056424e8180a47305e40bd8e5ea46f06bc2225235a46a2b8424e8a10a46b126c2548a08a46704bc23052318c3a192a917c5e10bfd2a1e08a8117150d03b60af81a081d303b407481e0a45b0cdc0b181e0a457058c17d522982ca0ee424951d580c24752913d20520814896022810c8e9f0d143a78758a44701ec910c5510471472e18d91caa2e707dc8b95185896a461290fc163222548761618966a43716942ec521982b2128487351cd8e36473282cd059018547468e880c2a33b07d48ce80c4a41b48340b48274a42f14642ea5215809a0892906d095241a09da909c5590475484607b81e502fd483e0f58808a3ef47dc0bf520d8b5a1242845c69521160afa905c127057548261f4878b8f161eea903c25b215948160718274a40704bc22f5201824a117a8ffd16723fb))) (q (q (ReplayFast.packedGroup 6 0x4c0e020810ca60301ec11c52838a324a0a685d30105020a4c68553019a520a1c68352ff807e0d9a97ec04320cd371e13c82fc9b630b3c09d870706852efe6d884771b8d292e5df8a4aa5f705ec0494ba7894612a45d352f9803e041a5dfcbbf093a2f0a97bc0e3020d33de03592f100de01b467b52f5a0da31ea969c17325a54bce087817301254b560ce84c925a949c62649270a5e3154411d51ab83ee1afc1a390bd22992eae8d583ea947b2eac5d8849d14794bbe053919c975713245d552ed8aa215c28abc6bb22ad4bae89192e0a5d300dc10b52e788ee2852972c0e304f51f0e2fe87eb0f854b8626592e0a5c71b3c3bf8c7aa5c30e7c23652dfa25a180a96ec173021541ce84987e09767150c3c987730efe1dac1d780010fc12eb628e804520e51b4e369876a8dff1bfc3b74a3f899228fc5d6849d17654b6e26484cd0102156c1df52d981c64b5e2d2827aa5ab199425e52d38c7212f2968c2e506414b3e26584c921b14b36172831ea597038c08652c9899226744cd8499132d46ee05591baa58f07ac962d0e122cd4b0e35e857903e64b0686f8346a57f1aec8709164a1bf437c3ae52bb817a101295cc4cb099249ea94dc5a3223549ee072841ea1b30d8486c52718cce067425e464d8d62193292fc49b146d497631b816f05f548ce26084a50b72134c89685fea137014c111506380de49ea6fdcdfb051e0a446fc4dfb9bf60a947044df389c610526f0c52d071136f613d8d8389f208ea6bec6ed213534ae15082189a3718ac24649b5853e05d44da4cff80de023a675c4730bd611b266cc2e504f531ee0378543075931c6316866a95eb2bd410b46ff8dfe03fa611c5f724652c56037854320c60eb253fc037006237ca353c0dd050e09ac58a8218800f306c00382811839001e0038c2304ca30fc288803f01521a9c94d8a7f186a168c61c873b183a30ac155852700a6315610c822515eb1cac38f4a7f884e037457a46a7987e1a6c0e983a70926494461a842714fd099619b8335033a4972003c03f0a22086438e906b0e7e099494d906d0e5202a460e82ab000e09a427184e10b2a16741128c35000a1a9a003c0a90016001c06e8225186a137c2d186a7a23e11d41d7426581520b6c95c8264879b168c241911e84cb099c13284e3001608ba131c511007e08620cfc6a700e20cdc19a8263033e34346128c6300760a3406a83cd18aa360c638871d0432142c6be8663116602741924c7181521ca439f826909c208940268be898ab143c2cc821904d22c5639f871c879b01c468680a9055634aa0cfc2630d4e01c4054803f0a22067c60d8c0d051a03541e68c1c95eb02a419b833906762c1c58a927115e90f3615582190e3a1ca439f826909c208940268bcc833f0cdc19a8d55033e315421a84391a3633ac691419f9aaa067c21a8433084e32146388c6d18e9067e6aa8cff079a10bc21c819f1bc236f46e78c6d8a2a168c30885d8833f067c66c43cd98f6497c95d8c8518ea10b46388511007e02a410c83cd0e3a137c28f852720da31a41ce8449070a0e2c1f3801b083e11d42418c6d00ea0ec21e6c511007e0d4c05482090b320a3c10c871d0e3215241e68c6c99ff1a8419b833518a610d421c8cff19d6340a938c22924e14af6288907b807e41ea95dc28f051a3212952c72724fd49c6288803f06a6082410d9270936b26d40804a1581ba285293fc511007e085a6aac511007e4a92675c19f24b92cde2968b36942b167420a42638d4e01c450a8d091a923174611803f0a220a3410c87250eda098c6b087e11aaa1a846754d5598ba098c6b0803f0a22342414682190e42427c2a285690c7210e46b1842f1aaa168c667c5150bb5098e01f85111a12317414682190e3a0d4c93f8ceb04c610bc21a84391aaa35746678d62a553198467cc5190bb5098e0548209066e0ce419d8b07162a2bd413192a8942b1a9c03881cb03a633e460d81a1050e285295bc0a904120cdc19d92b6942b02a450a92b98556307295bc21d04361c5c363854100d608f295ac337066a4ac65348a6b060627e267cc6a700e233e40388d0d050e0cdc350926119d90b5e15582d699f30cdc67c92b518aa0a1c58a82db25614ad614f8a7099f333e462a843507b2346a951c5450ad133e60548339050e4a8c958842f087210d467c8d338556299a67cccf90a2200fc19b83351a6634fc2a182190e42427c2b48a6925670c145354cf9a4fe340c67c8cff199f14646674d33a56649e469952b399fe0f3467952b18d42314a951c28724eb0cdc930c2db14d11fc63b087f08d4f01c464e86a7192932e63f88761068d2cde1f6838494ff11dc59b46db82e60c7a353cc110db629fc65c8337066a498462584350d4d498619b833503320c9253fcc9101520aac19b833919321a8464682db14fd32e66488cb9193209fc05482ab0672299a65cd261195a0cdc19a92751972067c18f5275886a312c5b6c04116d949862168427198a199465c5089866e0cd41924b0389d24a3250ac33706720cd45818b05060628525b6c19920b52cae0728cd08fc711dc20a46db9922304436d8c4b0fc60cdc19a827f19ba32623f1c0a905560ce458346db992202a4155833905062c1a1e7c6db0edd01c60388b6d079e3042353d26119710f3e92a833706720cd413a920504ee034c2d287e30642) (ReplayFast.packedGroup 6 0x155411b4111822e17841698110a287457c0da80f9228548661869218a32f0b14540487390ee21cc281478b86e6135c3c59196803b00741c453c3894a4f0a9cec2d127394fc627984f90b154e4e07b830d03ca0d0c3ad875f0e061c3c9c953ef859e29ea9f6d21b057d32269f68c8913f14fb6186830113f94fae2ea9040a7d305ac11c53dd8d6203dc25493dc8e2312ac38853e7873211829f2c157060e439a9f1c1f124654f862a58570a7bf084415e512da25a18029eec1e522ce1ee43db8703219e4e4e9c9813a8ff3493c30f830b0ff21922920c4ab24820c2c0ab91f6a66b14a429f45858b0a4cd29edc6ad0b7217fa8aed15d02713bee77a8efb072238129ecc2c9151d4f5e18989fe822303ec2df8110a74b0b0c9d253d586c20d744408c2310d14f4e020810888b30494233910a825b117422c812d07114f461b0835d08b1225e41788310a05225644a88970a05222e444888b0a054f3e1488f2aa2bf07c407c915f20694f36048898b132e03f44bc46058b461762300c6050cee18029e5c16503454f262e080fd087944f60f584a722794f1e03e8238a76b07c408a93b48f1302ac08e87888e231924388817ea78b170453d478986e617943c453c3861e45329e0d3c105aa0b444c553c193220b4c535414181f205029dfc4b92311044608885fea77b0b9411b53bb8d6e135a89ed13d09a14ee63dc879b08794ede00f801b01754ed68af84d0a76703dc189920f09521ee43db8703219e04e40da9328a3d70c4c9c8464da3d619329c3c11d088948ee254920f062648ea510d3b3270e28829d9c0f701f22cea9c3c0fb147502469c3809113f14e1e07b80f914e144fe89f9166830b06149c353b1863209ea9d7c6b1094a459a3c4c78907d54eb62048444a75712a4188914c8d971b2436553a9892612340b4910ca74f1aec26b4f518d76133a765cecb1ea14e961868624a74706ec1f55247a48e018a9d0c03f06d54e7e16782c914cd4e76186914ca737149c1be539982de059c2114af595ea426a9cbc12f058137266e4871ca6ff0c6c3374dfb807e37ea2b1c5630e41426e293909aa13b03ac9bf508f81d2108a6fdd09d25fd35f601b8d7d24f906be01b8d7d000106b672990130722408a0c2cdfb1c0e0a347104183a11e0eba0a0c183035a061209ec141035e04f29cac15701fa450a9c9c1b502fd259e1528966a72312a490790d10309259e21c92bc89ab1ac426a496192c20b1c4ad492192ce4e4448f82c712414e4616682d312ad259e4b38a7b058a24ba9c7d38f14f62c2c16689bca71f4e3c16982c7138d4e3e5b182c513e54e364eb82d317093d467a88ead05223ca29c5c6b701294e2625a86688ecf05bc17e40698ece01a29c3cdfb1c254e161a187f10c054e0e0b78165064d4e0602b845107154dfe173827aa3db04548f6537d884611829b9c6ad0b7617fa79ac6b7151b07c426b4777a6e62a341618aae8e673ccc79a8e0a84471ccc111437b8e5a1ddc1bd537b9c260e447a853799c223d1c1c88f4ea6ef2af416a8aa09e6b0e4479a5375805e383a9b9c2c705a22a02312c1f70c4945368a690bd0825189635f91750825139631284e4a6e329c456985bb15a14b7e00f80a0812b4b7c26b409181f62812000c095000202429b7c03300ca4db63b387daa6d701ac04753698fd61f5a9b3d367061e0c0454f536795220c2455853658b8216fc576536381ce09e21e7c3cf06cd4d862a187faa5cf00c497346a78b3a1a9a063c1ed018d200e2a988028ff714243fd400780e2001a259c42709654cae24c932aa5f701b497d5091854642424dac037136948ce3569232a463126c91851d583da47528d4c4ab2351135618484d4a68714a49a1483f83d620fa98ec03b26394c2e28c930a8fc710ac3f147a7840e1e9a9afc03906d54d762849074a4df0ccc937512983ea44a28a2c4a12289134e26084d2a5ff144497f412b82560b0253fc03f14fd49061859240a45312dc914518b83d2462a87bc35321ed1efe10587be88271afc2095051899241429adc3210652058c17e507b8a2210d483d535980da15141165357a09a043a901c5f724054d56294852b0d510b5e14082d6a6a7178c15b535182ca12429a7d021203e11dc80e534d85320a74709534b89ea13b429f534980ae0e1a9a3c1cf038e068a20dc01b0252106a9a2c553077d4d0e2a585130a054d062978388a67f1a9434e84cb025a117c99ec05503c14cee99d8ecf050e3ac299dc29f05123caa765cecb051e0a3477e4ecb9d960a947d852e78da2018a003c007184928668de827a908307bc09d483f893a459a3c9c83f1082140a259c47725ce12cc3d58792939f286499d8b2101ee273a99dc0fd01f226da50cc97d143203ec51553398812128478153378af2437a99ac5810a054cce053857907d54cc603d823aa65f1a3c34b8668a65b07f41a7532b8fda4774268532983d605fa993c6b7245d4c962cc82688fc7035c3f14bc781ae2f1a991c5a50ba94c8628c931f8aa24c2a98ec29904314c6e14c829f1a5143a628c90e90cc613e42b841818d6e060298cc2e5064d37ce23b8df320c54c5e26584c92236107c275801320cd4c561eb8d80a6274a6c078842b25d636ea988c31b0cd94c3e0679126a61b0e3c235530b8cc615c2984c19902154c1e2168d90a60b132c078912308dd)) (q (ReplayFast.packedGroup 6 0x170485554af8a8a45faa50c4c709865282133c599051e099aa53c4c30982529a869c42d06d2434ca56c4c3098a165c20754ab86fa149c66954a980364432a52c4c3098a10b42cb94a50fc1529e32084aca94b434c20754a3898e130c2a183a8a94301bc1d5549f82ee12baa4ec4c3098a035c208549b8756526683687a882b7013c1aa4073a0d601cc117815b0d8d525e2ce8268a92b109c95e54938a860ebaa48c02d00c947862339476888f4e9c8f08446a91f173c2e88584a3ef0ce42f686a89d9347dc152828f1d9152362f9845ea4270bb490951f79d560a447934919a37a09da171c15723ee0b8a47fc8ff120224642df88c091ff4f1447f85bb116d4f162dc93c48b4f16ac2d386a89e8b10a47a24f57885a3d5a759c43308723aca3f8c5a10b3e1aa235cc1f30d721fc41a3548b8c5a0bf28fec6b1094a170430f90d7a3fa133a69cc0ab21ad34de69c8d3703c142ee35f90baa913433c3ac833ea90f1af485d51e78bd2179c28147638d7a1d8c37bc6f7217d47560f982c923ce4752a42ccff20fe31eaa41c5ed23191c1e3839406a9031aec8e44cb98d6e0b4465c9326a8ff1b04334547d8d6a47243dc87bb0fd61f642fe947b8d0616428e1c50b238551e67cf8feb051e3cdaa3bc5eb08bd010e02194758a2e419aa39c5310d5151c69aa853ea1eb43d40d150258a36419a7ecd015204a39524adc95b1fb151be0828103067602c40f08161235951b60d38161077d51ae0f9944c8c031804a325469a36a0afaa33cfbb05023d7a1c3c055070d4b0e0f98344a49b15ec961924ca66f07cc35e933706891ce62bd858f0e72091aa32c6b50b214e8e2bc86b50b221f5c3ee879f2745518e0918146a8c3145429f84f323bd4e8e3c693a2a51b14649468570a8bf13cc29f545d954a29c41808a94803b13dc00e545b94da2a841878abe8deb029c37a541f89ce13c42b85369a8b61642961d3690b214ace53492b314f9315616782c918a91d262a68570856f1d6c3ab87490e9a507c15b508f8d6a423a8c7c6b9217707dc85d43418d7a463c1a04bc78a2210bc5e34b3b96762c844ae92c316654b1e103804d24db49b41094bc38d764b1a5b2c529252d28a65148b64948f2ee45e184a3148d516e9b485fca55f00bc95750918a0e42423fbc4990fed50c62af9430926f07b449b4b7f8d6a2dfa20dc5ef0835516628592e8a77f18ac9df54578bee4e5a914c6332451487e18d921ea12f142c84b4ce185863382a15d42b274d51561f99340a33f467c855515d83e245728a8c03722a12dce294858a94572dd4515849d16e5514e383833ea88712b43d5c7ab0ed13abe75794431d693abe21684391d5d2d7608a811716b92da65b49406a8a3308c237544f8a5e0fcc2c5409b81362aaaa26cb6922f5512e219836aa8932a948d58acc96d345a45b4527380ea49ca727c433084e393a78dc04d009e3c6a76dced51dc610b476d544784c6467c97f54458066202a7f2d445087210bc7f254459fa610c47e65443885e3d6250acbb3142951062cc85caa87f165c2e554399e8a3aac2188f4ca5cf0134973533f88e611ac0928460908b0e149a088452872121c99f46d7809a1b5aa1eceb1026a3cda36bc0310dae0862a1dd053029901a63ed803300d150e69a088450036108aa1bc03d0872202a4b0c5af12c1454603691509c0300ec70054358a160862a19c5111af9470e2a2806d2386023aa18c509029d50be16591aaa85b44ec4c85429a8522a824c2c5550b1525f64c2897ca8571aec87052c58d764b1286fc6bd21be45f2a14ca0106062a4a9c2c1e92709503e0a3814b024a11aa4bec97d281d509e074841ea11f43849d348458d3a14bc09694088d4b07dc0f788448d471a94351908ea6ef4ddc4c94ef79e0610b477b532982b2127499454078d7a0d1a8bac5e1280d44262888dfa9ea33d44884858ca17745d485d409b8136282aa12d16922f5026e1818a98812f025c04d9054a7d344d49f4911296d31af42c7498592fa07bc0f4898494532da4182831114512da65b4830314914c8e28c9322a8470e447475421839e075c0419052a6a74d4ca0fc1b505c143fe2dc84a523fd421e84390fea83b014c112437f86fe11823f8c7f1245d24de0f781e5126d48767698f99051a3cc24b7c1f709ad025635b85e101292586077842292b738c41c88fd2925f256c497896f05a62492497c2cf05a224ba4adca7b12b60b5448f495792ae25844b74957a43a0b441658956a43b487453d53858bc60b2c9c2539b80a64e6a812c39120491b46368806692cb17844b2541b8c8e0c52a0cceb1006e397a5b2ca2d16ca0c2c5c154178b4a09e25bfc6b70d722dfa9c2c6b9270902b605680588dbf013c36f5415809e01347b8497d83ee07ac0f8897c9ca3404472883912041504e2aa823ca823145499a538da71a2c9aa04c52f070922d62739408909322d44248a7b05aa20ca45ac8b511ca0b4c41d540f93aa0794516539183d64e42a06c5132669502e35286970d461a3c9aa9335281313a42c554078bc62d72a02c50926dd01de03c807703c1500e07582e704e9500602a8388a74717841b993a3088d4ffe2aa8238a7fb01fc0f053fba2123d428f5c1eb23d51fe62f087f8a7f3261407e89baa4df057493753f780320e223fec49d02b21ff29fac2cd15dd18069b48600a7e7) (ReplayFast.packedGroup 6 0x36c68c828f007e00246e98337067634ac39286ed24ea33ec2a8823d002201ac979425f833a26ca10fccb301b6346428880091ba60d8c63a819f087203543e589b51b9e35643338bdc81b70cdc19c83771bb2036c152920518e9036e92a8db706ee37642cb842d007e14440ec833703ba072c0e98339066a481413a8c7501a62c1c5908ce11a6d002619b83390012376406d8cdb1a31036e65980db20d61c74284803f04be086206dccb3043e021406d8cfb0a120d8c01f819f04be0864391875304ce05cc0cc819b1ab2373c16d941a84cf036c67d8509007e097c10c8721213e087c0428363033e00246ec92a30c7242246ac82db0c8e1a9c8778dcf1b6e0f346d2425f843e02141b1819f01b633ec01f8509066e0cd41438d5903320c8c31c825da95e085a10fc0db19f615142848353015230e401c806d196609740b98cd50dce1bb4835872519964d6410f821884bb036c67d8c39196608746ac806d00721514284835301520cdc19a826720d6332c9ac821f2492460210fc20904be097438c821f0d8d099e19b83350f924924951421d999a0a1c835871d2155036e06d80390d4230e206dc0db1ab20cec19b92771b4a00246ec8509043a1a8461c8cb304cb01bc2a182872156460438e872520da1bb41d7809308ea0c2c92886a71b6d087606d8d5906760cdc93b8da518ea035435083530152082461c806f02ea024c37386c7009a2fe206dc33b066e49dc0048dd90abe0d8c35080db211219941f240db8012376419d833724ee1a8406d81cb03a60cd40d186650641036e6d280091bb21a6c0e982650926373c9288db708ee109c50a40098a120d4c054820917960cdc195833b247a10b46db92551a3216649298cb3007e002467d92770d42369461c854300de42ac8c0871d0e4a18ec31f906d0e321bb463d85270a4a148c04780a717550026659803f247a10e463a84331b9e10b46db80e524aa346492985990a120d4c054820917960cac2a282190e3a1c94390906b0e7e1c64376909f0a460874992826701b60b745958c3919aa00242b4421d815208749ac8cd11871494e0ec81dd0396074c1428d36a47b32cc8e0c33706724af4152828f18ea481468c515b84b63e62859c4cb23813f868de827c9db74134086810f0286456a695c50f1a5537ee2138dc09bcb487c17c86310bb53706288935e8eb71ad43ad875d0fd61f64a3d86028f33459c21f87990f6d36ae1ed866e9b3318b4872474786121d1a6bdc6c5265935be0fe831d221d35a611a807d27f935262bd8d1f8d76343687094809a03121420e4ced9fca3b6a66ec96118453276204923c98c70374a4b4c258a6a14e42814007800e30425f4c4f709de14fa431cec91f5a0a3477c47179f9e3f842178edc8b3713c4274853e81b3083c12740518bda0afa004c03704261c748359359048215142858721213e1cfc3948727041235f485281e70d5e0364112800900a2166c38b40d989c2149413487c501b2070a10dcc9d1a0230946b4803710c6318c10d8d0d25020a945f4421b81520ce41468cdd0436299a431cc9d184a00dc6b48d0101520cdc19c92051a1a337410d928914cd086e104826104b6086c431926c99bb0ce419d8a4d04b6293a612cd01066e0cd46128071033e1a846868ced05b633746a44be986720cdc9298d6f06b232740548071006e35a406b92c717d134066808c63193a0cdc534828d2559340664e8337067248149458a6899bf0cdc19a8cdc8b37166c5a74cbd8a1642cca2c4c7f8592267a621cf0b202610bc8184c0183de07cc49647898afe1e22367c20b00da1b1a326c61108d50da665e83690c9a0f546bd464d9bf630021b4cc01188600dc10384cb09921b3c3268de50a1e31fc6d592db1a0201b410b871d0e4a1db41e08d7b06a636641b486c7085a034c20f8dc098ff19346f2850f188601bc01b84cd042e37ec3928d7b0dda4dca326c64d0d9f013466f464d98861a640ea93531b564b6c680806d1bf635ec28e929b1b820d6436780d30c9a037468f8c7ea6a7310c1ab806f1bf635ec367864d26a5347e68f804525b2169408782fb0636176a367c037040e133436786eb26e7023c05e83a108094d4e28e8c7f20cb01148324dfb8a2237ec6ccc38f099613341c8816d1b313b360cc8dc9819e47d23f4c5130ae1193606b80d51a3e4b3c6e044db8d62193226cc4d91da210b476644d9887210bc7da422d80da088e3f484db09b2088c11647e9842e1fa438e84df20d608b23f4cdc9042d1d1e163825b0bc6187c3a387e926e51d1e3a3874d26a5533625481eb23fd42f6a4090bd280d532e24f87eca3e312848f847a58632444a33bc6770cea1024222847f0f3b1e943ce45878676161c354416d8a5a0e120b4c16d02d1317e6af8d4b086a317aa5bc633296e124aa64c0f716710ef63198503077a124a9a8c5a10b464d42a62c16f232a1084a6254c782de531631b82f8a98708041a754c18a3a419c00a85028213062c08454b786be1464a5b416982d200a28cac16f232918ce31786330a0550fe28784290c8a0a84a1f54bf808a419a869c50d21a54be600892f8a97b14ac2f78502a97710cc6e854b982ee1e04257c7ad095d52de2a785028a9300e4a50909306cd01d626384c300ea15241d85499a9465264a5354b58e4e5162a59c4c3098212dc5c754b1962a)))) (q (q (q (ReplayFast.packedGroup 6 0x9c1af83610a162ecc7208e4b1c9238ac70a8d1900a6336c6ac872d0e5237d43b6871d06d64c742138e0519a239425d9c50b00460d6c01883911f9e3dbc66d87290e3a50d4a2c931d05263a3c77a8ecd1fe910561ad835d10ee4de41af83611c8e4074803901f1ee200cca0a85111a56408c6ac8e9307b20d741af901d0a860d6c803803306c2407c810934f084e2ecc1b587650e5241b490a83af09c2002c20a4d598a22081c1a8806f28b2425ca49871d0e4a1b1c3b6840d06d534ae1ae8f7106c2407c1ad900706be40741eb83db20423a4c213935f0eca1ca4836921509be418a43bccdf10ed3466019803f1c211f6e28487da99f74db40334ce18d2a1a2c30a4cdf89fe13b427d84f51126100c1ff888b103621ec35d94810af2438266dc527283933361ad83611967452c80a8f0d085e40ca63ac6950cd531c612a886e907712d441d40c383ea030a5fcc7c5122b1ef4267491183ea41648b3440b895207ac358914523ba459a133c2530815099613382649087210c8ca883691cb23346118904903f207c611882891c71adc26748e191c2244435d891491c31ad435b890e91bb07d48ab440b84a2102a46dc8511846215a46ccf611e5a0a1479c483b86be0d8468d464b8c3e192a411c57922ad118e23185eb27a1203630b84948e2303f42e087108817238c5d588d910462fe4202853d071e238435d81f50af220341a888e5107604c461c88dd0bc2135c90487b90f6a1eec3cf87870de64ccc8ec804f00de00b403386dd11b61b1c08c840b088930e61ae8361024a119422d483b91ca238435d85791076438479a4bf99046238c5d588d9014e23845eec1f5018a2f2e37987bb29012eae2c4835d06be02e41fe4b69a05e40442169038968313fc27684fb09ea222a59ec61123bd2cae0b291fa96370c1489d4673817219ca587c8c7184623da57ec1f9245928760fc93ca942f0c1487f4a15942a0a841324a15942a3ad41458ea4942b0a241518f2e938f1aa4244832a936b07ac24e913e8c9712a40f5864a87973b241e549b38a96153435447e58b821f921e6c519079922fe7868eb1051e3b3a431c29b052640023f2c4a509b51a86510898701fa26f2077c0ef2109156e2ad86a105920b1459347cb9e8e3d542178eb08ea7168c21146db8b9e174428146a1937a0b0c4eb4645858a2bf231fc6c318e1156e58589c7059e2d32292ce99085a3a7a291c239046a156417c44e98bd61172248c80721310f8609285eb08ce11721efd0b125fd0f760fa93ba8797218c7a643c98402518a1bbc3ef21890206040855b04710cae2d38422862b13cc275853e84d70fb41c44267851e0a841528ec684cb0994146829f1f51099677882871da10986234814a845f129c8d5421f860645f210ac2c916d1036e36294c2811713a427c85da801300246e98cb301b635640458c390a16085419b8335063e0c840cc863918ea00ec10ed17f042d022e19a833b043e33ec0368cb3006e087411787250dda022c05e8256845f32cc00494591ba5087e0048dd3196600dc2858215043a036c6ac833706760cd493b8da5064201bc31c91c4801332cc06d8d59250e3764287908119f6002410d833b066a0f8412b8c39017a35f210ec0db1ab20cdc19a86da842b0cdc19d85450a8633ec93b8da481b7002410d81cb03a60bfc10a80db034a0f7c0d040dba56a036c10a8c7505120ddc68c40db842a31d419b8339067637641518cb30076143c11782190e3a1c8c39387c701b6374c3219091163622fc5878af91b6e495468c80d50b320b6c10f40db842a31d46ec82a3045e036c10e422f8d360bfc349866b0cda00241ee821a843b085463a82ff066e072c0e98335142e30e210accb3066e0ce49028d190012086c10a821d1b9e0f741ef83c91ba630e46d2850b006e099210ec0090436085428e83370672481468c828705fe1a6c0e581d3092e08bc2ed821d0b46191c6db84911ba60f841e58c39034e36940bd8477143908be004821b066e0ce49028d19050e0bfc34d86930396074c33783e1034e4ad210ec4970bb62cf45a285a3093212445a04215866e0ce49028d19050e0bfc34d86931bb208546e7866d0c8a29f210ac009043608546db80e51bb2143c19b8339240a34642cc828705fe1a6c349833b07ba33446e9866b1872190c58d80371a56087445f8b0f15f2098438e8727043f4adc67d42159bb20cdc19c92051a320a1c17f800904361a6c34982151b9e0f746e9866b0c8629f210ac50f287e08543f240db80120f8410d40098012374c06d9287043d036e10f8cb301b6346401f85110012374c6ac83150656099c14382190e3a1cfc835806d05b608bc35390ef09c636dc6d2826b0b46120c0698422862b0c5465980db1a3235640048dd3043e146401f8511067630e49118cfb05b61a9c6db83cd8b46176a18accb301b634646ac8287043e00fc28880091ba60d8c19d86390cc20cac61c819f2446086467d872305b61d4c35383151b6e05cc0728e588657373c65980db1a320a1c10f803f0a221a6c0e98219292a41ec3928db718ea1bb492892fb092649e467d421f843e3762133d08119f5097e219935e843f32cc06d8d19051e00246e983370676087c12f8c39244633ec66f92611ab1097e0048dd3066e0cd48e084331b9e099c12f8d5884cf47042168db701ca) (ReplayFast.packedGroup 6 0x22f2356cbab080915fe1af83611b6d0cb65a08865112a0cb444f84a511c61f043b087b521aa1ee43f588ff0afe104c27f802706be0d84803826710de1ab413c88271146230c8ca88cb101221448f49008904f178c16393da8d5b009c00b835d06be0d84611882702461ab4845848d096e12540879124904f0cb427f84ed0ba6009c00b846f021a3332356c895065a227c25288e30f821d8480382670f7a1adc2bf84c71d921874443457f865a22542bf85b911ea20b4489457f882622541af83610afe235c45588e512264654356890f12163924261861d20e115fe2bf8827105b2eac4578401105a352448b4827912a0cb425288e30f721fac35b857f00a60ffc44a835d06c24cfc2ef85fc8aff0cb4209889506be0d8447a88cf11e2465425288e311da1ee43da879f0fd61e8c2bf88c50bc210243a0c445036a43022bfc6ad0bc617f2196c413112a0d7c1b088a911a224048ca86ad11f2130c30e832d0afe23a441388fa8aff0cb4480836106be104c468919511f2187426188950d5a22a447d849b11c61ed43e087610e3615fc4538267200e22da196c32d06661d023cec5e30f39209627f802704f2487a40ec35d06c2234c61188c28eab3fdc2168ffa8d971a5433644138826207442644139182104c59586cb11f6242c24f88c88d97104c59588c1112a1b2c47c849b0eaa231c3a388b68d972cac44a88c10d5a187c27f84ed0d96174c16c8027004613ec2dc84a5119a1d54133827d047a3ef47cb82db21ad1e7616693e28827125c44a88c10d5a187c19784b70eaa1e7445488fb118e1304209479d892e12dc3ce8755112a230446488250bc621a2412c497114a1304356861f10492296466886f04ce16e424b86ad0c3e0d741af83610ae622941fe81d7099e11843db868d0fa2192417f932c914b22b447988a4919b187c0fb8a169193230444a8755119a1d1c45e479d8eaa230444a88fd11922414472890b119a22843ce94ca9193230444a875511fa23844648747117123f6481889511821ab430f832f115223ec4638413904e23a448a875f0f8a15fc4538267060a104a3aac89511821ab430f832f06ba0d8461189030eaa22a447d882711d224543e2857f114e2c6c133482797561004453882711fa52042bd8f4a8eab0d741b08c231206225446086ad0c3e0cbc587890511ca242ca6587550f8a39244874b0f86ba0d84611888111c322543fb888691831b2c44f44138596104a40ec6cb112a207448088e112261adc0f591670f6e433c9f288c091c3129c489481d8616187c365881d11fe533447d481d912a0c2c2dc861f299a2d023fcc4c50ff11b2e41d881c80cf1b2c03348a9912a0d741b088a8903b20744494825865e2fe240ec887065e188c40e84c311c2392444a88e50e361f4c41248a188124e1a412ce4928c9207647088951142207420088250af215ec47488a50fee1264133942f11892096412887c915317842f18b0e904b2384450881d0c46130c1978499099e42243da481f8f6a133a40ec62309860cbc44a88270fee126440f85e3103a1c6c3da88e2903b15e42bd882517562072450c15d0c46130c197889503ea52043da88a10bc24cac45448a1a9021ed4261889506ba0d8445088f71846231c2f188a98e3615e42bd8dd911d12286a4087b5098612644508ec70bc61c6c2bc857b11d62eac4544ec7a1224afa450d4810f821ed40fa835d06c22284848871b0bbe11840898709014a029c76350918af215ec763c8c517563b1a450d4810f6a07d42f1871b0af6228413382cb217922862f181f5225e16fc45048ad8af215fc45650898e36177c1ae836100a6100c99f507b804e005c087489589fe13b427d84f51129418e6b7886ea0b30c64887502183ee32e280fc6b7107d21266b7884883031adc41f87b7219e07ac24e815903020a540be501d8d6a4932804c31719bd401e18782d108253eae27f84ed09f613d41ae83610bc2178c3c98c2310693ea6915868b26593b2627f84ed09f613d444a8ec911253e162bd908e8f1715fc3c54f718d1a4632472c35d06c217842f188e492071314261890290870d7c1b088429d9b0c2c8a348c586ba0d844628c2311d5207e1ae8361103d3b2642f83330af61f142f085e327a93b1e1ae83611146308c45448db86ba0d842f085e311b53a669d8910e9d1f07e487981a0815f02bc1fe48ab865a0ccc13388aa9ca31af42c84e498af215ec4788bab115537665d588a6936b05644da4dd3a3b64b0a479c57b11e5373e2f686149b6f234c8ca89029b4b187435986489ab3075435445258a4a3a3a695c5ed05791cae155872b18c534663948cda8e83099c453472b8e821cac66d4cdf82c60bd25d9c29304c51f3e26284c3082d11de7cf828f1fd510561f38404845b00dc11642a98062142c3e7405389fe009c1ae8053055210547eb8f71055609e47d7441580a60aa41ad887709fe009c20a83911f9e3dbc15582791f55105602982a909fe009c7158e15055609e470f4053882a0d741ad887719be4d2c01184fb06be0d8402981ad17660e44804900b1aee3dbc1eb8cdb20221cb423b878324ca3e1411c823b04961fa48ca862d0d8247dc4654bb386ba21dc1ad8053035a10549bc84ff06c239047258e151a32144466d872d0eda0dac213842d1ca24aa472a4053882a0d6c1ae887726f2)) (q (ReplayFast.packedGroup 6 0x222422180d9060621b4425888f043e1d5c86a91bb0bab100443c43038422083c083913501b221b442588170606055c052917322f21d5a276c0d9047e095a221c211041e041c89a886a86a3128c908430186021822083c861020e21b444d84ed0c06212c8c587590fa2084482085d50b6634ac2218867110618241a8886a8c07180c4358107113613b4436821110c217543048d2b10cd1826161915a8c0708441078cde89db21b4108820f09da0c4417a816310951756280821109de4faa2dec6a511be07c441c44ed89da21b22dac03919a9160e2ce87430d4d13ee1088d2a820f041c2bf8866820f21842808211004a13bc10780152082175436280db265a0d3c08381c505ea13ec90e82c5105d15fe10882bd05761a340e3834e8a8f080488740d981b2222227fc86110d60c1c42544fb90c2226c184886a85bb04948f040d9911e0b740fb93a70f761aec42e80d90fb215e42c842dd90ba094443640d981b221e215ac2dd05660ad45a744f5a9160c7a276c30510d50c0e425830310d513960f9940681b302e42c480d888fb07dca264463819e0282221c4a31b490d460b783508827160c12743cf863a43921bac3910a1a00cc15583cf19b50d9617c82f50ab24c021b0c6090c1e1aa21afc4a10956129c5de435d83d607a40f3896c86a30844107863705f9060635e92c0802f005c432405383de1c1c42040278d76491200bc4ff09da13ec27a888b00a6005c1a8818108d2224c35d8027110221f4418811701f649121a8c351080a2eac449885f1a92206a1a8c35118e10d6e3c787e286a3009c85d41bd8bca2282013c893037a009a196c3fd080906f605e81bd067a21dc1c786ad04ad009e0de86bd10ee009c00b84ff09da13ec27a83611036225c44583e104a607dc440885f0f16100443d41bd90de09540de881a84cf129c9f241bd84ce13fc27684fb09ea217c4498d49111506062318016804f005c29e802682771d3c85641158d2e19b2013c35d06c2009c611813108da014a013c02710d1029e2f682c0804f0b144324023862e4cb200bc895014e045400b82d50045005e1b0835f022a46540de80a7168207c444a86b7002e215446d818109a61ee43f585ff0b7e213a00bc87d022a0cb490f80a7026213fc01384ed002e0d741b085d9021a09e4a288ccc822b06f40538b4103e22254196841311a2214c08a883b11aa126426987b90e060d4409d80fb11610d46053832d112a0b5483141bd912a2d0435b80a7065a104c0de88d1206a20ec3dc88d50f3e04548af82cd193a207208ac0a70826045408b881c837b0cb4316836106be465444a8b410d6e029c098835d00460b541a8914322be044c029846f05fe118434681bc86a3225405382d5168223e424e91aa837b22545a086b7014e04c4196835d06c240d43dc87eb22be044c029846f08c2177c2ff85b30cda0f5c3354023865a21bc18c86c304ce18b401184fb069e07140dac23905f5029e9a58403065a20ec9a58413112a21f405388d711aa208441b86b7093207d461c84d311a61ee42f08350814f029c196887d2696225401184fb239608e413381bd105606d445e85bf05a21ae20dec32d014e12ec01184fb239608e413381bd06b621248d5435b865a0c6c31684ff09da20942ec8f710cd906f619680a7004613ec8e5823904ce07dc43e883b2696104c44a8499108630e42bf88bb0b7e32e2053c32d1076029c0c088f910aa127447d41818302126425388588303216c250890a814f0cb441d8895014e06040de8847065a104c46b817d10de225427f802709da0d6c00b83610bb2043c45e82d119d906f635b84d3206a07d44094181912a23e442a901f11f5029e19688950302110c0538855107a23ec0be886f273a22da053c0a70302110c196883b0812216444a832d1076242c209884311764e74437817d84024162053c7b90fd64d2c209817d187215fc05388f682fb22549a581b50d6e13fc27684fb09ea0d741b08374814f4d2c61c882910ae05641b281bd269606d40fa88950d6e1eec3ec87b7219e1ed43c387b90f360e3c1968639087e05f404483ff120e23ac05385790b1e4d848c3436586ca2252221c32d10764d2c20988d111aa20dc2048c3911a50d461a885bf11610d463f585fd112906063dc87eb2696225427f84ed09f613d41ae8361030206d435b835106eb1e4c7d58c23106a0dd42ff82c710650dd641e88950b7e20ca1a8c895269606043dc8c3911ee215c1a883658b7e22e21a8c8f70f3610f40dec0fd117106d64238c39120906063da87a30f721fac196883b112a17840c088fb10b6242c8f886750bfa23ec404889483032254196883b0d6e060442c8413065a20ec3dc879f112a1784222881111f206f40dd8443098a1ed43c3879b269618e41a883ff121a23b42bc918706ea1c6c2a381b5087a03f445d41b58b6a16f42724181912a1ee43cf85e1088a06d43da87a308fa11fc2a3882703020d9421c934b071e0cb431c836120f63c0c70183d700661fec78243ad806633ea1b2c36106b6402c1d2934a83031ed43d187b90f3e22542f08445036a11fc310847d0a8e110c3f5934b071e0d6c1b0885503020e948054181901e225435b85e1065a18e41a8850d06ca1d943b5906d0e321f1c1ba85cb0c060eb40378180904f1ee444a85e10d6e1fac2fe48098b7e) (ReplayFast.packedGroup 6 0x510215bc5970b3232c49678c928293423401e86fe82770b8409d81df03b607340ea81490c220534964810b08f905260a482b703be076c0e681d5088611e40a692c91aee34dc65b82d32579110e15b813b147905260ed8443039a11ec0a492c903be075423ecbfd18f204d469b447b88f6110c0ed81cd029911ee09d810a8887110c17042b785c2132c15b842b08f611f41d1864c88fb14748328c7888f70adc2138d7708f30d0c17042b785c24a6c23c8d73086a31cc15b8dba88f30b8494d851d08f241946394479a6260b863488699092e11e433483c505c111e609d847910de28fa23cc4c906be11e424c849f149111e6264835f148a129452042e185c211f423c92b908f610dc41f447b990e10d423d447d8852109c23dc3d31b0d11e66e6843307a635ca170c55f0276125c34c8691099213344378a3f0cda0bfc430886b147228c451b8a3b08f211ec2bc847d14560c64513832f099a28c42bc8a390d76132c51a81db097e1a7c2c791cd0fa617943a68a2523e60b82435c55f099213344358acc90c304ec4378861147d21be09d84c910de497c51c486f89922e9a430cdb5092e1a64348866d159a157c26484cd10c221ae24e81eb1726208c5d4486185fe157c09d84c9099a28ec51883db07a630cc6b6825f00721dbc3778861011a33dc18c9177145521862bc86bb239e45c241fc83f18f1217e0ed81cd0c22051c88e485d8a1a45549d0483f990e10a42198c7318ce0e8c98b46f58b2a165c2cc911b1a2d0d0e3088342856f4ae415b8343874a44ca15bc61122c637342198d7284b3184469b413b907e04ec15b849f04b20d0c17f8497039a075426681a3010a02744a78ac315ce0c7455586f515c520fe12c834303b61a7c95c883f063a218453b8aab1a6a0b0c1608a88907f04ec15b849f04b22b9a15bc85d04b304ec1a184c9094a126412c8ae1063a2aa212cc83f068504ee2648acb10be2b4c1a182ff063a2a942658ac914e22b3435f831b152a188c0fb82b7150a076c34f82bf04b204ea42fc49b15990d0e264834310be2194434cad309362b2a432c4a509322b8242fc85f10c3132c2648ad515b61024566485f8686125c0e681d5034a4ae40d38d5710ba0f1c1ed8bbf0c8e2b9a42ec4c915b50d0e24b81cd03aa069c34c86911b550ade2f282c304b60adc1a1485b822e491242cc5970b3235cc9678d1090af1704255864890ab1ac48d148538bca4e1a428c56d0ade203a0cac19520f11f8690d80e30e5e520c08646d38a1a10cc32086d30fc1213e7338e89051e39e2426c2a51d89212e315938890931b9c66a48478bd61852422d4af28b10d460ac835090871aec2c8482d814a20b2420c6bb0af6437486a87d30b2120fe17f9176907b45dc436481781b2223c4448d49102d20de25b8165106d20ee02b933c907305bc31b924308420be241bc1fb207d20d60fc9125034120ce7a182911e4902de05b8028906319942d19399222520b60fa9082905735bc12b44f789ee14b43e6c05900511e5e3cb87cc90532bcc58e8b1f160a1e24591482783da0184412d0ed28c90dee1bd8cda8a5f14bca3946db8bc21264204923709a5005e00b86da9043005c612481d802e530240dc017296d0ef600b83bc8c67005c3194813802e52f20b4c01702d1204600b91d6901f005c8f34809802e51ba3fdc01723311f8e00b948e8f27005ca1d4097802e025a3abc0172841161600b85848ea3005c9a1474f802e46b23a1c01721f91ce600b901a8357005c0d54707802e431a35cc01720a91ab600b90528d4f005c82b4029802e00a2281c0170a050096012801502191a962e084a50c9119d60e98d58868f07cc1a3426783d6099a310c57b1ca1182617f8a148c0707dc85e40b5816a01622eac51516c915fe35f896e8a0316ac680425f8a1a097a277c121221513b60fb8c0088872eb497540b1802e08fc06c80b0860714bc42242b583d644fa159c1eb27650abe167939284870c4c9ee42418d6248ea0e1c1e92431041e4478211041e041c89a886b0386090425d924b02ca220c31188890d76130404e904b01b215ec1998501004a13bc01084fd09ee10042018879003a0efc43980ab0486157c2c791cd0fba177c3c6916b26fa21fa121c1c3020e12ec277801520ce0f92120c1c3020e35bc276421f85aa42ea0e1c3031112130442581eb0422083c083913510d6055c10f80d90666070c78c8f250486090444786bb056a219c2bf84428387222442581eb0422083c083913510d6055c10f82b303860abc27fc203221d0abe43680d922e61d5c86a8d390ba9070e2608211041e041c89a886b01b20ccc121824109fe219c12a886d0d7e45cc15a875f055e070a27fc0d904820954221c21109820364199886d22e61d7c0e1811305750ace425821f0042005405080d9102e029444484c103d608441078107226a21ac0ab822b0c7208fc44782570d7615fc43382b308861ce47b3850b04b64602221c57f10ce041c36186bb01b215ec05284c10422083c89a886b06660ad422182af855e3e62221c6bb09821b640e187b50fa61d448b2858f05c2125c2af86170cdd0ace06c80a5066608447388e7b05664742181c211041e041c89a84fe843f087c08380d904aa205c4258889111e43742bd86bb0e7a43543de87d322ca20fc2c784971106157c31590e4843f))) (q (q (ReplayFast.packedGroup 6 0x140a475c6550cba0da222bcdef1cfe0e44740405780ae115a474c143028a07821b2c07b06ca08d2050c07901412396467857091c304d478548df826a3baa46dc6c10cd5235e0e881c90349235634b85d50cd9234e0fc879491a33f2c1528ed2919f203c22148cd8cb2165a465d3f10ea1232614e8f42918f20440f040cd81c600a2064c0cd01920782462c8c5118e247c07e891a918f03e407d8934918b249c4ae80f71271230e4e4927c918307ec0b181a2917b4b5c13b8127114922ee59a8a1f168615e486f48b9a73e29aa45bca7b27ea2692458c98d1312264c4ca8789133122be3bb8a6714d622b61658a7a915718cc24648a985320a747af48a7a4ce084a452c0a7058214ac29f48a38d36124a450c50b035d227e285850f1e25226e2a893bc912f00dc67f412d8bd604b20c1c543030519d623e8278877f155c1df448b891619d237ccad9157e2b1c5328789151d1a4631984928203035c0bb80350d221be40804895900e164c86c4893917e0a941468fba911f0a3414c8f9e911718542f3827888af115c8f248879c6e0e447fc488381024972440c5fb278a129481c487f8392466a43ec1fb08f520ce12a893e8b8b04940fc85c5028d099613288331d5121ee28893a090f302c41274583850a160a43bc01f021921ce2f584670c2921be43788731e0e10cc7794873884e10a477c486f9dee3c42435c62d063219b2430c53d1bc1217e03f81e090bb187c18594cc90b307f40b18317034120fe28c808b0ae120eea1e8e108ba7517c2e9413b827620ea297c13b0a5d0d8609d8360901704ec48c4809827626ca3f8c13b138d0cae09d832a8e7304ec57e46ff82763b6a2b5c13b0ad51bd609d8d688d5304ec7f045878276161a34fc13b284d193609d8a188b9304eca3845c58276202203bc13b00ed169e09d85a68b2f04ec3f84527827647da265c13b26ad132609d935488fb04ec8de447b827648b2074c13b01d1110e09d8738874704ec83e4389827641da1b9c13b20990da609d86a883c304ec0f041c383d20c34a4481c286873cac1558f1c856f04ec41d838883bf002c001808e83b7169466c41d5a156073601b8c50827704ec5fe813b03aa2fb40e6885f056d07560ea84cb074611aa0eac61103b617ec0e6813b03aa302c1d18bed03be4ae49678bd50dea50da0efc13b181607345fb847d0b2e202a0edc4cb08da17ec0e6813b056e448c95c8bf70c22458c6058bed08fa165c1b941cd89960e3c0e6864d107d073609d8bfd071e132c0e6846d22c6448a0e6c13b18160e3c15b81d509962fb40e692b917ee11f423585970bf621720e6c38f03b6132c0e6814708d904ee0ef838f107e0d0c15b803103aa04ec1b484cb099211ac23685fb2246110c95c91630a4e143c10c87230f8e11ec2e285c90c7212f40ce869f1a9a190c98a469f87224c1a23dc8590b2e0e446c841df856e0754a238343006204ec1b484c903be361c28782190e4a1bb41ec83d7078630a46c08d6d10c201bc969809286870adc0ea81df068611eca238d76856f32dc5ed81db039a1a7c37f80f1028e4b842fd81d51942110c3088ca719920e4415b94368dff1a7c2fd8bdb03aa313c37f84430c22458c6538cc919420adc216839128891a7e34f8443260a313c95c83a5267d21860ea90ab0e42427c28592a3230633bc2a192db1ad920fe23d8bfd196e00c40ea813b06d220fc28883d907ae0d9c61e919f1bad217e0ea9446907f04ec1b483d11aed11ee0ef847a90172f6c5f68373807e0dca37fccb12572313a34cc3a508e1133629b850288fb302c5fb842d17d911ee1c7847b08fa36521b9c1d517da202c605425996460dcc58f41df82760f441b441d5899a09646a381d51a520a8464b41d5899a09646a38c97054a316c34f86ff1a0e076c160920505b21a640ea81df039a34da34cc4cd107e33a437f8d0704b2351c64b82a518b6038c26484cb21b234d409d836922c649c46688d2f1a861a64610483f899a09646a38c97054a316c37f8d0703b61a7c17282c124091cc600f823a84b3145426686ff1a0e077c0ed81cd03aa096490d46ff899a1bfc1438c968dff1bfc14880f1099a077c0ed81cd03aa351c42f8d368dff133437f8c5b099a1cc464b47f5801e47e2398c28f02760da496a84cd1a8d1bfe2668d288d3310b439845279816361c1c88da0899b13346458527099a0a6c671458f87224422293c1db0d3e1454293861110be4fb437f45278d3e076c16086ff18f20a6465b44cd82760da4266858f0a4e19943fa829905021a6462b47f5899a163c09d83690a4e1994627828319261a662d28cce8a4f149c664829d189d149e14c829b190d133634f81db0582082409d836909924ae437f84cd0d32110c8b1883f05360a4c6e68d251b42361c6b2835901c648142938511033a49c413c82e5097a37a42ca8d050c7215143fa483f8dfe133409d8369257232c46648c9319420a5c0719205085a326c66882d905ca49c460a8c8f0e62330a34cc69f03b60b0434c86ff82760da439792d51a16324c13f8c9a8d33377414d8cb68d2341b43c78df28b1f163c98d8c5b052631822c7cc97189e0a5464d45838556318a266c2850502332225fc2c5169511f65fe83911aed0b6e16d858288f7132c266816c88f329d453b849b14f9110e26584cd073a05b2170c50f051e) (ReplayFast.packedGroup 6 0x1de03b91f496b72d6c1648b7891ff38ac47f8fce938b45dc4e24d29803602ec60a45e98bd234a26ddc1a507b206826dbc9a327b22ac26dacab121762b9a6d8c99d22ee26426d5d45708d923fe1c88fd691fb23fc76a88fd1dc536964a290bb129d368685083669637075c58d492d83ce24b26cac1f503d6246a6c8ce31054a37f26c3c5a70839360614d8fd89aef3c9c1428f4c9ae735cc14d82851c1135ce71082811c2535b67cd8f33051e3f4a443c8871fe91f3604187570f99158e2b182169ad33f3c8848f3699d3305413c486390c633a202bc05707f93596008810e9ab3083c6804d57839607640a64d4d8a8a32f26a3c34b132a0da26a1c1c9214534de296813a8917122c0f04d358bea0b02697d457070a4d2429882c09a4b16246924d298bd60e2a692c0b9049d17e61b4852f0bf1345e2fa82bc856f100406882b686df0dbc11d4d118b262582685c5550ab20e8a515c20f1455341e9e992f901c2037c06491f48b9b0114a3a45c78b9a13742e34d0584964ffa680c60d0c0e110c2cb8cce99ef15ec8ab4cef9c5a1904717486390c63cfc14b8f5e91a323447984ce99e6e3f1c1508fea99c7305413d420384061b141a74883910622525e0cb7f1781337e77a8f01084e3c22649c4f9192533667ae8f0b051a3ee2668c42b1fe5333675794389993092c23e4c8f9416055c54c46099eaa167479542658c120992188cad3154a0c445024197839e323a0c6c197031a0782628c169092930ce13d93f10c9930560738c32821b0dcc086486f982a21bc21b8c5098031464404864f0ae10efe328862b077e0f92245c48b18012bf607580e715fa09da661c0bd26d52e9e3618ba68aaf4fc42cb45538aa6155a09ec0f7027932e616a93ee996f110c475810696a72d4c5504cb18d8219b2653c1c907f9257619c895c99433a6c0ba8f08993b4434659427da53209f25b5cb6b1321326e34e86970b62161264bc4272065324e2758570991f071c0d04c8b89564f2242bc31310ad1a9635886a4842b07bc10a4c878a164a8a5e3c5ad178d21ae361886a98f31adc81a40b5824202d2639c1e71ba51c46189871098e3058c6f242158af60852039c20b00e5319e0f78db098c30c5c7d44309861247f2171c30b05c5316e0fc90f498b30a7c1508ee298af404480a84371de91ae60ab9210857f0afc9ef86b898a310ac48c900e85770aec16082110be91fee9ef87fa989f0b4c5bc4c3d85a20b3c4f244bf897e271661e89bb0586271261ec2c9059e2c225abc2c916ad30e600b8614986703ac0f0416b803e05ac6e34c29964a2c2453d9385143d106e13a841b04ed309699d8eeb1e7e0a347d34c218d4e117260ad019122e40344374c0b8d4e112402c4c0181d20caa5fecaa1157a0b445364bf9957a2a841658a8297ef16fc4ad4beda78226849f78aae977b267457282d515552ca65508bbd165122fe45f8368975329f45d48a6a97b74d9c959498f931e26425a7cb4f27ae2ac2500ca01157e2ae49d58aa097ab2ae485d8aa0978f0ba413b4bbf85d219325accb59132121f6194887d06412ef6500830d14d92eae2cb91de97530c444fc4ba78c560da25c9d0bb15c92ddea2b8aa696d742ec4ce4b658d2e19ba4c7c9a3060a263a5acc9a3062225e25a9cabf062228025a7c30f061a28425a5d17714d513d627a8328968f03ec5524b41954245dc55c4adf955e283c56881c315bd2cae53b90bb14d52ca6550862515712c8e52f8b1f95122b543c48ac2918323041904b1d893e2b6a451c1d31145040621581009637073c04186b882cf0bec0b3867505ed001e003819e961f09e49ad426d81ba09b257ec33703c12b860189246947b28f43c94acb98b23782564c559046d2b1e09285f8952b125c89d4a8f846e08d427893f6949709bc1904a45968e0b2416a8b52948707b449d49a7808a409245bc2e504ee13e4998414988720522322c8b7134e0b4c32249a7934e26ba229c45306d129060e581d9028d28fe28989c6947b01040a54a3b8a1a1444a188f62921f145432985c88c630bf4318890e946f32cc4cb4a358f7a238a518cecb07960e440c24a2b8aa24bb498f880f0cba1852513cdf528463a4a512c5130902507c32e86550b91288609a8bc69433292c254849b1485285e34e868f0c2918d63188635104103be0779098942b18c417e48f191e21bd24e4c6630a32271e4048570934f0b1c4d349958ab226523b3c6370ecd26ce2b7856d0be92656176823692df169c88646a194421a844f1413b82760e2a32fc1fb0345195e32b865e92bb17d41b449398d2a0ba415f49359e7a3c8c1488ea6924f1b04293491f923e3d2421b8f4c923f10d421c8f6091eb23d481e4919886a21ba48bc86f0872406225fcb25097e27522a6c54d0c62140a45fd0b30be6140a166c9bb059a2c22449c8bf11264f3c7af47e583e21f9248acb6b00c22752489c1f11249243e31a8502921b3a5474883911bed23864708e5292172ca46fa49078b4e2416074910c8cbf197c1b4490383f2068a480cb7713c60b245ac48ff91fe10d421b8fd291ff3f4421c8fee91fb10cc76f48fb887210dc80848f9863e0ca432e8675291517d62fa85f10a05155e2ab836891ef457454648f5887210dc80b48f38aa2140a175c2eb00fe4bc2478c2eb03c123b611f80d9067619742b6856f0b4e)) (q (ReplayFast.packedGroup 6 0x4fc44b74577880615da56fc3c50f9918de30885d68aef15dc312c611062a2cf224ac637092915de201825304aa18942bb85352906144c56f83d71646324c7828d829647041c3838cb095bf184c3058329063e195419b856b101210042c54889959a20f68bb8aa48c4b2f1c0a1825304aa032c2bb84670a7214d430994830c491d9e41e88888c4b03c40ff8625020e2a146c18f05021241042d683370802059a312c1ff05fe0c7c5a0833703c205442008b2322ee2a9489e89fe8aef2f1c129825508d6515c18a9163100a33a42ee82ff063e1d9c7388577115e2fe43128bf715bd39c6200906e97f32fe45ea4e1fa08215da24ad243078612525e3c1ff028e047ca078a41224a518c129825501962f1c47c81070a2614d430586131012239420083d71e8123e60ff84f511f22bf420093f0978f07fca07825304aa032c5e381070a7214d430988d1150a360e5a78a771d8e44ec5354bc7948244940a3946309ea0ca41088bc715fa1b04a3f847d16c60f441f780470ead30062eb8519080239c2177c07f05de360c6714ba9902611825b1cc1518012d3e5a78ba896a750a48898b52915b0b0c1688b62879722b458541859c3e4de41478fd880d30f2c03481849deb390c9764ce999d241044578f4a8ceb19d489d882899d30c542ee4c0199d24fc42984b1f915e2c7a5d8c25506512a46548830713fd0b8614782e09687093c692940896531a543458c00963f2ca45d88ef5163e42ec55187898f122a9a57bca6f14e6299c3c48a4c850f3e4c7fe8fb7206e3d6c8178545050d19d657b8b25168619d450f48bb91762c9258fcb1f1de93d2e53c89f914d629342bd81e903013d1691a8f448ceb15ec86f44ed89da19d27a4c4ed1e9207b44b649658bc62592496c1e51259220e86c8883100d3d26276867513a933ee5058ae706162a6248fc0330a2233ea489c91f1d55078e0f181a312f9099619082648ceb07d448945318a6219d26f4c8091bd1302e53591ab14ed25ce4a6894f093625524b5c96b217625ca2fcc5a70bf11896552862515992f162df8bc497333f4c1478f9a9597130426284c71731245e46892e520810e561ca8aca8213489c46840e181c20422488c68b122d1c6648884970e312efe18b91b8974f0cd45d3463f863218fa48cc3a10b99033610880cc91e7083c47948bd8b4a22f2487c00f18152116285884491ab196c48745d38d1e235216dc5150ba50a1e14382da9037146440d49178d2e2efa488c363122d1c661b189188aef22bc48845758aea15dc38c4f4595ce2b6c2518a0a85e334141784f43a36221ac97644cd8a2613321ddc5930c560eec9784f41916a3bda709c3ff074a157c7094f1987360162709c8631c253c1e46892f720813c1646885dd20812c6e58d8d349e0712a456646a7839e075c3534ef7822a4f82453c037114d3bd652990bb14bd3bce19a811510d61b0c3264edb9022069a765c24f04ad3b2616081d7049d3b1e53e89f9095229da762cd0506d13abe2a787e89d37515c2374b0981c62c2274ad0431fa52c262ee8b0904e93a4e125858a9d2327fc5058a0d0c0624ca740c67304ad390e2a893e923612ec654090bb15110bc6178836896f32de485d8bb0922329c45358a77045e27e23f9c7f3036e24426cac1f11b2903ae13c827701d6441239cd2e50bba048c39c4e13931629e453b8e1314dd316679e91091fa526964d28a7a91a32344464ce4318b223247544c59852e0a5475a48d191a20a8e62c8f3d05463a9a73fc39b07f915362a682fa9c870a64149829b1de137ce6f98e429cf738c4712842d1c51269657982d51349399e60a8274810705840414d119a22201a704d09d034510c67849039086240ba148c291208a0162701c4371ccd122e226844b091537967fb92bd1e8114c619b827482d305a46f2438d8d1a3824298838c98b700c40314b3188664af2589c813240102ee02a80ba9437193c32c85c88c972cc45978a1b0c962c4a145c28b20023c341448fba8523041c7018c5a85170a2c15182911f4d0a2e767828b1dd517fe35b85fe88a7169c2294e79806600f46fc4e718cb21a462ab85d88623445493d84f30d210bde1888bdb05ee21ba733c4331dc939460e881c90341393e19a833717b502de2bd87c4816702cc05b4e499012513c1b4482383ea208a08ac68f02290b8653f850f0432495c17046cb8d1a1b2a0c9c1930316078243bc01110ed114e88f848508a6325a353c0830d4d39162878e3fa4b6086259cca7b13722c8410f8b38961316b49154215964a2c2457b89bb042a2d0a132c27704c937de71f8df71c89202e13a880b04ee30541fb93f0992f169c88a4b69992e2da2722cf451e9938fe7b08f571e911d563aa90049be7393c71f84291c89325e64b84331be5325e64b901485ef49744b082f705ea16ac9cc4e1383e2208a196c3c50659382634a869d117d380e0d381610e9d37de21984271eb1059e0b3827727e2202a0b3c2fb02ce07449f88ce895fb2bf413c4df38852402a6f4c52f0a052bce5798aff05a626a26d0cda10ac91cc60c491248d53516c5a042f18ab20bc439886a89bcb18cc24a4ddd8976068a6ecc033009a33ea6ebcaab15ca0b2c5444a858e0e19aa2fac5f52319217e5428ad105962a9203ec07d10bd374e00992de91e34f1c4784dcd813e02643564dc78286) (ReplayFast.packedGroup 6 0x1b1419a8021126607d49d387b70fa222d41b4861713f21a963528a04924f0d1c4bc832701b51fb635d834712f222d409187ed124e036c362852712720c9a493c34712f200844db89328fdb0d1c4bc914f116a249c316862b140a27f4504896109321fb41f08a06936f27fc5a792c2921b26ec49948558d6226dc42a48f98f7606ec8b74347921a282c4e489ff0afe1f043b086bf126623e41a349c9921a24cc5058a0d04a226ee6a489f6936f06ec8ce490d84aa24345054827814a15ec41348b5941628344db8979004222d449949b79416283445a893304aa24364ff90bb11f30b3c4fc48b58d7615cc686483fa7be0af42d285029053484c76247e18a9e4c2a3e6d4250c411e26310916922e51dee36088510ada30e239cc73915591d9e10d8c1d192a50cc6734739804231fc54547319f9e355479b46ff95462a84529878915011be67e794471e6d1b468278fe68d531a3c5b24683855a0ff233ac8b50d21199e28988cf090109ae296839b04d5192e213887a85af02a46a282d71a4517e601886d0884b02cc202438d8b124bb49f9922107a60c6c008801f021e0bae97686630cce192c84092ed0caa1974331866705d6083c17f819911d61094437838d0ce60ffc297813b069222221c6c551041e48849e38019071a0ff2212d2ed05d6199c8b6865d0caa1544840820f033223ac4ae842510a217e400f86732441192e2c48f430c03100412b44258b4e22fc212452398f633fc1f392ba89ef12ec0d444ef8702117a22cc47327ce11ba176c52305ea2f6a0b4c169137607bc59241ff8af618020eec1dd247232820eeceeb1d1605dc7fe41b58d064e2a0ccc65d0caa15b445f4185880222ea0b4c1f103ee26da056c6bd18cd01a6010847280932e4c557402b99122a449584021805600840ec8d570ef61892015c02b013a01a4015802103a607fc0d383d700420ce419b8069021202b422c81ff0056074c0d38d57074a0f4410d8049240a1a6c34983350cd610040b68bdb0152349c6848d6317ce0dd46a740ad804201a40ff802b03a6069c24b8339066a0612034c02100120e94312802100921a4c34d802b033a07740cc81d9066a21f41d282ff020604140e98669210201a422c853508020f141c287670f9901a65f484810a5a2b7a024c02103b244da010c02b013a00ac0348103020a094c06584030042041c02485150fc231c4a3085350c22340427790eb28aa4fcc1bb87cc809305a402484590042041c201802b00d204140ff8edb209602b4200816c82d3012422c8021080601a448c80cb005609540ff82530326062c0a18d3719c20f5ca41802b02e602f446d8401029e1be43549379035a06bc745864312190126010840300d2032c0158255062a1ce4898816900560c5439c9041020e2464081810503fe04c405e8edb2096012400c84ef015a13dc39d8481029e28ec5384169892e064c0a181688043100c0348919005606740da94610c0e18344e4860d0a6a1454129840107ca155c8628df7004234020dac1ff080600ac39880cb0f2a34dc03481050dfe095448c81b505da289a22bc29b16610bb67ec93790a1e00ac0b980bd035d06d617f8b4082d322bc4318c0a80d307fc0a3802b224a197c1e8883507ae052c1d2812508d618440a78d3705fe518c43f825504a610041d2846b0c22184c1e8849703fe04c405e8b6300d228c457b406980d205a20c2c8af181505a6414913b165d047e285917f28b100ae0158169001100ae0678169029624640ff90cb21d600ac1cd8d368057100c200802b023e041c28a81ff02d20534091814b0e5e095412990eb1a86132c0088185180220fc46585350c0e32da0c2c0bd1e822d4c5a79379035a444c285823525620a4c22b411f83fe05a40a6812302961cbc12990eb1a86132c0088e7080571004201816904aa07fc129814d0246432c875814b1a86132c0088015005606d4820811f0abe488467482f305da15b495888870c95047e8208e1f19c2236c5a78ec70ce900ae0b48d4303fe052c265801104aa094c0a68123023e43ac015922111f100ae0b48bb104aa0c7c31682ff1a8607fc0a584cb0056094c0a6812321963d2c0b49379029e07fc09880bd163e085c360947f0e4a2d8c24b86e3030a19d27a5c25516813d064438b409ce3145412a8bb10cb613d446a865309924ffc6ac41b59cce17742d684f9036937de66783bf0745316e297838a830b4de40c2941518b537ce0268e2299bb358c21c8c5c99a3337484c4bf9a78a4d9453e4a419482129c2528a1088af115c3998d7d1ef63de41c88e1682d3033c0b44a3b9be62b846fb414f9476053a59ec43519a1290657384ab1415261628e94be8a9b041c2a648bb8b1632da2bbc4f925c90bb627a82f482d30e942bb820f019605a42a89081080222ec17982ec917715dc0b48551080242041d2820f03fe503c179c51304a614d446588e482d3032c2bb83a502d20bb40ff825305e60cdc11a801120d10bce0a188e90dea01fc1798d050ad50bb62cd8253046e08e419b807f11d105a61d2857703fe503c308860b0c26095420081ff028e0484a078125023e2904a3180cb05da0f441e18047041e07fc12985390a6a2cf40b484bd130a110a176c2ed0ce223445a788bb22ee094c41442ed865219a4176831e97ef15e45514bc7a8ae520c2354b3d920a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ba408f89c91e221c7431c817320da12f423a94928e33381c2518ef9113e0e4477e852d07da0e141e184490e32355244fc4a31df2088c789850925fe1dbc39383c725d2398a175c4a322123be2111c2eb0446033c73180bd09463be475a8511190a3c3457983d7080215b46be889f1d86289432a890f0ad50bae20182239dc60f6c73183c51dfe01bc1eb8f111d6a088c77888c902f6229a111ce071d6a144c1ed8e63078a3bfc037881709463be401f8c851d72013478683a515e628942b6865d0caa15ac40782eb1d86088c884823f0722392477e42eb8a260bac487489f9e22398c77881a91271128e75a83c11dfe0f4478883d31e260f54731889f030701bca2c81830a862724251811e948f0f0c33943879a4a0e1c5a14a199432291a5b1cc9b07f90836106929096a72d4c74a8fee96a72d4c7f1842d1fa12d4e82184291f9912ce7e48fc51f823e642598fc2966f471c35484429663358c2198d5c963b184416d486590ca2c745734a1b8a32286a579c513283e28fc29f4a9195e62a440a54af78042205c6e64af395ee2a44010904905ea0c5c29e8af3164b34942024af783f22a440828b1f15ee01ec1188bbf15e52c7e01088170f252bde548819d01b6520c17a8af3020a07e4010881704621e4a579c02104ad0bd60b18b0905e928fe309860b147d2a460b183370042205c57b8a91004207e40b18dbb062e095c57b846915e6119c0b1833703f234dc3394af788d200842024af382c60cdc0fc8021102e0f1c1e181a30206041421288e89523040c08289f89443342c6ac83f3121f092c5b9471f9be63daa372ce31051e3872317d31911a116ae96b88d0812b29ec53b809514e5163e464928d1ddd148e3628dce8a03066c185c7351a0d024e85587250dda1c7483680370a8601bc1d79183012611d496942198a1600dc149830b0e42086226cc01f002208c443c405580aa3c82070c299144101567b28021017a33cc70c80311efa03847c880551f06144426c86e50d921dbc38f8263263a0a4c1408ebf019e032c0688f811eea39d41b99161282e3e34a2b8dfb23a63e2226cc04d017a01947c5838f07223e1c1c6c52d045b145494b4055845a1c9437192af00aa3afa116c22d073e3e2a116c51d25fa39d4a2c83d31f1d052614e814881c33df405e82130e4a1b8c7b28f8b0536143c36b838f255e3afc3b691631f060e447c3852d2702458c7c1802119e6033c06580d11cea078412f8f8d01c2003c2008de08427143c018929280ab2eb47c540019e5e348c109871d0e4a41b4376876d045a3efc1c68fad007e21ec97f838f00023ecc71083911f763ec402a83891f6a109c7de83d90a4639f21c4c52d01ca1cec224841f09d618bc0b683f30711015610987250eda3cbc1c68fad25fe38841c88fb11f760e3c43d8d231da2136421a84491f7a05b428083f30ad611aa000ce210002205c10987250eda0e347d683c71cfa0f0c7de8f2f1f7637ec7da92ff071e0e442c78fb1003201544878b3680030e347d68f2f04261c943b6887b07863ef421a8ed1078e39f497f86ed017a00840008e2102e61fd42c7c39104d63ec21c6caf3045a3efc797850b04261c8484f871d20da0f041e88fb31f7a01bc83a89c90946524a116c3d3045a0f6c73e422d871a02f458f822c871b021410987250dda0f14548422d9f5a205c7b4838d1eee3cbc710804d045a08fc2898d230b1e3ec429684811f76184c3058e4910121c1c3f4458f8b1e3cba1c6c2130e4a1db42a8820f1e5e348c28987e9078a0f5c43d92ff1f7a0eec2138435071e3ed4768911f09e616ac18a8667071a32c2109cf2f15ee39f4a2c8fbf006e49fc1098fad0742269c76882991f490e361c68e92963f0e947dd4af79e5e0f5493f8fac95e70f5473e4adf809e0e44a484a919cfa3cbc44b8fb28e6b051439a4a858042040c6e947358042371a375c93f123a0b144a0430b80da1cd4375909f1996024c18592a294770e6423949a5934a2bcc16882cf135d28c64cb8a31187a313a518ca7b05aa2c82508c7432825283e08386c10a6a14e45424a0da25a3cd2505c57b285528262e78820940f1a3463a45f9809a17e22b1c50b0ac52816316937e940738240d449ff927e29e4535933714dd27f6313866893f70aac68947ab8f560daa4fcc0b311d127de11d823509e2155419d84428c4f18a43138820939300dc93492e89067143c14d8e3e812b262c0f8809514f217ec5f68251149a3524419405783ae015a4ddc349040926de7428ea3053639b24bcd10d16d124e60bd861692671a4c34d866c83bb06a40ee8616924f4254921920c921b056489c48b584a226223f6c78722e1185e30b8a0a8d4b1d6c2724617941a185c507834712f2008435289ff1d220b444fc46a584a20d1c4bc80211219185e1a38979004224cc0fa93a70f821d843da87a30fda27ec30b89ff1d220b0c4fc4617868e25e4010893303ea4e9c3da874d0f461f043b087ed13f60cc486a86bb098222d406d82ff0c2e0c644fc89fd240e28245d385df0bd6281c08e825113ee15ec86e80a50e360b7c36c4617868e25e4010893303ea4e9c3da87a30f821d843f689fb0f6e1f443dc879f1422185c2f58a0710a6101c493834712f2008406d82ff0f0e24cc4fc86a50c3a28248ca83a7076645c4501461794220d1c4bc80db05fe) (ReplayFast.packedGroup 6 0xce419b810904c61c94376871d0e7e2f9460380a906760cd495e842d17e649545f182ab15de4c945828b0b0ec6077a070c21b0152144419c833501ea052428a80e11a7e002430883a50a7e14b46cd8391148a17e2070c1490012086c3088511007e085c38e8729074a120418a852d22120e4469881d924aa4a3c6c680e118d1083619b833512662f6c6ae414980160ce419b810914e2086c0058339066e042413187250eda03d419d8335029208244df855b041a125c7a88214841b1a6c19b833519622f6c5984209804222ca0ecc0a90a3e14b44fd9214829334fc6a2825f07ae34ea07ac21b00160524349869b0abe02a4884838f0722355400494590e42427c19d833724ee08f433587230e961c94376804d0a2200fc1a9820901ea09ac07881d900c2030410691b70daa034c0a9822684d7393c66e40f58dda0d4c0548209002201ac00f91b70daa05cc07a8e4f021e317211ec5150c2214fc16d852d0c724d746c44227844e5164390909f0e461d2c19b833906760cd411e827d0a82166c65e85690bf6184435784ab05ae042417190af18e62c42106c33b066e49dc035806f047a35442a084f90b3642bc94785fb0c220b5a0ecc0a925ce06bc09892dc8293516439286ed043644241c88511007e22cc05e802119fe35f40d78b3919e633c40b980638fea09aa005d2a104360cdc19d82ff029203c49558063007e14440ec82170e3a1c9439187290e7e1bb43e388b3017a00841ba91091afa023c03582350ece08340058be084d3079c1d8420d8a2200fc10b87250dda339410685b503ce49f2005c0a9009a0ce419a82810556485411084df09c215f465e82690016077c453806121be27021bad2ab043602a40038c47179a306c60e828f0b32160c1ba80090b9630d46158c3f0d1206743fa43b1a14a4d6466585b5254612ac3578ecd0e1a42fa106c511007e085c392876d21ee1bb438e906b19ca211466592410b69076610d92a10292018c8848511007e085c38e906d0e7e1ca483592ab05fe02a40ec81cb06720cec19a820d119a22cc05e83c507622f3460d8c17183a30bc97382ab0e721efc09b87cd15010ec605e8511007e085c39286ed1afa225c02a420d871e02a46908c031a7e0e4415582810012366c90a8c6309be13846e1826901ca112420f800b02da11d41f383ed076236b20d3c33906760cd45778b050f9a2c2a031c14904364a846088063017a22ca031c0a917ae013401c83370676018c8409277197e32a4a029485071e0e441f38a8f1945018e0548bd7009a00e464681a724fa143437486ef26de1b243b7838f0722018c1b58009194604c4216846d089232b20d3c03901520cdc5eb8c8d198a0134036927d25b21b9c3748c910d92083456f8cad0012328c2d1873a833f11240b64149834e086c0548c4b17ae4a5464a804d026a067c65f8509075a05241c78391198a00241c68ca2833f02a45eb804d192a312c94a819f25424a7410d835303b2072c19d88cd1166323405e86cf0dba4aba0d3c19f043607640e5833b0a224ba439286ed034e233445980bd078a35f444b8cf2834f086c288819f25d21c9437692a1253a072c0ec814705fe0cdc19d81a7167208d466188b2834f355428892e90e42427c39286ed0e3a41ac1a983351afa16d45a18d4d26b2332c643857b0d5e12ac3ea859112ce1f7438780bd034e3b325a1cb4301511f5628892e90e42427c39286ed0e3a41ac1a980a91aaa16d43ea8b439806320402680f50d9d1f566a693591996321c2bd861f0d5e12ac2c887d521f12ce610d910916720e3c004861108e52ce662989671a052b4e5698eef1cc205ec7874ad395a605e40ba8ea095a73a340bb9002959310c421b842b206523ee62b88fb086a40e22e5c507086619042e54a4183e250aa441d3f311051a9e02386a680af020437a8ac927e6015c1b44a2b8af6091a508c5030e0e2024337489f897225821acc663113d08361ac820c8307142c0c1490f8aaa243a39ad2a10e6914069508500932b083c508490d894224321cac5170729079625281e480af1a7402b45f386323662277c5f309dd24e62768f48925b07ac49649118d36244217bc2ff05ed0a460fc829091e3145468048bd8a2a22f246bc5091b41220e19a8d46856f100c15b43bf8c9e0efa1ddc4b507751c660838eda80ef4a8403b44ffa542341a0f4c5151ab107960f891b2834f07940f381e9124906167e38fe712723a0a04bc2530a2642040c28097132a4bb4515865d0806172204bc25311ae154411c801f012e06141078e4304f213cc3bd84030629025e46b84ff041e235c2b788f1039e071c04b83d7034e1c6446b856f11e20f5c1e9812f030a00841298551047246c4721888325f218b45b488d119622ce2478c551041e34d246bc51325d9061612985510fd246c431685512102235c36085130c1613240c248d7880601a2466c551210223c244fd081119a16941258e428e334c8428c8551041e1fa4840864f0cb2132428185a504a6390a251c293288d127e2b78707117d0f8e2a5858a85d7185c5208f0315a5088e46b83e31ca1047e7868eb5074a0bac38c8eff09463be4703803304463c4c1c88efd0a5a047c73183d91e22150c28482171aaa1c74390906d213e4d74437849f08920ea41f38384823f088c789854309463be4284806f0306)) (q (ReplayFast.packedGroup 6 0x31f2405c687098e06cc0e0867b098225c45868b9c87bf331c1ef8de718120f4c6c283c51b660f6c62494a120da1d943be86cd06aa367c1eb8de30fea370432580f51b960e246ed47f587fe131c2608ac287bf0f7c66347f1807214241b343df9812202c6c287f11b3e0e441ef83548fe3202c6c291090fe2312426388290fea36ca414c80b1b0a14b46ed838f07da0f0c1c28de3089235542138dca86ab131c262804f07220d52405c80b07aa3122405c3d10782378c0c18db29013131c3facc7b296a1e123f8c7f107aa36123f8c7f1078e36ca3f8c4c70986150c1d492a50f091f563c387a307d619fc23f46f180c20824378813886eb08dc441837509e213e40918ac680ab01b403780548f9700842ad942b097d1f269bd8f4c8e2f058c18b81a485031c5c3e58281111e3b3a3cac6ad03c11d9e2f38614827f01840f687b90f761c0c379813f037608223b1c9e1299228e23a9c25314b1182630489c3058626e235cc4bb265d182616782c9160d158e5ab89e086b70c1c35c41018202159c2b187c91d623d4c3048f5b06b63d52080ce9d19b240c47859037020240aa10ec50b04391d2e140829b00010a3649a874b023e0a34000474b851e21321aec35d0c2d10c65648431023e10a4780472381ee014224fc6af0e21001e003849e8e1b001c5084057800e015a37dc00714411bd60038a3e821b001c08646e9800e2bca373c007166d1b860038a1a8713001c1c4430b800e0c2a03ec00700f91b7e00388288333001c0cc4667800e199a36ec00718b519d600386748d23001c34842f3800e0bca367c00711751b260038e668d3f001c6f442f1800e0bc2245c00709151a6e0038c9688a7001c2294167800e059a0c9c00703251a4e003880a8cd7001c6c3465f800e23c232bc00712dd19360038ce2856f001c15b45f9800e34da0f4c00703d1172e0038d0a8b93001c60a418d800e06322dac007138d169e0038b288b33001c4824597800e30ca2a9c0070aa5163e0038cb68aaf001c2ab4583800e23aa2bec007117d15ae00386568a5f001c46a413b800e04ea270c00711d1132e0038a248993001c46944a1800e233a23ec00711c9032600380c88887001c2974361800e0d8220fc00710110ec600387f08657001c19543a3800e15aa1bac0070de90dce003869e86d3001c3264357800e172219dc0070b4d0ce60038596866f001c2654335800e1e52192c00709910c8e003847c81d3001c07442ef800e110a171c00707450b5e0038372857f001c1b441e1800e078213ec007120d04d666f8717026a4442135c007041e175c685860d1042165c125930084d3013c1d640f5886a03d212eca7b14da29e453793a314e508f655e82d31325089e14d811e8437001c619801f1a510856285825c841b2acc55a9339156d08260f691a683c70ca4548832083bf001c0818105031627e20ecc24b1de906d60da908e83a7001c0fc88c68397004c13782be834f29c453b84a70932185c8288a7481ff001c664889a802f001c289860d0c0e14d44048017138d014675480511dca035477783d507820f4472e8ee903063bb2028cdff1d52014477540d7800e2eaa028c0d51dde14241b183a51da6014477680d70a2a184429f8eb70a5a0134773839125fe511c1d68765058a3462028c05101aa3bbc1ec84051cba0f9c1e194591dd24bd438e40f58866047a070c3910dbd014600380cf1cba37fc06580d104aa03fc772802101aa3bbc75480e1071e0e447738eeb1da614b407a93810a2a01a40f088d11d7a0bbc535898b17da01449cf40e19d52038407fc0cf1cba37fc01680bd01aa3bbc1e083d11dd23bb40d4806f19fe185c373906d292612742508acc81eb3b4c75b80bd01aa3bbc296853f27023aa412a8611014e142c97388d1117103868848ee481af3b94754811f11a2380c95e40d587a63b946ff8eb71d5203541c783911dce3bac29684810c22047c46892bd07ae10cc77640d5800e3aa42888dff009a157c97f9447075a1d943948ed311a2237c162861119b6163c773839d143502de1678aa081530a4c13f82951d4900be7fa91091e7d002e19980b6801300245e4899680132d6c4f24007800e0024308800a800f001c45981d32542077c0ec865f005e1a6c19b8693066a0f4c1e08669064a393c1068d511ac2060c64c402f83be4a844598021000e145c07a81d3066a00bc61a925503b2419c1e083d30026228c0f1875301ad00be950802f03b23032017d2a103be30fc5e688b3017a02a401780d50856307495781350dc21bec07f82991821035e95081cb03a607640d1869b066e1a4c19a866906462f6c46880e1034d035606a80d71836495461a41df87a2001a0ecc0f50b9a001a0a4c35700de4b8a07ac007073e0022070c0a91a4e0aac68440718bc617fa034c5110072085c392876d21ee1c8484f86ed0e3a41ac6be82690b69001e004800700170e9403488b2800f001c64a800b19320cdc19c83350412156c0048611198a042403889331c9d01c634d869306720cec19a8497097e05a47a8942b0abe190c2bd866b15f1001e95080a9067203840038c4700e2306c1478d331839038607a851501c2086c00580a917ce2f945d982930e3a1ca495e814922120e3c18a853f0a5a2fbc66d82ab17c649549478bf3085e2f420a4c611001103d600580e10436) (ReplayFast.packedGroup 6 0x84e00281d50426096c1cc8d7484b70e4c4c24213800a131c26184c10426359c5d6898507820f441ff8b9b1596164c90192d916ce2d5468a825b16690cee26184c102f6191c258421384260eac3bc872706ce0cec6bf4367842600da19dc33b078a35aa19dc7750efe5282109c0050742261206ec59d01ba1f3a0eac005187601d61d28624800b00140ea821300ea0f446204075800a084c19d8c0f00ea31140ea83df086e52641e08c30867724640ea421387aa07520adc4c7098a056a0eac00500ea0f7c1d481d5184e35fc64f833b0e3a084c696433ba0da0f1ca518d6a83ab0cec1d481d500ea0f7c219842d2976377c6df8cbb06ce1c743b8906d06aa528c6cb84851b510d9e1098d3c86770ea40ea83df0772143401983f706760dac1b3876f0e4e084a19dc1d507720ea4019837d00ea0cec6ef436787be01d41b38d4087ef01d41ef8cbb06ce33021dcc3df00ea35fc0ea8d79293235ac00283c7184d0ea65f581d507be0ea42198bfe87530ee40ea807507ee377c65d803f06770cec1d443f797b201d41ef803f06ce30121dcc005179d0ea61e38da886cf14341b3437d87be14340028075188a31041b3c7ab294d0cee83994a283ab001403a83d90786311461894a30f0a1c9c0028c13000a0f7c60f8213179d04e62608b88806f516464f4005800a1304566400588960f7c2638005006e04e4a5d8d79078232ec1958da8827300dc225813903a90cae63d87850e4e141ca5841d587a235d209cc4c70786369c63d87850e4e49fc65a403787be112c28384c7006e04e419581d507862c546b541d582720cac1ef844b0a0e131c01c94a5087207541e1833b095d075626383c303a90d1e26384c527350cee1ef8439075204e4195834706ce0f7c1dc833b07ee0df21dcc4c509820ee423386c1176d0ee626083b9096a2f145a243b98986130459f85bf17750df6270848724f6447c2338314868f0d9c2368347089a064c0854367898e130c2608ba1096a2e6a1a3c473036606fc0e084c101960fdc19d86c1172227c43788976865700dc00283df0896141c1d48d79105200e4a528dbf17fe0d1c01c854906ce36a43b284850ee20d546cb4139806e00141ef844b010a01d42dc81391af220a401c94a5065636fa1a3c39109590cae07283e5098613041a383b307de2eec309832a868f131c26184c115962e7c4778b9b08320ee4410413987be112c32180050752131c26181b9036606fc33d84c106fa0d1c5c389dd173612dc51980f902fe1c2c86787030eb204e4030897104aa0d145b7434787520f7c225800506fa130c2608401068e12dc56d43478c861304214834701f2159c55c8061129d159e0dc81b3037e070426081390e021c1486786f302fe28bc104893a885313044ce437d86fa16e4260846715c90df626284c115a900de002844b07be00dc2e083d1098e32ec855871d20da31ec1e08da8806f112c1ef8507000a131c1e883c1162a36a2002c3df0896141c2638641086610a421b8037000a35c41e081d5962a368a01bc4330c82141c2638d7507822c546d3400588960f7c32084970a0e0ea404284c7000a00dc0ea83c1095d075626383c1297e13ac39d8b151b1500de03a8d67090a0f92002c6410a0e1a6c64f8641006e1a1c26381b303821314696829b2156460c38e872109be138c3b8909f1c8a0df42b38005009e20940ea469b8782131c2e684af962a31ba225c3a900ea0f7c2258d7f095e0f446ef84370b9a320a241c06f098e130c24144af80ea37542258d7f098e130c8b18c8307a2377c1e08daf00de120ea4d84ae889701d46ea83df0a1a0ea403a844b1b3a120c6e28449090a36bc44188970866320c88a8ddf24f613cc2368487028a04ea242c44907da2b2a241c07507be14342168883295a36bc3b983c30ed6097c6ef444b80ea112c1c88c04889701d401c83df0a1a0ea42a490d31b5e37142258ddf04be1d943b883551809112e26184c109062e3a1d4c3a507520e846ba43a9874a0e3c1ef850d0a920ea426384c107fe2e521d4d4bb0786369a03ac3df00ea0f4c1d4850d071e157c26384c1078a0f5c20183ff101615246d4843317290ea66ba83a500e90cee19d869b223e112c24282be80eb0f4c1d488a307be223c1ed8c2700ea31941eb8d7929421e043be87730d9a21346b88429295921361c48d6707572fac26384c5009e52aa1d4c8a3111e0f7c28683a911061524216843307ae20a46df83ab095b0e246cb43ab87222ffa1d4c8a3111e01d41ed83df181e0ea421983aa87530ea41d5c3d718810ea626384c3098a130443d87650ed61dc4836878f0f5a0eac1d494ad095a001426f8c370c720df44268c2c90f721ec60948a3911e0f4c1ed83df07ae35d428694bb110630ea447c3c507be0f6c61883d31ad601d4637888f07ae36a2447c25f0eca1dc44478d8b06aa2fc2447c88f0866097c3b2878f295a368c31c8da7109b324c39d407587be0f6c1e283d300e912be26184c1293d01d645384af184e30c428983d7211a31043b2876b20da1eb403a884d183218e497644af914e130c26088a31ad60f5c8468da9095e1daa453c439086e0f5c6bc48a39146143444148a3898613041eb94a1297235e2257c177095d225e21c8882911f130c260825f0866510a441d4a121264d7a426c4c3098212b2414c4330872))) (q (q (ReplayFast.packedGroup 6 0xe01a8003084e056c0afc3d91ba1056e0018427085e057c0ad80dc82bf00d40af8501000a34740bac5150c22486a0afc03507b231f2001c0030eca1dc409c4003898613140ad8411081e000c26e836a82b71e443668139868e0d545ef409b87b600d201bcc6d000900d626084c315b600d404d84b507ae0f0c09c81d5000a2c7401b4139800a2c7465a4035813612d40ad8139006a1a0426381b9036619ec260838f07fe096c5ca8ba10e22511c65a84c1098e2e54565846513ba03e462640d58a3219642b684430a05026e04d84c709821004561409b82b600d41b18005098a130404d87f5080a0ecc1f285190c2e2b542d3815f091a03542d18663242e15c42f586c5083d035609c803506c607546a980d518be120c6af415f827207540ba817b18f9026e0ad803506c61a1c26384c115862b8c555894f0cf20ecc04d83e50abe51aa0adc139000a056c1eb81a902be48a4985415f8986130456d415b82e600140af83c3097618dc0ea80350072056c6d3415f82fe100440b8139006a0d8c002934707ca0fb40bc83b502be084c22f415f898605fc26083b3177205e41f683f107de04e49a380050b661a1c342867b037e057c0e09369177507062f5860f076211820dfc4c302fe1004260897507fe2e3c09c867b034613240fe89e916fa47546688b5e82ff130426384c31736059409c817f0786068c0fe8b6f143a27740d482ff037e19ec0e08c671669070626084c7172a130c5cd8139143a277407d8b3482ff130c26084c71736059401a8363000a4efc25b83bd091d04e60e0833b01e200d41b180050b661a040dc81b30cf613041be85a3222a0ea41dc83ff0802205c09c836107ca125c1a682ff22c2393416e83f308a61b141b386490ffe2004387876102fe0d145164367837219ec2608a4912ee31cc5c1434d867600d41b1836107ca00140e0837d0b4644541dc83ff0802205c09c83a9069a0f7ca6383670c2d0f7e39792030bae0f36233810a869b07041be833b006a0d8c00285a3222a0ee41ff8401102e04e41d4834d298e1cbc08594830bad0d360e0837d067600d41b1836107ca121c1dc83f5000a168c88a845503c20fcc22983ff0802205c09c83a909820d9c1e6834d14510f360ea80350072056c6a94361800a0df41d483cc827303942d184b702ca0e4c1f285190272206c825904507020d821dcc3a9000a0df419d803506c6131c2608ba107720ef61e683e4877313042638b9503821a040dc81b30cf612dc519871116690ea6002837d0b4644540e0833b006a0d8c26384c10c5612d41f28519027219642b681070afa1614561439389920414059437d8676070401a8363000a0df468d848d07ca168467c437d83820cec8ca81d5006a00e425a836702b6001419d86371b4d0d9e0e084b5092e03c400285b30d0206e40d9867b09820d9c0bf870f0ffe19245734367838212dc26084b519f507060e084c30982131c1ff8b9a8383130c260836713d2131c5cd80f1036606fc0e08b8f08021bc44ba4367898613042628bb5000a49442d986870d0a19ec1f08bbb26d22ee219dc4c10676131c561433b800a0cec1d9925086770ecc1f6817901e2130c0d981bf038213041ff8401076a2e3c4ba833b08c2049437889e88677130c2608909000a084e28a881282f3130c26284c115960ecc5da41398b464a0a01bcda71012375201ac0370782001409c838f006e26140ea821302f20f4419d8c831b5e2b4c01a815a86770f4c01b4179842600dc09c81d5000a14741c7898507a20d9c0028c6f1b52354c66b803502f20cec3d487b10ee21bbc1a38cd51b1633d429686fb0a7d084e01b80050a3a04e41c7898503aa130c2608deb04260f441b38c6f1b5232ac66b817728b21c7439287710f1e1bb43d7834706fa33542588d8b1b4633d431c852d0df649621b3c005098e130c2608c7b10121e046268cbb0f5a05dc25886390c6e32d2109c00504264c2c27e80170b35084e0028dd50c2214bc31b403782720e3c0ea8005042635e428a8cd3006e35aca5087810efa1eb436683471ace14b429f8c9f0c1a181c1b38d7f0726107c3f440379af200141d480370fc235fa01bc3b919a614b46b38347006e1de21dcc0050a2a0e3c29f86111ae90ea66a583c51afe0cec3d880378e4e00da1c9c0050986130431c8663096205ec6a5437d88565272109c21307ae35fa1b3c8091ad5084e0ea83c31ad6202464f41398fea13142608b8d06ce130409c821318ca28bc5c480fd165d0d9ea598139000a131c26184c106ce2e3c5c388e726a205941f6838110360f921b3c213268e001426384c309822e3c5c388e726a2059450e81a3039214541b0c3bd0b0a13c427783fd175211cc24483608273084c00284c709861314260851d02720d9c24b83c106fa2e3c5c38b8d11ce4d440b283bd0b0a068c1c08ca686fb125c9a3800507260e7c1be83ff15950df628e845b28ee18121b3c21307a204e40b981d518fa00d41e08da902b7528483f9262827307541e983c107a20d9c1be825b02ee377c6d494a10f0a1df439386cd02b6365c1c98cbb027203f4855425b898e130412d83ff14650df61b383d107820f4c2638c7d190631bca50877d0d9a056c635839304b604e42558c4d0a162c521b3cbd307a22ffc0bb825b073e2fea12dc4c1145d084e10984c11571) (ReplayFast.packedGroup 6 0x2ab45628a610752099418288c32375020e0d6840104a614a41f180371e7e3d7432381291eb60f440414055817a01542858e9d1ffe3e54149915080ab02f410b871d0e4a41ac83686ed00aa39cc73b8e9725ce43bc93287bf24e604dc099926e80ab02f402a808e85533dfc7158e831fd23cdc6da82a90ac235f201bc25504a600dc17f8573004209940b4942b056f2aac3e68a5e806f06b417f82550a5215cc010840104a6162ca058a17011600dc005897c835b09542b980210baa10040d6825327e20adc17682ff006f02f4132942b006e2aac167818085db36ac78242b7835a29e42b9942b14ed09965719177155906b612a80210b7a06b4132897d0baa033c0658401121e1ae415b916304a6020a15bc02110fa4d1c1e183d10d4e11b2132c68f0d3a503420f81cb88020bca0d6c255004217544be816911a2410443b8d051b562c22094c2550ae600840948aad133e2b8c8d58167859e29e2094c97d258a2aac4ce8181059e29da041c5730042020c55c899314822aea041c0cf0a5243141f183e527e2032c068858b24521a8c0b984972816095401080bd02521844236808328ae1ce4567899f15c62a2c7f293b482530c0c0d693791142289a041c0cf0a5243141f183e500424fc406580d10b1648a435184bb0aaa020ca0582550c2211b4a2b8129056e062c0b1826517b605a453587cd149904a69f886970d1e1a740108461039e04a458781671e0a2cac17689c514d5027e04f809903950eae53680b7816e264a0e5c1cb00510ea674e82a91cd50e360188e00847b1e5c2b242278532089a10ac23d14d9084e286944a841b258441841db9a4a440433941d9a19e084a0bac1750b4a08d20bac6530cc6196c0ba838d0ba2083429381db03b2002c010810b017a18e410a93cd1d623c2c7608e5f2832470a10ac0cf03b305d433181d9071a174432d8653041a149c0ed800b0429076e2d282e503b6007c4ca42158c72520c9e6810b1d623c2c7609419042908361c685d10016199432981750b4a196c397936304f2425449384e90026006c36e90670752185c9e68efb04190ea61c685d10cca194c33185a504f2004c83389270042076400f838505c50e3628a921a870b200c1f2437d87e650221bbcd250c010d9e270804686c31a748c643479e6e3f9c7f48e8303063f6a0ecc1d90632095c2d282e5164a08d629e91de83b316940af8dd304f5069e124823482bf1454005921a815b198432c864f0cc6146405682bf07b606a40af85a525b20cec5df910704ad057e00580ad02be198c33083db0352412c1a3836103b2069a1b0c663020e146432786590cc2168c23991150d3e523438641d98016193c32c80ad04a60afc2008674834f196433181a703b10d561f98384868f198c3278659015a0afc28c840303b20cec2d185a5034d07669968256834f41443278659015a0afc331851903b2487c33083db03524114825815f001618e40b9858928d221dc9a28251137e0f4c22c84b30da251720afc3db0c9e196405682bf034616243318661020e411482581a902be008478c84048347008441540ad8b3e14642ec800b8d82002c32780ad0cc6041c080c851057d02b600586630b9e041c3a8400b834617442e7835506760c6c1a386110cca194c18e82ff0d8218e4192853d105622f401081fb1a560ddc9df83e5130a20746f5800b08021504351812d0202069c44488b10dfe03ec54380ac86ab068c32986c103650d360078019163e4a120d3ca6b14ee069c89d43478346194c2e785d10d820d1c19d81b2868f068c18e926a867708fc06c874283471b040d184bb1409068e0d184f7020e173c2e886c106760d1c010834d0ca20afc3a1882a869b041c29a86e6868f0cec0d18d6f0d82041c2e8887713ee12ec354866f208a0d1c4c284031d950d1e1df824f0c010cee25d91c68347068c6b78107019e173c2e886c10c0e095c50487430c52154c2ae41a3820e174499884f109761b9a005c1d11ca219940d140038006002a12dc0030f850876001924e8427000c38a41d580061c4a0e9c0030db107060018708837f000c3e241b980061c6a0d9c2e301ad05fe0fc9125034505ee316931082f31b044fe415f820a074a0adc56d0a5a199a06ecfef1e720a3c7d0409b98ae23ec07a8f08806f253c010899c806b145419c8502800b2afc4aa80611345000e0028515000614b401a80370c220e7429f403581ba00d40af80dd006a026c00180dd0a5a001428a803502b61bec5fd8cb519fa00cc2a28d55043a109c21a86471b7231dc5b68d5a82b7000c1cd852d000a145429f40dd80060e741c680048007000c6528003006a056c0018d93000a184428a80dd0c0a363a06ec0031b2600d41ea8d67000a184428a864b0eca1e3c06e921b1a29056e1ec8d96827314542968a2281370f6c6ea403782b635d2001c00302b635d401a83c70136000c09c87750efe3754a518da680070014636803702b6000c6b8839117e900de001815b006e35c40bc8da302fe05ec657417f806a0f6c6e2417ba946424c97f4179878e00d20adc3d50069000e01a83d50006056c0bc8c6482b7056c001817b2939056e001803502f2056c21583d91af105e60018d75080e0dc401a850102f203740bdc7910d9a0eaa0bcc005098613142608d0f0e5e4b6461192431769056e01a83d518c9)) (q (ReplayFast.packedGroup 6 0x8041a7868f01b6151c010814b1a86053486690b901be09440908315055a166c3f4840506b20ff411c83c30bae16641ab82eb03950d6620283b707f90d5e18a827882eb16940ba85da860b14b418243478ade205c32c866307fe0f141a383570b0a0ff40e4834e86af0f6c33180ad0cc2173c2cf85a3267e151c08581dc868f0f147404311868e0c442a386c3102e094429b88cb1c2615b401a43478622144c88781c9038e151c6b786c3102e14f429b8e130b660d1c34e854b0ea220fc2d185a502160dfc2378043184a24849c78a7b28fa0b321a3ce7f0a9e00d2188d10f0392205c1eb8311002e1b82188c817022a056c19642978af215ec52b421388e6010a103d3cd0216006a02bc6c30632015a0d7c051003602a495840e18bae4f1408f40bf8e962362031c297052a047a021ce2b00c602fc021806307b202fc2828fcf00c635a41c88fd70a5a14fc79b8511253e1c943b6871d20da00c47f38d5504261b4421a8feb0b46006c37d911f1efe0f1c23a92651fb502fe1c78d6906220f6c031ce8300c60f4c1e28fdb00123dfc79b8fcf1ad2144493f838f1afa1c7405e906d082a49ca031cf3706223f3c884838f1d063db403180bf017a3cdc7f494590e42427c38e906d0a160134103802d1f9e1cc41a983911fae03847ed854300de049c0c18c7b21524d741d786c702a615e4830840d0faa1f4a070c3ed0809018e79b8e831fd2516439286ed0a1600b49738cff02623f6c1e08fcf0e6203840d780f91fae05cc031801a86230f441e083d5068d0c161ce938082931b94705403d807e39e201dc03d00764dd202dc3050622095c18883050c2618448b183d107420f5428b805b268e008c0fe817f114a1a4c1aa81ab051a0bc437582c500c22a0a02dc311060a18448b1805b018323441aa405b86220c1440b861122c60e841ea8327030a10142b98deb07820f44193859305fe0f9c1aa81ab0c2e3d1406081eb1786016c18140c18c2e2b9c8d48acc80b728644db80c11576016c30b8add111a2bac8d48acd0c3a13443da87b70f46433c079923102921eca1aaca4d14ee24fc6a48a7886230c1440b916307a20e841ea83110352094419081850b121012188c251060a18448b18329169e23441888d2513fd0c4628b83a1102e092c1d181850ab20dba182c61122c60f441ea825505520ca44688d82860724f44a78a0b12a10bc64cf891d131235244ce42ed87460d5a15fd13b135a1f344f642a9918206a2064c2a5044e0322143c44123a507360e6945880fb01f41784237857e0ba41b4422d8b4e196419c80d48433104c12b421790ca21a456641cba06e40e42838286830b18d41d141278a162722064cf3d07a23fbc1ea8e8907823f7c1e981831fe1006e064801b07a23b5200dc01b1dc20f5c064401b8036396c1ec80c8803737f41b181cb071e0e4476b8edd0a5a061400d90f70ede1c9ca2c8ea68193085c76b852d1dbe032476a81271d4e355407a822d1db9085e0648ed51d4e44241c88dfc8193032472d8ea71dbe0f4c770818307823b62093c217024e3b52064c3d51daa032410bc38f039503261ed80c90c4a3b72064c3d51daa3a9c01f8edf1dc2047c32082130ede1da4393909f190e3aec0648262841f008440b84e709e217d20e5d1091d4d006e2968ced08920d5400d41a785ca0a320cac1fd0e2d049e1cf8edc8193234414682e5266201ec45b84f9034e09ec84e864d0026049c0648194835b042c08f4033807200cc01f8dec835706ac1138d908357382c9a68df8830b0e74116401b8d12112400d86570c2611aa07fc2c31319036608b93ac80ab03fc0c2800b0ade036440b8d6f0a7a1b0442886150abe24e429a82ef0ae636ac02a40d9830a15b407f81cb030a157c07f8d6f042203642de8d2b097e33dc2ad4185897603fc0058d6f225604cc0c280d90b7a4f7c2ad857b0f95061607f84bb001605e2099c81702f103fe6b78bec816b1b04005884680ff1084a2b9094808f011c1b3810a801300242a887e9244201fc04b82570aa208dc36181330f4900262a883d3041e094412583d70432144c2b88217071e14f429b84cd0e0e0d6405a8e130cba23b407f895d16d20024a3c86f8816b154410c85130ae2083c10b84cd06b20e6c1ff853d078a0f5c12883d3012e052c2fa8b13016a4bc400f90eb06222da413a81ac816b086428982170736083c2a88b13016a17d40a590eb0ae213341ac853d07b60f141eb824b04a20f4c26c874f03560c4432e8b6910be061210cc3a5042f092c04b8551041e1fa40ad83c50ce610120d5c62d04960afc1eb8251026615441e98097041e144c1e2895d0afa203c1dd866b03560ffc192803516d206b642f9479167506ae12585130c5a083c2a882bf101e0d5a099c62d012e154410782e50266095c12582bf07ae19b428c81aa82670b943168133026f0f5c336413385ca0d3c0e38551041e146469a82512442007ca0b41299c0a4464725408f948e1012041d3fb1085015625f91570ab500de0d685290d2e1a3c01b840104a60f8ca058a1700aa19bc005849702510156294840104a6162c2a083e3035a033c48782550ae6008405e82a900aa268c5758a4115cd0156294840104a6162c2a090c507c6243c12a8037035a033c2b9808300aa38dc70d8e53043237d202ac0bd20ba015439e87dd20c2) (ReplayFast.packedGroup 6 0x2b8c0928aeb029b017429e8aba824b35bc08dc08902ce267a044cacf01e62b5c044861700b207e4571811b155a09942bf82ff0f721e7c0928aeb224212e456e81bd28c62a2a092c22502372b3c044861715c6046c18b831d14f22a6c1848aea823703cc56b8acf0112185c571802112a2036c57485e107ba1ee43da879f0f46046c25b8add024a12ec5754125881212943a0411b81b62ba45718059159e03cc56b819503122a6c0b287f715b902260448aeb004225440f38acf15c6129c26887b7219e046c1008a7927ca416454d411b82e6077c1324089804225440f3813101e62b5c448888d15c6483c3dc87bb0f821e7c379876123162ab40a68ae9024a06ec08e81190236030c0628a8b0112021c85c930d00cd053690787c10ec2462c55687bb0de61edc3e890cf0f721e6c3cf86b101e62b5c56784ab004225440f3948301b62a2c17f8a79232203f42e0885721ce09048f5843f0c3606dc04488d707220312092c0f315ae2b3c571840b15ba17842dc844510ba101c0b78a9a81e72b8c567821f0c2e129c0798aad2356049457482d114f10496103899f29062a2c1618a7881e7081c4cf8125040203cc5748467029903ce0798207133e29e4253802112a207d463c87b7219e4f940be8a9a81e72bac07984a5159d03ce5678aeb043e185c103899f004225442208a790d6207d426b87b70fa2433c3dc879b0626215c07e85c1191603cc26d89b50c32186c3cc84170a1208f210fc207133e01640929116840f2b8c1228ae9043e2ab40f882071ade2bac1468acf0f3a48cc54585df272d0a361228ae905a629e2122c24504aa059e556816721762b8a122c53d157625440308ae3040e091485d8855155a35bc57542458a7a2b8c55d820702620154575805d14f108965568265061e29e2103ca79040e0b14a2b8a8a840f04c410341df955a0c3453c41c58692095a0d2c28d06060a6c1ab418b859a29ea0c4c05903f206920adc7e72326091206cc90d0cfa0362082c751074501de01081c5039e01dc89241038bae0002059c05904c102c611282c081330c3c8bb408f87da0f9202cc0590a7a023c82480991ade02c204cc059011e412429e8099016322bc021409980b214f4047810320920084128809918c209d42eb8043019a519c1aa40998bae07e41a68105163e008403d8099033a218c1aa409983f22efc1ba8718811f0e9402cc059020607e4010881701320674202839303be17e404780df04ad026602c8105020607e401088170132373421281e08133026402c810528ea040c0fc8021102e02c41f2840501660edc3ca40b18042205c28986e90fd24bb42a787570299026602c8105020607e401081a30162138419a834d055a026418d810983b6101204cc1a3055a0414010808f01320a4202cc10503f2008440b81cf03a2062c0c488110212053402c86250ba6056c338410982c204140fc8021102e0d94084879286cb07440e78021102e0414408816502c606240c59475020607e40a68bc700b2189413a8365071104260108163031218945e3810917b609441aa4389a08211e43aa8de4861b0c3430b436f96d2269c21843698e9611da045c08b23c50a8e03182a286cf00fc1c64291a0960a42003c56d000d0d961cc838882df05bc24a43598e962e620ccc56f033109f6245827c834f069c4684357850a0a74752435185720782181c11f00020a0c146419f909e1d2c0cf8e6e8567254c1638940853311cc100940e83671a540d98a06852b002c0994099813207e458f424986e24ccc4ef4247a1c645920f9c1f30f99090e9c68cb9137a0b444f94225a26217c497241e983d22d3459382c7170907a645683ca83970d148bd8bc0835b08140f0419f850a39920cbc5ed0a720bba019c03314fe383c0168e6882031b040804155821a3382029c0531555022e085800b0115043629a865e81bb008408581fb021902fe05f80dc827f07a430a40c78bda1fea02fc39d033d017635881f1031e017409f825504a20c0a02ec18f0d6204c4162805d04aa1bac8e487bb0de6082412880a5149d01760c78255031e017430b82d3018e254c362802312860c244a4405d8d622a343db90cf0f6a43540c782d3018e094416281f1062603dc1a8939109520acc26a82b501e6017c02e81b702aa065c4a98815103224f44a689430d8a17b436a90a70e5a1cdc2b98247048a089426f90fa832f09540c740c7831e1ac403091c9018e0acc3da87bb010a185c3a686f3041206dc0dd80a511ee03c4141829510b248fc1288a50831f1ac431c8131031e01848f691c9018e04fc97782b30f7602145f682cf1546185c3798a81041217b40dd80a511ee294c078858905823b240cb92d11a55063e35881f1031e0b141678a81128a094c52981ad08022a8a0d6c78b16ed063e0c78da503e24e9c3da8787290e090c30b86b10c720e3c0d68aa909362d1c42d93b5154e2a042008d2f19a106b60b284b7106e492c0788321248a19e42c981bb23422a8a0c7caad27862b3a09fc13f2391061e9e681ac819b2fe49b84029820e449c03d8187031e0334014836504920b5a028c051243a0a641418f2481bf08040a68021080a041c06f86ad076e0d6206fc3570396037a1acc12503ae00842028201069e1a3c1fe81cf0bf10d5e08390b71b9a037a11cc0111479072e0828e8e81bf)))) (q (q (q (ReplayFast.packedGroup 6 0x43649c810d0af20a54a1585910d7a2e02086c10d16de2dc4a3e8968821b45dc5cf82d5053903e629782da813b027403585d6813b1b0c00b806b027201d404e80f9221e071c22f869d036503e603586c304a2145429783ff0d2102762d9802b00d60954128808905e2027407c8ae5203a2b5207cc57b1481027649e8a5f28fa298a035c06b0111022e3e68aa480d701ac0ba808b102e043404e85350a7a005c30380750a2a101416e82c90b0a0ddc1f785a30b4a090409488ab024e03e41af8f08825301d41e8828106a9049e03a828d11c220ec09a83d51216049c10b9028811705d440b810d0ae6027429a853d002e181c0158515130a042c09988770116176c41f81291af645849849351070904a601580750086290425f406b82ea205c2e588210b4a168c504826b00ea14d43068607027e092c04e853d002e00ac12b8d0504820044035887728ea20ec4858c43050204a40e68a6c82eb01d412a8607005614541718175057a0a5c0ec804285c7041c14bc53d03b700dc086409d8a6a181c015851503b60b8c12a825301120274132825512fa20bc1648297285509965ac89910f12262204ec02b03b60b8c12a82530112264400581f7013a282c4d8409d83ee0274962857b131102760fb81fb092e100404e826505fe440c4c742e38a7a101416e802b05e10b7629a86070c1a01d46928589027d0b263f182ee84cb1acc1a2875d0fb21f3483085791355076e015899c806b4fe407c80fb143d00ae28a802b006a14b403a853f029601640ed83e1100a0ab20edc0750a2a00d4015852d0a7e052c6a18021102e168c8e98821219a172c10c403580ea052c015802103b600d41329410806b00ac0ed8021102e145411a85f50e5e00d211ac59b0c520b8a01ac1db00ea43ac0158021102e282429780df0069076e03a90eb00b200ac16d9483059208d40ed42c985b6520c39785350c0e183403a8d4321d6016401088170a2a080406f82d7064e18c46b286de846b1a5c397898500ea0ca417c8bdb110e29b45508a9306022a0a0edc2db0c1a0ce46674035a22610140ed860080570e8429e85d700560944361823507fe155a015c035059214f41618059071e01d428a82dd2436444c015802e860701645428e5885bb01d4875403580ea43ac01082c300b20b2432d8653064a0b7440b8257063e092c119803485bb14f428a921b05860b3602c84f4859314f42eb42c380ea052a14ec9dd13de0a562bc9464852315e48649186807700ec755428d80860e94312804284cb205c504810d0b021012072c97916d2039404d42459a920222120c949159a02241288d4914b108f650b861519c2040489540b58a7a02d20f7c1f5151a23e447b418180b2445a055c75300422a9405589e30c421f743de857f13c102ae3a98aa503de02ac5c5857b03020b3c59640ab954a02ac5cb8baf03de1d4c01086bf21761e2c4809457174902ae55281ef0ea60084310857b0fba1f4c0c0942b0f1a435416782c9166602ac1f483eb22d646ec69c837119b61cb43c1926508ea158c6688ba2839b01840e6422580b2417a10fc02b0c5a2d3a103c09b0ea5038631c80e083d30c4c39141af925a3654521417b8a2e0e5c37e41098356089c3e4829d1d5a0e44755401d835e002c3608817097605ec3138cb1003a042441541b780b220d2099c00b0266067450741af89760a5205ac6c108ce0b741f080b510e6168c2e8810d0b0a4d04402814a827743ac09d4187819a061a06bc5af036d02b602c814a802f1454056801705b6181c30685b4802f1b843318107002d02b61e9853d080643a4946831104ae02b440b838f0a2a06bc06b85730ea2152c12585a51a2e43c4085802b026207a47988e230e3e247c7e041e99bae255c68f81e881af14f4946865901ad06be29e928d0cb2035c29e840321d24a341888257015a205c28a85730ea2152c12585890b46169468b90f1005606bc028820710be255c0f48b3d257e30a2103cfc51f8210bc59d41e18042100c67541c38586070a0eac5e70b61031606286f303a9077e2bc86bb241107664368867059220ba0dbc44929521a220d6ca6b14f6463c53b4189a71e010a092ca310085007600c80210caa007402a812500bf11b402140198d821954221801d00be0c6c00c8125816a0e0ca2a83a280330e2c00c92f1070e20aa02fc6c10caa110c02f8817024a1dea02fc6c110e6017a092c37d0745017e40b8851102e1b0432a8443003a18542c1938108da144c1fd8449193626ec0f0945728050076697801d029a1b04092839500be182c289830502da14b46f083e1083e1b3c28194010e0e08fc2d8928507ae106c591886f06320c6c1738753035905362968480824b1b04423816c822f26fc02141118a561202079c02104aa26fa06cc0e3244a01640874091a1a23b32044cacf15c6024435b8089133e07c40798ad7022229e2048c0f315ae02244cf8ae3022e2ba408d86c5024a185c0a68aeb03122a6c18c8091092e12d45678add02b219dc81a87b90f6a1e7c3d180d8812318b430b8089133e03cc56b866d0b9e2b3c048810b1072107499c8adc831329e457481250c2e055c197811b01e62b5c044899f15c607c408b830704aa09444a88a61159e029425381d921cd059e0f8916721a20d6a0a6cae915c629e4044814d133d049653c8089133e) (ReplayFast.packedGroup 6 0x482a054c46f0085014602880a900360a7c1448f228003000c00083a51e55000600086e91e55000600b80010c72205c1e98f270a1a0f5c79684330ada0f6c732803904be1d943b7876b0e521bbc3e380ab0bf63cac1d284cb029a3c947948f1525f6426c78f823f1c8502ae28985c30b8e165482081270a05008601082610156011401080b3066d02ae01084691a85008648c814b08ce00840a381210559008603a83d100420f0420280ab10fe0ff434b8467102e145c5b1912509260dca055c1290296466c010881708ce11a420283c1015646bc28e85a5001e161434140ab87a20f4c8cd85c900b619c4488947e813b032400d409783f213242fc40378bc606fa013c003082a31ea012cccd044e33b200ac56b031a12f2005c45908b9000e0018027001645dc00a802505fe005c338400b802a008400580550006009c12a8025092e44ec17f821f061a262c65c801711b5002e01390bb00071004201801504aa000c01080970d820274236800b006e515c25f80af03f612ec06580ab04fa2d4a057c10b006a006a005c403004202742368255012e0054005810b006a006ca2b84be806b00d43b1409d802a008412a80970d82010c25f85ed09f6076c30a4097977a084a046c4710085009e12a8aab04aa00844c8808903e209541298a0b14a5005601382550042025c046898b13460c3c00a408d8042009c04b808d01120b3c2008a6f0af2290204bc255004229ac55589911562100c0c783aa811b29dc167899c804f027424b840304aa009c5a780970042022430b8a01011a453435e82af13390236555808d156102762018255004e2d3c04b8021013a185c5008aab156212a4046409d8006009406783e5074e0954010802712fa2d3c19f875f0f1a10048bb8ac3237e094c52f4027812e09540108027106e085ca2480bd16d5009e06580cf004a000c078802707ca02740c94027880602bc12a8b41074e03c40448401012e09540108b6b1b6a009c02e86af03760a4456140bd81f6006a057c0d10196033c12a82ff17b6456423d80f1013b044c12a8021004d026e5a7816317b5025e12a8b2a811b063ca16408b84621b7a017c5130a6a182c3674025805e09542018021006e144c04683d7080215b41798535020e16f4012858f05fe0784045408d87ae005c201803701a2032c0178255012e000c010808d021625f417b808b0c2609f443784010155022e00b8003040e026c0458088811b0f1406880cb011a462404e80e91926108a04ec403006e0f1404e80af005e02341d1801704aa0dbc055409d819e00bc12a8021055210049428860811b144c3a4402f84aa094c0178403004211cc021855f048628c45de89a5011a33dc0f881f713b627641eb8880811b00bc201802108e6010c001805507ae042c04d402f8806518200ac0211b61000e001804501960372001c255002a000c1e883d507a6100c010802f034a234410881cb02f211ca017c0750005005600a82ff04aa094c0448401004205a415b917717ee50aa00ac0030806189412a83d507a206a41e986711b05000e021801507a20f541e083d3005e09541298017011a3384a3f809d002a1004010811b097e000c6db409da05a40e474f81831ebd00be04e84030b9a00dc1e983d10bda4f7c28b802f04aa0f540e581dc813b09540108bec811b00844df402f8a6a05e411a84a0802b095404683d507a610042018021017a03cc0b68017002a04d434c851f2076408c7298f5d282a3dcc287905d05362b8436b8c5504b100560798253002e02341e883d507a6100c01094750b9a11b400a88e1013a33841548403004211b42e6801707a20f045ac802f091a22540d2898a805f00844be801701a2032c7a2802f057e2a92079c517080600dc04683d107aa0084129945701e6156c25f85350bd6163435d87dd0f7a2a34a3a85cd002a0bbc1548264811b0f441ea83c107a6100c28b828d1c5e3f74743802d297e3a1c05e806f1fda3fc400d8177011a1bb439287a71e75072e154832880a71af45bf8aae804f02245b5802700a505d618b82f4827f01840f7413984aa090209ac5170a7d04ce11292ca8253011411241278a5614a42c1941e821b324c13c40038d7618ec3208643099e45dc3da87bd15462a0452990d500060ac469c40f9897a0f0c6284049809206d455594070eb60122060c4a50b824ee40f2409d8d8208f2032c2510406005c03280c080d732cc120406581b635ec0854031876a0ff2017c373086100ae79582851ebd005e07c83a1002e0e3c015806b0272145403a8043005e04a4a0a80311e8e3d3c7ae850900ca20ec1d640659e3a486c795834304fe1cac1bd82871ea900c607c838f00ea005c1d0804300d604e4015802f025200c4a0a81270e4a1b8c03280bd013a043412b41299c824424708410d80ea01ac09c80f9002e0e8411f810d1c82394c70a8e111c8e00fc2858af4821b01d4021802b01f20e3c1d0802f021a3c742518f6e821b1454035813900ea505411f8043005603e41c78017074200bc90d810d0e5a1ca43b6871d024e3d1c3ed8f5c824f0a4c0188263286a404a086c22121360aac7d740f980d65182015c06b01f201ac0869457013a00ac03a8116821b0ffc015806b013a0a3420182ff0b66090c49c810d0fae1f743ef87eb0f7a1d849d381cb16f62e042f08b7f0bf9)) (q (ReplayFast.packedGroup 6 0x408b40199796030a000c09507fe002423683d70032198c04a802f0172085c43581d70392002432a8001028e11ac93d8105290648140ea402f812a00bc2c483d70032198c10b886b1ade002400080570022004c0b883d307b6011a02bc3db078a0254017858907ae0064331821710d6071402b856f0ada000413f86c906e60a4a017c0090032195432e856f05d9006604a802f00320022017c2dd0ade0f5c06a8b23022a14b4299829c803302342354001811a0b6c1eb81890996049c37a801d0ada005c1288319005e00641d98d1b07a611b409c8bc700fe101c0c78191031602fc000895b086635b20c8c191011100063a587c9050a00020c8c55f0b1a1f7438787d70f3e064430b8a6704ce2a220c8c8530c2e29cc1338ad4831f157c044858d031e1f5c3cf88531569063e5a8818f1a922bea0c5cb19162e2bc46a48212824f0f5c2898189024e090c265829519263abc9d441898a26005c1eb8ef70312019429a825504862c8c976854f23de08620c4c5130b3615c414f82da822f023408b412585ae1774088909d06a1045e374800882230d2c11b410d88423332080c1450692064410240ef97da518c4574095811a032a01ac55f006a094c46e86a0811b0e94004c017001200ac04683ff0abe29dc04481fb104629ba046c513002e002404a8481266a053408882bd01960a740e081d71a86523404681890056062c1128d490c8902561e9801705b61b14423809507ae039409c4095802e338450b8101192500ae0218369005501ae87582cc80130254035827909d613e427994170012285c12a4009801202540358279282e09d464983d710d6045a004c09500d609e427c84f30012120414a87e88013052c29e90eb00b2350c0048095212a01aca0b827919260f5c13a886b042e13ac279855f0a9a093c17f857320be0db45b4885f01120d0455240c787ae21aa035c3db00d614f4071814b01de025408b8e130692172412883ff056102ae45482271d61025604a80ab217209440868125041e004c00f826f018e1fec2eb868d1c260d241ff821a841f144c08680ab024a09ec10780a721724c8c9768c61030d083e976941f039e0ae42a6834b0b6904962b7856d0576071c0738e98821b02540558251192609cc13886c301d70ffc2cb40ab812a085c00b80ab029643ac8c681230302083c28980b10be20434479854c8157515c10b853d1c2604340578c9305aa02ac075851b06da4f8443c40eb81d6067464e8124821b0c7c19482710c5a15bc2b682590cba161c0e540ef8a32486a075c0e5024902561ed806b802e025429a8a170a260a5412a92ed00d6029c29181d7043101ae04a8535052a324c08690950bba004c16d947500d50256004809501d64124077945717da0232077c0951ade324c0778c6125c903be6b78c9303fa0f5c50140eb812a03ac6b782ee81d7025410b851309964cd41278b090445025618a84cb05c6037c17783d701d63bcc00980ef1e0e0252171c4cb042e0b8c177d41f09010b8e2b783d701d60cec3658ec885bb072405c910f042d0b6e065800906ed0b5644d825125a103562e7864f01aa0aa20e0c58901720a72018c1cb046200c201ec333014a070201dc03d06ce00ea014c3810ce5000e00180288243000c4b940f9824203e2035c00300d502ee00180ba835f000c0d742c9800625aa05ac12101690afe0908626803b000c00e4105824204120e2c0030389006600180188203048408042b380060aca0cbc121032d08e6090823882ab04840aa42b7824218d2158c003276d0abe00182f08557000c1aa41858242061210cc003043108b6090822c8553000c1a3429f80060c4204fc121013d00160018004853b000c196429780060d7206ac12101a905e609081788437000c10d40078242001a0ccc12103310a56090877a8527048464d4289800624e2143c00309d90a06001896484ff048458d427d8242345a132c1211025098e0018dd284c304846104259824226ca12bc1210b890956090847c8143000c050425380062312125c1211041090e090863284830484407423d800624da11ac003125d08c60908584844b000c490422182420bba10fc00320f1085e0018256840b000c102421380062562108c00312bd081e00189488407000c4aa41fb800624fa0fbc003129d07be001891c83c3000c4a241dd8006254a0edc003128107660018942839b000c49141cb8242140a0dfc003127906a60018930831f000c4b1417f8006251a0bbc003129905b6001894a82d3000c494415f8006246a0acc003124904d6001896c8253000c49541218006205a08dc317208e008a083cf33054a3f4a065c003080900fe01f83a51c6d00fe706803f019638ca01fce0d007e144400b8e3d023637c4711829b04c61c74392872120da1db484f825f1c720f5c0838e3a8237005c71e8e0d07b2388c22b8e38820f041c271836b0b6e15a2083c0030da638e41ec84051be20f9c1e18c7b1c69032e1ea83d307a20f046f88e3b019638e2079cff1051e3e8a074d0872365037623390cc81b3487c18d815f0ce10346304899716920b1459040cf80b24482065c1831c69032601c850900de524c9318cff21524d7430e81e702b2127a013c76f0f0a1fc41c780268053010401440518b56014205ec04501b102ce02c817e815f015402140ab9496) (ReplayFast.packedGroup 6 0x3c468888928173009c078809b0352057c05c87c10ec2401c0ac8309039a047e0ca83d910b102e60d484a511c501c62fd86b70b7e027c4c682c700e21fbc3de803903521294267403983ea52049d789f4804f16fc05c817300720a1c26987b90f6a1f043cd87eb0f0e1d8421e8073080e009c08f81a9200e056208fc5fb023e401c4e089d70bee04bc611908506e211cc999837f1399047e4fa8191139502ee08289da804f17ec05c803908de16fc2eb811f021605cc14384d30f721e6c21e84070d6e1e641b18b690336026c013403983de16fc0b981f509a61ee43f58073131a05cc2df81f509a61ee43cd843d080e1adc3cc85fb0172175c08f88770216026c0c5819b004e11cc23785f7025e308c0c9837f04a202ea013c363000240ec2928039078640b401386ef24c5064684285f7025e308c239837f0491062e81c809f08dd05ce05c84a51345041616886028173026c05c84990c2e03be6b78055217605644eb89d307ba4efc8c287b5074e1fb44e640b98bf616fc04d86b7099e1ee43cd843d080e1fac03980b900aa46ac0778d6f138103be02a85fb013e02a205cc407021625ec04f846f13023c2420484b51305027e8428a3b1845026e04484a70d6e07ac9ce8991020a22d2039c2c700e1015e19e8216807729c40b98a4d03f6015c53b803b05fe44a40c5403b82e629340c58a7700ae02240fd91650f821d8401d86170d760cf489484e500e629ec08a80b901362f6c4c5939f0bda0b040e3809f034203c429e813f14d9027e095803b013e185a039c5fb278201640fc80ee80af29dc24c84a50076185c53e8a7500e6015c8c2801d035a22bca2b825c82e708fc15540cf822a0c7430b403b807629dc253808903d602d687190da8077293405a825114d600ec53d8a7703d6022425390db0f821d840b980cf00d244a2067ca6b2316084205ac03b016a29ea01dc191019e05cc53385fb14ee0004155825114d6360c5f6918d22ee0bfc01d419194ee07ac04484a721b61f043b081fb09ca064453540cf819e064612882aa819f29dc53582cb045d02e608a8a9117b62a54067407381724efa036c017109501363f3804d00da00b4039418b84a229aa0c4c0170a45059607e914082c306940d38dbc81730f1c05c82170312062c0e8816102ca200c127418f80b2240a0c5c18b00b207e46ee418b80aa0e9402140b983fa0c7402b83c3017218a41e383ff28d9062625d8095220102be05680ae802b4e0c00a418392b60a3c7ce4171847e085a0adc0170c29055624e824682a701d40d2415183be15e41d3880d037103261868617155e0c1c1898a9d0c7e2bb2049c3f1056101be0a884e080d30bfc08a8b4e807f00fc712806907a638ba034ce0b007e389403483d51bdd01a601f8e2507a238b40c183c11c4d01060998034807f00fc0008e2e807f0d8c02080691bde01bc71685090abe382c0a98cef0866097c17092bd0ed23874150909f007e41d417291011c4d010670580411aa901be0ad80c902aa01bc1e18e271bde382c049945880df05540b88def21ee1d943b783c320da1c9c713806f292611d44b08e0b006a42aa0aac18902a905c62d9815281930d8c1468e7a81271c8484f87250dda1c748368def1c160324049415586c6382c00d8e2502aa3552020c171086a109c00d80431c52010406181b083131404021417187b238b20adcd551c150556712843902a501a60348153851a38c2034cdef1c2e3894705896700d104ee296813a82931bdc104407380e62124052815702a6056a09bc1cb04e209f209ac5e1088e06ec00c40d1871e034409b8135022a0bfc0a49177159905263608001002e212c30580b5024e045417f813d0ad615cca41917721be2d840e18bb8826f034409b838f022a0bfc093813519d6052424b856b0ae6055486f89ec82ab0e3c09a91a502290526000813d802e05e2068c0d1002e1b0430a800919c219a450b838f003a052c6a188050bd2032c1e183fc81a3005c36086150bce17b40048ce10cd2211c1c7801d0216212c20e805f01a20f44659413780c20e3c00e823d022a0bfc09380b5026a0b3ca29813c826b2aac5528127003a0a5c05a8001022a0bfc00b86c1094e03f426887b7219e4ca44258aa8824f007430b40b58a7a02d208bc0cb078219ca05ac01d0002045417f8a771696185c0f5811505fe005c3608319011229a40bc86bb02ae125c15a884b14ea29c49e6932b016a29ca08ac0170d82283c15f8136820b438c8b3403b8d3a00ea06cc9150269030607d80c0818f031c31f40d588ca4332061c0590e6902e600083ce812b000406c408d826206ba02bc001063a1b0c86140478c5e069201dc68d036500de34b8154806b35cc0a4402f8a6a065a014c331006d001e0f581e703ed00060008095022e00a436180070552000404a8117005215bc02382310b2a15cc6b783d307ae18e4004802f0bf6119c1e68139006a23f408f803b10663acc48940478002025408b80290d86001c046819905ba0a72003c38107e6001a017c001022e00a4046856d0ade099404a800908e6151c2c18315046100a61e28001022e15b42b78265012a18042c49457005208844578001022e025430083c50ce60e0c004856f005215b4132858904421144224845904ae0a5c1eb822d07a62d4c5bc82c901121a940da8b748003))) (q (q (ReplayFast.packedGroup 6 0xec01a8033049e4b444314035806a010c45482cf027e078201ac043059e0364708829b1ca900ce01989ed13ae02644fa403383de00cc4f889d5135a0c3c0f9403383de35244d880991351005629e801700760eac2918a83058a264a006c00d0046016440283a5007600540198467055900ce02c861701120534568801720de032457283f50d7601bc0b240158046030c1d28059100a00348b18143007617ec18a8017055a41bc227945700f23c141fa83f309c215ac00a40139a922ae2006c00d008a00ec0198013002e00d4047839101761d2c0c14013804601fc1d28013062a2f1c2ee4013801a011400983a50046030c0a2814300b20004a418279240a16b42d486130746032c03e83ef06ee0f948ca817d097900ce00680450026008c02c83a500760224019807f0c2e05fc55981e70082119ca418ab5157209e49028a830d76135c9d284f90b521ee4550879f01b606f41738111156e13841268b7307f24652020cab3007601045e38a82806744c40228ab3150600cc020cabd002e16fc16380268067016430b817f03ce2acc0448467156a2ae435d84d70f721edc3cf90cf037a214c1338ab7080e05bc549400d874a008c061814500b200ec078905b02660cdc08780a303a2034c8989163006601ec23380010112185c003804102fe21c443a8ab315062ad455c83310bca047435d84d7094e1fcc5ee87fd088e1ed40438ab7009e054400687790105010600b8041033e023c1c880cb07e202ec1f38d550e9601dc4ad832b1fa901ee01183a522c601640878145066e0744099905b100a030c098803b002e166c020819f2082023c8a9800109ea053c128807b0722024c1f2933f0d2a03e431c80bb0e9601dc4228f7a81771f2439982851e5101ee8848f1b075900c601880ca804f256c62c4023802e00ec0008023042e0e940138613007202ec8b08179064201ec0c240bba08201ec19140398a7214d4305803b067608840c28321122d009e044828917da0122011c03b004601940138065002e3a6c7824023a2c6008c8b08251074a040400b8001029e00ec04482af01960f9401c83ef07e20ed405d819f006a023c05f8473027a092c43281210b2a4d7c03081ed0eca2ae4438942b06a615d205dc34b0646049205cc08915ce080c6a48a648153190c58a40a195ca07d40ee409d844e027203cc00100f1020e1bc85210105027e8cb8990812b0c6408a408181fa0382033d25d01025312025c0670096013c223408b811608cc120408f9ada0d646bb407b8b12032a03cc08f019501de3a580f280e7011c43f86c8808f069401d40398766032a012cd6f004635ec039402380760c0c98484ff1af635bc01180e30bae4102011c3032605000e00183170632098c01d80230d8a00e49e98025056e01dc02382fd0312505c445404784d6011a03bc03b05ce015600b81a4804b00e4011853d1b56000c18b8263007600e49e9801702a60f5484a8025027100e601186c5000600ec18c831701ba520c100802100720c2c09c8077002e011c1318055221a0f644374055807628542d780248073098c11c82b70142087c23182fd02d6505c3b340238006008c18b82632169008e011814b10fe08041e480550076069457e8027874a0c52011c003062e0c64013400380f209440b180230d160bec980868d023635ec01c809500f604ac137803b1606000c4648160812b01e40b180230d160bec128930109f2046c2ee807904a2058c011868b05f64c046bd8039160601c203cc0951b924c3c03c82fb0d160d3c10084fe812b005c03840738bae01c6468803a80ab175c01cc017018d009e2eb8186803f265c01d800b8b7e17ec013800b003e00e421080a9050601540814039803e1adc038807303ea00e4a40916720a212644f54073801616fc0b4807320420562039c00b02d201c400f85fb08de009c07886b70b7e01cc91787ef0f421b6c0948d6f0bae12dc21840738bf60252038c01f0bf6002c01385bf0f721fac04f807102d24c9c0398234813f007c2fd800b08de009c2df89e7264e025602a85d7115101c600f85fb001611bc01380f1020a02544e885e1013e175c0388cb2812b007c00580270bf601ce23780f11ade175c51b807187a210c200fd3cd004d002e04d85bf0bf602e4005815f130e52043dc87b50fd61e1c039897b0bee04bc611908506e211cc999837f12fd002e05c85fb012a007c84c85fb004e03c403880b900aa42ec04f85df0bc6002c4e081cf038e0c746dd409f80aa1adc2df85ff0fde1ef40778499099d007e04f827704ea17bc009801f01ce1164130409580e212ec04a40b980e202e405d8095113e487a05dc0710172101c2df88071ade03d40b980bb08ea03ba0b9c10529021ee43f580732132270207ac05513ae46ac24c80ee81771adc0e6812902ba1264311847f0f46207a05cc071004e026c2df815f130e520408287b9139e1fac039897b092200042f9863f096a0832038c09b0c2e01c40c58961100e009c07880b9096e065205cc5fb0b7e009c2eb8071017200e43dc87eb00e626340b9818b12c21e6c20380f50876129405d808881eb03c4000836301ea12dc47a8509031a0e6481c418d81ea0e3c81382691cad062e2df80b900721ee43f58073213226320b9c12f0bee03c4239845f01960fb41fa8173031a12dc4b0828a82e7) (ReplayFast.packedGroup 6 0x14ec29e803f0eee048c15d80b100b2086200dc017009e006c18a8009001602b401d800b00861ddc01392cd2261006e00580091a8602b400b81710a72285c02f801b022a1b04037831e8037002c00b81e3009d002601d800d001600cc03a82a3001211940114009807600540068075008e00cc005887f224a007400d80cb00120ddc04b92cc803b0034005801d03c600e200ec02f001611a400e812701a201a4014402f801611a401d800d17aa2d0400b80628047007c444401b97fa2f52005c00b003614f401a401b801600d40058043007602dc01780408017005c0b8802300160e9400d400b808e14f40058613064601240654041813e4e7c07f401b808226fca2b8471046a4ddc5de82890002022402a8045002e00cc03094310096032c00d8067134226444cc83e707da0e448bb81350152014a004c109001100fe1c7803f00ae37640264039858601c2008c23f0021002e01c800a803308fc00c4003847e000a039c23f017101be045800a80db08fc157406b847e1a4a004c0090e65019e004937880bf093c00540598466002a02bc0091e6501560048e1080a700247a9404d80123c5a025c0091ebd01262c4800a808b00247ae40279a86052c10b806b049e0d842ee401f80120434023401b9e8e002601d8009001a005c00d40098012015200dc3690013005c01d8009017a0272008c1310022085a004c009002e013a00ac075009d004600f80de801f004c0bf40098036003c00b81330022009c00483490696094400a85dd240a05d418a810b0262006200ac01b001a038ca2b90b90216011418b80ea8013006c0998011004e003c0788009002a00ea013c2e50aee08ea004c0270a7614dca2b801b002e003c0068009042e0ddc044805300920ba413881370676104c2ae80a31a860e9c148916101ca2b02024c321015e0c7a022c01b001a00ec18a8043213a0a6c2fc8fd90429009e007801b001a0c5497282e5042e00d46a191b5231900563bb8076801f006c00680e3002e14f450b8015212a14c41a586c1001e0ca40ce8b691565003e00d80e3001a005c50b80150a620d2c90282e5212a14d429e800f06ee04b2007c01b001a005c099800f0a7a00ec1568d8111fd005629e80170a46515ca41802f002a017a00dc0170076089c00d82a5020e01146aa802701ae33b2020c28900920222016c1ed005900f635a857b26d100b619980a5018900ae128800a805307dc0f09149040d007e10b801980060064100817d00b6007c00b8072803f00ec0069205002e00aa00cc003001602240f786c30002267400c89a1019e01b40aa899a8033007c4ce40038016000c044899d1346010405a84a5132d000e29e80890052000c01680190c2d00b602c811e80332b9401d805b15120b1c03b80fd1599000e014800b007a0b64005838f000602940fa9481003221045ee8cf70f6a151487d802d21aa1cdc51586e3254d000e00180d50096081c0268317007600340408616809b081c0b681b700ce185c2058176809742e402182b3007500f66a482028053002c2bd80d5071e0ccc02b86bb00522a7c56c889915da227410185e1014a07d4a40801910822f743da8229005a06e402582df0232074a014c00b00ae1aec2bd80d5066600a454b81d9153a52040fa85e10f6a33dc0dc863d048d00a6005806f01aa01e430b805903024494014849715ee063a014c61f0d7615ec01e81f50142076c51a8028807b060408986bb0af646cc3da87c121aa087403e80a500322104416803d010a082c115804d02ba02cc25b888480fb0a040ee4079819a2172037c2010246518c0c080f10c2e0bac90781eb0121015e2bd80d500ae048c0c0861705d62b345738ae515322b542dc86af0ff1015e06a8a9915ce187c357857b06662b948ba8acd0b72096a005c21700ae002c18c8a6514be01e4037800b00ae037452d9483149e0c5c30b920f0f721e7c429840714b205bc03e406f9312002c02b803b062e0b6417f8a5f011a01fc52c838f02621ac401d84a501f607942e080c10fca042c00d87b90f6e47fc3cc82c50e8a433c30c806f0282185a037c7f122121d94153873f04d9015e52f805700de019410b407f80ba295203eca5b0816297202bc057042e01e404a8a6480f301e452f4057842e002e528800b00ae297c03f8a6480af26246b785470c2e00ec17f8a5f0112055c35d816514b1002e52f80890262002c000808314a21aec53280870279002e005805700f9021e24b803b02ce033a041ca5114be01fe01d830914b101f60378b0080af015c4d280798016298a02bc07d00ae2bfc03c8d6f142501e64d78079007501f6005821680f700ec07b82d300ed002e005806f14c9002e01d800b05a635bc30b807981ee01de021800d0035002e03b800b0346185a03bc0770a8e05f417f8a59272a294203bc09b14b101be0df8a63042e01bc03b807900b2047c5288a4f0e8e00ea03cc059079101de01d85bb00160b4c506400b80162962037c6170076022453181f509520c4c074867f211d016e1e4800d2171013e01d8863001a01c2020c1f503e207ba019c3a107a201042e68017008e01fc01940458156010a020c04102f6173408b8299042d010603a83d107a605e402d403597da010a019c01700e210c417f8acd027220f2017c53d002e285c670802f014e34ac29381d70d56)) (q (ReplayFast.packedGroup 4 0x24001802b000a002c2a38072800b0024007800b000a00ac04480431a92002401d8ae5058e016c544400f8012002c1a4800500560224001800d1a92002405280890af60ccc5728ae728ca35bc18c87d30c2e323c00381d30226051a005c009003e0016004802b014a000c04480050012002c01580030022008c2f585ed01123524007401180121b140ad400b801200ac05280030112002c002c11501b62b9c0028bdc801f00245738ab9133a2d746b7831900c2003a005c00906920034362802b000602246a48ae70632005c0058047290601aa001c0090076004c01480110c7200ac0018015008609140134015801200ec00681e90c2e07f408f802501da0142008c0090052004c01580150022006a00ac0130029006e00d8088805300240098064804f0b4c5724013801200ac00980890076352457285bb203a00f456a85e328ae2a2200fc0890056006e6a4801a802714f400f80130047005c004834b006e0c9406e83490276185429c85e71a8600c200fc0090692004c01080dd0272003400ec017003d004e00480890056004c004802b01121abc0528089029201b2005c00900760034015806d001601840d5401b81122ae44ce882715c9003e0fb8c8f0059002e00780888013000401d800b026205c40048033002e053c0a58d430036) (ReplayFast.packedGroup 3 0x2400181f7011200ac00081dd000e002401d8003001600060048089005615ec00181f7000214f40028203027a033c24b8bc2800b0024002800303ee00ec0bf805d03de008c06d4005801200ac00181f7011200140ee800d000f080c6b78617000e3e12006c0090076000c002800b83ba16ec015808903fe4074159945702d900160048089000607dc35d8001007600141018115027a033c04a82ff092e001c0ec916702ae1edc86790e70271001629e80090076003400181f702fe01740f7820101ba008400e813880070024005800500560064001824500122b94573807b1ade185a005c53d000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28233 : (runProg 6 (evenMask 217) (s28233,get4 s28233 0) p28233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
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
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7726 u44 44),(R u1 Z4 1)⟩,⟨(R u79 Z790 79),(R (R Z5078 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6016 u68 68),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6738 u68 68),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4292 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,(R (R Z5341 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2319,Z6162,Z2319,Z2319⟩,⟨(R u63 Z3239 63),(R Z6973 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z484,(R Z4672 u106 106),Z484,Z484⟩,⟨Z1501,Z5508,Z1501,Z1501⟩,⟨(R u113 Z2538 113),Z6336,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R Z7158 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z695,Z4915,Z695,Z695⟩,⟨Z1808,(R Z5748 u112 112),Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6564,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z7436,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4004,(R Z7787 u44 44),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5112 u90 90) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2133 u106 106),(R Z6056 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3136 63),(R Z6817 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4316 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1306,(R (R Z5363 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2355,(R Z6196 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z7032,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4738,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5535 u90 90) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2606 49),Z6442,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3491,(R Z7194 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z718,(R (R Z4950 u22 22) u86 86),Z718,Z718⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5834 u112 112),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,(R Z7574 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5183 u112 112),Z1141,Z1141⟩,⟨Z2189,Z6087,Z2189,Z2189⟩,⟨Z3194,(R (R Z6843 u44 44) u68 68),Z3194,Z3194⟩⟩,⟨⟨Z364,(R Z4420 u90 90),Z364,Z364⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7077 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4786 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1628 u24 24),(R Z5580 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R Z6487 u92 92),Z2700,Z2700⟩,⟨Z3555,(R Z7244 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z739 15),Z4980,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5869 u112 112) u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2984,Z6660,Z2984,Z2984⟩,⟨Z3764,(R Z7633 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4258 u22 22) u86 86) u90 90),Z159,Z159⟩,⟨Z1247,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1247,Z1247⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨Z3220,Z6899,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z437 65),(R Z4540 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z5411 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z6290 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z7116 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z646 79),Z4827,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5647 u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,Z6526,Z2764,Z2764⟩,⟨Z3619,(R Z7289 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5038 u106 106) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),(R Z5970 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3024 63),Z6698,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3847,(R (R Z7673 u44 44) u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R Z7743 u44 44),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5083 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,(R Z6027 u68 68),Z2084,Z2084⟩,⟨Z3100,(R (R Z6751 u68 68) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z258,(R (R (R Z4298 u22 22) u86 86) u112 112),Z258,Z258⟩,⟨Z1294,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1294,Z1294⟩,⟨Z2338,(R (R Z6170 u82 82) u83 83),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6981 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4694 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1507,(R (R Z5517 u90 90) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2547 49),Z6406,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7163 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R Z4937 u22 22) u86 86),Z703,Z703⟩,⟨Z1814,(R (R Z5770 u106 106) u112 112),Z1814,Z1814⟩,⟨(R u127 Z2852 127),Z6570,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3683,Z7462,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4028,(R Z7808 u44 44),(R u65 Z34 65)⟩,⟨Z1037,(R Z5134 u112 112),Z1037,Z1037⟩,⟨Z2142,Z6064,Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4348,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,(R (R Z5368 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2364,(R Z6202 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7042 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4745,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5540 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6452 u92 92),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3498,(R Z7218 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z722,Z4955,Z722,Z722⟩,⟨(R Z1892 u38 38),(R (R Z5844 u106 106) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),Z6615,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3742,Z7587,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨(R u88 Z1158 88),(R Z5189 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2217,Z6099,Z2217,Z2217⟩,⟨Z3200,(R (R Z6858 u44 44) u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z382 88),Z4448,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1400,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩,⟨⟨(R Z613 u68 68),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u88 Z1646 88),(R Z5601 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2719 49),Z6494,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z7253 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),Z4989,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1955 102),Z5915,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2989,Z6670,Z2989,Z2989⟩,⟨Z3810,(R Z7639 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4264 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1259,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1259,Z1259⟩,⟨Z2288,Z6134,Z2288,Z2288⟩,⟨Z3224,(R Z6907 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z447 65),(R Z4624 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z6304 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z657 79),Z4851,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,(R Z5704 u112 112),Z1736,Z1736⟩,⟨(R (R Z2778 u22 22) u38 38),Z6538,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3635,(R Z7331 u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z761 15),(R Z5047 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R Z5990 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3858,(R (R Z7680 u44 44) u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3954,(R Z7759 u44 44),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2105,(R Z6034 u82 82),Z2105,Z2105⟩,⟨(R u116 Z3111 116),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4303 u22 22) u86 86) u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1298,(R (R Z5352 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2344,(R Z6182 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7000,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4716 u112 112),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1516,(R Z5521 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6412,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩,⟨⟨Z709,(R (R Z4941 u22 22) u86 86),Z709,Z709⟩,⟨Z1822,(R Z5785 u112 112),Z1822,Z1822⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6580,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3699,Z7467,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4060 u22 22) u86 86),(R Z7835 u44 44),(R u1 Z38 1)⟩,⟨Z1063,(R Z5165 u106 106),Z1063,Z1063⟩,⟨Z2146,Z6071,Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4376 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,(R (R Z5372 u22 22) u86 86),Z1350,Z1350⟩,⟨(R Z2372 u38 38),(R Z6212 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3267 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z4750,Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5550 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6458 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7227 u82 82) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z4965,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,(R (R Z5848 u106 106) u112 112),Z1897,Z1897⟩,⟨Z2961,Z6624,Z2961,Z2961⟩,⟨Z3749,Z7604,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5315 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2224,(R Z6106 u83 83),Z2224,Z2224⟩,⟨Z3209,(R (R Z6874 u44 44) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4488 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1407,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6254 u83 83),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3322,Z7106,Z3322,Z3322⟩⟩,⟨⟨Z618,(R (R (R Z4796 u22 22) u86 86) u120 120),Z618,Z618⟩,⟨Z1659,(R Z5613 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6502,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R Z7264 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),Z5006,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5958 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3002,(R Z6675 u44 44),Z3002,Z3002⟩,⟨Z3823,(R Z7648 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4273 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1274,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z1274,Z1274⟩,⟨(R Z2293 u112 112),Z6146,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3228,(R Z6921 u83 83),Z3228,Z3228⟩⟩,⟨⟨Z459,(R Z4636 u112 112),Z459,Z459⟩,⟨Z1491,(R Z5419 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6314,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,Z7127,Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4879 u112 112),Z669,Z669⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R (R Z2801 u86 86) u120 120),Z6547,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3642,(R (R Z7365 u44 44) u83 83),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),(R Z5053 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),(R Z5999 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3057 127),(R Z6720 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3864,(R Z7687 u92 92),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3987 u22 22) u86 86),Z7765,(R u65 Z24 65)⟩,⟨(R Z889 u22 22),(R Z5104 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2121,Z6043,Z2121,Z2121⟩,⟨(R u63 Z3125 63),(R Z6785 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4309 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1302,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1302,Z1302⟩,⟨Z2349,(R Z6190 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R Z7022 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4732,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1530,(R (R Z5529 u90 90) u120 120),Z1530,Z1530⟩,⟨(R u113 Z2572 113),(R Z6430 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R (R Z7177 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z714,(R (R Z4946 u22 22) u86 86),Z714,Z714⟩,⟨(R u104 Z1849 104),(R Z5824 u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3708,(R Z7567 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R Z7845 u44 44),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R Z5174 u106 106) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2156,(R Z6082 u44 44),Z2156,Z2156⟩,⟨Z3177,(R Z6835 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),(R Z4400 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1383,(R (R (R Z5378 u22 22) u86 86) u112 112),Z1383,Z1383⟩,⟨Z2384,(R Z6218 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z7067 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4761 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R (R Z6476 u44 44) u92 92),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3536,(R (R Z7234 u82 82) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4972 u90 90) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),(R (R Z5863 u112 112) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2977,(R Z6655 u44 44),Z2977,Z2977⟩,⟨Z3760,(R Z7625 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4172,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1235,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2236,(R Z6122 u92 92),Z2236,Z2236⟩,⟨Z3214,(R Z6884 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z420 1),Z4524,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R (R Z5407 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6270 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7110 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z4814 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5635 u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6514 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7282 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),Z5010,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5963 u68 68) u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6686 u44 44),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3829,(R Z7659 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4282 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2303,(R Z6152 u44 44),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z6959 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z472,(R Z4656 u106 106),Z472,Z472⟩,⟨Z1496,(R Z5430 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6326,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7136,Z3412,Z3412⟩⟩,⟨⟨Z690,(R (R Z4905 u22 22) u86 86),Z690,Z690⟩,⟨Z1788,(R Z5736 u106 106),Z1788,Z1788⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7424 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2019,(R (R Z6010 u44 44) u68 68),Z2019,Z2019⟩,⟨Z3068,(R (R Z6731 u68 68) u82 82),Z3068,Z3068⟩,⟨Z3873,(R Z7700 u44 44),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7728,(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R (R Z5080 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6022 u68 68),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6742 u68 68),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z244,(R (R Z4294 u22 22) u86 86),Z244,Z244⟩,⟨Z1291,(R (R Z5342 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2326,Z6163,Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R (R Z6977 u44 44) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z486,Z4676,Z486,Z486⟩,⟨Z1503,(R Z5509 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6346,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩,⟨⟨Z696,Z4916,Z696,Z696⟩,⟨Z1809,(R Z5749 u112 112),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,Z7445,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4008,(R Z7789 u44 44),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5114 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2134 u106 106),Z6058,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4320,Z300,Z300⟩,⟨Z1307,(R (R Z5365 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2358,(R Z6198 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4739,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1549 u90 90),(R Z5536 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2607 49),Z6446,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,(R (R Z7215 u82 82) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z719,(R (R Z4951 u22 22) u86 86),Z719,Z719⟩,⟨(R u116 Z1858 116),(R (R Z5839 u106 106) u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2946 113),Z6607,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3733,(R Z7576 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R Z5184 u120 120),Z1142,Z1142⟩,⟨(R Z2210 u44 44),Z6088,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3195,(R Z6844 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4424,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z7081,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z595,(R (R Z4787 u22 22) u86 86),Z595,Z595⟩,⟨Z1629,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z6488 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R Z7247 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z741 15),(R Z4984 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2986,Z6666,Z2986,Z2986⟩,⟨Z3765,(R Z7635 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4259 u22 22) u86 86) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1248,(R (R Z5325 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2276,Z6130,Z2276,Z2276⟩,⟨Z3221,Z6900,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z440 65),(R Z4544 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z6292 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7117 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),Z4828,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z5650 u120 120),Z1712,Z1712⟩,⟨(R Z2775 u22 22),Z6530,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R Z7292 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R Z5039 u106 106) u120 120),Z758,Z758⟩,⟨(R u102 Z1970 102),(R Z5978 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3025 63),Z6699,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3848,(R Z7674 u92 92),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7754 u44 44),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2087,(R Z6028 u68 68),Z2087,Z2087⟩,⟨(R u116 Z3105 116),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1295,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1295,Z1295⟩,⟨Z2340,(R (R Z6172 u82 82) u83 83),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6987 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4696 u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1510,(R (R Z5518 u90 90) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6408,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z7165 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z704,(R (R (R Z4938 u22 22) u86 86) u90 90),Z704,Z704⟩,⟨Z1815,(R (R Z5771 u106 106) u120 120),Z1815,Z1815⟩,⟨(R Z2855 u120 120),Z6571,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3684,(R Z7463 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z4036 u112 112),(R Z7810 u44 44),Z35⟩,⟨Z1038,(R Z5141 u106 106),Z1038,Z1038⟩,⟨Z2143,Z6066,Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4356 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1343,Z1343⟩,⟨Z2367,(R Z6203 u82 82),Z2367,Z2367⟩,⟨Z3264,(R Z7043 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z555 79),Z4746,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5541 u90 90),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6454 u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3500,(R (R Z7222 u44 44) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z723,Z4958,Z723,Z723⟩,⟨(R Z1893 u38 38),(R Z5845 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3745,(R Z7592 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4126 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),(R Z5191 u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2218,(R Z6102 u82 82),Z2218,Z2218⟩,⟨Z3201,(R (R Z6869 u44 44) u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4452,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1401,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6242 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4793 u22 22) u86 86),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u88 Z1647 88),(R Z5604 u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2727 113),Z6495,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3585,(R Z7255 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z745 79),Z4990,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1956 102),(R Z5935 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2990,Z6671,Z2990,Z2990⟩,⟨Z3813,(R Z7642 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4266 u22 22) u86 86),Z194,Z194⟩,⟨Z1260,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1260,Z1260⟩,⟨(R (R Z2289 u106 106) u112 112),Z6135,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3225,(R (R Z6912 u44 44) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z449 65),Z4628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6306,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7123 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),(R Z4852 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z5713 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6539,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3637,(R (R Z7332 u83 83) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),(R Z5048 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R Z5991 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3050 127),(R Z6713 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3860,(R (R Z7681 u44 44) u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R Z7761 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z5100,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2107,(R Z6035 u82 82),Z2107,Z2107⟩,⟨(R u116 Z3114 116),(R (R Z6763 u68 68) u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4304 u22 22) u86 86) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1299,(R (R Z5353 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2345,(R Z6184 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7004 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R Z4720 u112 112),Z512,Z512⟩,⟨Z1519,(R Z5522 u90 90),Z1519,Z1519⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6414,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3460,Z7172,Z3460,Z3460⟩⟩,⟨⟨Z710,(R (R Z4942 u22 22) u86 86),Z710,Z710⟩,⟨(R u104 Z1845 104),(R Z5818 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6583 u44 44),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3701,(R Z7479 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4068 u90 90),(R Z7836 u44 44),(R u1 Z39 1)⟩,⟨Z1064,(R Z5168 u112 112),Z1064,Z1064⟩,⟨Z2153,Z6072,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R Z6829 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4379 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1355,Z1355⟩,⟨(R Z2373 u38 38),(R (R Z6214 u44 44) u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3268 63),(R Z7049 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,(R (R Z4752 u22 22) u86 86),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5559 u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2681 116),(R Z6462 u92 92),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3519,(R (R Z7228 u82 82) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z730 15),(R Z4966 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),(R (R Z5849 u106 106) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,Z6627,Z2965,Z2965⟩,⟨Z3756,Z7611,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5316 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3210,(R (R Z6876 u44 44) u68 68),Z3210,Z3210⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨Z1410,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1410,Z1410⟩,⟨(R Z2477 u44 44),(R Z6255 u83 83),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3324,(R Z7107 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4797 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6503,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3602,(R (R Z7267 u44 44) u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z749 79),Z5007,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5959 u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3012 u106 106),(R Z6682 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3826,(R Z7651 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4274 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1277,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1277,Z1277⟩,⟨(R (R Z2294 u106 106) u112 112),Z6148,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3229,(R (R Z6927 u44 44) u83 83),Z3229,Z3229⟩⟩,⟨⟨Z465,(R Z4640 u120 120),Z465,Z465⟩,⟨Z1493,(R Z5420 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6318,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7131,Z3395,Z3395⟩⟩,⟨⟨Z671,(R (R Z4885 u106 106) u112 112),Z671,Z671⟩,⟨Z1770,(R Z5733 u106 106),Z1770,Z1770⟩,⟨Z2806,Z6548,Z2806,Z2806⟩,⟨Z3644,(R (R Z7390 u44 44) u83 83),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),(R Z5054 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),(R Z6006 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),(R Z6721 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3866,Z7691,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u22 22) u86 86),Z7768,(R u65 Z25 65)⟩,⟨Z934,(R Z5105 u90 90),Z934,Z934⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨(R u63 Z3126 63),(R (R Z6788 u44 44) u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4310 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1303,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1303,Z1303⟩,⟨Z2351,(R Z6192 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z7027 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4733,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1536,(R Z5531 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6434,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R (R Z7179 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z715,(R (R Z4947 u22 22) u86 86),Z715,Z715⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5828 u112 112),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u49 Z2927 49),Z6594,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3710,(R Z7568 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R Z7848 u44 44),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R (R Z5175 u106 106) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2157 u44 44),(R Z6083 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3182,(R Z6837 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z349,(R Z4404 u90 90),Z349,Z349⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5379 u22 22) u86 86) u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u102 Z2394 102),(R Z6219 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3272 63),(R Z7070 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4764 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6478 u92 92),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3540,(R (R Z7236 u82 82) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4975 u90 90) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5864 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2978,(R Z6656 u44 44),Z2978,Z2978⟩,⟨Z3761,(R Z7626 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z148,(R Z4176 u112 112),Z148,Z148⟩,⟨Z1236,(R (R Z5321 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2237,(R Z6124 u92 92),Z2237,Z2237⟩,⟨Z3216,(R Z6889 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z423 1),(R Z4528 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1452,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z6274 u44 44) u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7112 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z630 15),(R Z4815 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6515 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R (R Z7283 u44 44) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z753 79),Z5011,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5964 u68 68) u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6687 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3830,(R (R Z7662 u44 44) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4284 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5338 u22 22) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2304,Z6154,Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z6960,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z475,(R (R Z4660 u106 106) u112 112),Z475,Z475⟩,⟨Z1497,Z5433,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z6330 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7140 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z691,Z4908,Z691,Z691⟩,⟨Z1789,(R Z5739 u112 112),Z1789,Z1789⟩,⟨(R u63 Z2815 63),Z6556,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7425 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5075 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2022,(R (R Z6011 u44 44) u68 68),Z2022,Z2022⟩,⟨Z3071,(R Z6735 u68 68),Z3071,Z3071⟩,⟨Z3874,Z7719,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,Z7729,(R u1 Z8 1)⟩,⟨(R Z810 u112 112),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R Z6023 u68 68),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6743 u44 44) u68 68),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z247,(R (R Z4295 u22 22) u86 86),Z247,Z247⟩,⟨Z1292,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1292,Z1292⟩,⟨Z2327,Z6166,Z2327,Z2327⟩,⟨(R u63 Z3242 63),(R Z6978 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z496,(R Z4680 u112 112),Z496,Z496⟩,⟨Z1504,(R Z5510 u90 90),Z1504,Z1504⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨Z3436,Z7161,Z3436,Z3436⟩⟩,⟨⟨Z697,(R Z4917 u112 112),Z697,Z697⟩,⟨Z1812,(R Z5750 u120 120),Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z6567,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R Z7448 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4020,(R Z7790 u44 44),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z5120 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨Z3149,(R (R Z6819 u68 68) u92 92),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z308 15),Z4340,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1308,Z1308⟩,⟨Z2360,(R Z6199 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3261 127),(R Z7040 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4740,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1550 u86 86),(R (R Z5538 u90 90) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2609 49),Z6448,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7216 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z720,(R Z4952 u90 90),Z720,Z720⟩,⟨(R u116 (R u104 Z1861 104) 116),(R (R Z5840 u106 106) u120 120),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u113 Z2947 113),(R Z6610 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3735,(R Z7577 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4106 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),Z5186,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),Z6095,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,(R Z6847 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4440,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1397,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7095 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z604,(R (R Z4788 u22 22) u86 86),Z604,Z604⟩,⟨(R Z1630 u24 24),(R (R Z5583 u90 90) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6490 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z7251 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R Z4987 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5871 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2987,Z6667,Z2987,Z2987⟩,⟨Z3769,(R Z7637 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4260 u22 22) u86 86) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1256,(R (R Z5326 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2277,Z6131,Z2277,Z2277⟩,⟨Z3222,(R Z6904 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z441 65),Z4548,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6298,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7118,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),Z4832,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1733 u38 38),(R Z5659 u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6532,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3632,(R Z7299 u83 83),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),(R Z5040 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1975 102),(R (R Z5982 u68 68) u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3037 63),Z6700,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3849,(R Z7677 u92 92),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3930,Z7755,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2090,Z6030,Z2090,Z2090⟩,⟨(R u116 Z3108 116),(R (R Z6753 u68 68) u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4301 u22 22) u86 86) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1296,(R (R Z5350 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2342,(R Z6174 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z6990,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4700 u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1512,(R Z5519 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6410,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R Z7166 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z707,(R (R Z4939 u22 22) u86 86),Z707,Z707⟩,⟨Z1817,(R Z5775 u112 112),Z1817,Z1817⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6578,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3686,Z7464,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R Z7811 u44 44),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R Z5144 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2144,Z6067,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4360 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1345,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1345,Z1345⟩,⟨(R Z2369 u38 38),(R Z6210 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7044 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5544 u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6455 u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3505,(R Z7223 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),(R Z4962 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),(R Z5846 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),Z6622,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3746,Z7596,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4128 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2219,(R Z6103 u82 82),Z2219,Z2219⟩,⟨Z3203,(R Z6870 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z393 88),(R Z4456 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1404,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6246 u83 83) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4794 u22 22) u86 86),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u88 Z1652 88),(R Z5605 u120 120),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2731 113),Z6496,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R Z7256 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z746 79),Z5004,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1959 102),(R Z5954 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2991,Z6672,Z2991,Z2991⟩,⟨Z3816,(R Z7646 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4270 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1261,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1261,Z1261⟩,⟨(R (R Z2290 u106 106) u112 112),Z6138,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3226,(R Z6913 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z450 65),Z4632,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R (R Z5417 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7124,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),(R Z4855 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1751 102),Z5715,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2787 102),Z6540,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3639,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5051 u112 112) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z5992 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3051 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3861,(R Z7683 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3985 u22 22) u86 86),(R Z7762 u44 44),(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5102 u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2108,(R Z6036 u82 82),Z2108,Z2108⟩,⟨(R Z3120 u92 92),(R (R (R Z6774 u44 44) u68 68) u83 83),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4306 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1300,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1300,Z1300⟩,⟨Z2347,(R (R Z6186 u82 82) u92 92),Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4724 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1525 u22 22),(R (R Z5525 u90 90) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6415,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3462,(R (R Z7175 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z711,(R (R Z4944 u22 22) u86 86),Z711,Z711⟩,⟨Z1846,(R (R Z5819 u106 106) u112 112),Z1846,Z1846⟩,⟨Z2912,(R Z6584 u44 44),Z2912,Z2912⟩,⟨Z3703,(R Z7481 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,Z7839,(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R Z5172 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z6831 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4380 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5376 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R (R Z6215 u44 44) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),(R Z7052 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z579,(R Z4754 u90 90),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5562 u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6472 u92 92),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3521,(R (R Z7229 u82 82) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z731 15),(R Z4967 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),(R Z5853 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2968,Z6628,Z2968,Z2968⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4164 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5317 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z3212,(R (R Z6877 u44 44) u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1413,Z1413⟩,⟨(R Z2478 u40 40),(R Z6258 u83 83),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,(R Z7108 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4798 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5628 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6510,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R (R Z7278 u44 44) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),(R Z5008 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5960 u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3013 u90 90),(R Z6683 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3827,(R Z7652 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4275 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z6150 u44 44),Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z6938,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z466,Z4648,Z466,Z466⟩,⟨Z1494,(R (R Z5424 u90 90) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6319,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7132 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z688,(R Z4894 u112 112),Z688,Z688⟩,⟨Z1782,(R (R Z5734 u106 106) u112 112),Z1782,Z1782⟩,⟨(R u63 Z2808 63),(R Z6551 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3645,Z7415,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z767 15),(R Z5055 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R Z6007 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),(R (R Z6726 u44 44) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3868,(R Z7692 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R Z7771 u44 44),(R u65 Z26 65)⟩,⟨Z935,(R Z5110 u90 90),Z935,Z935⟩,⟨(R Z2130 u106 106),(R Z6054 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4311 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1304,(R (R Z5361 u22 22) u86 86),Z1304,Z1304⟩,⟨Z2352,(R Z6194 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7029 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4735 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1542,(R Z5532 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z6435,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3488,Z3488⟩⟩,⟨⟨Z716,(R (R (R Z4948 u22 22) u86 86) u112 112),Z716,Z716⟩,⟨(R u116 Z1852 116),(R (R Z5832 u112 112) u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2932 49),Z6595,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3718,(R Z7569 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u106 106),Z7851,(R u1 Z44 1)⟩,⟨Z1075,(R Z5176 u106 106),Z1075,Z1075⟩,⟨(R Z2159 u44 44),(R Z6084 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3185,(R Z6838 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z353,(R (R Z4408 u90 90) u112 112),Z353,Z353⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5380 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6220 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7071,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4784 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1606,(R (R Z5571 u90 90) u106 106),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6479 u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3542,(R (R Z7237 u82 82) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4976 u90 90) u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1911,(R Z5865 u112 112),Z1911,Z1911⟩,⟨Z2979,Z6658,Z2979,Z2979⟩,⟨Z3762,Z7629,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4254 u22 22) u86 86),Z150,Z150⟩,⟨Z1241,(R (R Z5322 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨Z3218,Z6890,Z3218,Z3218⟩⟩,⟨⟨(R u1 Z426 1),Z4532,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z6278 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7113 u44 44) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4819 u90 90) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5639 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6518,Z2750,Z2750⟩,⟨Z3617,(R (R Z7285 u44 44) u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),(R Z5032 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),(R (R Z5966 u68 68) u83 83),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6688 u44 44),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3831,(R Z7665 u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1287,Z1287⟩,⟨Z2317,Z6155,Z2317,Z2317⟩,⟨(R u63 Z3237 63),Z6970,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z478,(R (R Z4664 u106 106) u120 120),Z478,Z478⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6331 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7144,Z3418,Z3418⟩⟩,⟨⟨Z693,Z4910,Z693,Z693⟩,⟨Z1791,(R Z5743 u112 112),Z1791,Z1791⟩,⟨(R u63 Z2824 63),Z6562,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3663,(R Z7426 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5076 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,(R (R Z6012 u44 44) u68 68),Z2029,Z2029⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z6736 u68 68) u92 92),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,⟨Z3875,(R Z7723 u44 44),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R Z7736 u44 44),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,(R Z6026 u68 68),Z2083,Z2083⟩,⟨(R u116 Z3099 116),(R Z6747 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z249,(R (R Z4296 u22 22) u86 86),Z249,Z249⟩,⟨Z1293,(R (R Z5346 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u63 Z3244 63),(R Z6980 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4684 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1506,(R (R Z5514 u90 90) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2546 49),(R Z6404 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z4918 u120 120),Z702,Z702⟩,⟨Z1813,(R Z5764 u112 112),Z1813,Z1813⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,Z7453,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u106 106),Z7793,(R u65 Z32 65)⟩,⟨Z1023,(R Z5131 u106 106),Z1023,Z1023⟩,⟨Z2141,Z6063,Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4344 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1313,(R (R Z5367 u22 22) u86 86),Z1313,Z1313⟩,⟨Z2361,(R Z6200 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3262 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5539 u90 90) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R Z6450 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7217 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z721,Z4953,Z721,Z721⟩,⟨Z1871,(R (R Z5843 u106 106) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z6611 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,(R Z7583 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4108 u112 112),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1154 u24 24),(R (R Z5187 u112 112) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),Z6098,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,(R (R Z6851 u44 44) u68 68),Z3197,Z3197⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4444 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5396 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4789 u22 22) u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1631 u24 24),Z5598,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),(R Z6492 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,(R (R Z7252 u44 44) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z4988 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5891 u83 83),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2988,Z6668,Z2988,Z2988⟩,⟨Z3774,(R (R Z7638 u44 44) u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4262 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1257,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1257,Z1257⟩,⟨Z2278,Z6132,Z2278,Z2278⟩,⟨Z3223,(R (R Z6905 u82 82) u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z446 65),(R Z4574 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z6302 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z656 79),Z4836,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u38 38),(R Z5683 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6535,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3633,(R Z7321 u83 83),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),(R Z5044 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z5986 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3045 127),Z6711,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3854,(R (R Z7678 u44 44) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3946 u106 106),Z7758,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,Z6031,Z2104,Z2104⟩,⟨Z3109,(R (R Z6754 u68 68) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4302 u22 22) u86 86) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1297,(R (R Z5351 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2343,(R Z6176 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6996 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4712 u112 112) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1513,(R Z5520 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2550 49),Z6411,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩,⟨⟨Z708,(R (R Z4940 u22 22) u86 86),Z708,Z708⟩,⟨Z1818,(R Z5779 u112 112),Z1818,Z1818⟩,⟨(R (R Z2883 u24 24) u40 40),Z6579,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3697,Z7466,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4058 u22 22) u86 86),(R Z7833 u44 44),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z5153 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2145,Z6070,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4368,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1349,(R (R Z5371 u22 22) u86 86),Z1349,Z1349⟩,⟨(R Z2370 u38 38),(R Z6211 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3266 63),(R Z7047 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4749,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5547 u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6456 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7226 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),Z4964,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5847 u106 106) u112 112) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),Z6623,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3747,(R Z7600 u44 44),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4136 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1181 u83 83),(R (R Z5314 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2223,(R Z6104 u82 82),Z2223,Z2223⟩,⟨Z3208,(R Z6873 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4484,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1406,(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),Z1406,Z1406⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6250 u83 83),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3321,(R Z7102 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R Z4795 u22 22) u86 86) u112 112),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1655 u92 92),Z5606,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2732 113),Z6498,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R (R Z7260 u44 44) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R Z5005 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),(R Z5955 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2992,(R Z6674 u44 44),Z2992,Z2992⟩,⟨Z3817,(R (R Z7647 u44 44) u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4272 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1273,Z1273⟩,⟨(R (R Z2291 u106 106) u112 112),Z6139,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3227,(R Z6916 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z452 65),(R Z4634 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z5418 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6312,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7126,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),Z4857,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u106 106),(R Z5728 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u102 Z2796 102),Z6546,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3641,(R (R Z7357 u44 44) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),(R Z5052 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R Z5994 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3056 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3863,(R Z7684 u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u22 22) u86 86),Z7764,(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5103 u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2109,Z6042,Z2109,Z2109⟩,⟨Z3124,(R (R Z6781 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4308 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1301,(R (R Z5357 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2348,(R (R Z6188 u82 82) u92 92),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7011 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4728 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1529,(R (R Z5528 u90 90) u112 112),Z1529,Z1529⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6428,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3464,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z713,(R (R (R Z4945 u22 22) u86 86) u106 106),Z713,Z713⟩,⟨(R u116 Z1847 116),(R (R Z5820 u106 106) u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,Z7485,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R Z7844 u44 44),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R Z5173 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2155,Z6079,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z6834 u44 44) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4396 u90 90) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5377 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u102 Z2383 102),(R (R Z6216 u44 44) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3270 63),(R Z7057 u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z582,Z4757,Z582,Z582⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5567 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6474 u44 44) u92 92),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3524,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R Z4968 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R Z5859 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2971,(R Z6654 u44 44),Z2971,Z2971⟩,⟨Z3759,(R Z7623 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R Z5319 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3213,(R Z6880 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R Z4500 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1418 u20 20),(R (R (R Z5405 u22 22) u86 86) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6263 u83 83),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3326,(R Z7109 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4813 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5634 u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6512,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7279 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R Z5009 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5962 u68 68) u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6684 u44 44),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3828,(R (R Z7655 u44 44) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4276 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z6151 u44 44),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6941 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z471,(R Z4652 u106 106),Z471,Z471⟩,⟨Z1495,(R (R Z5427 u90 90) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6320,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z7133,Z3399,Z3399⟩⟩,⟨⟨Z689,(R Z4900 u112 112),Z689,Z689⟩,⟨Z1787,(R (R Z5735 u106 106) u120 120),Z1787,Z1787⟩,⟨(R u63 Z2811 63),(R Z6552 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7422,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5073 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2013 104),(R Z6008 u68 68),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3063 127),(R Z6730 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3869,Z7693,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R Z7782 u44 44),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5111 u90 90) u112 112),Z936,Z936⟩,⟨(R Z2131 u106 106),(R Z6055 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6813 u44 44) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4312 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1305,(R (R Z5362 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2354,(R Z6195 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R Z7030 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4737 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5534 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3489,(R Z7189 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z717,(R (R (R Z4949 u22 22) u86 86) u120 120),Z717,Z717⟩,⟨(R u104 Z1855 104),(R Z5833 u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2940 113),Z6599,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R (R Z7573 u44 44) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5177 u106 106),Z1129,Z1129⟩,⟨(R Z2162 u44 44),Z6086,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3188,(R Z6842 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z354,(R Z4419 u90 90),Z354,Z354⟩,⟨(R Z1390 u92 92),(R (R Z5381 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,(R Z6226 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z7074,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1627 u24 24),(R (R Z5577 u90 90) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z6486 u92 92),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,⟨Z3553,(R (R Z7243 u44 44) u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z737 15),(R Z4977 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R Z5867 u120 120),Z1923,Z1923⟩,⟨Z2981,Z6659,Z2981,Z2981⟩,⟨Z3763,Z7632,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4256 u22 22) u86 86),Z156,Z156⟩,⟨Z1242,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1242,Z1242⟩,⟨Z2240,Z6127,Z2240,Z2240⟩,⟨Z3219,(R Z6896 u44 44),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z434 65),(R Z4538 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1467,(R (R Z5410 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u49 Z2514 49),(R Z6280 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7114 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),(R Z4825 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5643 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6519,Z2753,Z2753⟩,⟨Z3618,(R (R Z7286 u44 44) u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),Z5035,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),(R (R Z5967 u68 68) u83 83),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,Z6695,Z3018,Z3018⟩,⟨Z3832,(R Z7666 u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4290 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,(R (R Z5340 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R Z6972 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z483,(R Z4668 u106 106),Z483,Z483⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6334,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7151,Z3420,Z3420⟩⟩,⟨⟨Z694,Z4913,Z694,Z694⟩,⟨Z1796,(R (R Z5747 u112 112) u120 120),Z1796,Z1796⟩,⟨(R u63 Z2826 63),Z6563,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R (R Z7429 u44 44) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5077 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6015 u68 68),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z3094 u44 44),(R Z6737 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3878,(R Z7725 u44 44),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28233 ok28233)
