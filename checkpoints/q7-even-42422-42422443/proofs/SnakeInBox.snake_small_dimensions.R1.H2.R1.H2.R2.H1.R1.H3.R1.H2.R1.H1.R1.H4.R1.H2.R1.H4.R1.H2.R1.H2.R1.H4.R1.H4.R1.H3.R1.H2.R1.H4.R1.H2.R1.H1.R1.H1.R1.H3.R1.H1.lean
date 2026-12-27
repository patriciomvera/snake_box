import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 828743703081713684) (lf 57349)) (node (lf 121506840682637) (lf 10469343260) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 16644636744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388489) (lf 990899676537126980) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84122371432583) (lf 3342691) (lf 1044928579018129450) (lf 84122371432583)) (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 122604674023432) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 1044956066809110620) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 1008885487810969616) (lf 1062950674914705464) (lf 1224996691971768328)) (node (lf 102816619602099) (lf 1008908577555300396) (lf 102816619602099) (lf 102816619602099)) (node (lf 999917328870719638) (lf 909808494965243924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 801715508247674888) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 10200907800) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184565) (lf 119858847760436) (lf 136902151184565) (lf 136902151184565)) (node (lf 106390194929471084095537184) (lf 1004410480989077554) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 7231925394598193938444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3293509) (lf 8560199058696801173524) (lf 1597579)) (node (lf 1319067) (lf 8264979100320919928860) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 123159664394326) (lf 13490495621) (lf 13490495621)) (node (lf 15906726059) (lf 108858027212870) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3178869) (lf 828760195756130354) (lf 9597722763)) (node (lf 1333096278779019272) (lf 963880277192015912) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 6567671468958578475016) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 8264952072126085890064) (lf 127551134302268) (lf 1812111379)) (node (lf 33538930286613) (lf 1135017065582231596) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398212635) (lf 105013293514772) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910172) (lf 7748515291257270468616) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 7084387477402337886232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 1117002670965063734) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 122607895019576) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 76971720015884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1220741) (lf 3539279) (lf 8707628905994274553894) (lf 1220741)) (node (lf 2214830105) (lf 119857237147676) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1117015866715406414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 1004423676739420234) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 891810590539431986) (lf 9887652990688889487364)) (node (lf 1053944579064422538) (lf 136353803845672) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131956429357200) (lf 945832893937762316) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986896951) (lf 666607515668217864) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496403) (lf 16644177936) (lf 108859436499014) (lf 15944596496403)) (node (lf 101717107957927) (lf 1135030259721961516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 122606687289382) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1062924286098604040) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 9298059816646293913624) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 16644522042) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 1062972119954849848) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 8707854071681992327180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 1044926379995103270) (lf 11208417415)) (node (lf 15100813465) (lf 102258474057768) (lf 15100813465) (lf 15100813465)) (node (lf 110514274869385) (lf 1004384089891045384) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 1062964968028889170) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 684626311150501904) (lf 1044936275599523896) (lf 9731956871)) (node (lf 16174817455) (lf 927840484519739436) (lf 16174817455) (lf 16174817455)) (node (lf 14832672917) (lf 1004393986301149204) (lf 14832672917) (lf 14832672917)) (node (lf 140754200477880) (lf 7231889363602151653384) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 99516339658901) (lf 9297861658262689251352) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 7379535397975390371892) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 1004418177033715754) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 8707529812508821061644) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 1117015863091527704) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 127556167467068) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8707628896098669903892) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 81369766526996) (lf 548869)) (node (lf 990879889489084564) (lf 136349911187484) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 1044957722250641476) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 110511187435657) (lf 3309929) (lf 8707746001783609655338) (lf 110511187435657)) (node (lf 88859811120682653817520134) (lf 136351656099880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1044957718224109576) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 122610311397468) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 819734300642869264) (lf 1062957271447273532) (lf 88520417976457)) (node (lf 133603213615283) (lf 12885426220) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348809) (lf 1004418175557320724) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727732084845) (lf 8560117987306438590472) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 136349642752024) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 138550545711156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304993) (lf 1004413779524010034) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 8117369110137863028748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 945837293393559572) (lf 1409359877)) (node (lf 1826977) (lf 105563585773596) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 131956025983066) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 1044943972181205062) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3309941) (lf 990889780730888242) (lf 11476787339)) (node (lf 1400875) (lf 136352864206888) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 1004403881369075724) (lf 16175079631) (lf 16175079631)) (node (lf 16577880243) (lf 7305541231908302716936) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 105562780467216) (lf 8707755023276515573828) (lf 3422773267)) (node (lf 11363464596172608782356) (lf 15033172012) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733439179) (lf 1004400584578973734) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468831452) (lf 8707745983091911983112) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 101715094462613) (lf 7379562404179991855128) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998078618) (lf 138550679928886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 891813887665029176) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 76973599064076) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 828753594928267302) (lf 1543577607)) (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964805) (lf 9298167937122211463254) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 1062972121162809418) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 109955995164716) (lf 8707809056576439468082) (lf 86321394720907)) (node (lf 59927477723149) (lf 1135030259721961512) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668972421186) (lf 122604942458892) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 666607517547266056) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 1117015862554656784) (lf 1062977062656868440) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 1062954526560845862) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415))) (node (node (lf 85232590957988797898440714) (lf 123155503644696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221912093) (lf 1117012566838296634) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 107764957872188) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 6789149498030877360148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 6789203553321033809962) (lf 22541129293831)) (node (lf 8265006124671490523280) (lf 117653515894824) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15638012101) (lf 1004403881100640264) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 120959097602136) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 8264825971336519286800) (lf 882806687940509752) (lf 13892706443)) (node (lf 16107700398) (lf 1080962874132037676) (lf 16107700398) (lf 16107700398)) (node (lf 120960373522580) (lf 1004400583371014164) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315))) (node (node (lf 12147957909) (lf 900803493189976088) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 747674507984289804) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 85764860084252) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 138551351017536) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 129757338239036) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162419) (lf 7453286327881157722132) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 81371645575188) (lf 77978150488493595035746308)) (node (lf 270351) (lf 98966515908636) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449416) (lf 107764958265412) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 900803497552822404) (lf 3309933) (lf 1044928579018358826) (lf 900803497552822404)) (node (lf 126456052433063) (lf 136351924568104) (lf 126456052433063) (lf 126456052433063)) (node (lf 43435743043599) (lf 122604674252808) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 127551134302303) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 927820693310373904) (lf 1044946171204288572) (lf 10805715085)) (node (lf 1089973376486105234) (lf 1135012667535654956) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1549291054346977352) (lf 990873288258060308) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329366077) (lf 891787497708158984) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 105015306551346) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 990873289667346452) (lf 4630683653)) (node (lf 1826971) (lf 109961632350236) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 16644833376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712109) (lf 108859436556358) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624500363) (lf 3187075) (lf 7305793456577180106802) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 14630469672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101141137) (lf 882810539720867852) (lf 15101141137) (lf 15101141137)) (node (lf 1675407238955417700) (lf 8117197971152999383048) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013707411) (lf 109960827043856) (lf 1044942872669519940) (lf 12013707411)) (node (lf 12416622741) (lf 981897974504865836) (lf 12416622741) (lf 12416622741)) (node (lf 121510733373595) (lf 122606687060006) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 8707754990291166740488) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349897) (lf 8855301930079440338968) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 1135043457754038326) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 945860937456959544) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8707745985290935238668) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 6509830161) (lf 1117012564825030684) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964745) (lf 1135043460169957466) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211051) (lf 115455096979538) (lf 7584211051) (lf 7584211051))) (node (node (lf 79174300680324) (lf 2031651) (lf 97864320221234) (lf 79174300680324)) (node (lf 11142328850567594819598) (lf 11677319212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 1044957718492545036) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 666607519426314248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 7379400274593406222360) (lf 1062977063193772136) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 122606687518758) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 6272559594774731063308) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 8043708241229526974488) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1135043458022473786) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 111057050353724) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 747678909788897300) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666164741) (lf 3473761) (lf 801734199945347114) (lf 22541666164741)) (node (lf 15369412741) (lf 138546786959400) (lf 15369412741) (lf 15369412741)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 127550328922200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7600842263877932630150) (lf 7084252365015470014480) (lf 8560181064089500958776) (lf 7600842263877932630150)) (node (lf 16107700368) (lf 900819985864507436) (lf 16107700368) (lf 16107700368)) (node (lf 65426915254343) (lf 105013293056020) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255135803) (lf 801715504489578504) (lf 8255135803) (lf 8255135803))) (node (node (lf 6641530511650192507012) (lf 1080947480969150488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511025036863824265240) (lf 109963242962996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827035) (lf 93466273767466) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 6567806579146423091212) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 10469310492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 9298167925027583557696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807456308923179341512744) (lf 909834889686761540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326259) (lf 801722105317441556) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8707745989688981749780) (lf 1597573)) (node (lf 188431) (lf 1116992773615435804) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 119860592590926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 1004413780866187334) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3457393) (lf 1062942978333311018) (lf 1812045835)) (node (lf 31338833174537) (lf 1080969471201902632) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714443) (lf 860278797688422412) (lf 16040714443) (lf 16040714443)) (node (lf 7986913395) (lf 129757338304620) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187977) (lf 136349105881104) (lf 7785349180) (lf 1187977)) (node (lf 64325255864371) (lf 981894675969933356) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054346862616) (lf 1044957719029415956) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 114852675792889672658288700) (lf 1062924286098374664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846101) (lf 1116991673835356184) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 1116998272918487094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 1062972119552196658) (lf 942147) (lf 942147)) (node (lf 3326221) (lf 8707691942095406694412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 6789167522324991524902) (lf 13221568645)) (node (lf 1564815) (lf 1117002669220233244) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 16913465468) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144620) (lf 111063492919370) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740152582155) (lf 3539325) (lf 8707746006181656166450) (lf 24740152582155)) (node (lf 102266259726474) (lf 16912449576) (lf 102266259726474) (lf 102266259726474)) (node (lf 123159128375440) (lf 1004411577950584844) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724936101522781798452) (lf 6124985639985762959368) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013756563) (lf 113259361976336) (lf 1044942873474957380) (lf 12013756563)) (node (lf 65424633258023) (lf 136353803845676) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 891803992060379174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 909801899304763400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828746454143238280) (lf 7600959361861928157208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 1116998273186922554) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 101161445818424) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1044912086343942156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3293529) (lf 1044926379994873894) (lf 11208302727)) (node (lf 12953329821) (lf 1135043456009207836) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 122608700391487) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 1044950575089516626) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 136354073174106) (lf 1062947376379822130) (lf 3154255887)) (node (lf 11745419407) (lf 837768490630152236) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 105012756643852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 8707610875103090622472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876947) (lf 8043483061248158040088) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 7379517383576880857140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1004410480452206634) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 7231790286609372577804) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1117010365533306904) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919687724) (lf 1117002671636152384) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257831) (lf 12818513980) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 7231889370199221420052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 8707691958588081111082) (lf 40134926082057)) (node (lf 15302295684) (lf 900818886352863272) (lf 15302295684) (lf 15302295684)) (node (lf 12175256455500754599946) (lf 1004413776705437704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200706664) (lf 129757338239064) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 79167790317584) (lf 1044936275599753272) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 1135007169977434156) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 882786897200971796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 801715506368626696) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 810731499300421656) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719513) (lf 8855337974269622157364) (lf 106115288719513) (lf 106115288719513)) (node (lf 70925010313305) (lf 97862910705714) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162371) (lf 8560054939110678544396) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 819740897712635932) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 117661166649416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 945863680263340100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178809) (lf 7748461254658811691028) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 882786895388966932) (lf 90117)) (node (lf 121506572181645) (lf 963856087935975452) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 1004423676336767044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110511187370119) (lf 3178857) (lf 93466273480746) (lf 110511187370119)) (node (lf 56628003266567) (lf 900819985864507432) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173398212802) (lf 990866691188293640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 1044957723861254236) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 136349105848336) (lf 891820483057057852) (lf 9731956877)) (node (lf 100617462112403) (lf 136351924568108) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951382) (lf 1004413777510744084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 828737102253850632) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 927825091356885016) (lf 14429659287) (lf 14429659287)) (node (lf 136901614280857) (lf 123157382692916) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695200) (lf 891810589130145842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 7305712370893166362636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 873778601320824964) (lf 3342661) (lf 8707773011286746021908) (lf 873778601320824964)) (node (lf 1319063) (lf 1116994972638724124) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 16644751446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 122608834773062) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3195253) (lf 882803388063383602) (lf 10403029131)) (node (lf 1333122668064743462) (lf 981894675969933352) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15101190345) (lf 1004400582834143244) (lf 15101190345) (lf 15101190345)) (node (lf 8255332403) (lf 6789032397843495747592) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 1116992772810129424) (lf 129750157590588) (lf 3422724115)) (node (lf 64325524332597) (lf 13825065004) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978075) (lf 122605479559188) (lf 67626206978075) (lf 67626206978075)) (node (lf 140754468946156) (lf 882780299661443080) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 84628054252200188107210760) (lf 7379535382582227583000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 9298059833138968330294) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 882810542673657912) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 990868890009960460) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 801731997163995174) (lf 13221666949)) (node (lf 2214830097) (lf 123155772080156) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 8265123247394833252438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 1044946171204460618) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605194) (lf 85764591607836) (lf 909824989048946738) (lf 9887652997286160605194)) (node (lf 33538124898317) (lf 1080983764853276712) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1004418175020449804) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 138548129792016) (lf 8707908146763358076998) (lf 29138736029715)) (node (lf 101717107957911) (lf 136355548889132) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 990883183862710310) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 74774576037896) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 113259898847256) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 138550948364346) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941733) (lf 105015709433912) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 1062940778773020710) (lf 13355901063)) (node (lf 12953329809) (lf 105557411594280) (lf 12953329809) (lf 12953329809)) (node (lf 15638012103) (lf 860278797419986952) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 1062972121699680338) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 6641512492847125954576) (lf 1062950674377441336) (lf 11745239183)) (node (lf 16174669969) (lf 963869282075574316) (lf 16174669969) (lf 16174669969)) (node (lf 14765670596) (lf 860280997248581652) (lf 14765670596) (lf 14765670596)) (node (lf 136905708339384) (lf 7305676339897124077576) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537345173) (lf 83565836828696) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 102266661453876) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 105014769680426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 666609718449569804) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537051025429) (lf 9298167903037351002136) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 123158187999296) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 127558314950716) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 765693308298412052) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 990873288056471572) (lf 90119)) (node (lf 990879889489084556) (lf 1134992876326191132) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 1117010368754532424) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 1062957277017636932) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 684626317392527492) (lf 3178861) (lf 882798993238163498) (lf 684626317392527492)) (node (lf 100617059360903) (lf 900822184887795752) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1062924286098661384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 1062977062656868447) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 864770297587662864) (lf 107759924707388) (lf 9731940489)) (node (lf 837769598330101906) (lf 1008911876090232876) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 53332287348761) (lf 105013293285396) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926889558125) (lf 8707691939896383438856) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 7379481339386699038744) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628740248) (lf 8265069185507607035956) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564941984) (lf 945853783786119218) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424519) (lf 8707664920497642422284) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 1062930883168370708) (lf 4630585349)) (node (lf 1269911) (lf 8265006121918684200988) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 16644784218) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 1044957722384859206) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3342709) (lf 1044932977064640562) (lf 13624270987)) (node (lf 32438747504683) (lf 1135017065582231592) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190289) (lf 105012756185100) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 7453115184498247565320) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 8265006115321614434320) (lf 891820486144081988) (lf 5570453523)) (node (lf 12416622771) (lf 16107044908) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139091) (lf 860288695038050342) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 882780301540491272) (lf 1056887) (lf 1056887))) (node (node (lf 101715094462601) (lf 105563317338136) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998013082) (lf 1117012566569861174) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1089999768121016514) (lf 1004411580903374904) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 7305793435686459179020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 7305739406784581795878) (lf 2617319431)) (node (lf 4362346521) (lf 1117005967755165724) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 1117024663345430614) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 111058459811914) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 12080144436) (lf 990889780731117618) (lf 86321394720901)) (node (lf 1433647) (lf 1135039055815114792) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 990868890211549196) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 8117233999950018412552) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 702645107438092312) (lf 127551134302296) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 105564793733166) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846489067610) (lf 1062972118746890278) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056383) (lf 1044909888126124040) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 131951596797976) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 9298140900131284402234) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 107758515421244) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 747678906030800916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 801734196187250730) (lf 22541666164743)) (node (lf 319523) (lf 119852807585832) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 122604673794056) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 120952655151192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 1116976280135467024) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 16107552912) (lf 1135006070465789996) (lf 16107552912) (lf 16107552912)) (node (lf 14765555860) (lf 860288693830090772) (lf 14765555860) (lf 14765555860)) (node (lf 8389615731) (lf 8707628889501600137224) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 10200875032) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542169) (lf 7896071253637961613364) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 747674509863337996) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 837755296490520604) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 8265069192104676802624) (lf 1564855) (lf 1564855)) (node (lf 62129454227497) (lf 14966227004) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227955) (lf 801722103438393364) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7305793440084505690132) (lf 1106053)) (node (lf 778273) (lf 9297969746852769595420) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1117024662405906504) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 107759924928580) (lf 1925227) (lf 1925227))) (node (node (lf 900803498022609030) (lf 3342701) (lf 1062942977796276266) (lf 900803498022609030)) (node (lf 126455515504774) (lf 900825483422728232) (lf 126455515504774) (lf 126455515504774)) (node (lf 12322920488879339945998) (lf 860268902083624972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 127558315049064) (lf 1974505) (lf 1974505))) (node (node (lf 1187981) (lf 963849490866208784) (lf 1044950569250865212) (lf 1187981)) (node (lf 1089973376620322962) (lf 13422362668) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12691792317210438467608) (lf 1004423673115541524) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329235005) (lf 74772696760328) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48929945346069) (lf 98966247473176) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064487979) (lf 9298167918430513791028) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 122607492595762) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 7305739392490930634764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 8707908119275567382548) (lf 9463472261)) (node (lf 1237135) (lf 7896107269240841109532) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 138553498501216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478765) (lf 122608835002438) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453367409167124955186) (lf 7453250302387237781643)) (node (lf 90068884532267569981440010) (lf 15033172008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174882961) (lf 882782499154460684) (lf 16174882961) (lf 16174882961)) (node (lf 13724936101522781798452) (lf 8559919828922833928200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161191059) (lf 8265042144118633463824) (lf 1062957271447437380) (lf 14161191059)) (node (lf 101167217918100) (lf 1008919572671741996) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855819) (lf 882810541465698342) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 891787500795248648) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 1116998270905221144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026781) (lf 7379562422871689527354) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1004418177973239864) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 882782500563746828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79187223900077411688054791) (lf 3178841) (lf 882796790993616934) (lf 79187223900077411688054791)) (node (lf 6510092321) (lf 1117015863359963164) (lf 6510092321) (lf 6510092321)) (node (lf 57729259986953) (lf 1117024664016519264) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 122609640079442) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771571798154) (lf 2031683) (lf 8707854092572713254962) (lf 85771571798154)) (node (lf 11745452199) (lf 927837185984806956) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1062954524816015372) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 747672308961034248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 85772107743256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 1117002670428192814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 122606955495466) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 6567707499954620760076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 8265069170114444247064) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 109964048269376) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 122609103093820) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 6567806583544469602324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 828755793951522858) (lf 22541666230281)) (node (lf 1474692) (lf 837765192095219752) (lf 1474692) (lf 1474692)) (node (lf 58829979639883) (lf 891787499385962504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662171752) (lf 127558314950744) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 8707755016679445807160) (lf 1187857)) (node (lf 1466419) (lf 12214255660) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 81370236289044) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 7231925392399170682888) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 136349642719256) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 7600959377255090946100) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 122606955954218) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 6789167508031340363788) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280084) (lf 136349911154716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 1117024661869035584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282128667113555558440) (lf 909834883244310596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424565) (lf 828743699323617300) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 882786898610257940) (lf 1138823)) (node (lf 516119) (lf 7084387479601361141788) (lf 516119) (lf 516119)) (node (lf 11953940559313576148996) (lf 123159127523406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3482023) (lf 828760191998033970) (lf 2885787659)) (node (lf 57728185999399) (lf 136352327270440) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197967) (lf 747674510333100044) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 5460866824533992112136) (lf 8255348851) (lf 8255348851))) (node (node (lf 1319057) (lf 7379508356586416799760) (lf 1044956066809086012) (lf 1319057)) (node (lf 33538661834773) (lf 1008916274136809516) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 1062954525352886292) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 74774575808520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 7379517368183718068248) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 109963377180726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 105015306780722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 828739305035202572) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 765703200144965670) (lf 10000375941)) (node (lf 1826959) (lf 9298059818845317169180) (lf 1826959) (lf 1826959)) (node (lf 127008023044231) (lf 8265105228598277226574) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314407980) (lf 111057050468426) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740957888523) (lf 3359103) (lf 882803391284674610) (lf 24740957888523)) (node (lf 128655344124075) (lf 1008919572671741992) (lf 128655344124075) (lf 128655344124075)) (node (lf 131955221397648) (lf 909804096918732812) (lf 131955221397648) (lf 131955221397648)) (node (lf 1675407238955302964) (lf 6272559592575707807752) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14161240211) (lf 117657408552976) (lf 1062957271984472132) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 1135024762163740716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 1004411579695415334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 8707809033486695284744) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278472) (lf 8265042148516679974936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 9298023806540972556346) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906709733) (lf 122607895248952) (lf 15906709733) (lf 15906709733)) (node (lf 3244315) (lf 1062926485121859596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3342681) (lf 1062940778772791334) (lf 13355786375)) (node (lf 15100813469) (lf 95660598984744) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745161) (lf 630578720997998600) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194343) (lf 1044950569250971730) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 136354475016227) (lf 882806686598266936) (lf 5301739535)) (node (lf 16040452263) (lf 864790088797028396) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 76973599350796) (lf 14832787653) (lf 14832787653)) (node (lf 141303956185273) (lf 6567806576947399835656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626131) (lf 8264843990133075312664) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 891806191083634730) (lf 16980386013) (lf 16980386013)) (node (lf 8658067521) (lf 7453151215494289850380) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 8265123213309972791320) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 9298059838636526469184) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911047) (lf 14965997628) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 7453250299084138692628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 828755797709619242) (lf 79791760533807327459983364)) (node (lf 15302295684) (lf 12080021544) (lf 15302295684) (lf 15302295684)) (node (lf 12175328513094792527882) (lf 945830694914506760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192107241) (lf 12818743384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224988445433233416) (lf 810727101253877776) (lf 1062950674377670712) (lf 1224988445433233416)) (node (lf 92487031319406406334308386) (lf 864793387331960876) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 118211661586583) (lf 1004410478975811604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 8117369107938839773192) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 819738698689380376) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 9298059832039456702516) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800609) (lf 122607492366386) (lf 53332555800609) (lf 53332555800609)) (node (lf 3187075) (lf 765688910251900940) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 837755296490553372) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 119860189937736) (lf 12953526433) (lf 12953526433)) (node (lf 132506789404873) (lf 1004418178778546244) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 828743701202665492) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 891794094777925652) (lf 155653)) (node (lf 720662262378037388) (lf 981870486713892892) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 8043708267617806041160) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 1044942878508122180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84122371432581) (lf 3211625) (lf 7305793452179133595690) (lf 84122371432581)) (node (lf 56628540137479) (lf 12214255656) (lf 56628540137479) (lf 56628540137479)) (node (lf 981897982089117834) (lf 1004423672310235144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 1062970465587028060) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956873) (lf 1134986279256391696) (lf 107758045659196) (lf 9731956873)) (node (lf 133602945179827) (lf 1135009369000722476) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553853078) (lf 945860935041040404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 7231952413996934955016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 963853888912719896) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 131953475846196) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450662432) (lf 1004411580500721714) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 7748434228663000907788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3162439) (lf 909808496374530068) (lf 1089541)) (node (lf 1319055) (lf 9297996768450533867548) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 990900776048754758) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3228021) (lf 945853783786094642) (lf 11476770955)) (node (lf 10920940896786378440712) (lf 1008916274136809512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16174932169) (lf 860288693293219852) (lf 16174932169) (lf 16174932169)) (node (lf 7718199347) (lf 630578718649188360) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 7379535378184181071888) (lf 891820484265033796) (lf 5570207763)) (node (lf 64325255864341) (lf 14362001452) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 860280998456541222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946140) (lf 8117450172732132589576) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 84628054252200188107194376) (lf 102264782405656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855786745484361882) (lf 123157516910646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 882806688410271800) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 1044912086343712780) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1613957) (lf 3195219) (lf 8707664934791293583398) (lf 1613957)) (node (lf 4362346525) (lf 131951865233436) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1117012568717344854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 1044957722653294666) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997285959254020) (lf 10469269532) (lf 945853784188928050) (lf 9887652997285959254020)) (node (lf 59927477723179) (lf 1080987063388209192) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 105012756414476) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 7305577260705321746440) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465171) (lf 1117010364996435984) (lf 1044943972986585158) (lf 29139004465171)) (node (lf 135802102669491) (lf 138555109113900) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1004423674323501094) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 8707854069482969071624) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 117657945423896) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 8265105217603160948794) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 101162855161912) (lf 1876165) (lf 1876165)) (node (lf 3522845) (lf 1062926485658894348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 8707908129171172032550) (lf 13356032135)) (node (lf 15100813457) (lf 109955994976296) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 1004393985495842824) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 115461539659858) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 7379382255796850196496) (lf 101162854875192) (lf 13892722831)) (node (lf 16174817425) (lf 981883680853491756) (lf 16174817425) (lf 16174817425)) (node (lf 14765670548) (lf 1004396185324437524) (lf 14765670548) (lf 14765670548)) (node (lf 1153058410315186360) (lf 765686709349597192) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516071190661) (lf 810731499300388888) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 9297996781644673400884) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 93464864423978) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 6272640659568023879692) (lf 17249050865) (lf 17249050865))) (node (node (lf 18143888187405) (lf 1117024659184680984) (lf 18143888187405) (lf 18143888187405)) (node (lf 516143) (lf 131954281152576) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 129755190755388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 801722101559345172) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 1044916484390223892) (lf 155655)) (node (lf 990878240020267148) (lf 95667980976156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 1117012567777820744) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 1062957271447494724) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 8560181056392919564330) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 12482723880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 105012488208392) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1062977070374420584) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 900799095143497744) (lf 108857557303356) (lf 9731940489)) (node (lf 1089973376620331187) (lf 1080969471201902636) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 48934106505241) (lf 81370236518420) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889558077) (lf 828737106011947016) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 95667712540696) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780440) (lf 8265105214304626065460) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843877) (lf 945853784658690098) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 801717707270930444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 81371645804564) (lf 1409392645)) (node (lf 1269903) (lf 1116998271173656604) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 138553095848026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 1062958370959122502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3252619) (lf 1062947375842558002) (lf 11476885643)) (node (lf 90067113590792198824411146) (lf 13825065000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174932113) (lf 76972189777932) (lf 16174932113) (lf 16174932113)) (node (lf 16846315699) (lf 7748263089678137262088) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 1116998270368350224) (lf 8707773037675025088580) (lf 10134659219)) (node (lf 101716973740181) (lf 2031660) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439131) (lf 1004403883113906214) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 891787498916200456) (lf 1056879) (lf 1056879))) (node (node (lf 88520954912905) (lf 7896071238244798824472) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 1117015865104793654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 909828286174543928) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 882782498684698636) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 828753596807315494) (lf 4764803079)) (node (lf 6509830169) (lf 8265105201110486532124) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 8855446081551400173658) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817700) (lf 122609103437898) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 12885426211) (lf 1044932977064869938) (lf 702640716170477700)) (node (lf 25841409253391) (lf 810743593928343596) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1004423672578670604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 8559955857719852957704) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931263069331474) (lf 6862891440528599253016) (lf 129750157590616) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 109962840309806) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 105014501474342) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023663) (lf 1062924286635638792) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 16644243480) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 1117015865373229114) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 122608700391484) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 7231925411090868355114) (lf 40133852209159)) (node (lf 352291) (lf 123151745122344) (lf 352291) (lf 352291)) (node (lf 15638012041) (lf 882810539452432392) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 122610311200856) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 9297843639466133225488) (lf 8707746009480191049784) (lf 13892706439)) (node (lf 131954281660560) (lf 837769590141796396) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 1004403881905946644) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 765686711228645384) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147990677) (lf 963853888912687128) (lf 12147990677) (lf 12147990677)) (node (lf 31339638497305) (lf 1116998272784269364) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 8560036924712169029644) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569877) (lf 864776894657396764) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 8265105220901695832128) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 891820484734795844) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 8560090972305744085012) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7453367392674450538516) (lf 1138821)) (node (lf 221207) (lf 6863008536317934354460) (lf 221207) (lf 221207)) (node (lf 1459221259681833026) (lf 1135043458961997896) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742795) (lf 122608700784708) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803498022609028) (lf 3285391) (lf 93466273710122) (lf 900803498022609028)) (node (lf 126456052375686) (lf 12885426216) (lf 126456052375686) (lf 126456052375686)) (node (lf 12322920488879339913230) (lf 666609717040283660) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 129755190820972) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 1008885487811002384) (lf 127550328864828) (lf 10805715081)) (node (lf 1482805) (lf 927851479636181036) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977304) (lf 1044940126843371540) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68726792364093) (lf 990866690986704904) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 7896017195049270280216) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 1004423675128807474) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 828739303156154380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 1044916485195890708) (lf 10000343173)) (node (lf 1564823) (lf 8043681221830785957916) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 16644964464) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 945866978798223434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3391869) (lf 882803389405626418) (lf 1155085)) (node (lf 102816082649227) (lf 16107044904) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079569) (lf 1004410478438940684) (lf 16175079569) (lf 16175079569)) (node (lf 1675407238955417652) (lf 8707493781512778776584) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 12013723795) (lf 1117002668414926864) (lf 107759924871236) (lf 12013723795)) (node (lf 1499191) (lf 136353266909228) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 882796792805621798) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 909801897425715208) (lf 909407) (lf 909407))) (node (node (lf 720660063086346376) (lf 9298023787849274884120) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 101160975851576) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 891789697939456012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 91265371176998) (lf 9597689991)) (node (lf 10805813401) (lf 9298167905236374257692) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745221) (lf 1135043460572610656) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 990907373118521426) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771370446980) (lf 136353803845667) (lf 8707908135768241799218) (lf 85771370446980)) (node (lf 11745452175) (lf 1008901980485435436) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 1062926485121916940) (lf 16309248211) (lf 16309248211)) (node (lf 16577650871) (lf 7231871349203642138632) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 7600761203478323494936) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 16644423726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 882810541734133802) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 6789068428839538032652) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1117005967486730264) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 7896107289032050409536) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 115461539381308) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 6789167512429386874900) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 7231952432688632627242) (lf 40133852274697)) (node (lf 1867956) (lf 864786790262095912) (lf 1867956) (lf 1867956)) (node (lf 58829174300683) (lf 1004411577682149384) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200723052) (lf 129755190755416) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 85771570872336) (lf 909828285704781880) (lf 9346855575561)) (node (lf 32439284441139) (lf 1008906378532012076) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 122605479100436) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599019) (lf 7305712368694143107080) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 1134990677302902808) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 7896107282434980642868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 7231889365801174908940) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280076) (lf 1134992876326158364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1135043458425126976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960348811304) (lf 1004413780731969604) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8560181044298291658772) (lf 1204359)) (node (lf 778255) (lf 7379535384781250838556) (lf 778255) (lf 778255)) (node (lf 1459221259480481796) (lf 16644685902) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3506545) (lf 828760193877082162) (lf 5033271307)) (node (lf 57727112241161) (lf 1135012667535654952) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 1004393985764278284) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 6124949611188743929864) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 98965710602256) (lf 1062970465587003452) (lf 1204243)) (node (lf 64325524299827) (lf 1080973869248479276) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 1062930883168428052) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 7305793433487435923464) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84626873552489231146975240) (lf 100065759117336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 8043681236124437119030) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 122607492825138) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 882782497342455820) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155205) (lf 3457359) (lf 765703202024013862) (lf 1155205)) (node (lf 8191210140627507527822) (lf 113260167282716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1117010369157185614) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 122609103208522) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3383707) (lf 7748524321546269409330) (lf 24740957921293)) (node (lf 128654538793098) (lf 1008923970718318632) (lf 128654538793098) (lf 128654538793098)) (node (lf 131956429406352) (lf 1004413776973873164) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 123154966773776) (lf 1044943972181147718) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1008926169741606956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 945830696323792904) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635262088) (lf 8855337958876459368472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064438813) (lf 9298059835337991585850) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241477) (lf 1004423675531460664) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 76973599293452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 91267250225190) (lf 11208351879)) (node (lf 10805780625) (lf 98959536521256) (lf 10805780625) (lf 10805780625)) (node (lf 13490512069) (lf 1004379691844468744) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 1044957723190165586) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 138555109113923) (lf 891813885987225656) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 900818886352863276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787605) (lf 122604942688268) (lf 14832787605) (lf 14832787605)) (node (lf 140754200477928) (lf 6789167505832317108232) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312403) (lf 8855139800492854706200) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 1116992775226048564) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 909820589593149482) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 666609716570521612) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 1117012564556595224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 113262583201856) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911015) (lf 122610311200828) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 765693306419363860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 882798990016872490) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1008905279020367912) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 105012487979016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194349) (lf 7785406552) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 9664004112) (lf 101162855104568) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 900822184887795756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 891794096455729172) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 8560090965708674318344) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 864774695634173976) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 113261777895476) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695256) (lf 882810542271004722) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3219847) (lf 6789203536828359393292) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 864776894657429532) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 123158724870216) (lf 17248559289) (lf 17248559289)) (node (lf 136904835915977) (lf 107758515585092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326265) (lf 8560117993903508357140) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 286725) (lf 3326269) (lf 909808493555843092) (lf 286725)) (node (lf 8117288054694580748428) (lf 1008892084880769052) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 1117005970707955784) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 1044942872669577284) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110511187370117) (lf 3260777) (lf 8560172049193664806954) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 1080963973643681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 1044909887320743944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 1062972122370768988) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187983) (lf 810727101253910544) (lf 1044942872669356092) (lf 1187983)) (node (lf 102816485367955) (lf 900825483422728236) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 828737104132898824) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1008889885857513496) (lf 14429642899) (lf 14429642899)) (node (lf 864792845495992472) (lf 16644472884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821469) (lf 909824987639660594) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 801717705391882252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3211591) (lf 8707809040083765051412) (lf 872488965)) (node (lf 1564833) (lf 7379562406379015110684) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 123159932829786) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 1004423676470984774) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3277173) (lf 97862440943666) (lf 13624254603)) (node (lf 1333122668064743432) (lf 1080973869248479272) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 13893181585) (lf 828739303625916428) (lf 13893181585) (lf 13893181585)) (node (lf 16577880275) (lf 7231754255613330292744) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 7379562399781945344016) (lf 8560181070686570725444) (lf 3422740499)) (node (lf 64325524299797) (lf 14630469676) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 860285396503117862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000063196) (lf 8560172030501967134728) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 84122774184073) (lf 1116994972370288664) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 16644489270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1062926485121630220) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3227987) (lf 801732000922091558) (lf 1105927)) (node (lf 6509830173) (lf 16644276252) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1117015867252277334) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1062960569982378058) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997286160605188) (lf 10469531676) (lf 8560235103986494619698) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 136354475016232) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618214931) (lf 76972190007308) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 8265123208911926280208) (lf 111058459754570) (lf 29139004497941)) (node (lf 101717107859607) (lf 7379508373079091216430) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 1044957720237375526) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 990866692597579784) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 119856968712216) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 8855419042361449857082) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 122607895478328) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 6567788569145960087572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3277149) (lf 1062940779310055462) (lf 1122313)) (node (lf 15101075617) (lf 360488) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 1004400582565707784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 122609640308818) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 83572547584016) (lf 7305793459875714990136) (lf 11745222795)) (node (lf 12886327440) (lf 1008905279020367916) (lf 12886327440) (lf 12886327440)) (node (lf 14094467220) (lf 860285395295158292) (lf 14094467220) (lf 14094467220)) (node (lf 140754200363192) (lf 8117333079141820743688) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10268876933) (lf 864774695634141208) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 7379562419573154644020) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 122606955724842) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 6789149493632830849036) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537319477269) (lf 1135043455740772376) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581247) (lf 16644571200) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 129749620613180) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 7231925398996240449556) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 1062930883168141332) (lf 155659)) (node (lf 990879889489035404) (lf 7379508363183486566428) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 1117015866312753224) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465800) (lf 1062972120760156228) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 3260781) (lf 8707755008982864412714) (lf 900799099506311300)) (node (lf 100067236438150) (lf 1080966172666970152) (lf 100067236438150) (lf 100067236438150)) (node (lf 61028197556295) (lf 74774576095240) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 127556167565416) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 9664036880) (lf 1044943972181000252) (lf 10805715085)) (node (lf 1089971177462849682) (lf 136352327270444) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53332287234073) (lf 122605479329812) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366109) (lf 882780298319200264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7896026202252887867526) (lf 7084360455804573614104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116998273120764056) (lf 8855401024664405458996) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 828739301277106188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 8707854076080038838292) (lf 4630618117)) (node (lf 1564827) (lf 9298023790048298139676) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1062972120894373958) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3449251) (lf 97864319991858) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 14362001448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079625) (lf 122604942229516) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 630578720528236552) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 9298023783451228373008) (lf 909834884653596740) (lf 10403094675)) (node (lf 12148170901) (lf 16912449580) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139083) (lf 105014501015590) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 8560181037701221892104) (lf 1056863) (lf 1056863))) (node (node (lf 101715094446217) (lf 8265006119719660945432) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 1117024661197946934) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 1004413779926663224) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 4362346513) (lf 1117010365801742364) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745223) (lf 1117015867520712794) (lf 57730333745223) (lf 57730333745223)) (node (lf 138554573168868) (lf 115461539430482) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 12885450816) (lf 1062947375842787378) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 900815587817930796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 1044912086343999500) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 8707529810309797806088) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 7084252369413516525592) (lf 8707908158857985982556) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 8043681231726390607918) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 91267250511910) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 6124985642184786214924) (lf 2023647) (lf 2023647))) (node (node (lf 12550643867) (lf 138548666662936) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 9298167921729048674362) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986798631) (lf 122608834625596) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 8707610881700160389140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 8707664936990316838954) (lf 22541129293829)) (node (lf 417827) (lf 16643358760) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 882780300131205128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946281) (lf 127556167467096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 702640709391581200) (lf 891813887195267128) (lf 13892968591)) (node (lf 131954281660560) (lf 864791188308672556) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 81368088805396) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 6789203534629336137736) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925125) (lf 1008889885857480728) (lf 12147925125) (lf 12147925125)) (node (lf 35737953443865) (lf 9298023803242437673012) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 1062972119015325738) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 8707610877302113878028) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 900805692213231644) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 1117015865775882304) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 1004411581708681284) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309875) (lf 8707664924895688933396) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8560172037099036901396) (lf 1204357)) (node (lf 221199) (lf 100066027552796) (lf 221199) (lf 221199)) (node (lf 1459205866317692932) (lf 117661569302606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3375473) (lf 8707908131370195288106) (lf 1138699)) (node (lf 1035927981531652230) (lf 1008911876090232872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 1004384090159480844) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 129750157590623) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 1080943082922672144) (lf 129749620555836) (lf 10805715081)) (node (lf 31339638579221) (lf 963880277192015916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205854838808) (lf 1044916484390510612) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672658419804) (lf 1044909887320457224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945329673) (lf 8264952076524132401176) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 1044957721042681906) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 8560117989505461846028) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122437) (lf 3342667) (lf 1062930883705405460) (lf 1122437)) (node (lf 1826967) (lf 8265042150715703230492) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3416479) (lf 8560172053591711318066) (lf 15944059559947)) (node (lf 129205167055019) (lf 2031656) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406408) (lf 891789698409218060) (lf 131956429406408) (lf 131956429406408)) (node (lf 1675403390463279156) (lf 630578722407284744) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14161207443) (lf 9298059812248247402512) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 31339772796967) (lf 1008923970718318636) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 1004410480183771174) (lf 138003407790235) (lf 138003407790235)) (node (lf 909375) (lf 8707773004689676255240) (lf 909375) (lf 909375))) (node (node (lf 828750302635278484) (lf 109961363914776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 8265006138411358617658) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693637) (lf 105015709204536) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 8560181039900245147660) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 990883183661121574) (lf 10134560903)) (node (lf 10805813393) (lf 1117024659453116444) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 122606687084582) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798148) (lf 1008926169741606947) (lf 1044932977870307378) (lf 85771571798148)) (node (lf 16040452267) (lf 819754091852234796) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1062972117002059788) (lf 14698569875) (lf 14698569875)) (node (lf 9150697582724241866934) (lf 747672310840082440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 7895909108658213191704) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1117005968963125294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 882798991828877354) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 666609714691473420) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 8265105198911463276568) (lf 12550627467) (lf 12550627467)) (node (lf 95507501207548606221221916) (lf 8265042170506912530496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257863) (lf 122609640030268) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 765693304540315668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 828755795830571050) (lf 40134926016521)) (node (lf 1867908) (lf 11677319208) (lf 1867908) (lf 1867908)) (node (lf 12175328519692063694914) (lf 909801897895477256) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723048) (lf 129749620613208) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 9297861653864642740240) (lf 945857082723811384) (lf 18143082815497)) (node (lf 30240126951443) (lf 136351656099884) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 882810540257738772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 7748434226463977652232) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 783709901133545496) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297269) (lf 8265042163909842763828) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 97860763222066) (lf 1843297) (lf 1843297)) (node (lf 9482761497348356702400) (lf 765688908372852748) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 86322065875085) (lf 810733698323677212) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 113263120072776) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960214593576) (lf 945863686705791044) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3506487) (lf 7305739396888977145876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 891794097865015316) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 138552290541646) (lf 15369576645) (lf 15369576645)) (node (lf 15906726091) (lf 108864469663814) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3539313) (lf 8707691962986127622194) (lf 5033517067)) (node (lf 57728185999369) (lf 13422362664) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165199) (lf 765688908842614796) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 6272523563778688778248) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 7896017190651223769104) (lf 1062977062656868412) (lf 1543675923)) (node (lf 64324987412501) (lf 136352864206892) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 1062972117538930708) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653533) (lf 7453367386077380771848) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84628054144109948558278664) (lf 1116992773347000344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001260109995) (lf 8265042165009354391606) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 105015708975160) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 891789696731414540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 8560054953404329705510) (lf 13221601413)) (node (lf 1318945) (lf 117658213859356) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8855446074954330406990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314358828) (lf 990902975072010314) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 891810588660383794) (lf 9887580933094851559428)) (node (lf 128655344099466) (lf 1080981565829988392) (lf 128655344099466) (lf 128655344099466)) (node (lf 1080987069697294480) (lf 945860934504169484) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896983) (lf 6789068426640514777096) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 131951059927056) (lf 1062958370959065158) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 136354475016236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004418176765280294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 1044909887320686600) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1117002668951797784) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908965) (lf 1062954527768805432) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 8560280119092047478796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 8707745999584586399782) (lf 13355835527)) (node (lf 12953329817) (lf 100059182366760) (lf 12953329817) (lf 12953329817)) (node (lf 128106595147973) (lf 666607518017028104) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 1062964973599031378) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 5756068777307456864272) (lf 101160975827000) (lf 9731956875)) (node (lf 12953444497) (lf 12080021548) (lf 12953444497) (lf 12953444497)) (node (lf 14161584277) (lf 860278798225293332) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315186360) (lf 765686707470549000) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86321931657349) (lf 1116978479695626264) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813353) (lf 7084387492795500675124) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 945860936517435434) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 8559955859918876213260) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 9298140881439586730008) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 127550328660028) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 8560054943508725055508) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 93464394432554) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 837769590141796392) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 74773166751752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 14966227032) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 981863889644093456) (lf 8707908139066776682552) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 12482723884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 1004411578487455764) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 8707664918298619166728) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 900803493190008856) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703129) (lf 117659824472116) (lf 106115288703129) (lf 106115288703129)) (node (lf 12986944728738600517664) (lf 882803389875388466) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227907) (lf 801717703512834060) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 900805692213264412) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559265) (lf 131954818023496) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803301) (lf 122608700555332) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 8707691946493453205524) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c3a940438086108a446c279008a20be02084ea904b17f436e420f8d5e04f4187420d841a0884107478f8b3647cc31e4785863e048c0a8478186de0d9c5cb477d8ba20144218477b91661e3a34dc10d08da023a010c021239518de08980d08043170c87d90fd23d218dc2d680211e0e20bc41290f5080e171487484590832005440f8785114e43f413983150d7518de0108f070b8a43a422c882f104a43d420385ad0b8643ec20c881d0f02223440c877b10f218542f386e321fa168c2d0859d1b6e36ec6da8db90efa0a74826918d23d218dc33788d1180230e48ee846f0d321a6c34f90f700ca45a484e802304e24644149834f06220b6c8ddc6f90ea546463aa87690ece2f9c618873904a616148dd88ba8dcf18d459646e38dce1cf4371518d80423c1c3be85c521d21164417882521ea101c2d685c321f6106440e8781111a185487e85e923d218da3bed1c90ef922168c8881a8efb16b40108f07105e209487a84070b8a43a422c8419103e1e14453881b0efa22148c690fca393170c87d80211e0e17148748459105e209487a84070b5a106440d877d110a472431a8a66a39316b42fb482f8056477a412c82f0b46167c412840521de125c2434825a3be20bc0108f0708b2472440c877b104a168c2cf91d5090d47262d6841a905f008478385ad014e3e5401385c521d2100c22c841b239a20743c0888d014e3e540589077239e43f430b882e8b331c3c31e40218042477a084d19f1031008608485991f2a029483b91c923ea170c87e80210b2e43ec41782c521bd20be2d691ea8b3343f401085990b2e04248e485c3105e43ea8f5d1e90c7920be01791ef23d500868e68109012e16b42e290e90806472420a8819103a1dec3c08879105e1e5487a80b1014e41dc7ca826d0c2e00bc16380c10b3603cc2e5802108ca43ba20ac403082920be30a81090b8a43a42018097003643f42d6882f10f211ec24691f721de172c225859b23ea09b483b90df0e22029431e82c91f2947de2d1859d08ca11028fac4030b5a22343c0881d082947ce44588b110f1477620386150b3543de34e869f21ee04f484e51d78e1e1ae20fec03323b9056e0ef8150821304242e290e90b5a056c7ca802f23ae07f48f6c403083907f640e8781111a07f22c7c617058e18e20fec5c321f643f486f81fd0e22163a8f3c191029d475e08485a3006e008c336811904e6022c178815722da097c0db415b8212168c01b8023021a0334139808b02b645b4183c255036d07f686f85a3006e008c2e190fb0b3e36dc6dd82c520ee0af415f82d504e6475c18383328213042402b8055002636dc6dd85c521d200bc0188f951ff6042c06681f703fa08f2084c05700aa004c2cf8db71b76479c83b91ed1f2a0afc084823d039e47c608580948213004c08480d0a3db171487485c321f6016c877844b0b96101402385ad083220643bd8825085e12348f691ef8592437a8f6c5c321f643f42d1859f23d6185424390f4a3d716b42e190fb23ca47a638890dea3cf171487485c321f6185c02d90ef0896101487e85ad21be0b1438891e5883218f48f1c81d23c322b444651df8b8a43a28eec10b01a1476e2cf82bca3b31c4435c51d78b4600d4011812d035a045404551c9888e47228eac48d092e43bc2e5804d085d474e3c288a70d711f6615887d90ef6206420e51d18daa06341aa51cf858e47362e190faa39347248e5c5bf21f1472600d801508b23c1c8e3c119011d471641788b1103100862df90f90b8a43a42ce802100362c4c22590ef0882125c2e290e9080643d420e88190ef620bc04b861908f6123440e8781111a170c87d86390cda12ea8e1c1ad034e08f28e0c5b9006210728dfc12502a146f636a818d0a0546ee45e886aa373102434e812509991eae44a87aaa36f00fc21151b58dee14ea8d9c5bf04e9025605280cc812702540098092a35f103c8d7463f868e18ee03082948b1f18fc2c7863aa363185431e51af8c5602c424351ad8e020e9a8d3c007000a469a097c0a505a60af2096c12f025a08f28ccc7e9116222823e7d1990f9d46ae2e182768e5315d433484a08e4f1c9c39d8728a353018c01151898012000c8c451a78d3e0bf28d2c59d052946560c0837503651f5616291948f131e243ea5183a3061f628d1c8bd112d4686458882ea33f1dec412519d800e00042e68286a317001c002831d2315466e41291999162220a8cbc8b10fb1465600380030c2e0aba8c9c18304791ff63c487fc90931e1442451918be6463e3be8884a31b17cc2ca86b0a30316f48c0518b87261a7c17f47ed8f0a1fb2413c77d104d462630a847aa30f0cc413951858b7e09da8c1c8b1111546062058469084545fe349860aa2fb102c2318422a2f7102c22e8422a2f322c43e75177911a1e0445286b88fd71fac3edc8ad0fb545d62e685f2a2e704048b8c8710f43226c3d0464f830e062c011464b8c9e167c325516f83120614011516d82fe05f4011516b81b203fa8b4c0650529459e1ef83f6a2cb0cb4098830e81f302f407c5163a2c60d741b48a88a2c72e641af8a9aa2c345845cc8361136545861ae836b133d457e111822b041545764e68c310a16308a8adc1cd03a212228acc5b10d61455e0fc81ff04793cb6225845908aa3cb28aac7430e76073c1d444178806105a8a9c25307e9) (ReplayFast.packedGroup 6 0x22b40e44865915a2192419c8ad10651e56456879490ab22cc42a47c791621f1a3bcc8b10ef1210e45888428e73230439c4879917e1ce23e6c8bb0e71166e43e859a8f9721ec2cd47c790f2166a3dfc8810b351eee43f859a843f1f3410f478b8f96087a3c3c7c7043d07263dd81c880a71e2c02940118f0e00423c1c78300211dfe3bf80108ef31de40084719848e159c2c1886d116e1efc0e181f3116a1bbc38c886b117a1ffc18f839987c20e621cdc3e1073514962b4852489ef15ac27b44958ada125223cc40708f111f6203847c88ef101c23b44cd881213322c0c5670b0115f62b3857c8aff159c2bf525584a64952940c3e9250146d62b891b4a4af0f9c92b52698ade49a291dc5732475496e1f4925aa5830dfc8d152bf84a2486a87bc76121ed48d630c9234a3fb103c8fe52038d5e480a8e6c40f2399470620191c09b73096c6dc509d87c242723bec4050ef9010e2058042a36f102c8db51ad87d246b28c3c041230d0b761f682dc894315d425044238816108a29cc5710a71122e207848a890b103c2424483881e120a1a9c3eb06a50d5e1f5835686b30fac1ac43ad87d20eb21d3c3e9074d0e961f483a489b3104426c4443881a110a283c5730a0d14162b985048a0715cc281435187d60d421aac3eb06a91116206844488831034220443d881a10f221fc40d087d121e20784868913103c24444ff8ae613fa280c5730a0110061f384008b1715bc2c5453f8ae214fa29dc5710a7514f62b8853ca2b7103c8ad40eb881a03aa95ec5c321f946f62b991bca3a30fac8e852bb807e460295cc03524c605c295bc12305fa485c0a852b583424ace43787b5915e1ed2958c243017a03e410b81f0a55f45a414a85d908dd4ab60b181b4a073414416390388f931f2410f52ab8062106a954c151254f48a420d52a5824a49923ebc8af0fad49de0c1927703691fd645787f4a333466417e52a3839e0812950c28f05224a7e00982798b3a09e294ec03125371adc94cc41b252f2084454529582464992949c2d501520af2948c7ad11514a3e32086430b55168e02c806508dd03ae03285e30889039e07580e70045106e201841a803300642d18276a4ab159c3b08580972b156c2c54a83972a49544b48365150549561b79254972b26a45ca8367152549e60c19278a51b00dc930928b8b3a09da944c5d9230a4a1e0098294a50b070c0f947c5902e1f12938c25324e14a0637c83a68b0b159c2c24ecb85a60a4c00d82b89d634a0475881ed03de3a6a758cecb03d23ac2941c5d90c114a067608ea503d63c5293fc059006a022a4d3c95f134e0ef44c452278b8a489a93ec7e9103149ee39e87450e4149962018031029e48a420d4b9997324992293ca2314a2294c52b85690de2071c90d886b117a217429352798ae61b4421b8504a4ef15cc8b492610da2141293ac9bf00e624d2939c9b3134e0ec44c452718ace1d842c0919122cd49be207862b0b55497692e8b0f07662c0a936c03b01290ea61f483a8a4d700dc02c808aa4d309842c552678c2e026c2cd82af11021f7e40487de97332e641b7836515112e6654d8367173149964cf897306c626ca931c01d0115498602c82948bbb17842ee875285fb09bc17e525f84aa06ca92ec3bd07922ee292dc6f9075149665f38a4707662f0292bc769080149564cd83631351494e444879190d21e428abc7510e9e455a8d1c3e704be10023f0d1a30fc1173e06c82d08673173c35083390b360a243c4888087570fa41d5525187d21be41d5524f839e082a926c62b01620afa925c5b30be54926136809b0561491e237849d088944f64988a31017a2c4a892d13d2262114c89247d9858e1f6289ec459089a44f2922c50b0a1a303a921c95f11d602f44c44f5d9eba066c0cb8f549ebb3e540ca8f5c9fab11642d9841a96db3b747ea819720ed2d768b0924316ba0d945b65243a2c22662920c04102e148fe3a2873b0dc948f66148c370a8630ba91dc1830a0548e6017841ca46f088411581b4a46b09b404f82b0883b16dc20e47d98b6e185c201826d013600bc3ec482190d22082919c221045606ea918c5c5008a09e23d6c8690f591a4634886810ea548be01e8272a45b00f413d522b880607ac8e087852453208c3d7c8090f5d489e0228276a44b167c2d08704a2d3178c8b4522387ce1dd41338400a443195c1f280d9059d0fde3ac83df04a60f2c1fb521f8cae18d433a521d8eb60fd290dc5670eba160a90cc5b50e2218f290bc7e90f4d485606b87630ea5484e20685750ae61112908c6d90db61d4a907c197029d483616e80ab01de121a905c09f055d482634f81230d72466417f47e991621fa2903cb290c6a30ca902c331037b010413c41b98372088c0de5203827a136219ec3e306791066015841900f61dee3bd881aa1ef0f7c87b5201805610628ffc40d00be03bc22251fd814e12128fdc5730c9e008c0e5823ca3f3202c8fbc8bd0fc147d643691f3916e1efa8f5c183037547a63ae85670caa125433b91dfa34620e206bc6f50de616aa069c0d3002a035a8eec21701f9475632b8676a39f195c13f82d0a39b029c24451cb8b76187c32451c98ace094c87b85832323204c439c87510e546362df90fd807a09da87bc25307f143d60c0825f06f206ea84ec6f1038e0e626dcc56f0aba162a6dac57107d2)) (q (ReplayFast.packedGroup 6 0xe6e37881c70ffe0e6a308c1cf24b5183e307859d0c214d5e32b80d90f7a1f048fb87a110fe4d5a8eec2430f461f0c8ee5171a6b245c407e47f782f61b0c10f87f706794eee0ac816700451e2e3c580fca77309442b380ff0f361e843c38871032616129b7c03301990696121814700ea4dbc0d253b7899e140a969d2d303e14ebe9d781d506154ed60258288a75f083c9d7830ca767091c9ac471b8dda1c6a9cfd39f03e54ec66188549148d4ebe356853aa75b00d4046483d907a21c284ec2f521394eae098830aa753063428253a7830614125abc0db01b22d5a990c75926414b269648582a74b086407f53a38d860cf29d0c01d02e14d363ab82430c6a02f4905483ba69a20ea9a1d34303394b6e96d80fe97931bbc3768bc8917322e40fa539f8f862002995c1c30dde4cac0fa47c98f9207ca972c63525c91c662a487188fbb1eb43ee539d899e46f2152c7d705494e6e06093998f32208a0e0c14503814e5e8c7881aa72b483c045539387924dfa9c8c7b5101e0fe29c7c4c309cd4e368f981f4a71706040db53898aba493a9c3c27304ea00548ed5385806e170c13d485190a221ba9c1c85f10d94e0698290f6a6ff459c0fa937d8f86204a9bdc0db01f947ee06591faa6ab070c9aa53798cae473c3f0c7e10ce94dde0e581cd00454d561e09354a6eb05d40d1537383a2082a9b8c23d069a0b723c5c7a10f154dbe9a180fea6db09540b1923704094dae0e5815d04114da62c292b303494d9e2128494a6c7195c06c886b10e247dc3d0887f24424d8c07e48938f32224a249c65909251aa63548752859f1964167536584b2493a9b1c2c70ce9456e8ad84a0a6c3204c4398584a6bf00bc062530d8ece4c329aec76711594c761e6931ca6b71d3416e53598a921d642c15357a3aa173c14e80fea66b0f3499a53558dde0e6a9a9c6210575464e2b99192a6a31d6c8b3887d8e3621f4406534f82be0554011534d90a213da9a5c07501fd4ab612992aca6934b9c33a534784a201d428793458b0a4acc0d152cb8eba4b2c95f532d8ebe4cb29a1c7b50f3d4d0603a850f02024cfe8b88584a67b47dc3cd533ba2de0d5a99cc0dd09294cde2a491f4a66b09142a492ac8a7f1c0c29f41c1838207ca8fac247017a4afc8fa8871042e1e8407e52f98caa4be2999c5a1061d4cc601d80cea65f459c98280fca65b4c3c97686748f9347cc3e4532b8e3622e63e288b8a653071c378839aa64f089411981b4a64b06041ab532380b20a4a990d2cb0b054c7e2ec8292a63b1d6c8b3531b8036110a98cc5c304e94c5e0e8853ca62b01dc07f53138bc6110a8fac24723e94c463d7885aa61309540b18206a5cb1d5c98492be91671bbc45986570556225c8fb87ff25ca0b3a33cc1db0e0614f2339c6790e5a19ca987c24526154c26436887110fa21fc984530d84ce22b2985c75f22cd4c2638d87310ce94c1e07f93058f46204a2afc55f04b54c0e3b09166a60300dc13d51f5a57e47d40fa52ff8ef21e9c0a752fd90e61f92956c76125594bee0dc818107114be606d8492a5ef1d7432a92e70ced4bd643f8676a5e7029c06a52f18caa4bbe2138494a5db205444f52eb8ef22062974c2650b15487e01b921ea5cf4b742c2425b84b6162a3dcc7b910254b9610b839aa5c7483c04752e18bda195433b52df8b064b76439889ca5b720e43cd52d98232024a96bc83909294b562ec92608f4b03fc3d28676a5a704043d087c0a5a3212440f52cf8dda1492966c23303754b2e38d92c990fa21b2963d2bf258b45c407f52ada55a459a961c3f5255b204c4398582a4cf20843dd522b8082487e2df827aa43b01cc05e8100a41f015402b823ca41b00443dd51dda3ba07d28b9d173257d21e610f8878a41703f433a87a58f4a227a904c033019a480600d808aa3cb16e494d51d78a8213aa8e4c255255945ae21a8504a2a7036c07f4fd5806e09ca401c80310ed2e563ff8398918304f43578310917f09b493348bd8806479219cc26b067122ee13792088833100c20c48b7881e483245ac029241d22ce3ab921e916316d48eb45998b6a1662457c3df239103e612180f8915b15bc5ca48a780563f522e7c3e50b9d226e1ef921c883b100c20e48998806480244ac0312455220630c920a8f0b00c43c248258d8e209234dc0330d3521d63b1872487f30f7c1fc42cf87ca0b3a158c26d05610ace13682b2855f09b4157447f880e11fa434c24f22d5160e2b38582885710142154431880a10c219fc3e3067d0a261358288850f09ac14342d187ca0b4223dc40708f50cee1f1833a855b09b415642ff84de0bfa17dc26f05f521861ef915287eb0f7c1fa43f387be0fca1f8c3df07e1205e018841689971024265442d880a10b2217c405085d10ce20284328993102426444938ada124a40ac8171029200e40b88028fcf205c3f347a5902e1e9210fc875043d1f0e43a87c2907f21d441f480990ea21823d1c8750f451ee643a87b8900f2024403479990121e623c9c8090f251fc640487f0802321a4008485990d221623cbc8690f2d212e434884a90ff226c44c483d913620f2029c8af00a51fce45787f290a322bc428487d916e22d242fc8b710bd1f3645e87cc8f0f22f43c3485d917a2172427c8bd109d20e645e88388fff22f43ff487b912a229a433c89510cd215e44a88568393) (q (ReplayFast.packedGroup 6 0x125c2208db18036121a6cfc87b1ad70bfc3c283c10d71357e122937e9a4b044c0694d1582561a942664bcf801e0bfa5e5c3b515b51fc65e58bcf0a8a28923dfc2ff0fe21efa402c7e91009341640a83f899d70f345824cd3892e029c2948484997f1e244114cab802e007c31b4ca583be0352649c7790f4d32361f483eb27fe3294a4394811a920c541958c8d1926368c6758db11b3e334ca384c93991a0cac18a8ca5290e52046a4898f04d6324c6588df71b9234ac204869d28e2355445086170f8e17348c68e0499270c544c7826b080632ac6828c9319e21a74695871119c61ae430b88a10f8e46342e68d1499571d0c317874b0e460c543a88d25197e32ac695918d0dbe35aca138de0995704940188cab28e222a43d69474997f39648c68cbe9a4b1d0c317874b0e460c543a885e70dbe336434e8cbf1baa34ac3888d5f058a2d1266cc6b719a722a441091c0991b0cac18a948729020fb41f38e111a4233646e18e65231a3a3c66994171919334e0ca9484994b329466c94391d293296a4394811a920fa43a1875107ce520c6528d1b19a6397c01881250d3a500c6df83251bca463436f925c994b521ca1c8d25194a500e1959402a91345e4143548787d20fac19793aa9a4b089c1178cab040a0d6c1f487430ea20f9c69286df24b1521622c9264a4bb497435b929102a1520e65892bd1c155206a4085b10b7238148c68cb0a90338442d98cd9231a3a3aa3fc017003e0342a3ec6170c7151ee00d80d0a87b00cca1e5479802e007c0675477a3da478c31c5475829e066466254738c2e18f41e09234a8e31a748ec546f8b4216a4326546d8d26181a6a6c017003a3532a35c6170b31515e28e847ca517171487e4e65824a35247324df1813602746aa94571be11dee015841b0ef601f24c7d28b131d51a640c841aa8cf0a7c40d918f24954a2e1f583ed051e004c1f583ed25160a42a32c5a50c99518e0098276a8c31694322545f8b3a1694324545d87d60f9ca06545b809a065403f545981360302a2bc3e907da0b0631580b10581515630b87c6a8a7186423d545189da4572a27c5a5090d5136a23944ba52222d2a24c1250d3a132aa23c5b1063e5022a22c4310996510e424882aa883142c6274949928a23ac2858948a87f181436e45bd8c3e4732021c5bd08d2010aa1ec08d2877006c067543987da0f9c346811305d94df69be81f2a86f066c03f5435892e46ba215c5cb085550ce29491cca863016c221542f813a0312a16c6870c9550ae01c846b084550a61e08afa9a9b04640464d4987d20fac697c13d0d5e0c4a693c039084534961f683e70d0e0ba244bc8970ced263e4c7918d1a4e1d0c3a886df1a9a263c6958d250e961d0c95e8d491a5e1c8ca13c2c5284b1c445a2541782160b9a695c3e907da505a66fc2bb057232662cf801504ed263e64c8d2f284e349c6958227045e0fac1f3898f19be08140f489f913fa0d8c4f4498f9932509c6938d2b131e1d0c3a88041230a1b7c1f483e724b250940b08988a84f0b241619426a84b0fac1f38d33961e0d9457b4d27931e0cac1988d2f1a9a349c66f9425193250a49138d32a85307a434f8123131e0c5420187850f4e1eac3f4881f05fe48e41c994279a92508c692542587da0f9c08982e6a8470fa41f69352a843053c94886b6a45b1714916541f8b8648b2a0ec09b0189506e1c986172491506622b841aa82f029415c541588a6172c0268430a827112c2e5924aa81f175c221540b8d4a04ac26554078332053a631c87b0d6d263ea018d272816263c6a6940719be318ca07869f05fa50463f488a10d6d503ea01831f1a4d501e6a683e907d60f9c9d58041280e349c13d83190b7e34aca06d4050711502e2d68274a30300e48c054098d3e1adaa00c11905cd318e1f483eb023a048c1858d26931f5024a0087430ea2501c4c786dd07d60f9c1c38235044e16fc98081b4931f5004a038cdf281208d43a182270ea20f9c69586df0b7e09ec01b8c63036606544b28363131d5026a008b86a80f010413d85bf170e50163a187510db950063a183eb0ea20f9ca018d271a9a0c7c18c8cdf1a564814a008388a8070fa41f593fea80316fc36e53ff861a0c2c2d0801704f54ff61c193fb82d206da997c059051d2d863af8a0f849e4cba356ca0f16f60f045b046a98d5a1aa2249c0dd09254b260c181b48e2f4b2438b53f9809600ac03f877b082d46a611e813723514fde0d087b510de16129fac1db0e0614ea9f9c7630dc14da63b686e081c3093403a936881bf037c070802284b715743b6825aa7e307340e580850102008a982d30507f14fbe0e193ed8dde0e629f5c6d306b14fa63ac85430b054dee128937aa7cf09442c253e58d8605ec19f53e392ea18d44b8532b87824caa9f0d16f00460c0c1aa53df8caa19d29eec87f0f814f6e78581971ffd481e9038c2ea7ab27849228c46a7a34f449ea4a058a86152450253d18a1e4f42283c18d0a0d4d16126934492c3150c4b053d98dda4c829ebc24d03454f5660593d38a1626fa9e8c50913b14f3e0e58204826f04ec09b823ca79b135c2b153cb899e13fa9e4c9cf0a92254a9e3c16d04094f16236860e978f1bbc3768bc6a7870fa40e7823ca783073c1d553bf80ea4dd29d1c17b27454ef619781bc910b221420d53598c420af2981c2532605) (ReplayFast.packedGroup 6 0x34640188123083a208c3d7814f063e3a4a262c5730ae25414a75427984f2397426e94f71a3109e65098e4504f2027466880970016349c4588e090b6e53aca6984c51a32058c0b38e7329e213bc715840d2776016c6448de3019d131613c800f00063a3441187af0296077c2624d6d8b3e0afa262c13f1426391404f8d6d013a3344a7594d3046e15cc11485751ce606d427780331c56016c21f8089012909e6a758237045209e468c94f71cba39cc26281b4a9ef22c470480311d1a208c3d785730ae210449018d9729f63a4a262d4d30ae615d42778e2b08ca529a13cca131c8a349c30a88b11c123a3440c91a108fa16dc20394eb29a605a40b384dd1cba39cc26384c509de09e4715800700561f1c64485c72313016c9094e8d9a4e22c470485b71d1a1052458c8b11cba3a4c693862f142639143a487410e9e15c436e918909c23a0c390851d0e1e31428c4c8b11cba53aca698237045239cc0da84ef29e638aa458cd271d2616d42058a131c8a185420394eb29a608dc2b982290ae2480c26f8d971a3209bc34f8123063e136c74181b5116253cc45088a91c5646843e387ad085246240a754f38ae615d4a7b4e8da9e239ca693d4f319a23a34a7595071a4d54068e9881e9a4f3a4ca808e831a4e38242dc94f319a23a342b985711a325424a8584112406365c739812324ca53c6a7884491c55542ea808e831a4e139aa32c59d28c9542618a941e9a4f3a3427084db1a4e3972a80d4f319a23a34a7582370452540470485c1236e542423581b4aa133a34a808e090b8253cc66891b71ce6534c26f8e5d09de117471555018a8253cc6688e8d29d6104ca80950782d2507aa80ce091d2615cc2b88d1909d200c48e084112406208c6cb87af29f7048c18f814ea9ef016c230843ea9e73a34a7b8e8329e63a4c5098e45013a53aca6987410e9e15c40b4816709c213747048e5d1ce61b7401785b923da206413c84c7185509e62ba857329a613bc71580eb1a8e09ac5098e45080e1de40238279242553ce74985730ae2346401694fb0822480c26d94f31b2e38240918de1238153ee7498d19005a39740928d271c12470441187af029e0c5498c4d27a9d6534c11b82290b8239cc0da84ef1a4e118471554f7a9ee00b40178d1929f63822a7bce9329d615cc2b894f729f6540472e9505826605a426c95038b4206f2a80c54129ff130c27154fd8b4e0c3aa7dca131c8a137c72e851d0e821d3c36e94f98ae230aaa7bcd1929ee489c70454f783d622548e08d97104653a43d78e5d024a052a509ca1329ee3972a35c2c728d553de2b985710aea1214241801f275716a426c4de19bc2208a509c5710aea284c8fe8cd09bc703cc20c4a13891653aca7b8d19295a3a34a7c8e8329f635b43a487410ade08a4118857102d2058c6f183ab0e2a07bc3f88a1307260ebc6cb8a2f27560de420054fba95a53e43a487410e4153e6a7b8d19295a1024746848b1ada0b1c30b8de309c23824749923923c64862245c5710aea02c4315848aa9ef04fca7594d3046e08a473981b509de38ac23294e6a9eb1c1c2b154f38ae615c490184dd1b2e0c7c68c54f18ae615d42238457087e016c64454ef8aea27528bdc0450b8a45eaa76d29723d953aea6987410ade1d3c73986dd28a153a62b985712971539e2b985710aea10f421f85a50036122aa72c14f29c34a4435c49e3845208c42b889dd0a8a53844af49df8a86273a4acc95913c6276c2a489de93c715142a389e2a9c708a411894e182da0822167c0dd059d537e2b785750971537612394dba992160aa6cd2290295535e28994d590aa206aa69c7410ae61d3c36e8c22a9a3080c06954cfa30e06d2a66c5730aea305aa65d2f507f1532696e8676a5eb4bd440854c780b200d40d794c18232022aa5ad4c119a23374a5794b5195d53162b985710d2e1a7466194bb82661362a5ac315295216cca5d832f1952328ca5a869f28261adca61c87b110d530666894a90b661d043a78c970062106c40f881b10f6463c66e86dd282652d465494c1170e0c9c65754c1a88e0cac65154bf82624902a5ed3c724b152ee18a83310656325c66e8ca30062367e34f812308362064411881f0fd21ebc6cf54b98822480a93fc11924fd52de19a82fca96b0a7c62e94b3806e46aaa58ccb901d63272a57c5c3037952b62b885752957187c24154a98ae615d422384590896317465c94a780b610faa09c5b30ae615d4a098cb901d632742e685f3088e116421f805b18b9157e3b3855ea94b022417854a38e06076c1d549a1879a0f044d054778b72228445487e91042469c20d53138c2a16dca3b496180ca4c4a4acc95912c2256aa50c76b0dc946ee3b291baa93f048c34f831f029e485e90b82fea93b4e5c2f8549b88aa16cca4cc29b0be5525e2d886b6a92b0e4415f54938d1a192aa48c2d30525515e04e9456a91f175c220548d8b520afaa45c4cb086300342185443a88613228dfc32703d246faa42c6210c99520e3108648a9031a3432454758c561222a1cc09d0181509e18a86b6a82f027430a847aa7ff172c229804d085d4dfe193947103d222a43d691bea4bb185c16392489d2b0d0414a4e8f8df21c8a732c5cd2769397e25584409cb30d041874de5909a37863d7814e9bab112420d4dc38e8a1cf439145078daa141a6dfc59f0b3a)))) (q (q (ReplayFast.packedGroup 6 0x8a41188315065e4f1c1d587f108121a7435b88a1114a1f1c8f085991d191fc62b785711bae395c6c7871107261fc26a5c2791a9616c474c4d4b84f2001c68f92b51cc6122c6b78e2f1a9602d42b885750906184c2cf93991c1e00bca34840904da1f1c35293bd1b314e6624584e11d0e35bc3a487410ade08a4118857124623a64390832f075637a41058d9907261c4c3f852b5808238bc26f8e271c1e1a5c2d085b3005e3a6494d8e79862a09ea6a5c5730aea17342e58d4a9c5f111ca738e2f089e39e2739c8230f325162502c56f0ae2151c5028b3c9c9304ac17f4e3da72e106a71bc56f0ae2158c0ef91ed273203126e0ce731035292e08c84bc898f116444c4007898e292c71e8dc1000e09e472485af09ba010427093d323da509440f8e371c9a21ec34e92b4a84b131c5258e3d1b82392430a809d09c24f4c00382790b5e15bc2b891ed104620743cc91e1018a18f40ef94f4a7a71d243a0874f1c2a461c36f8723284a3732749c5cd00960a741434007805e001c2708df4800f00bc72486150012001c13c85af09ba13842bc8dfb1c2a1a743c787111b9939267498e49005e48c47074e499c92027426e8e6304f213849e98e0f1d32208c40f85b30d3a1e6443d80c50d6e1ac41e98de8a7a709e42708e0f0b6647b2749c3311d25352e71780eb1a953a4e05a87410e9e1b7c3a48741045208c41978de908020ea492c822904624f1a6e0ce3d149602d43a48741045208c43a78e931bd2461c74c8dc10dbe10041918b87065e0ea4a5e533f88b2519a749c4c7149638f474952b58d6e0c541394e9385921d243a0856f0ae61d3c2b891870dbe1c8c2b1816322ba376a72ec5b30b62385271ecd031495386631082be9a0701048d54cff823212e2670c455083531e6129876107f2464492a4c07a732106a525c4c7180e292a62cc26f0f8e1a7c6914c07980e33ec13c844b084a33ec01782790b66106c40d918f175615bc2ba85ef0cda12dc25e811908dd301e3a0874f1a1e1b7426d926309de3422525ccff149645ec67d4a4b84f233fc5258d03005e16cc2ba857301d633845d591ed1036463c62c870718f2347c60385f298f320748f085b31cba46c262cc4c70ae215bc1148231016a31161028562980f0a74a598c60949715cc2ba844708b210fc02d8c60898f02d41148231098e344c1038a4a975715cc2ba85cd0b9633840758cfe94971d042b7874f0dba53e44eeca470a8a30c2278ca390a8a303a263c4c709e2277426f87410e9e1b74525856f0ae653e48ae8c3102c615145234a4b8ae2394c28e8c2a93bb27743a0874f0db9277613c8e3d09be38dc4ee8a4b08b6113c63c94f31c31292e2b785730ae230346078c0b27a615140b18a3893bb15cc22e8e1911b313bc611488d8b2e164ca45457b81b6094499f80fe817f01cc05f45798ae615d42e685cb0a3f34dc0758dee89e3131c13c87410e9e1b744468df51c2a37fc278851f1a6e15e469b8dff046e15bc2b9874f0ae2311462788d909c6142c90189dd1b020d640d78bab066e369a2bcc5cd04d616c4203851d1bf6389c52586970b4215e228fce151bfe16c420385730ae215d40758def0b96147c28e8dfb0822480c7138d8114961a5c2d0826f0af31f1c45086b7062a4c0228fc2370ade15cc3a78571188a313c46c84e30a16480c71389dd0b4e06bc1aa9260891f15bc2b985650ae215d424744f184f237fc04e840718b21d3c3a086dd0ade15cc2b285710aea31c4013845b1d2634dc0758def08de123e6038c0f181a302c248848f0af615e4290851f09e613c443c4e939bfe116c70a85b10ae615c413585cd053a012c2f98883110e45e43bc887b1cca138c20892031c4e360434b82f70d6d22363a787410dba131c13c8d31111939b62b985751a8203ac7114e4180b20242698c5b30b2a17342e58c85005e15cc2ba91ed103e21ec35887131a6203ac6e74c858ae615d46a880eb1c65223601785b3080615cc2b8888d1c9a39fc8f688192342321427184112406367413787c71856292e2b785730aea11cc6208c3d0a8a142c525816329dd389e2b98571297532162b985710b2e1a5ca2b94bb1ccd223601785b323da207c43d84e30b6615cc2b8813309b21a5c2d086b7062a06f2263c2790ae615c47208e89013a16c474984c71c06321472b8411240604cc6ca8e6d09b21a7c22a85a125360c544464c859c82027413c8e891d26131ca7f4889808209ca263c2791d1216c43a0874f09be395c36e8e6d098e116c2278c8529e6389a263ce8d080e15bc2b985710aea498c2778e2701d653cc6a28c8504d6012c14e85f3110622243bc8791098e510403f52638ae6308a749ce8d0002001401780271c06321426f94f31cae39b4713869d09de113ca224e8d8ae615d42e685cb1a8a03ac7134e838c42191a739d18f0bdd39761648cf49c8b005c9314e2ba83a4e6420e4e098ae215d48fe4de388020d545cc4d97821a022a693c0510ba210ba68cc56f0ae64572644c13f09cd284e6198561148509e613c819129d522c636e915c899b1a7c2dc831f0d6d13160bb824d0a161d6495a858084f3284c7228d270c2a22c470482791d06131472e851d19123a4c34e84cd001e001423e8cd1a38a1072644c615108e2124419881f08fa000c20e44c59a4e22c470485730ae210449018d97098a) (ReplayFast.packedGroup 6 0x4942d9803125361adc22388a901221eb48f34ce5806647c266bc125280d22368c48d3b00b208dc3a782f3111a0d5414a4c658fd209bc3e382ff0c265252446d1891a7649846728c85063e32142d88d3b0d3e504444647f18066042c04745798bce171c2e685cb0fe22f248c48579025d2eae8c48d128af317342e587f1179215e418a85c7260216846428325063e251463289e28fe315e418a85cb0b9a171c2f387f1053e25140978cd724262eac6c2831b1b9d335e097813f246215cc2b88013003a09ec2d084d909cd32f600e830e8fe31fc403382370e8208a43a785e719ca04fc0cb81b50dba25ca654c1e91295319669d8c5986820c3c00e8e949757484c74a8d3a93c715cc2ba8c648af3172c2e685791cd9223619a83411b0a048c17e45798b9617342f38c85111a15e4654812e911b179c0978cbd0b9617345d5874f0bce1d0436e8c590b8e04fc4468cd709b615bc4f089e31d19335e11b8229036a0dd4a7992611a75223665e85cb0b9a32142c685950d6e22a43d68c51024a053c01685c521fa223265ecc590b9617342e38cd719ca04fc0cb8cbd09ce2f24a798d139a76016474a4ce58bce04ba66bc5730ae2179c2089203025e32f62e585cd190a16342ca86b711421fa42e38197179232a42bc94f31a7636149308123296d32a62c6859508aa4a72650c13f025d31662f38c59025d31966c280eb1a51316611b8229027e06dc2e585cd1cda25140cc874f0bce1d04372856f0ae651444ec4c518ae615d469f80eb1c392f262b9857518ea03ac6324bab8e821d3c2f386dd170d25162b985751b5603ac69648d587520afa446c5730aea52c23e2d1790f191e3e05282bc8863467c21846b18ae615d4a53451da96a32d2097c12f0a3a1ac495e8d1e8d6318bc09787410e9e1b7435847399a1252e467446b19a3e348c3a4874119ea1c8c3888c38825f147401e812f04f21d042b7822904621d3c2b884dd04061ac4a5685c309c2507c9de83150662158c06a8e5d0dbe496c20087070036029492c8deb1bae354c6e9869d0d761024136861911421f1c2e385cb2426373a358c12f0a3a080c338c7490e8215bc2b885c98e46158a2ccc44f089637fa28ec12f000e325c8c382790a3a335c2d784dd198610246548599193a09ac2e6829b19ba53142708cb52826220c3e3840f0c2a32842458cbc8b3332a426e8cc30a8209e43a0856f0ae61d3c2ba80eb19721b7c2cc84e1196a3324a5484ef1816311c560846f053e04644a2825122e5166666e94c504f215d42b980eb1972147466b85af0b96137466184090ae6138465a8cc9295213bc2f788d51106467c421888d0f8d1476a5a84e11969103e13685af28a904be3a48741081e1c84207812f0a3a3a6474487151bd5147628e870f0e2637a228ece870e223772097c599081e001c3a0874f230e1b7c28e8ccd1d0e2d142e490fd0b3e04bc6b482c51bb917266de82370e9e0d5c6a28bb1066e3654098832f26664ef228ec7410e9e461c36f85c90ce21ac439c878f0a3a375c3e28e668a3b14745d58e091ba52eae3e28e091c991f16191816d170d1e3e6d98e090a3a36ba39cce2702da540a358c57118a119c62b88c510ade29642a28c548b9315bc11482310ae2082c62a8c510a8a29622ccc40f0e921d042b78229046215c468f8d131a461c843878c2d186615141048a488acb044c04a440f8e821d243929492837b05b40694007800e52b40de8d4b000e09e43a487410e9e348c36e840f1a261c842cc440f9a46122c672861704da2eac2d7840f0aca136c68484090d3a1f1c4509427246115962b9857119f6139c20192392406206462c8ce8837b09e46a585af000e122c2b88575037a1e3c26e8d311ac215946ac85791bf609b4163861708121f2c45f882705961214241801b0b4a484c6f7844f09de1df41498d368acb09e40038d4b037a1e3c6b08d310aca122c6b985af005e115420d881f10f6122c35887111aa5159613c8d4b0b5e00bc00381bd0f1e34c422a841b103a478441187991032465c2018d610a821d042b2874f0ae209b404d82c70c2e497406088bd283a18e43e386dd07c20e445e481c30782090c33786710b9207cc3e287389ac334c426e85af0916165c34b8d67005e115420d8819232e358434e86a51b3a35cc098832f24ba0e441884d618b5e00bc2458d6101360b1c45e87071c6d34c626e8d311ca61a7473f4d6789ba37ec34e8e149a6337fc2458d67080616bc1368617247220643e387f18b9a172c736478f837a09e4245878f1ace35640178d690b5e115420d881f10f61fc46b988dd8e1e1ac23f8c6971c4e358434e87f08f1f06f413c848b0f1e1a5c7138d6f0fe339fc3f88e888f1f06f413c85af0e921d043a787210dba1e3c6cc8d311d191e3e30b82c704da16bc2bc8e031c2a1c3c46e878e9b33100c30b826d1b3135be30b826d0b5e35bc2018a051d1a395c34e8d99a4ce48e26b7c617058e09b42d78dfb0af2380c204870f0d3a1e3a502c40328d6478c91c47f18b5e38546b9802f08aa106c1638617104622f43cc941d03be28120dec0b50e821d3c27086dd037a39fc744856f0ae608c4a7c915d261227720dec74f0e821b743a484e10e42122c0de8d690b331c3c61c41bd8e921d04270872109be122c13c85990b8a06f22ccc617058e09b42d780b50e92)) (q (ReplayFast.packedGroup 6 0x25226ac55709a9546e13f93e4aa331cfc3a6943e907b109c2c2883d2671545e2d385a90cd520161b58b8687b720141ed551586aa0d4c0c48292aa27075c15e41a18eb2051c2a481a0a36b08ac8da5511886a13fa0b8c03b02e152760e7830107510686120858110de21b43da91f3293a0682a87c5d30c114ace73683c103864e7a332c61b0c9119863328660833f4acc0cf550d87a627f226ac4d51b2d4fde0ba824d06c24fdaa85c169170d1046208840d09fd1abe20886af0b5503560fd80d4a5e320fc97846f18de2071c2924b39967e142459c55098c9e1412268c4d12475541e2a084e2aa0b13448de55038e9a4d0421e923b09ba4b22a7fc1d1040d53ee078823ca9f3060c9db483b81ba05ec21386c3107553de0ba850f0eb24d12a7ac3cd140d53ce2ac9316a9e31e8c40054ef803e007407854eb86024742a73c18d06b1537e0a383d327661524437886d0f6a47cc0cf82151a25534e39f874d0db924061268249120153162858ac0a97b088429d483b9076125292ac549079a4952961c175268944963b092c295f31d742c2457d8eba15f24fcc9f9079a2be2796d1251e5952ee22c8edea96f143c5ec54b58e121f32a58c5d10865450e0c683569173143c9f3489b9e9244dc226914290bf09141e6889a901b217c406471b838a22e438d513fa27e3d0479884491e5144fe89f912908a244ca89fc44d08ae44faa56c147033952a63a3873f0e45527610a81f2a937427453547198eb21c62925d24b272f4e5c20a549598a627942858c4a950f25c454c8365150d52461c28092a91f23041ac548b8c6a2fa2a38c63518050eb60ed83aca8cf0194149545d8c6a2ae2a2dc5cd1d26515e3e785f09e5b3cfc7968f229e673ccc7a5844b1e55504e125850f282550ee009943aa8ab2bdc1ae8b0ea8a30dac531544593122cfc2858b38a883094ca0953f7828e4fdaa13c42709ed50960968170a8371584069541988a611648945255a4aa464443054138ec24d8443054118aba12f2063c13709b1030e06380030185502e233805b291d2c16236809295f72bec1e383af16092bee57d83bb1621501e5318a71076a29829f7c0a501a14f4e5978aff076a2c22649cc9302a14efe1d593c103ae03523e2c02b08b2012c74987c500f94ea612b8204a73300c49c9c69f23c94dfe1658e92a683016c22053378fd20bfa999cacb07962a6298ec69f02460bfa65fd49d08352a762638cbf1d2527b654e83d513d94b060a8800f01894ad60918c5693d329c44f483cd14c54a7600d82bc9d2b16842ce83411d2a007418947f78ad61fda94dc24926814876121921c917f0b1c45f48bd8b6e22f246ec5b511b9498e01891ec9bab00bc6ea5239864e51c2909c5b526fd480e2a193d881c3143c07051f184924efa459c3bf11651c661dd871891770c7c45d48b787da22da8f3c5b70829356609c8d5899c3151467051cf805e47b2628c5b318a1229e18f88a6a3770fa48dd51bf8b9a526a8d8c02d237d46662db91b0a3130b14a0d517387aa4cda746c3e5239d0abe16382ae9ac30cc46b04e8787924c3a732c29d1cc939b61e093ee9cc7091498e4e5d84c247aa71bc40324712206136888090c31d844304e2f806e46126a3c7692581123e2478d46898f16cc26342af8136185c1574e278b72506270ec5290911382636a93a89bbb174c2ea87529b9f1764a484d998aae36626dec583107a12526ccc4cf1b2f074429d4d6f80c610fa6b4c5db0881017e02f823c9acf17341434d61a40a16fca2e4d59846208bc354831091bf0914127824b11bd198633085aa9a97091c3b09392915f1d844574d4581b6195424a4d4184ce1dd42c54d3f815e14c42444d3d814a0afa69dc73f0e8e1c82698c7630db934b612c84009a3f0e0c0db4ce1838a3382689c24703e5338612381f4993b205487b4c859c9a122c6b94c578d3e0bf2628c44b2555302e42184ca979313bca054a4b8af217ba458c03300b2365a247cd410bce22c45258d37091e04ba525c5e7179216cc28f844f0836206c8c788b10a3e113c2bc856f0aea17bc33684b6946b000420d48b1946a327428f844f116234dc2d985e7000e00b4670881b231e1094237856f0aea292c2bc89e2979300c40974a358a3e10942f388b108de043469b85b3089e15e42b78575082a206c8c784bd13c719b42f748b18a3e1d043a785e708d622c426f8d3f0dba13bc93148b1846e08a40da87410ade15cc3a785e7116126660cb8952891f147c227813f0e8215bc11482310e9e15c42f389991a8a123c69e8e09193a081c0f58a350dba13c24ccc51f089e1d042b9874f0bce1b7460584db09de34fa247c51f18ae351422787410e9e179c36e848e914f048c34f9199288d2236014945a8a3f147c2d88c848a3f39b428f840b190a344c2f3812f18a222345e48029027e08dc3a082290e9e116c0cb81b50dba26fc45383152841229e4cc832708ba373a28fc51f080622345e488a7103e21ec2f3812f027e321427385e7025e15cc2b884112406511c4f1451f8ae615d428f4c51824a048c68f8c510d5e278a694c11929bd347e2b98571023a049426c8c508d6311943584d138ae615c434e869f18a2480c4f1488d911a16745d5c03704ed22362f391891a76016444689e329d22eac6288945025e00dc64283251a26489c6f74d138d3a) (q (ReplayFast.packedGroup 6 0x15b42b4861508ed582e0cb8512885715b42b5842aac13215c2894479813a11e2b03c1eb0a9958168d08862826704cc011560384461402b00c04d08594cfe8c68cda85fb1a9417e48518b9a4cfa27bcaf910a213daaffc76d24d1054e06e8152abfb4c042ce9322a24b094c89255fb806e0164047547587d61b2c3a95085816251d22ffc0652bf517e62ff85f90b553ed6842908708a63b824b2cfad1f6a112c7dc48fb91f601d44b2491b932201cc48d55fb8bc61102471c07900ee238aafcc6d10a0957de4f7807312a14e7e54589a380e6268a9aac1c3273e4d52afac6ab0d4e1d4aaf9c5d9052957c6120824311cd57be4db893100e62a7a0fac24307aa02f40fa51cda39a1c0431583aaabdb093caf5c3cb22cd4c5612793149b7705740b580e69b6f36ec6db823cabd3196413f85cea6c31d849b055e78ebe4d861299360a7231b1c36285aaa3e3093c1b2939123e157968d995d6abc7188469e55e18ede0e0469655df8ed64a3c36286dea5cf093c97355dd8d960df49b455db8706183aaecc37d2649575e36486dcabab1814a505305849e01cc973d30501fd0bde17b833ca3ab4b9c8ea55d18bfa5742ae9c7451a614f9e3ae93e6aba3180c06b55cf8ec61c823d2c65501b61e92ae6c6c904ce0e140c193a71cba06dc01a95cb88ca56e2ae4c6c90a09571e2dc87850d3e5382a84c43d2a1257162ef8752a28344d48a08f4282bf1db42c5415582be05541f680e7047a07349a755c3a49a0b729add35b06b15706127916682a71964249815305a103f698280fc836706040d955bfab7e2d9c1e58b7aab7f0f0c1e88bdaab7b058c10455bb9ade06d2a30c59d28c12f2e91182f095b32b645e58aeaab73016c047471b84860f5405e871aab6f189c24146018ac21c9a2fdc5fb0c02035aa47c18d1c1246f49bc948eab6b17fc2fc80d6ab6706041c74153907e1f920a6c153000a0532ad8c5d708ce182aa79c5bb0b4a18749088608a9bb1d74a6e54bf84ba05849f882049bab16dc6ea52398b6a48e2909c02d242551ce19794be915b098445653398cb24ce2713c02b1c4d135637d84d4a8cf1bdca7944d18d9a13428a1c6d522854de62f19466a35310348d447bf84de1efa9b8c2c528e50f961f29378a48f0fb49b8440b8816491aad7cf971f26112c7c855ad8cd2197417455ab956e2f9c1b18ba6a61f4c3c57c5579aaf22aa2ad4c16909d52b065608aa8aaf32e841b18bd89ad312746b4467b8cf655e2ad3cab72b4e2f9a739ce730835067e126819e93bb277461555a786de2732ad2c52d03b955b6584956d1401568e0d5823cab430ef4529559f886a3822acec1a30f731ee41f8453b845614eaacdc86510395666057853503b9565e4f88a8d077a299a94cc5b900624a6435d55598d065562ab9d573155156560b092372751564e4d5850b17bd4b7e3ae92df0ce95316a6289729a0b1d7c1258d05113d174e2e995918b7e182aac7cb07115e2c6aac6ca93115e2a9274eceb305363a72542c96b152a0d94542558b82d206e276cd58b1e920a6c76c558b853e0a6483255899e16414487687c521fd543e2df950eaab35564a545587952a22bc55955339e06412414e90e08cd7176c24e866a976f170c3244a2194422eda985d5352a654bb6976930aab0b3aa42258eb2a28b11642269144aab3170c33252eda5da5562a29c09f28a54836131925680a301449064aaf955e142c4b5558380564e4aac0c02b23c91f1614e87c4aaff1a7434f8ef6aafb0034932557b8d3a1ae2abcc5d32aef16ec30554db8eba536a938ca6d24e2298aabad04d21f20a747835573958e143c4b955718bda30d2898c5af0b6e44c2ab7d16d0375555e01891e4976f2edc5155531aa6e289c58383bd17655326aab9530a61f1d74a6452f58ebe4bd49874bb7976e0ef45855537aa6e0f241d98afcaa6f27fc1d88a1c9a6734cc4c453498eba09349a45531aa6e54c2ab6c3b307922bfaab5c3bd1769344e0e285451a2555a63af83f8aacf14149e8457d8afa4b7696e8672a6c34d8487b5565889a3edaab1c75d2691556e12987610b0a46449814a21aab628841d88a06aac3065c7f9555f9312143c58f555da5da4c2aaadc3c907662c02a89d2812a26496aaacc75f0ce9102e206840b08dd555ea9b824b048a256a09ec13d09cd200e9d9880326a92f469db856294472f441da83cd14452f4652c83b317a155263a695488933188c24c8482aaab1554390530983a24c22aa9c16d041955462a78d408aa7154c98b551daa3a2fa2aa7c5510e41549e1809527075152c602894b0aa9b00cc046554b8eb236f28a0c44d2281552624e93a6aa8f139caa2c4eb099e158aaa1c3bb143955067da84531f71392634f8e48aa7f43bc87c844b21d10cee0ba833aaa7b176c222553b803a1112a9cc4d30a0554de1298247049a253aa9ad53508aa116c7875535a20e115c78b5533a22a441422c8f12aa5f38249e855098bb610f29eac59d2a5d4f469e893d488231044a845531935e09045155247a48e176c237552f8b3e19aaa96c5b70ef554ae05180a1047954a6009801501e1189631282bc85eb0bd49d14ac1958e14245605503815a08f2625c73f0e9a4e9c2c585db2a05304e62585091825549e1158354aa4b1abc273552388b23abaa90c0150579547e2a18b80aa3b151c5f04095807a) (ReplayFast.packedGroup 6 0x91c99056098bbe1b24a1855d98a561c12299c53309d156de30d861d0ea553eea9594fa91ef0f2447b55918e3e13aaa9cc6cb27e554163b186e4a9cf1b24a9c54c58e9a1cfc3724da38ede368a0aac25502aa06daa57c4d309cd5266a628ac6a90f1b2436a838aa89f1da474754438bbe1b2422254378a52158a9c1c5630a52139a206c40d086e54142d553758d3e0bfa954c02f254f16cc2e68cbe83c7078c0908150979f0e4c5e782b080a7014c3bc520580624aa28eac18323471b242814283838a0a0a8c1c2470a8a160a292c85d042e149273dc5ed0eba143c8ea4e79830218ea73ad2a7029939be7378e7511f201e44704e7580ee01d44b14e6f94ca2434039897e9cd31b54a734e4f84be06ca71cc5cd293136fe0258dbe9c3f510ca0a4dd98b7e48126dfc299286d364608c95fa9ac71a4cac840b1816218ac15e4d49ac1220aa685c0ab09361212662c52f2b6d3296349860e991b36fc24b842300260054a27844098fb125c2204aed8d2613024fdc6cb2bb10b06162863d230648d2142c76f23450a0e123854524364e0c292423986ca4dd2095c12b244e1d2a095c2831b2208e46858285016a04ac73a94231ac60fa4113822f1bb2081416181e9072627ea141c239082635242734239825639d4a578285025639d4a118d631bb20b0ca438d910726263c11a83e90472089c11783eb06620a0a142c12b1cea4af4662412b825639ea141caed066e36da095c5b708060fa41f6812b1ac60b0471c86151a5633140178e37013a206440f887b0506342c14283271bb10a1630a898f050a36446a48e4f0d3a1ada142c7e904d61a7c09187c70ef20a1462b4283931e09ac02094871b221a7c3e385cd1cde1adc2df8e78825731f4141812b1c9d31f62db8d0b191a38dc63e8e1f1b21323668585b7082632346c891c118fb0c7c631c69f18c528166528784850735246c8869f0c2e16dc201898f04d60a0c662918d1cde1734207859b10321fb48f6918b1bb10a0e50284dd1cd104ae70f8d910d3e130c0958c7d050638dc87e8cc48507185c2db8403131e09ac40c91970f8e1734737918d198a026c1578283005e1de270fc6170b6e104c201898f04d6521c6a48c8d1a16393c017809b1c6e049434e88190ef2465c3e38283055d31f6727869d046a1d44281859d18fa16fc7374c7d8b6e100c4c785cd081e2064263841518fa111c22594311c3d594e2d385a10c1959463548312ac971684322563989d6387427354218d3a0494a10413384ae0822080c035026503ee07d82110201540e11382350369500e11583a8a8031d6c0e285471abd2d8606d8b60a5b7036c96d8d44a6871b3c1ab8359060a0e3a97fc04b0b664b7622c877aa53b0a4414785a5253948761e892e49c234b7495f4e0ba2460b1c8414e058ede58e26fbc2b90152540a6f8c27f01b2195c2e7933d01fd0bee34f839305f537261c086e29b470dec6bec6cb0dc935861b680730492051c9a1921c9aab143c2c24cf7970e0db455b4805900a2732658c75b18710bf609582fc985318d46144c6d98da2cbc1da8afe98db0f2c1d88bc2950316dc2d985b922a129fe2dd864514eb16942cf860894e7167422146078b4a167c3034a5b9c124de48a14a15a6ee08124f5c0450b8a108a3a5c3e714e635f44c7874b1b460cdc1f483eb1bee29fc540964b14bd1d2e1f683e705ce044c5398d7d1ac233dc7088dc914b61d2c3a18227045e32c410281e913d60e4c6aa94231c161c8c38882c9165d27ae4c783e907d627ac13f8a1494e737c4a018da294b70fb41f38a5b280231b252dc98f07d20fb41f38a5b25fe29ca52dc98f07da0f9c17486931c0a0a7453a8a5b2c970ec46e452ff853a0ba43498e049bef263c14c829b18da38bc7024df1931e0fa41f58d2f191a521c6fb8df11c2233dc2048125005a0c9497f8c6d2966382cb258dc8a5ff09ac025819525fd593e24b940aac9b00b40f480c4ac970fa41f58d2f290e37dc708921319ed59262e685f091d3092c12788e89ab306041f58753264a0d641ba83a11ab120ee32c883a9d13185c31e4e0380824612666d227199a32842754d9584da026c3bc4ccda366489c7018315231a333474485b91b2a473c631cc63103d01461358050ac8f15bc2ba810d097912fe2b78575021a11b425f539ba736226272bc4ef282912fe34984be9b2b1a7c34e8d9529d2395ab22c261036d46469f391912ad1590e36484feac830e04200466787da199c3a9563f8bae10f20eac1d903a958560199614ac7b060cb1dc255036958e61bd8d2cac6f076c38183a8a3470e148d1516b8d9245aab1ac88b28f907560ea8022ac670e0c0dc487d87061b821fac87d07e914fe0ed853e8dff137471a46fb8df61bfc2d55631899e309a968c5b925a158be1699378ac5b00f4066560fac1e1322b15c4cf183158a60178479238a106a9ded3bd1a01589e42a88a2989315b42b4809f0c3211fa5e2c56b0ace2f1459b83bf1891581623b96052c2558963b595d6ac471db4aeb5621814e07f2b0fce6109ba3472b0ec56b0ace1442b0dc0a701a111e62b6856908f1586626e8e50ac2f0b2c17552d188364b442644091806e0242264c69d0ad215ac26456138ad2159cb095615814e008ab08c5690ad61a74b08841cac271c3c2a55611a5a21322b07c84310a5583642b882a88ef))))) (q (q (q (ReplayFast.packedGroup 6 0x464582573dae7a32042268dfeae7b11442248c70ae77176430557399bb23282b1fc5730aea58fa2ccc5990ae615d46ff8def08b6529c63844f189e2303273ac0311ce95cde01881512452105a572cae515ce150c57557358ae615d42eb846308795cce35c85972431571e18f95c6ae6317b44f9572f9bd650246bd572da38200c46f05727832e066463446758caa1d7497c91df0ce947e606e865923f1538e13e89fa8e4b538c3924805900a2f9aa71d7270a82538ab93c5412e4d5cae0b6965eae53012c28f5727845208c48d9922f1942081ab92c10b2e4700cca3d808eae432f842a18be895632ae42a18ab0ae3f006c047571d8a1251024efc9df138d1c963a4971d0e821504392571d8ade15c4b8dd7191866309c2a38a42ae335c64524854314815c662a285491859547ea8f8b88ae2f16a42d08648ae2b012c026851eae2715cc2ba843d088a12ccb88c01328f55c3e34e869f2e1b37eca748d80ad9f04fc272552786ae0d641ba83108a67004c2ce84408a5f14bc29953478e9a1cfc37049a18eb24d1a4a6c9a1129a0ed44a7435586e6509ca9383550e765b3ab85c3812419568e00a801b015a022c0d895a2ae1300cc9ca570782d258cab82c3e70ee657d261ed3791c1127564ea850b187903b634f85b50e22185c35c88a1232e1fa45e740e981d203b49dd57038b721c3cb80d50108391b3636681870a0114fe0ed870329460ea4058820f0a7d547ea8f8b82a2e302f48b855b3ab660d62b7fc6c90dc13666aeb873b1b315bf68c8873d10bd5bee8f981f4adf311247db56f7a2da06d202fc06300bd5bd630185fd0b551c6e2a3871aadd302f4507549da93a0c048b796e8a5f74bec8e44e6d8c0a39b2b79d5d110e94e2e1ba938aade30f2495656ef84aa08ac10280c9019645b28dac55703a256f242fc4cf276e15548da480d838a4b3c406885ea58f094496346cd89fe3824366830eab8b0004006814e9d2b0cac74a827a8bef153c2c58223276d17d62fb858d0be905562ed95c4803300640aa410180320402b0ac0192c291bee00c86fa83ab00640ea4a15803228526ddc0191b7547ee00c91faa6ef00649bb55b5803256d2aefc0192bbd4e4600c9390a677006499d45fb803217ea2fcc0190bf155be00c956e8cc3006433053f180324fc206fc01901bd4f8600c93e0a69f00649a753bb80324eea947c019251d485600c921481af006406b516f803245ba8b6c01922d9193e00c864e8047006401145ab803216aa84ec3bb21395bb6355852b09b1014e02988189a9715146a556eb82461a7c3df559d84965672b43c67f0d1655561179686aa4b1684a924d55849a355217dc31d05f539ee1268e7aa3231bdcaaa42f784a646420bcc17905ed4c5606d9314989709846254e4f86f2393ab20c76f2c8123a612988e8aa931b146984c8d88ba3232073c01901cd54962d39524a9bf091ca6f4c4baa92312a41ec509107906861e981a08fef0f8c3fb56e98e8a0d62b73c24f0f361e848fb88110b9e1cb41fc52218d9234c28fcd30323f20b423f0c6570eba1f8491056e590260fc2b71c7711b7156f612a95bcadc30b2c17456df805e5072b6ec25926e55b6e0c195c8abdb1d6caf656d981b64b9ab6bc24f2ad14c161b79304adab195412992ecada71bdc39256d18a8e5a2ab67c22308015b363b98400acdf0924039819c8cc7198c16e52b38eda1b72736d2f10dc61b2c1c3480186e634b2348c0192b6a1a422c0c2411cda152440092b310e606642c054278e8a1cf4b3783a8909f109c41c884f092a1ccca1356cb8e4e4af4aa954bf8032042ca5f54778d3e51dc35b55d180321d14ae88d30ad93094cb63c65529955b1616982e8ad87080c0539330a9b300c409294d908352d9e4578b66ad8300e404756bf8ec24b9ab5ec3c714915aee2b184ea8e03006437e87010bf155feabf8f010d4a3cf2028c5d100a15ae601588bc9257091c12282431255039607780e505cd5ade172838c91bf237c1f854cb8ebe532a322c5bb0c895ad6b5a8f0f08a6441ab5ac44d08963c5ab59c5b9083550fe08c82f0a5e31daca1f421184224bc2b58c76f2d5f098c200533d8ede34b2434c869267a173ab56c7470e49423622c908c8b031d642c056ab8e8a1c92b54c24b2ad15a9e1b68b86a58b0944962483d8cb220f2b52c7731a594a161e092849817302c45056a38e761002b50c1cf2cbd546e1af951aa8030f34a00569f879a4ab2b4ec255040a5a6e11581b6ad331464b4bd4d5082d5a563ad92e6ad2715843265691884e4ce26f8c0731be15a3e2a092acad1b1b2c370568b848a07140f956898d964da26afc0bd1abd5a1e1188752ad0b1a3417847eb87260bfc3f59234a39f468440c91cead07073c1d256359102465cb1a510da21a112c88a54038c2a18e21a9c30106a60d443a29402ad033dac1649054acff16dc44c567d8b6e0b1c31c91e3113159ee3a2873b0dc159e61f782f0acef1d14391567586920a52b39c25125bd59c60bb850b268959be1108400acdb096492b566b8702488ab34c1830a0122b63b388acaccf08ac1118208accb089416e537ba6f64cf4167472981de1ca2b31c25502c20822b30c6052c49597e12c8208acbb09549e154ff84aa53fab2dc37729d526d65ed850f1369347e0c18d1eacb31c7c38e8752acaf12a49a056558a92) (ReplayFast.packedGroup 6 0x2fc00889450852064404184731bde5d0413c85b10d6e589c28c4473817e10a40c889451c2a5c3c00887410e9e146442d88550f5e228c35b86b508e616b43708383260111ce0c880110e4a08dc2b78573045215c45c38c47189e05a42778cfb036e0d6c1bf814d101a2fba214c945017e019c00887410ade1d3c2ba84291716274c62086e10dba4bc41c0835b0bce30fc55d8beb0ebe092c1fc880f0fae0a9a214c9451c2a5c3c05f80110e8215bc3a785710aea11b423282790dba37bc2d888db0852313c3098473090637d2214c4050d6e228445487c710b210a42884945817e1d043a7894508da1b724a2c0bf08da3854b8780110ae615d413c85b10d6e228c8c78a4b128a275405f856f0ae6230c08c8948918702fc03387251185251670a85b12e1e004435b88a3231e292c33680bf0ade15d404484bc9187036c963488d8ba21f1a39cc46d017d19c62d086088b9315cc2b88738865b1c9466684dd065a363a2ccc197284108ee11d89908a3b0e0c1c08bd50a1626a211dc0110ade15cc5ba850b16ed02fe33880bf0a3a16642e484471b8e1c94666823b046e08a411884dd29d2136c6768d751b6e369cb9387498b722232338c0bf0b3231a428e823b046e1d042b78573045208c43a786e11b6e526433889451b560a74b9a82788ce31d3c05f87410b3236cc3708011170e08c411d8237045236dc28e8c690b92111c3928ccd0ae613bc33889d909c25c9c6764671846208ec11b82291b6e36cc6e38da709ce00acb59832f10325d0c6ba45c9847608dc3a0856f0ae608a4118874f0dc24a522ccc74f017e1d04370851d046e08a42cc83570b91166605f851d0b3219c42df874f0e821b8434992828ce31d3c3a086e104f204bc14f819512e5166628e80bf0e8215bc2b9874f0ce209e436f8c810b324f44a4c85c5053611bc212851e8ce316fc2ccc51d017e08dc3a082290e9e1b8464090fd0b32378a2e4c4011731166662e8011170e14741148231065e31841028c6b033207a44af451d817e08dc11481ba891f0cac91740bf817e04bcb9c8237045208c40da92270b324af428e8205091e37346ff8c7103d22662247c0bf091e5ce411b8229036a1d043a786dd1a31123e05f82790b324af41149739244e14742e18237036a04bc3a0874f1bb632040f4845904ea0cac36e848e8b33166411497390462081439286711999166605f87410e9e1b743a487410e461c94666856f0ae2158c91397390ae615c42cc94b909cd16660ef9227046e08a4b9c81b5017e04bc13c856f0ae617242cc93d08b9300446c98c811bfe048c22c97368b33489c05f8725199a15d423790fd02261674b899410817f463405f448f802215bc2b9915d1b2637fc68781232e6d02fe05f97390e4a33343a487410ade08a41188571040a1724245c5bf0d0e29d432440bfa44e46cc1149739046216fc87e820507020e0c3a4832b0752179c1ad9749017e122c6bd8deb0d3e123a245d7490022122c2c885990836207c43d88c31b3a5d346488e7f0246065c93248c38b22004434f86bb19d2319c6c981971299166670a869f1b01122eba4856f0e9e15d424585991bfe33ec65a819703d225444a7895b12aa4bc4b64895c8b330044392856f23ca5d3466e8e7f03d2065c4a788af12b502fe223963f017d123e0088dcd23ca37aa05fd73d017e388a245c01118e24794648440f802215bc2b985751716109c5c640bf888e01fc13c963f18ea115c6f7407f888e11542cc401199ea004403f94e91b3901fe0088cf51b3a0c548d980bf00220c5403f9231025e00b420782791cce35cc6488e1508120494136809b2e2a4bac263440f862a3f5203fc3151faa1d2411880bf0756004418a923104f215e403f83151cce33746b98c911c2a102401e941f098e3a5474c88191aa245e4207829d276a1a5c19a830c817f123c008807f2e7208a4118848b040a5d2c13c812f09160aa418a8c8519ba02fc7ea8c90817f07a418a9715005a02747338125081248c470a85b3098e116440c882329b21de43cc80bf1185123e6f58011ae9604bc1938011195e122e18a922e802315c42b9807f2e723684a5c974b025e0c9c6eb81250d3a102413c85b10af20c54016848b1aa609b404d848f0f8e1eec40c80112e2a31ac91893851b9a38dc6f4448f8ae215d430b86191bd252ac6e9448bae9604bc1938315091648c46e6448bae9604bc193848b1ba6027401682790b620c54931848f1faa31aa247d74b04f25c5440c85710ae601fcb9c8da129725d2c09783271bae049420483150ef209ac247834105a64a826d0ccf51af60c9c674407f80fe0c546e38da1064e33b4915812eae9f007c15f4cf5862a33d418d974eae9b348cba68ca0ae9f46cc0974cf599ea0c7c6f553a180264e82ba6cdd91b8d33d603f8da119ea3764097407f80fe5d2e18a91b2a2c3004c149407f862a09e4650812f064a458428f92311c2a112c62888230f263f541ad974b00fe32428b0c35b0e9e08dc13e835719421d0411481b70dca10048b04e2b858e38aab94c5a305294a569e88db6911b0c7c94a407f853e00a403f888d2e515d2e6e38d23032a324266cc69f0b723362ba4d749006200ac630574999f600a463857478b720cdca3b57418ae615d4ba04de18062378440b574583324992ba1c84317915d062eb8444ae7f)) (q (ReplayFast.packedGroup 6 0x330e36a818d0af24f82648c02b129d27d63b1872293db08b41128208925f24bc6488a26925f0f2c1e48a3a91ef08040fd822891e30f2c47b407d8056012c03e478d91e20f54497458d93da0f241e589f480fb01f43bd878d0b1a522265fc03f27dd32e60c78228996b443c22c8f10995f11647524ca3a72208da650c4a10979325e2e0864899230f545ed4c898b6632fa642c1b1035615e2640c1b1035608a263ac57901a131c69bb822898d7043c081822898d3035c3904307a2da0c1a633d455170d318600e84d898bb00b43d687972581314609a818e989f58342884c4790ae14423a1c7510e861b8228ec0af0156147261fc5090a1625a2604c491061d27ee99289fb0baa1832160c61705812fae0b48332971b2e3498a4bd58dee0772380c3e90e0208c25cfc385171f1dbc37041d383a608a259cc1050451075e59c8b1e83a7075c0e98022957700ec0d381ad0af22aec06781f706592e361b1827f2dcd2e2e287936096eb0fac0c0822896d7055c0b280e696cf05a4b198e2f0dc50d56180835496a31a142dd95b0957715e401d934f019d292e3b385510b15276613089d3830606da4ccc0e705b9018616980b080bb018402e8228932b16c48ba4185a7d6061426c49918b724aaa4aed0ad12ab0c7c95a494f8f0a48a4b59486186ba21824a6c24506d652b24a4c25925452516589893ba8e22ffa48fc6c90dc9236e23285049187458c5c34007800e5c1202fc00700bd21f600393948ea7001cb844155800e05523a7c0072b451a4600386908e83001ca124739800e53ea392c0072b6d1ade003965c8d63001cb2c4019800e0062354c0071bed199e00396508bbb001c33345c9800e35622bcc0072a5515d600395f48ae7001ca844571800e4b8a2b7c00729e5147e00394748a3b001c8e144cd800e377225fc0072375124600386a888e7001c8d44431800e4f0a09bc007026d103e0039246865b001c907423d800e177211dc007242108de0039214825b001c0964231800e1d4a114c0070479031e00395f5018d04be2b096ca8183001c02f8440817f003c00280c0811316c435b94c30be500462d9841a800f001c2238230800f022405f823108da0044729812f017e1c946668d0f000e332403fc10d29a10046044807f00221c9466684dd29d239fc68793991b2504be03f813f08264e3a044c0bf025e5cfc09780bf0e9e1d04392807f0452112404484ef047608dc19686e106b611b4008840f08e60e145b3432d80fe02fc23680110ade15cc2b89245278a594c34284d9023a49942db85b91d3108de03f8725199a08ec26e82370022325c69185c9005e4e4a13cc6932bb508ee11b80bf08da01fc661802f04f2342403f80bf00221d043a78e6708621b848f281af0d3e0cb411d4431802215bc2b9950b27a110a634993c484f301fc2098c88846f12fc05f412f84f208a404484ef00fe11240978c511046207c3d7887b046e10a403f812f0062328413c85b30022124473394e91b3a048c218449180fe104c2d980112aae1a5c273807f006200442b9857129d2136408e843182a207a4b974429998653a466e9447194508de03f812f04f208a4628881b231e112403f85b30af202fc4f19646845301fc05f822904f211542d98237085232e4b23812f0cda00c420d881b231e292a214c6b1017d08de11480bf0d6209e428f807f08aa16cc017841b1036463c8df8dab103e21ec00380110e821d3c36e8e33288e2e1c1958d84845315d405f846d0ade33fa044c07f017e15bc2b984490112302423687410ade15cc3a786dd188d0226a668491011208dc114827900fe00440978c510852207c0cc887b170e36bc1958e4d099a3622114c5750ae208a4242801b002a530405f42378ae615bc04482290e724f42114c0bf086211b403f8449086208a411b851d036e0d6c00887250ae62dd41bf88af17a9147603f8449002215cc39c816916e910c60c88279025e10a603f85b30af211240088c5124ca10c440c408980fe1124a6680bf00221c942b9874f0a3a103c5ba8089123e230c5c784292ba9216e13f8152892315bc2b9849110b645742b78573188e01fc224887d017e019c11b857304522fe4044893b02d206dc1ad837f2d7e2f7a43ec0110ae62dfa42dc0110ae614742078b7e90b311b4372451d817e1d043a7973f0db9103e11b822927f901fe03f80bf0ade15d42358cfe80ff01fc6ff42319a5202fa03fc0bf00221c943a085730e9e15d41188447294e37bc03f840f0a12143c5c389950dc210a61c2835b115e2daa03fc231017e111c214807f07064b6203fc23100fe09e42238ca4885308dc3a0856f0ae608a43a786e127f64f42118c7410ade15cc3a7842904624f44370823b0a3a1d043a785730ade10a411893d10dba02fc370823b06ee4b5469b8d4d012615d4a538def0ae230245cf8aa509de09fc6fd8b5109b20b8c406c5a70b42182a28ec35b0e4a15cc457851c8477004411d4231802208dc3a082290e9e08c4370950b036d08c605f80110e821d3c1188b87243e1b72118c0bf035e139c261970d19f60d6c214847303223854b8780110e4a08dc11482310ae24ff41bf8c0d17b2216435b86b50b6a20347078a39257a4f1a42cc12300221c9445088a90fd21eb417f814d07664492239c0110e8215bc3a78c0f10fa2dda214ce152e1e) (q (ReplayFast.packedGroup 6 0x515636586dca3f347e4913930aa3f32c1c5678af1163647e458a4b1792fe2c6c2858b16a84b2b6c575925513ed50868f581d6a83f1424b7f8a68a83315cc28784b514d95006587836315ed4ff6587836f13114feeaaf8b3ea7d7298c4b1836514bd475eaef86c72a092c6636a84be847b263c11e470195ce4d8456d468196422c1c4ff94011631189e3b586810db21c02297c2310aea14bc3134c3d987a39a28abc981164a142c59450dfa3ae26fa3a4d107201a44843a490aaa0ef441c787829d20a534a61d883c9143d1a2e32186410d161a1c6944085a1be3e5416190768103020404293f1142a082c0d781a722ae1b9265cc32d197115ce3468572a3772a7c8dd8b4ca4c716cc93145e58da217928fcc27f23f14f861f48228a78f441c89090ab273240329e1cf1b1e1e3b049cc8ef0a76b1734a2b8e64a72f1cf49cac35706b20cac1c751db8026006c8ed8276a71f16742d2952104ed04de096813709cd4e1614e903aa69f0b1c8404bb3925e073c5d9516fa2de45b41c6516184ea09cc2ce91609ee73dcc1628f8ea4c74e5c2f744398872008a8ebc36f17b146ee13f8b9a8c4f189c3824bf98a162fe2517d16d004604b40db4a258c520aea50dd103144a286c1df8a2e9eeb0b147ba50798dee1c9c2b081dc80a31014028501d8c5208c22b9c693203a15cc365876b0db91d465499361154915ce089875104e601042b98693023240743b584b509661b8c36e874505ca046c1c381b50e465bbcadf91a88ea31d441959187203a0e042b98693244e1dac25a84b30dba1d14171811b13ea41e41d38bb323ae469283cccdf254624bc8d447518d261b8c80e45738d260464913901d096612b4985857311360b246ed45738ed61b743a885729c670fa41ce8e3295432a944b4850b154115ce3b586dd2c4a15ca80ec4b5096612b408982e30232041c34982e50d061a5408d9227203a41e413a8273270e167400980410882491c8dd923716e946eea9791baa0f3046c0838119022641e460051fb8daa06348fd51bbab4e3ed283cd22720f2063436a91bb248e17fc8fdc357065639a28ddd1bb19bd41e691392952489407608d82e50d26046408984b5096612b48fd901d20f2461c1c4832b24c54b069609122a64b4a8c2b152e39f863ad414e8f6e9ecb0b241628f791d3e0a747b252c1a212403c3a490aca56b442478c8459223d3de616482c51ef14a5621e843f24fb1674a315263a44e48dc0da92c92b2a0e946b792472a6256a42a091a4a0b7416c78c829d223d41e608c9214a0e741cc16482c320f141ce87182c720e5491e6ed8d37058e226a90ac1b9242301040b48272a03b47ec1728113096a12ccb5b901ca41f09d4139859f002a121a64cc4831932121280ecb992096407491382730082483a825d07721f60b1c7ca501d9732489c907922727a2412c80e84cf2a0d47ee913811b0d2a1a0c083811905c6337c9c391fb24220cac1989214a48b376c44d82c9196948561f4923725920ea438180c709cd4846ac59386a3f70b8c9c38cdf095a46bc91382e5023212d42598b992d6e2adc8fd901d0a8219e4907904ba03a15040b68727209547ee8fd8f06a41f475c80e45738e8a15ca8fdcfb5238701e44e651bb87d6063436a8229074608c28d4cbfd180628c42a491a597fa4ab45e9517589fa139a636d6ed09cd28961d883cb14492ed66368bb5077e2fa2881c3c907aa0ef45dd4bb3a2062f6c1df8bb2a2c71d94391510387960ec45de50f387860f3c1e88a2ea11b190432180d71bdd412e6189719203b30c44579013a96e26aa7dacbd326c22ff27d5d609094136ae1198225036d36866d58da09dc725bc61f896c9d8b240c03a8aa89d5302b415f4e998b76192274ac0a7094139fe2ba84e69ccf43b4785844d21e5394e09b84d89c9b03248fd4e33845204d460443ad8e060eb2711c5cd0b96412a70ac76f123d383e2ce84449bff017c2224dfba32212226fbc05f088537d602e828e997b32f413d8013002e53f42204cbd8b3a168465e84409bdf1b3c1184ddb9bb6561422c95649bd73d048998459229137a63b1851e9bc709cc13a80132349200e4f888031519377611e82949bb73eac7d784531d4d375e1a482308d9b083c3664dd38a9228426e6cdcd1f56113c7d74dcd88aa5be22f2c4370bc9371eaa08eae9b6f00f49f74db3894a03aa6d7cced1d9e06647a04dab9eba3a6c0cc8eae9b4f40cc80c84591d9d36867ae8ea29b3b055422046d38da6405c766844d20391b4e369845908963b12369cec308a6404a367c6d30d9e16aa0eac1d50a79364e068818f0af1363e3138230833f067c6aa4d898b3e34f26c2c45b089e3aa26c0c6210b551e3e3c7859f21f932be7d28caf1f3935ee06b89f499bb066c66e4d759e06436c22b90de9ae709541024d59805e32226a9cd53220e113c8814d53889211548874d51a9c2054244dc89b28323ca42258f309a6f3ed469b908d1dc534de225844d1dd134a69c886de9a4702f45134cb5ad6a32d48814d199f72548c7d64c919da6414c8218fcb19224172687c7250d621932684c9f50e8a541267fcf571f3a3ea47bf92b524fa5aca67dc5e12ce923c605e8a288f1b23c43c64cf59946191a676c19b032a40aa674cf1319bb06548044ccd9e06558486f4cc984fa263c248834f0e4a16aa06ac0a301a9) (ReplayFast.packedGroup 6 0x4e449f95355a6923a626f7c3eb1bdd27beb1b908492d35564358456f8ade3a622c0c969154a27bc5558581151505960b293eaa69316942cf860a95ab260c56a89c882cb0594577836712f93426684897c98bb1d1439d86dc950b07a462e41098212349a338c5a70ce11e063c08a84a6071ca425e52e1844e0812947c6572691295eb988a56a1bb4374870844b21b549f686f8aa8a4e317b454d5255948a2f946179255186d480661c8be7079a291a8fcc5a92c95475e27584e70a9e13628dac75b2db137062d98dc108354656111820499b30c7c66c50f387925ba2877c31d01d9412625796568ae743cc2b95045810219924a7c031129d39663af92e09c5700bc71546fd8b525492184c6fd0611061e0c394e6847b09f411e4e4d80564e6a6afc6172cf934ee2db963499d70f246af4ca38daa523a30dc3c126a915be30d856e98db0a74a2d497792ee2ca2635c38d187a00dc935916f272930f600a920097f34ff4537474f89ce0ccc69794a3297102a6054874e97db139c275855709b12b6600a971e9007200c55947818f022b625b3cbe90a9228a259ccb39158d2d4e3bc94688c4f2f9c3138ab69677169400d8292967327841b78bee966f158c29684e68737309c1cd8bbe96671d0c6514b179566510454a4b01827208a2572c0cb0c590e9e28780791e0d0c2618483a69007200c55c4ad993560d8c4ce40518d3e0142526cc3124b251045f343f58eb60fd24d7c9af0a1a2fb24adc95b0a1a293256ac50d184128263278502940f095c2ab820a940709344d549fd9f9e0c7c82249f996a609fc5d049f798da13aa38bc7590e2d260e4c185090a1e27124c1cbf9136d2186b6d8183281606ea372c6c92a091b3e87c90ef004254fc229942b1e0d045e08b8b388d23519c59e45c995f62b622b9d0492a1a2c42268cb3b161512d6020832f04e512ce148927d051d0ed63138b0e819702bc24240c98192032c01143af9c1206ca172c18b1c9906ce58b869123ae261a0b2c36f06c625ea040c0810ae6299a0acc35b26c104ce3278c6a81bf1d846aa4081896a15cc04082e5161e037c09986870f6104ce48f80de820b109499c40df8ae60b94040816513f22b6c0d98b1107a604144fe4081810206cc2b980df0266189c0ac9361140d0b8e5ba86cf0b91056604081330c4e037c0b2825d036615cc372936103022b9c1d78b01020e10c2099c0df0102059412e82e50ae62cfc0b4811926c24654a0040df826602040b2825d0ae60b9417184b303ae060c26883b502325084964838902b2059c1f58c3d0daa46f472c952701be464c26e86f9097e5a1c69d43b584ba05a408c92c8826702044c181330ae627dc0d94133810205940d982e50ae60ed43138163236a04cc63c8860826715045728133039e2bea313c369170d0ed6040816504ba06cc2b982e505c652fc0b096ef232a50049b08ad51682189c1da8b01039e31ac9514983810206cc2b9898313ef28241e68b4487670ecc6754983810205942b984b303ae060c0b189832391020604086870f6205940d98573140641244fc89f694070594082c163020a260e08593f11ae50206040891faa9234c43a286c7251e458a372c57316524d841b4836315ad02063b58165036615cc17284b30102260c48f86e493ef2bac1e689f68dcb412459d86e5284a27e61c18b668dcb0d6c1b186e50d9627e248fc57303662cec284962514050206040810582c65bbc8e4408184ba042c08280808f6356d48b146d98df2458a0b2c6930ae60b940b28b08895b1bdc11841658d2a12d425984ad0db215cc1718b130f6226041b7891f02ca20f69b08b3e8f6320f48eb836f049601e49b08ad516662cdc06e87b0a3af1a442868b36907b20f44c34d09a6c2261a503cae7078a281a4c2d1d71a111b661ad86d9096612d40b282e50ae62c3c9b08984967753d45a04a0394060f3459d49858ae62cfa36cc5730db212d459446d98db20d6c172857312ef4d8458447b182ee1ec241ec2530ec226144bb883d12fd260e59083cd13fd20f641e89828f63068c42787b0a0930f1c1e28a0a8db312cc3b58573096a1b6458d89870a1a575c59b486196820f1c57346d9896a12cc2b996250d232c5c284850f1309189e1f5898f04fe2bd20d9c1b30ae629bc3b58627036615cc25a8a6d09662994a0f857305ca06ccaad8a628c4f15cc0d98a6f10c215cc17281b314c6181436c862714ca12d45308a6d2606202c3ff8691283214244b18a6907060df40c193b714ba526c52f46918d0e49c488c812b222e1c3c3488a7090c315cc0d98a6f209215cc17281b314c61dac1c1837d096a297452f8a6d10c21d84129881310e612cc2c28a650a12575c534504986b615cc0d989630ae60b940d98a63096612d4532941314d906ce349947104ba0464a2b91f90ae60b948249401242206ca824d1f90232489ca38819105c603cc78190e121b60a74015845920924de486e804d00f61e4c41184c6a8e31a4c08c84b323f2489c1728573096a51c4a3a8b0706de25faa3ad53528c551c687090db1e06116458951f985ca0b8c2b984ad096612d408c811b0d2651c48fc8181299d51c625a84b328ae0d6c172857302ca2c3ca208b3e82cb15cc25a93fa82af05940ab8022a8af0b9417185730ed612b425984b502321a4ca2b54639652556c5845457a3f2)))) (q (q (ReplayFast.packedGroup 6 0xd844ba93b307ee1c6e4a595e112cd0d8605c8dae865318d43ab871a83271b8c2f38193065230fc1b0897112da1b249f989750dc2526c3b7889f193a259a1b0c50f15422a9c36493f30dc22aac3b7897b15250ca60c985e7154a25bc562850d157a1b2437093f30ede2b244fc8a968327179c2318329156625ac079850b03262abc36493f3279651745588e1086532acc47e84a7156a2abc55686c92d922e3c54a4193957e050e36494cf0dc102e6020827680d70b0c6664053a99a2cb4a6689cd299a33dca2d806b299a1fcc194806b010219b4a668361088e2e1c762922704e648bc13a888908de00942d68da1084a12946188941183a234c468824d00e602e406d8f0901fe3c1475f879f1b82106c0c981430b9a014a3f9c8052d4e52645c38a8905c2296a194c69300d753340358b2c8383150c9f492c710d6085c42e92ce80d753345c3806b299a30d2035cec5299a0d8403588052d4e0d7c4f0899f244e09cc13a91b31112004c2ce846f0fe623ac19489e70ed207023f9c2df094e296c222432987a21fcc972406ba99a516c4e6806b299a22241948c3117ce0f0c95687f38a8220ba194d20d0ed20d8491391b308de070613a85c30b4209cc00b922709ce464426c8435097902ee53a8e9880d75334764806b18722f9c41783d12d1d01ae035888904e648bc13a80151b4225242cf85c3057e2db416393da80d73b2476294cd06c2111c44482750b5a48bc6d08273004a489c285824d0eba20bc27385410b0621bc43687f323e601ac5278a59099e0f4431a920314a101ae1e781470176070475f8ff5065201ac201841b04de4baa764d4cd18aa18d413a88890b864f6a762d4cd156d2a26544897298d734b4069462585ae18924fcc24b074e55a24c3c3c72881038e071866292f743dc1d3c81110fe526a1b0c9f9284227e41d38a5d14da25ec80983612366368a4bdca6512c6143ca2d43a793f225ec4bc8ae715ba0e9c80983672cf64d1c3b7851f15ad25ee4bd89f928b6404c1b0876f2d1925ee4fc81b30d9231ac4bd897d8d2652824bdc9f903661b249f9882f0a8259ec9a386e30dc225ec9a4876f0c8a3b144c388af12f93b162878079240e3c2a635c9f9036620bc4bf836d16361b242a086e10ede22bc58349f9a99a2e1ca6689f92ae631ac7648eef01023b144b94eefa99a27e44b994cd0c1e27e4ab98c6b1d92530c4028ec51512489c139827505be3cb4009859d14b6110a635d4cd13f255cca2d49f9a99a2e1ca6689f9283e516a4fcd4cd105e4f444fc8eef100a5a9c1af8c6b133e46f426d84dd05c2183c4f295350bda0c8c19090349ddf46cc87549f9a99a26fca6694c327a209cc02082750b8648bc6d089f92a5e450cb17907293f3533491382730082139c9178da129862e84107817529b227e416f893524ea35847868f051d7e253c77749f984e6004c13a859d052a170c9c389f9207153665f783c31999533e3b782f0a2ff175c8bf54cda3661b8aa10d3fb2842516aa61caa92d4e26faa5fd1bd22d213fc28085e10c750ba61f382e8a96f1b2ca5054ab902a0fdaa4dc6350ce5523e52d828f26f20a440c595f8a8b7008413a50eba8b6116c22b922721d5516e784922708aa3c12a0fd41f28b5522632b9562a8b75a9c76489bf00ee23aa764cf43064a2224764542194de5a9c4c4541fad4e02043078805137e27942f68f3f05320b7c8b09060a7fb1dbc9fe54198bae182a4bdd0130ede147ca0c836186c20db41af897a86c3258c1b08a5ea83325e452e836715ad4ff63b582f0a6b704d4188516fad624cf40695013a8b6507ca0c4e538d260bc2720d45d15692fbe8098bee905f489c41782729a9b3abc78982c31dc92b5656a93fc98d74f44ab98b8714b65a9ca1041158d261b8a048c037230e2eac9138fd505ce16841f68e53071a31ac0498d4d0122390408a91fb16020cb2635c1191ca60e341738fd506562eac2cf9227230e00dca598c3d1c8a0bc49358c6b22de039c2578dc326b60afcb1b949d2d75394e7ea832b230e0ddc7295475896212bc1784e53806e46149468bab0b42167c913811918ba534c1738c3d1c8a0bc4073962505ba0afc58083a895cb158c72984e89447288c5724bf589ce14a42754bb9915e564a572cae517720f045fa42e987da0b9e17482e695ab111c56a43cd98062f4c1e68a3083ff00d40ff81f910f90e6e1f888af0736202aa38c5bb0bfa33d22b9c57316d228441e68b8885d302041745451878a5af2572ca231459103621a8ae508194eae16e86692a7946561159194960313aca2884e695ef0d9c57b4135826a2c02833c08112d2192a4fec9fd20cd35f63b68d7ca1cf0e3c1c3876d28a91b3e87386cea6070c349814d8f9b1e4eaaa34c6230905516e56d897906de29729f0cb83170a264c73d8b48a757264c1b78b689f6b4ff47da430d89ce13acb1c8529275504e609c813527c20c32a2bcc012ae22adaa28c52d09b150963118488a8430d7c4cf4a89ad4e0d8454451f989d6156c8fc91d6a83f0db41b4897c9b1f0db41b489aa895b1da425646238c46363aa0cd45112c5504e6f48386a817147c6ee4ad196262ca459589811cf62b429fec98317f904f6098813c955f2abc55953f18a3e0e1a873d0e721d6112487853eb8aba554a873c44f08aa439a938d27117e54e6e3989350a72b) (ReplayFast.packedGroup 6 0x13e45e8462d8462055436b45d580360074ad2805e8627518494391aa856f18d44f341c7a31a18b415b867100d6014c4d491850b7e380c00b8609066617540e3894904b20814189822b06ad071e03581c70c5a489c15b85bf0c12175c2ea80531c060ccc8c28017002a004ca8789a914ea0ba44d89293057e0e7c1a9839d289e08c41ff8229031e551427f49b593ca0d9c5d749b1856e01ac0e3862d0b7e18240298e03230a005c00a950f244e26a41b085dd0bae175433885e700a613ac2a089b122860d5ca4a830d046612844ea865529ba257a4d8c4eb06660c4ca51944f0ac526a653a8b9906a64614a878015057e1d3a316c2b70b7e4a0a2fec4ed2d2e145a15bc62d230a005c70185bf05d2014cb3d934706661d0c2fe876f2d621b8428f82eb27220adc33345fd8c5a4d1c3a182e705aa380c9a39185002a16fc91385fd2692182c2eb84b712f758e425045fd838e380c0298333230a005c2df882f06c217f491384eb0dfa15042d582b70626450c5f68a1b255a564a3a1c74f0ede5ac4200966505d518b60e385bf0bb2182c8c28013263e0b6c7018dcf25121b2c029967b06661b84182876f0b560bc4316922717ea129c64c41c7838e02ea2eec19b03321d0c6d04133822632fa071c5b30b6e43fa035c0e300d61b8c87589bf0266014c18a819300d6038c91390eb0bba25ec87e85a1066611bc09e81131a4a12f421a8bec92f71b8c4cf8a8112f61abc23789be92f700ac0188ebe8d5f1fcc20d88230f5e58bc312c96d13c20b24a9945dda1d61b8c17489bf00a6170c913833308de192c27584e72b221554a5c866509f2343a071d227231a038c4cf87f3230a00542df85e700d60d840c986250c1e4d24305967b105e4e4415e85d70bba1dbc35790f7101e1f5c1538457137a25ec4e046af935226d44d886351ccd18960998053230a00548c680e30fe6189400980170b7e489c199806b06c20ba43578a750c120afc2ea85d706020e7c1ce82310fe64a4c15f84eb0a8222bc4d98949289e0ffc114818f2796158a4f0cfff21c607a40a6499f9f22436c16490ec8d5f04cc0299185002a463407187f30c4a004c6e780170b7e489c199836105d217f4b3d84e70d5e267c3b796b10a3e199c15b82ea933f13ac2a084e705ce0adc69791431771038e2df80e30c8b183c9a493950c89038e09985bf244e0ba4071950f0c1229fc2ea86b109d5038e2df82e92cf64d1c2fe8cf50c4225c4071876f2d6210041758663844a198a071c2e701c60bc24b8d2891bd2192a099c0412356014c18a8e03244e0cbc8758581026625be7cd8ea31f22560c7be458193f20b242c0496d9f2e3a8c14e8f66852f3b2cb6282d306aa476c14b47f3a0e63dcc7cc413382da3492038d16f0fe501ae174805300e201ac4b686c70dc6333416282c916da3684052803d21fa167c1998d3d073a043ca2782f1026645724b6c071257a25ba035c071231a368403588d08d77522c5f2406b80e246346d085bf00d501c691383610a1e064c0298315065e01048c291ab0dc627e42c082c50592288403880a5021e1c9c6e186bb22b901c67518f9b1f2201c47be412d826a0c4a087cc350c6a30e2081c103021e04b2417d3f30ec659da3a7c2f112da0b9a1b0c19300a60d844b8874f167220bc4f0819b03320d9c3638c53175a18d41aa8c55179a59b4ad08ec0905f2ce4913832f008209dc2d689e1062a066c1b38bad06aa47445e693d1088e05b452983bd1e363c3ca3b8ef08e9f0d844f0899f12e21b1c3a790eb244e0d848ae8bfd08de10d425e8113105e36824cfc74f21d6489c4b88053133e0cbc18a92070b01288676e907520f641a4038c071272527e686d90e51e06560c84d499f80a60cbc4b883610e4e52a46e184dd22ba52fc281822b044608cc92d925705ce0b74154854102da155451094c907362f8a2c0cf0b21da1604880497186c2064c0298971167227848d58041002a4af40cd819906ce36845d683551c321d0a4b8c36113c24af48d5804112df36842e1806a92db041c16e406ba90601aa4b3cc47103d1d3e1b0874f230a4634020896d12ce27824b6c9e11b421b1c0cd819905923b024b3cda111a31b1c417c2c919991fce08982f08a0b3824a5f863b09ba49ec282474f81760d861b086e28e873aec1618ec080d701ac5b646c79b5e4f6a1b0c3611391071e0e3864a8d7713745044581ab021a7c84f41c7a7e61b1c0e3860b0b76370a0e3d3f30e8a27d402993f30d8a5bd431081c686c3064c02983610d764d2432292070b023c2c03c819718223ffc0b68a3707aa438a35dd67b27e61b1c30585bb13e90d86029860306c21d0ca4181c788d2071a35ac6bb0b221ad20e3d3f30d9254e40e3874e8e8717f43018d7a86c3014c325920706c216060e38dae86c3192c90383608327064c55b43f7a7be477c6a243619e16065c7ff81c782de46120c9c6e300a6064c55981c70bce0d8461f83f712da1b249f989750dc2526c3b7889f2956259a1fbc05303262acc0e383612692143c55086c927e61b8455586450ede18d46d78a8302da596c8e882f30b01071e4b8850b2cf64d1c3a18abf0d924fcc1188acb0ede2a1c54c93332cb64e748e883f7151e2f1c56182f31016071c5ca436186c24fcc3648aae86c3180c2f38ab30326014ca2e864b0ce6227444f8873102a)) (q (ReplayFast.packedGroup 6 0x14c15b840d01e6178c206860905be569a304c40d00a6019403e8063056e05bc173920d1c81178e78390f921f643a4826804b22624b72206c05300ca01f4031816f05d60b2c20685dd85760c4a206d22700ca0c0420684179bd6105a206c609081a177422c85e2882f45247a0913320c616cc20b4609a2621034b4085dd1d261f4c41088990bc73eb416491048bbb3abc1648f12882f214444c440d9f720b2488a43059b420b2467443019e0e43e48748a9d20990ade14b82bb0602412c14f86710bb90a5e182957480c7044c032922700fa05bc1788063052e0adc6f58aa8852f05bc03290fd0042167403e840d00a5018e0b782f100ca43f4010922700fa014c237841700c60a5c8b48355056e3d04849911712e62a446768393065e433a15bc16f056d0a5e029806502de01f420b844705d60b2c17882b722923d04831914d1d261f3c4ca406385e243f42cf859d007a0a5c0528095252634f46968259086252748aa80630c9e314220bd0fd00421674206c305052e1774206829f1dca0b14789440da1220b1488a43058c4a178c76b42b781a659b4720407d82de02ec0b785bf0c124a0c701918d00ca0c1403e95a705be4e3c18082b7081a0a644b5407d80ca05bc53a918d230a00542df83052506380c913860f088e0bac17882cb0626019415f89490d5e01f488b8daf205632a47dd407d80ca1abc20b82c9220a3c4c82a8cdd00fa02f44a544179d5e105c7b546af8d5e1b1c1648f410532418a363cf1305324152357ceaf05323daa182cf9523de43ea0e3c669038d05be08a806500a605bc18282bb0d1a0c4a338cfb9058e4242182c68d0609189614d82991e7d178e14f829920c10c160b7869300ca014c18283130cda489c0c985e31a3237ac164930a8bc7020493e877305c234b466f835515520d344d4924283273c1c87c90e908b2064a182c16f00ca0c14189440d9eba33b40ca82c71fb90c163499227088e05bc336806500a6064cad382e119be0d54149c40d156d064e783904d21f23e54874829d255105be349922701020194095805321fa1674010830503260a4c93e8f2d02de2582149c0810ee60b84696943b0525064e029830500ca1a4c91380810256064c0b783028bbb452414f8f4088e7020406944179f5a36849fc43138626105c84982c3222d105e16482c720fd0c4e7bb8fbb058a3e82180cf411d5e0b1c77242b7a07a418c1638f6a838f03bc16e419381021dcc6354065a44e071c0c9806500a60adc180957327a2523c1708bef06260dbc5cc90df29d649cca9a431380a6019404082e9056e064c18093d1291e0b840b782bb0d1a1fca0b7d22721fa00f42ce947b052a05bc66184eb040209a2180c053056e0aec1749227038e064c032808108de0c0c2d1868d22d24de48e882e1065e0c4c59c830123a20cbca75922709d615042394313a3a20cbc91387f3007a034c661820109d50ade0e3819300ca020415b83132ae64f441a69143082e2e643b98d2d24860d9c4d88bac882f019434681c703260c4c15b9573082e014a293c933017a28da282c92f2a65105e91390eb069a0c544cf8581005e105c19788230f5e2344312431383260c4c8ae434d92da3a7414f82991ed90c4e0c98ab7228601940e392270d2a1a342378447056e064c0298315069a05b46968b9912da0c4c4cf434d80ca071c913846f22861a3422382b70326014c18a834d081b27341b38ba686c3139c33884ea869b489c4cf896d062651cc2c04313805e038c46886ae856f00f415b8064860b00f415bc0810d061a546db80d301a234b405082b685770b4c4f082e706aa0aec59d82b8860736cc23742b785ba0b9a11fc073127905be0b6816f04d2330a0e3c69300c9064e08a806480d72a84771850f0a1a2af2032c1c70dc6064c032914322b901960c98053056e0ccc1818305244e13ac282806b047e34b412c8bed0aae1cec39f8e0914b6192c032962f05be0b64207937704e21034260423f80d6141415b8053244e13ac1998193069a0d3c0e382e917a208fa180d62f033606643638ebb058a3b0211fd227069a0d3c0298303060a1b8c9e88b01062611bc9bc85e323fe0ffc114406b8a0a0adc029922709d615041998193069e0c0c18081c70dc601ac1b082e9241a495cb3687690aaa0bac069823f04420894145828d05b60b4c11885dd01ae09c401180b308e2149c4d389e523ea23aa282c1c70dc6569c0354473a4e64ab44d94313a7a227dc2d1840b04610ade0c981c70dc6014c19791d122b9064e0e386e300d6064c0298b990626489c28289b50666489c3718b9905d2139c37e813d1a5e192c15b8d2d04b22fb44a481cf0e7a1cec01e93bf014a1e3c16a8473082126d619984e71a5e513c31d895f8b86520a282c1c703260c4c03586e31732014c02091ab0a0a05b415bc9b5056e0d9c50c8bb112b318d41ea905a856f0adc82d895f07aa279a282c6e30e4e495c6e184dd0446140c8ae431383260d8403581c70dc626d45cc805322d21414199922708de4f444d894bf1a5e0c4c4f0863a8627489c8b48313056e275231dd25704424942282d16903260d8403581c70dc626d45cc8053244e0cbc020846f04ee46ac0b693d113621674a5f863b0a0a13742679567056e2564a1389a722392786169929c93ab226c4df49b18a1e26a61b38ba08ce3) (q (ReplayFast.packedGroup 6 0xbba52ac4a71479168e0e384bc851f168c1474a53a2ca0c3c0be81b4827704ecacc4a5183d2295a09cc139061d293e1ba8373012128b60e391690e5128ae1e691a8900b058c92f43b5876a29ba39cc20103f61ce231cc8050c71288613e898f05220a3c6fa823d003600745ea4a19877a0f545de4a0b9e6645148958453227127cea5d90808c5318a41cf974f0ccd27964f289f293ff34a4ab58a2891e323c44fccb09115e2ca2478c9e1115e23c24f3c0bd13cb28b41b18a1893ab08b41d244d193aa13424f0c93d017a290a4eac9d517e20f5451549d587960f2452a496f84a245c2293c96f255a149a4dac2e70d060b724d9c03100563b024d8c0d70e4526be1619458935b47842c749a9887a10fc2d28db0934f34644d38eb308aa3a9a4d3c45708b63eba031c06314dd25ee24d822892e305d44d048f191e224a24b7cd23124d25b658893611681252e5f49361186524be4ff83c115f923ae0508e9491a334ac80e8d3c9187242c9b0891490a30b24417c1e9141520168f1841a8fa708946dd82068f9f039c114474399ee273238dcf9d0d8f41f416391088d5f2ed49e9462589ae365a2f1cdb7007a26622bcc9af0a1e14244d6430587a20f0c5f442b7a8f205c2108c4e709f60d820b7cf0b20a20a7487f40cf8af2033a0b2c95b146d050e13084e10b15014e91381430dc60adc0b283052466014c1308b7502de084414bd40114dd08460b28211056e0bc40298261037639742f1814302de12ac14b41658bc608440a1816f00a60adc17886af1afa12ac0b286248d5f08442f182b705e205bc0298bf909561892322c5ed1685178e02984b1179608460a186e300a605bc10881b904c20c149198b752446178c0b48c668bc7014c0b78143095e084413081bb0952397414bcd6f0d9e2c7a108c053028612bc040816f1cde0adc14b8d7d02ca084214bc16f0102014c0a184af1cde2fe4108cf091e0a3c1c22a8b128287014c2f1816f052e179c15b869305e212ac10881432d120592108cb1314ce2c245958b230c4a396432a8e5d113a532c1088b248c4b2c4c5338b09165626045918d051cb1178e14b8ca48603243c5338073130105be0b786e3052e014c0b785bf0d264d249c89368856f488c029429780a6488ca3a4227a3ae545c0634193954e18d4555416f852e48cc113805304c20c14114817f16ea488c173819302de192c3b3858b0e3a37742e1860882df014c9118297060a09849198b75037205bc029922303260bc431294750bc60c042af86448327014c14b826103721dc42c584e100a60a5c3469233044e0984182822924461894a3a8e5d095235bc33685e316ea06e40c992452af1064e029922305ce1fcc36782d3111212d40c98315056e25ba312c05324460a5c0dc811304c20bc43b894d10b15178e029947519490a5e02982972446178c31286af0abe0c049f588048603014c91182e70102192c25882cb01e61fcc16992270602562487589448d5f014c91195a7052e014c13286250962178c04086450ce34d74325464580a6488c17382cb0fe60b4c913830121d6515c5e98a3107924382312c113052d178e14b8053010212c43074505826a0c3a14bc053052e488cb7182f0852f141402982970bbb156c3934297852e141602992232d090a5e55b805324460bc42ee80d3095e569c029922305ce1fcc28282d3052d141617387f321d60b4c28245dd80a6488c72945d99fae3d5c163900e8b03116c78e44b984be5b3220bc081097108d614282f0844f089c11a81ba881b0a2c1734305844a4b3215bd0eb0b0105be0b488c280a7485402941439c0606e2095d22708dd0216334872901de570a032c45d1c11014e02986e300c9014e91380850d264d243078aed020e014c9a391851c0616fc00a860b0bae25ea042d227230a380c00a80170d26118c02984a705d601940a1930280a71a4c04285e700a626045958b291646093497b4085a44e014c349918d230a380c2df8015010a183c9a485d30366182c9c8939509d617642eb95f90dc24f2c111876f0e9e4c9415f408580ca380c8c6805308c6455c27584e70d92133cae493f30456088c622406580a62cb2031caf71311014e03186e300a6018c0b7967b268e25c4032816f00c6014c09593470b761d0c322862128e1014e03186e300a6021415d8065231a0c4a042c0630dc6018c0b7806500a6021415b882f0d5e380c18291171f7636bc815897503d20f2c38d4305860a4f8a15bc16f00e2018a042d0fb231a47bc7ca4063a44e018a03ec621192d018e029840d05760adc031807d00ca35348d58041010a105c14f8973010a17746a644179f7244541619090881b018c03e816f00ca014c20b85e30c4a111c7968107081a0b9c5cc914306a619c4ad6874f0c1238642ce931a8ce3450c21e8d6f0bbe0d5a312c5e300a601940b7807d00c6105c31285c3208a10343a74625881a2e6493e914306a611bc70c84a72906006c70745e382de0bac178806500fa018c20b85c30bc6495c1128609a906199416e45e380c646ac02085c302de019403e8297056e3a0c6a689730bbb368466e819505863f7220bcf0721f241348748a9d05960bac173840da41a192a15bc11302de018c178864b2cda3492031c06500a6018c2ee840d01e6014c032807d00c60adc91385e3082e019403e922700c6) (ReplayFast.packedGroup 6 0x60c0c6966107150cb627384eb0ee60f9c25284af02e21a4c34183fb05c20cb42b18949154e031cb308ca307160e6c0438a14865b05c417083fb0d061a4c27384eb0ee60f9c25284cf0aae135c296852b04620d2c29f83f5070a209427d846f065a30f40788cb889f7175422243f589d6139c29584cf1cfe18b47ea846e86970d2c114952904e50fae88590a3063e400a1cdc2552c7a4c9c5c781370b4e2fb20eec7590b0904ee09d81dd0a6213a20c2c3bd07aa2f0a0b8c6930d2a05c40b4818504aa0dd41bf868305ce0ba41cd94af2c7a49dc0418087187d0e6e17481691cfe09545f6947f279d061634a8184860706c40d58087060506160b8816909ce13ac2a084af030a133c2b184af17f21b641ba92792e52060c069837f06b6458c3a288db1992561a0c2cbf902e205a4275854109ce0dfc1c184af0d060b9c1748185036206ac04383030db227fc61892ad17cd0c0e59b93cd0f9d06160b484e706ea0e0c993846f06060b745e88c3b0db21bd4ba789f682e31a4c34a8535149e11bc1f584fb02da139c0b884a5095e111c3418575030a1b5411886e9031a0b9c1bb83eb066a05b427585570ac215040ef831506b60cac8fd962f05b25a0c47b922504ee00945968be70d5e23a4457839b19fe0b1c1fa418588de13ac2ab84e706062fb40c2953a8a6b1a5427d816d02e212941c6966125e2209404886c508de54ec5f644fb866213ec25784eb02e215041bb835b17ce22bc61844fb89f605c448f838c89f705c425284af09f60fac527846f066209a427584e7166e08449e6805f13ee111434a815489f70cc40b884af04d212942758b37071a4bc4a02809108de017ca21417186e61dcc1c08bf902e21c9ca2787230ac217ec1709187144a1d142738d2f09f6119461e8e45006e10444fb44fb851e034c2238b2d19862ada0b8c69306e61dcc1c083e7094a12bc18a866d17f20d6c223868305c20fec27d8067187a07f40b881df02da554c55389490a822a6415c8bab0b5a14d455b894115a6176466686c7240a26b409190ae935b26444a7881d20d626b48564ccd999a3ea2569ccdd05860b247f08ad32131337607d879f0fae0a8415385cd19ba3f141628f7a99bb2b4c9318f58999b3dfc4a78f9c95a72b4c16182c920de253c8444ad395a6253c65fcf751f612b4e7b882c51f1514d64878b2904a214d43d088710b0624463ac8b448a6b454c07f891115a505c627d83fb095e05c2242c535090905c61f38037066205c443e44fb86e60b841478bf9094a111c2378cdd02da139c275838107ce0cac65f803d2e221ce427d8ccc997f05b40ef894919be2cb465f8ab699bb11bc1b986830ee60e041f384af230e2f4673f8bd0999b5c44a3f837307f6364a664c9ff11e23282661c941195232fc05e8ca0997f32a4650905b19220b1c840829d1dbd32a67b28ca905864b8a654d09720820a747754ca18c323e9250ad36d04aa285264ed08901363ec232dc65b220d325e0178e9a98d73ca47798f0f14132e54770465ba27242dc8438b95226d179632d85e489a7007c2698a088d9b38243664c0981a6080463a4a138b6610521fac54117c6284c1e583f486170c2c6044c679f960c7c8214c55863a0c9c7e34c45895e192a5fcd3190d1a2fe41c082f08c333a9414e8f68856718641594c3f8046007c05489989223036406e8910987715d43164bf98d1a02ea5e8c21109d62f442734bf38ace15ac2b68c3a97e34ec461c4bef81065bda5ead2371ae52f462b1852b0c592f365b4912517052dae112823316d606da5ddc3eb17752b0ea1d8ac2940f07445034b95858a43ba57dcb9515f510de36884368d57187435546258aae18925e5c75b2bd52f1e37c907897771d94846419f8a1e067a5dcc31f2dd52ec632886530f8d1e2e06d878a975f21ec35a4bad84a207025d0d37704152e561e183b707a22eea0aec16b02ba008a5c7d503172927fe4ff956c8177340c05d46098c42544c9a940bb8c9602ec06bd30d05e102ee05d86092632517cb8b864b0b86489ca5980d705e20f9c3b48373171d18a631482308c134c6419985c32356005c17894830cca517c32583e70ed218ec92b8667044a18241754b95a46e11bc9648dfe971f11bc25e849d086a18b2304ccc90c1115463b385512da528560418a1496db314c9b08bf29687021c59dc08300452ce623184a0946711bc251844489ff01cc9a24437886e13fa4abd51d145125460e680b282cb255c0b28a330a16254257bc4c108ba3282576c3eb28192b966a9910d22092b2e2d9924a87d3528c244430b87d20c2a564c05b08ca35a2562cc310a1e2732561d4792c292afe85a844d217d0b8e1c782e307112af63d7814c955f0e143074aad8e624b7a256c4ad223240b418d90d095530c7c7bf44ad895a0c9c18f90a6895b3fac18e9008856f0f9c256855515250ab61c982ac830b169ca5c818482e32cdc275410382e2040c15b4aa7845a08941024aa5841e139a4adc50d18450e861a183450742555411446ad8d5a256caa18a3a92b70f4c1dc8bbc92af256c287850912ad27564ea8ae48cd71c94335823095431cfcb564a99826a199a54bcbd3078a28c2549c73d2d552a46ad98388951f09246f8497b9a7e25ea544c5bb28311aae38e86ab2bb10e8611483a126b52a1e0f48fbe95071d6c8f84a7f945a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc2b08081165a0d8455c8a8d14ee22cc55a422b9f86447c1619096830b0cac5968185065a044c1fa817f06e608ac91383350e4e150418a835b13fe13ec22385ff057639a48ae8a4c8bff176438d80311502106c67f88190fd217fc163895d224517fe8358955210516169a7911e8457496c94086f904560aec9cb872289f74c2c8d2432d830a05fc1c6826305be1da4a278a210e46044c5129227165a0cb41b0cca90697416c65082c706870ea4840432d81e62a34acb8a7705560cb20c2c3f506560d2c1b982df02262cb455b84b3030a416c6548cdf2c6e5c6c2b189d5148d06162598081068606141b084d187aa30e21b0cca1058e0ea466f96372e36158c27d418586c258dc66f81850baa42021b0d71b0ac63efc27d82c9229d0d2e913832b07ea0d6c0bf838d06960d8473484d10b0a05fc040915d148e252c4ac92548bab0b1c650458582fe52643358b1689a305fca22883c86c30b9c040877702fe0e341ad8347073a1ba4596836112964954523863507aa59546184361a2ba0d84237434b810205fc1ad89f3069613421fac5dd0baa044c16f83730962020419584b307ea2514a2b91bb20c90fd625889eb01020fd498589a70592369c0f4883b226e452422b8f4887eb12c44f580810b0a1d2498583f523b64e3c4ee43f58cb60fd22eac5dd022605fc1c68335096212ac04089eb0656229c2ff8e69252a376c369889b1416175465a45ffad8a17fc28287499bb61b4c44d8a0b0e9232d2453c92f128a403c88f9123114e42b21fac3f52291285692d96370ac527ceaa393d08d5329cc211432da0760cb48404343949218d45224229a32a1aa48ca8430815b0d0c05682288aeb2b744bc8ae30a1a15d241ec83d161d27762588e5e89f313ac27381370aae23dc32784d886b34d6c1ac425d89ce11bc12e84f893ab3f040f4902e935b50a4588475183d23ec2353cb09224a2ca227ccc6108890a262e68288873713e42ef86a70dad0d2e1a5839b0ea124bea9883cd0df21d9c39148f18ece4ba2474c15508850da605783692aa9235621f929f0879214654b8b70873749c41a5839a9077295c51c482f8c2e19ba3e7cde523711d26388882e8e733c5c1648eb28dfb2a042d785b522710da629b848886bf0da41af8aee8da355643a745058a0a32d2363d2b5195e0b1c4f986c68a0b34dc1618dda873b0b6c6eb40ad815a0e74a46935a826b04d4282417f8232044c0bf46c5863e44820bfd36d02fd1abe54086af227216d489b46af8b5e16c489d465b8cb6115422b8ee91e923d2c5ca8efc8cb7196c22d8c6b1e551ab67a683271d9d0c268d683088cdf16d431e91e3238119ae2c68a6e8327064c53246459712374c5c1417f822605fa2f2c5e5143228ec1df8a1c8bcb24bc59045d58e222142282c5052a2e0c2a0bfc11902fe014a2c2ca6f0c8a2c7a0bfc119230e05fa2becaa1056d032e29880ca89f7446c78a829d20ad0cb676f92ff20f9097627c866a844f57444fa417fa44e09740408227065a11bc0bf837f236505fe2df81b5030205fc957817d246e4b248d9838314ea543c337432d844e129c12e81b502fe4b24222859d0d8a09740da8227094e4b240bf84450b3a1694a9e8181244e4abc0be9237010219ba113c25d036a05f499395032592489c0c880810d5a0cb41bf82df155e0ff42c2931904ea4e1c2d089f7044e1c8c2ea43a9a70a3b7a196c6ad04ba06d40be923725920d6c913819101020b9c36883830656576c27589f707521504196935d23f213ec357857c89f71794511894525810cb619692590af90cb62f284fb065a5632368c27504e6168400a830d23ae1ca425b46ad84ba06d40bf92372a064b24913808112c237dc6b4859d0b4a1ab4362c37f04e91ab60da817d246e4b24337c2750e9e09dc195801513ee2352316c5b92a0115f665a874889a349544a5862d09a24d845b3857d0d762c22316d11f0c6a518a2f2cddb0bca32d22fdd11f20660c9c8a844fb8c1e0d2c27d87511bb6179652886d28bab17544a292c10d5a528c4ea45d59bb632d43698a0b03d20c9c508422789d60204255854f0b0e089c2734585836a060437e8a528aeb2b845718ad710762b3229ad16d277606da296d4a726821b4491d452b85d208a226bc2cb05cd0d2e1a5936109ad13ee563944115350c2618485aa89af49c45ec434b86962db21fad09122962e5486643eda22a3c4c14e905487374d84563405182460142196c32d1582314c1a5c5ed181d0cb660985ed115e2f62181c57713b905c633794b4804b05c44448024851f07fc95c41f9a8864e840fc805e804b05c414784eb06061d942b086930d062bb473f832d295e598434180d30a8212bc1ad844707120cd436a84bf062209cc01288f113fe3ea467f8aa91ead0cb634183030eca05c4349828f15da39fc5fc919109ce136400b8272860713ac14784a5095e05c434983030ac60cb45768fd507350c0e34186950d26139c275828f094a12bc0b8855706962bb418183ed08dd0c0e18182e687db13ac273852b0462133c2ef8445002609ca1a5c28f02e20cb6736838e86070fb4181428f894a05c45fc83e70ee6139c1a5832d289e4644349868307f60b8473f891f07ea328c147838b0bca3f545c743f5818e53bc26c434b89d61dcc1f384a502e2034cb88947f0d060b8473f873917da) (ReplayFast.packedGroup 6 0x3b449048753022e08b427c4b6facfe20645b291971fa21c8c7f182c511012d9640c917900561734025829d254e19b4b0b828696bf029c01e863696874c9c2504b3baa9a50f402a805711ed2c1e91184c095f7034c575c16d245d06260c4835095bb42b438790a8837b06f491849b5936a0bc22c8c45b0b2a164414f85f295a339bc56e8d47160d1a462af8690949b07b44c7c03102a248a48f6496988d227aa3a8d29128110c060dc83012d39172612a8d73279e2d0c91b43b195f617241d841cb84aa082410692370146072c0198b3a87632dbc57583b116c9172638385c9077e0f2c5af430182fe0c02368c46b2d8115561c2821a84bb046412e43f5949a014a12ec05302fe0e3a11eccfb0e9d05562b78052825716e435c407d825601f41d0827d131e2b42095c3a100fa1c7438f823d0256534c6f492272e5104ae13e898f12d205fc1a483f505be0e3203ec11901020554095807d0c423a64237412b8102055438f811904ba0f9cb57856f0255097604085c30cca1d3a0aac3a108ba556438f87510e3a05542aa80812e2e15bc36882df230e0972368c0810b86520c368475181020f9ca11874e84bb046404084a704b912463a890188273124409c4b8f852a169c0964b6d82fe36e43ba877105e10fd63a2873d047a0fd21a2c73d068a0c2a5b3c76f06f65a3259bc4b905d52c5e0f68c78962348fca62940a95df007c00a82b513312bb68e08325175e207a1a0c32b0682378a574c1e914012b8e1ad805295c30c94b96408d80b6118404644678232119cadc4ac788ae36fa26bc11703f90c0601993ee8187077c692406380c63f5406140c58836031440e41f7806e471a0b0c5bf2831018e03180c38186014a031c1191c5e05847c68ac721b242bc1648037018607dc935808b00ae0d4485086e300c507de0618bea82c3044c06984d7007a2b1c86c80c31b3643f4178859f1a5a0964857833322aa05840fb8d3d10fa41c478082c506012b4e12f938a89af030c199816d215e2b1c86c80c324da41c416284d7097248241808f0089af2b1c86c90af24da41c41629331014e430c33692272176135c69d4ac781860dd6a5980528187030c1ba90d71b362b1c568c0810add2b1e1b080c286eb42bc06194b31e024af47c69227217611642d986c720e20b0c04d837501e60d821bad0bb1f1a52cc7268f008187030c7808375158e48c485d845721a12b1e8c390af158e0dd49174ac79fe20dd40618f0121b23e3416481e9158e42ec2db893b1132002c04e809b1032430c838917900c246cc9c3904721ae2b36165829d1acd2b1e918837586ea489c85d437586623fc485783751f1a07a486c831501863c042db90d11583065c22b8e7486eb044c91390bb21fa16b42ce918d21ae00f40618f01215e43641ba8301058a4fbc838437588b20dfc1ba82f105ce19b41658c6d208e5c4414a40c3a1b2366c01b90af01860b14164827304ee461c8388f8d0b3e029469e9293021658b40e78aa9155f080447b81ab10f92aa6b2f96630121030e7ea90d9006e366c06187978216034408bcc851879030e1988ff1244e42ec71790d70b5e00dc8578f8d03d2045c44887971042030c95580f3088e112cadc90c0822f0cc47f88037215e3e340f49227217600c471790d71b3609dc500859f154e465455486b7057e3aa408b80a88d6f252435b8090955328042d790af20e25a0c04d8a5728fa24ec38384470bda501c3edc1190cb5031604d87db0f2a478492e80c507823a2254dc9711e963cac22a8f4292e325c422b8459229525c689c845b2269241e56b8add15d62b9c483897112f12a5e37783c12ca9134e20d8899192d10e6018802f1ec5104620884d3087108be11792e0951b01d447e4a81ab3647b253ac8932dbd29ce10581cd02b929be91f872085cb0b948af4a57a83a224c744457d8ab215f22fcc5f918b900d601a81b694a7090c05e92d294a30f141e18a00949b05fc1c343a18232014a09cc3a10271288e2d0859d18b1288608c8a1d806e56e250cc20f27ea4eba012c08100490d66218835893431a1474c452d8b161dc425d44b78a5a59a220bc417096d086e0bf82f081c31d644d0821b01c1280e34f81231aa1086e10c821504364ee24f9c36f07f1213e06d9153109e1e6a4eec06700a527560bf808115a125760bf808127c22dc2081c17f0406040a497c17f010224ba4accd8f152a25ac1b58a7a9297185c158493b805e301c9af492f92f2297456e8acd15d239ec57348a786da4f5a129c25317c6092c4e4425384a6280a44dc6032bad1eee04980528db7175c2318c7c8d1f1b6c347860e8bef153c26785f70b161d14a5e4777a2da0bf2352c7150c790bf615f82bd01ce1ada140c6a505fa0a043dd4749863e4c72391c2d305764e1a363c95f0ce302041b0466b88da576c049408f802e0074047465b86fe024a078c05501e117fe73f91d68967115c25944fb8c96157c260439b89ce13ec1cd823089f713ac35584e68967112479743f586920a421b0c68d17f21304b42832d84ce1a34338422ba4b24c2a114ce4114cd06160c28113041a15840c2811304520dcc9d4919504ae4a8c9e7831502fe0cac9138b2d065a0cd41158447176a17fa115c08128ae08ac49d8f790d8d0cb615d934323f62c02114c185022608345538257254605fc1c682df0452)) (q (ReplayFast.packedGroup 6 0x1ce47a486a51dd20b0c78b49d58102515a4aec11915c51ce61648f168bab0b142ea4661a3661b722d5d187129114161c096b089f70ff41c095e483674fec36481b28737020439c864b0ed213ecb8b945f2aee1a9416f84ab13aa044c08c83e700a6170c13a80b90b56198491389f306e60cac8d6839b0a091ce616f84ab13aa044c08c817f010229dc913873917fa26dc5ff8b4d18021dbcb58918706f60e049508b9b237625741398275270e46cc00b85a1061e2aec56a94870db92aee3ae824d29124fdc7b28c908e7329dc16f84ab13aa044c08c817f010227cc8e1873893e7489c089811905be5ac41c089f3270e46cc2824739994a515c39c8f4894ef0b7c25589d5153e2aec0408ab528ba2acc53b865702fe25ac287824d261e515cb8585e7022604641319257244e27cc9224abb82fe02045598a7712d62ad4287928e93e7098c1fe810707ce127409c82df26f205fc8d9827304ea004c2ce84431cd2575c1c5495d92ba29ea4eac9d514cd26be2e5844f0be5253604d85b70806185c0f281e1004e22f431c88991c9a1d5c40c80f5232e0abc32b8677113a087c08f80491b2922c6091869f29c91fae0898afa8fab0c9c091869f0fd516b619588c0896f0494193944b247100e6086846b1676136c01f9669096e2b2401c849f0b5a2bda3dcc6830981040e17481028ef716dca01476780562b1a37ec24b13e519ae08c866a8da30ba455d46a982fe57322c5c7670b150d163a68344890b046436840af815e1212352c08112bd18e62db86388c8f02044af91ad2502191a20cc5b72afa10622f1c3b726510996132854f02bd162e37b954e8adf09842a7858a8a070ba42b744fb8102192c98c970b18010a0628185010bbe11020c9c24b078a1ee44a641558c061b8a067c0cf0ebe1d6c61b40cf97ca1d5c5f440c582ae4eb2001d02d09f6489c80d80cf206e16dc0018ed10d523f44062918d206a178c37e9000818b033c81b8f63018a0b2480840c5a0221aa47e880031da240b427d92272036115c06790370b6e3d8c20d88230f262b1c8008155206a46cc1959185002a03147f181930c26185415f90252c6e12220c9c6a91fa2000c768902d09f6489c80d8457019e40dc2db8f630836208c3c98ac72002055481a91b30656018c18a9185002a03147f1881d23c21e6440c87e9104209ac2018193117a1a94383903104520a04814877b287240943158e1c8ef703cc03982f106fe26020aad227203640b40018ed108ae13ec06790370b6e106c3548fd1053a2d9407981548d531c8c7f18003244e014c37e80c5819e40dc913901b205a000c76884570b6e3d8c16380c5202113ee913901b00561dea0fec5bf2e75055622c85b303f9033e06792bd1ec5033e0018053244e406c0018ed102aa40d426388230f3200ac80883610d8e03cc06741558006064c6908154819f26bc7f1408d89f6349201cc10d0072016c354808d093e060c130919326ee033a3bdc0031da11dde02291aa8bc7116c71c92531b7d07f63bd800b1c99064e3bb8fe303fa064c7b141fd8d1a40dc0018ed1244e406c3368d5f08b207f20c9d2272036000c768802b0bc619b48c6903508b2322495385cb1fa2407c0c993788eef489c80d80031da21a4c81a84590056178c3368723254e3f422f1c1fd00063b4414f829d1fa24004346903700063b4433692270e46406c7f184591abe1bf47b145ad830602046044439814e00cc5618b3b22da23da0c9c08128fe197c0c985e283fb1a4c81a419385a63f8c0018ed10cda489c87e918d257a406c2d69035206e116401586170c720b148084003960a40d46908037235640dc00181191faa489c17582f120360b2c0c9844708ca07f4816901f1ec6375440c881b232e467c8c782af1fc61c8c16b8fd10efa46fc276900120220dfc1c083fd059239142ff94448327489c80d8003160a40d401b91ab206e04641788fd52b7257ec049865b203e3f446a3900108960a6c0c940c5887203120fed2270dfa1e5c4588fd0800700dc8d59037160a40d42d7866d03fa111c913901b1756167c69080031fc64a4c3918fd10b9a074c800829b1912592421c88830f1e45e4165919c83a7020405482bd057e0b840488083036206ac0e94003806e46ac81b8b05206a16bc3368fd517a2000c3bb900120220cac162806328fa0e4c445919712951dde5e88037235640dc58290350b5e19b40fe8447244e406c3bb808106b64044162947d1116465c3ea82cb05ce1dcc59b8d2d24112f46582903503fa2f442e58465203d2f46913901b03fa111c5829035006e46ac81b85af0836206c8c789e28eef185c7b18439058e18e20fec037010256e480f8ad9011e024c5829035235640dc4f5901b08962eac0fe859f1ec644f45898777058e3f8a5dac5c528552c16582918120352c1634993c508da203408c8b05011e104c5cf96db23ae13025cfc693278a0464582846d2c122e7c1784b6f8066586a458c033203640b48009185206a173414d845515951e5e87e859d022622c402c93231cf2006406946fd807a044cb0d9025231a40d495e90370dfa406c6909011176a19b43cb8ed108b218548c6903500562dbc31c82cb058a1e3c7f14bb5a02200f4089961b204a463481a92bd206e406c17582cb176a11645b74bb5a45e044c178837f07f643f42d0803d1a42) (q (ReplayFast.packedGroup 6 0xcac7f7869f062a11a4ac09018809f0cc40018315009e1c4404a827901da045e2da86b9252e38da076c331065603b47a98003009e045c5ca8f50822f0cac1ca811684f309e49138117009e0cc4001832b05820e56842963724990b065ca8fd884f30cc419592271fcd02561988003009e1c4404a85b5062a165c31e8baf111d045e07683310006013c38880950b6a0cac91381170b2e1a7c31e8f531fce224401783e4822f0cc407692270006013c38880950b6a0c5435c88a9114a20848f0863d0c2a3d6c71b901481db4a2c8c680ec81e3228435940ed84f22d7c01e83310006013c38880950b6a0cac18a839705820e5474480ed111622446738fe7232e468441084c71d7a3fa444094530232045c165848d26de03c40fd8aae822f046408b43959fa63f6c1ca8fd8872f00f419590fd01aa2cbc2cf925b1a790e5634f87110b6a45dc8cc4339a32e1fa419c42c19fda40847ef839305810ce634f8bce84f30cc402780950c5e1c9c0018711165d029601e92f2809f0cc402780a516be401a114c62b13de34f2052c331014a3b04027803d0452489c8c2900308b24032114c0a5009e0cc4001832b1fca1a7c13780950c2a101c760803d0b6a489c8c29003201a26ccb3f8639117a206433687070f8e17a411440a5866233c426b804f8662000c1958fe50d3e09bc2da83151eae013c01b9227200600bcb81900b04f2471c02a805b00b240147e58cf10232024c8048c811baa206405286130c2a34fc803427986623d5c9139003005e000c1958fe50d3e0c5422391e4824f016c23091c6809f0cc402780be814b1014446404f86623d5c0938fd71d82009c001832b1fca1a7c04a83152e0602941cb8395013616d46778cf30252393407b80f5013616d42018617004e1a7c1378899117a24ec31c88190e1607cc5d891970f7a0abc8fb87870f9a4d5c2e7804f0671049e1988f571d82009c001832b1fca1a7c04a85b5062a0aa4093922720065c0c052924d200e185404e850501e603dc13c88bd0c3624ea13cc44708b239bc13c900c8a0b3934094c4572011049e1988391014a02fe9139002814b0cc47ab8ec1004e000c1958fe50d3e33bc6798095062a5c0c71b881910461fa43cc82ff001e049c05f812926be03d407b87c8812b0cc4001832b062a02947f2869f244e400c04a900d1c5e3b04804830388ae560204ac331014a000c1958fe50d3e33c418183150a0a3b045d5859f0a66025469e45338662029491390031eae38dc19880a5062a000c181832b1fca09bc34f87231f9617349139003080616d440c881f0f8e21ec319812a8a0b1c8c7e59227200600ac22c829d073618d495340a586060cc400185b506560c541648711244e0ba439180a51f9a3d647f3878f231a43f434f82cb202e167c69e80951d863a4c8e987d0814b0c0c39182e905920cc4001832b014a1a7c7a98fc70f1e463487e82cb1fda167c69e8095153a3af2052c30305d20cc4001871105920cac18a80a51ea6463487e8fed0b3e34f404a839b1d7902961988003062a02940158711083b16d4b8043e590421072052c2c906060cc405283e51c5e463474d43e585d20cc47668f5f0216045c87e80951ad90296181872305d20cc4001871105920c540528e9b1e9e17341f2811901510f9620185b50d7222844548c651042001420e40a586061c8c174833100061c442da831521fa02942cf82bf012a3ae42e683e50c2a2d7c76343e584de100c28240958f1e0b54198810b012a073c5548c8104021d4a181c3310676000c1958315244e463418183e5058a400c7f285331d82131c40f887b0b6a5022299ccf109ad0f96198833b19c60f9475d84d78216135a282c59b10f604aa1f2c33100060cac7e9869f1fae1c449138fd9067646341818315073716d41a1d501098d0cee31785d9058a0b247a84303a01a0b147ef42b79e1e0b1477042a39d9e3bfc7a6894f1e510a861e98a0084c7489c06e91b3020e03741d083fd026a129c08c82df04c605fc04083e708de4de41398275002616749ea84450272521c7348661071503760bf80dd0a0a273206ec11905422adc08c82a301ba04d425882632c8230c206ec1350962044c06e85050676556409782b706050cee2a0955317e1037609a84a702320b7c04082a1049a30d45aa8c1d174e486c06e92fd1d190a8e1b9805285430e040294135826a141439c413587421ce43b789d5236604d416f873907360dec0898119141614cc0bf85752c4624ba09aca7705be0f9c13187390ede02041cd810706f604d41ad81130232489c8d99319270e22248b0827304ea1abc00b93d51576262c19d834307ca0a8458e82a316f10f9658a82a316e50d0e57882a316b10cee5678b4705470a8c19d85d51eca0d0a19dc5fb20b60a7435642a3958e27f2150c17501ba09fc42d8e8d080e1f8c3f287d70fea20fc15182a1067e0cec9f293390bd21cac350826f282a0f9441386150f95262e1cd811302320b7c0bf80811376262c4dc89bd12fe266c3ae80dd04fe0f94563c5d51eca0ea481f4abbac4617fa53bca9f230e0b7c1cd81130232282c52e8533a44e46cc98c85329417489c8d9827304ea004c2ce8441196a282c19386d293e72b7c1e98b2e93ab461cb574533a70e09cc13a8533248d1ce66528c0113aa2adc5968113023205fc4e680791d66) (ReplayFast.packedGroup 6 0x14147788add0a5e429a299c4592531141611587270656018c045804f0a0a434c77d8711219614be0cb8c390706273a282c32b00c608ac393804f06621c4c0f68a49041a135e94584ea89a3136c2d8802921921664867448b832e00a44584483866a45a21edc3db0e9111863f4874887cf0b2430a809d2432224cb26409f858a0e4c04f894a87cb116414e92a687b3048ca2643d7872203b21cbd0ad03d23e2a1c6c2c9045d0bf617e83150e1e280c8518f8105922802004c26f2b8e280c34f800900521ae47948f1f1e4e21ec5ca86151dc2166c2e687231da907ae1c681ed03d63e921c6ca8722350d8609287ce86131a7c95b42fd805a0bf211bc2371f410bf601480311d4d0bee75082c91dfd0be60318f1b2216446409181971bc10ace2da85b9221108de7de87111f7508be38885b52e65074e08b85970cdd06c60f4802d02461a7c1c9921702a106ae5ca87d5225902a62dc81230d3e35aa045c1b1035602441fd838107ce0acc01b82770b3e08ac045811901520afc43e81cf289e1344523408b835602443ed81ab01220fec1f38037244e293c9468331023221f401280370232022c02b8e45244e09dc2d082eb13321d3446d8b0083630bec0d5c2b3006e09dc2cf9227149e4a34115832b066205fc1bf8383035606c4174822f18ea0be411b82fd252602a415f81d32c6e1adc36c913d0d010bf611782e70cbe2664012808e846f0dfc1179227004a08da0e9c2e92526074a17cc2e70cbe05fc01b82e904ee167c946844715b2023c2b889991d520bf436c9200856700dc9138e2f05f20c240bf837f07060acc1178025163d0c2617c82fb81220e0459642f9a44e293c9468e2f006e08ac027832b06620c5417d809107020be4181c11905650be618186af0062106c40f887b05f20c249e342f98062018c890905d2246173417c4343806e016ca6042f984de106c40c84031b8218c431a8ba70f8e30e417c8339a89e2f02184c031288e525c35a90ad0b2a18d46e043038d5e442482991072216428c13585cd0d3e511c45088a3231e17bc31888d30f8d0bee195804f1c5e489c174803704ee167c11586af149e4a3418a819102fe0dfc1c181ab036208bc1738c7505660bec38d929303a6300217dc65f1cea49940ef811d0246039c4cc8f7f03a644f2159c4472b722b9211ec69f23b108de040803704ee167c527928d0456471c32d809300aa0ba464089b51d521b645d9422f85e205fc048422b8456170c027832b06620d8404086a5208a191c91391ab257a52cc174826300261d3c67d9067041a3ac411b822f1e363c3c7528ef1112a3c5211bcee11d3e3bb476d88951dcd08be5008a1b05861c1c7538ea12b8e3ada115c361257a170c82286a5010208ac198820d045e46ac8338263002608f2115d22704562fe436380810b86098c8d580130c92411419882e90e9e33ec39280812b22192a115c6712356004c19585c30d8e0c24159922700ce0d849aa945f0c96199417482630e9e33ec11b822a8567489c2e183310d8e0acc8d5801306c2199417482630e9e33ec83384ea85671b1c95e92270b860cac18a8081061244f417d85e52a6e1184a988ad106fe0ef415942fb9f3a3ea4ac18f7e858318b4b5942b3abee23ca06ed39f1249013e06e804f0d8e170c8d5801307020b9c1bb83610d1a041c82282dd28be0a52156c5c3012b187ca40404fa44e0cc4001804f06563fbc34f80dd07020e0c0488ecf012a0c5480c8da72b0106162d8834281bb0ab494582ad007a09dc2ce80dd0662013c68d809505820614b0d90232032369c001903306563fbc767900f005616c420d88191036465c17d918f066a0acc7e782bb853a2652159c72305223f841658393013e0aca156d227009e03741988f610006025481985b105823b3c80c8da706060ab415d8fcf0b9a0a742698d59103219b48bc937f05d50ab619880dd058202540278da71d9e40cc19583150006406401396b3000616c47f0809b201e0b0c7f788191036465c19c918f055a164c165838d13c60bba1c6d00f1fde3f841c9800310321fa4724902726ea04741619197246a408c19c86131046201c68d83ef07f60ff41eb83d903be07bc383902f0a5234fca1b849909060e942ff897b22ea14ba181c33101ba0b0404a804f1a36061217dc7e922f2399417d8fcf0e463f8206ec5c3235601141818bf9208a0cac323817f01020ba436392bd058202541988003062a0374325874f071a1c1c1a49067041a49641cb430385d21b1c95e85c306620c0c1068361010205fc8228263071a1d3c1a4906686070cc419580950582170c95e91ab00260114363830307c90c26940946506111186492953115160dfc4d143438e260d0a1f2c003062a0d8434680dd0c8e192ca988707072f3f947609003201a1a7c2d9834286070ba422386d306c21a3406e8d6902fe191c1c6874f0692419c106822a8583489c002c095009e0cc4001832b062a52cc8158fef201e40cc80c86af0d3e1154a0491e51142001401787e905fe3d848c583911fc203b66c490fc812b025424580950d0e16fc1c083770d8e03b49448bf9208a1d3a076c6870cf607f43a74095809e0cc4001832b062a40ac7f7869f012a489c80c80ed07060c0c96c8ece81db329404ac09508d2009204ac331009e02543358ece812b013c19884470006)))) (q (q (ReplayFast.packedGroup 6 0x4ae0ef83971d61045e7958f470b6e2932078c0a5008a27ac02781210246022c18a80f11e5616dc08b8eb703d2263a08bc08b014a01144f5832b01da36dc1cb918d0102184454d894481e3029409083150d3e16d438880f1014a01144f581210116013c18a87e910861d241c880ed022e3a9c90982b71e41045e388869f0256045cae388a5077a47848cc8eab210a0bec28d91b91d59029602289eb0242022c115804f1e9a3c6479480a51dd608a43c287ab103e4702052c22b01163d34027804513d63ca4090869f1e320c541c981b10e923ad43f787e9007a1eb445087850256077c1ea87d525e63cda022c121011608ac0278315088e02947a68f190d3e05c40f18eeb07261d243f787e91096208445089911e52136c79d8f411792525c79880451e91078e115808b014a3c64223804f06560cc411482a303da078c7a4422983be07a41cb8eb483db05c4090822b011602947a6869f1e32013c18a85c509b643f479d8eb523624a44a4b41e382e208ac04580a51e32111c027812102460cac1988315231a3ad401681e902a20a8c3d384db08be210c79d8f4117923cc20b8c22b0116029478c8447009e0cac1988f4503da489c15140a5a44e022c052844706560cc418a93c2814b111c090808b0456013c198831502e2078c34f85b50e220ac4052822903a63a9a15bc2fb07ce3c7a114c71109b61c9c758820d1491029618a804f088e078c090869f0e220ac40b8808b0452077c0f68397014a136c5ca8ee6856300c416040a5872e3b8415b87d5014a3c7a114c1e3088e0484027894f2516002638885b50242022c115804f06560c545ca8ee1231a08a400441e382e2013c0908123011608ac198831505624a2c2238f2b0b6e0bfc0ef83971dda4aac40c881d232e47849b881e2883303541d28afe872f00f42b242ff9e5616dc2238123062a4812158ceb703d20ac426d82011e550ac63938f47041a1c5452442018b6e263a0e9c02d03d2280a0b8c44702e2489c0e941e3814a3ce20e9c08b065655fc0278121024608ac18a86af03a61c4479580310836481440c83c1266d074e045832b2afe013c0908123062a074c7958f3d0062106c9028819103a1fa442191e105fe34541c983bd0a363bb48cc90851e71074e045832b2afe04840278315172a1ae445d88a9072220844c88f211dc2484c0768ea682e3022c195957f088e013c18a922703a61c440b841d3809e0484091808b062a3cac2db920503d2463475b41718b6a1ae4454882113223c84909918d1d4d0486045822b009e0cac18a817103c60484778820108d2074c031420181160cac090822b1de2078c0b88063009e0c544f581d39de646340e941218656018c0f18121045605c42df844713d608041cb87110d1e0ac455f85d70c1a182c4d883830102241403c88ec8563048403a807702e2111c19589eb045616fc0f182010d1e018c38882b10bae2afa158c60d13620e0c4ba4201888e115c228917f216104869138121009e00a40f181710656018c851918d0a6607a47c040458b7e01148be4121809e00a4195806303c616d420d881f10ae048410090a7032e145a100c315009e0cac031852f03c504860b881210bae118c6b141218656018c027802903c616d420d88230f5e05c418a8201032e2b0445a8419254a571408e82b1024246347bf41218656013c0148201062a018c0f185b51582065c20c841b10461ebc45a824301e604840b8835b01ea02f43fb869305e20dcc57942b181e613b41958063009e078c2da841b1032467c20983150e2207b40f482c10b2a1a5c1588f851f123e0c26c842f0a9e12341eec417004a12f21cbc32b214d0bee2949084856346340b84201809e078c1958063062a14bc85341e3865608ac867822b0656078c91390b883c70cac03185b9009e022c115832b1dfe05c418a8ac1231a0e5a0b8c32b00c6022c115804f062a14140b881e321aa3bfc2d8802909a242e422c84c71032208c40f91970f5e1e4c43d8857219e065c56088b5292e4a64ae2807b0a320e5c54b83d5001e165c0798db7056241ba0f1c1710a0a0cac031808b009e080402285c50846136c22e81e31dee55fc77c8ef5024a48e42778c0a83c708042e280450846111c22e850509b60cac03181710e22013c18a802905f60f748628d8d1b1642f40cb804d0d6a2284454919f0f5a1e44a0a93ff03c6053403d84f303ce07a43c543dd8b8a0cac031804f096e484c87e8f8685f7431c25b90cc84030cac03181710e22022c027831504023bf485b929908ae4332100c32b00c605c4045822b009e0c541ee8ef303a6044c77980630e2236dc76d82c5105d029e10080a70a5250cc68585a909f1074e38882fb03a63a82299c7110b6a3e041648a5707ce41b41ca90b287bb14cc195806302e21c4402783150d6a22a445588070aea044c1ee45759f020b2454243dd8e960cac03181710e22141418a803d1b6e43f4604906d1a4a167411982c503be18fc1ee83ef136914ce0b8832b00c6013c18a84590a5f1c4494c41718a0a0cac031808b0456013c18a90ad1af242ac7788d770b6a14cc851852f214e116401485b50836207c42b887b0e16065c56094970a32165434c93b31b8205c443545338052136c8528599214d14be027808b06563bc403190ab062a14ca282c32b00c6022c115804f0e4e) (ReplayFast.packedGroup 6 0x3b047ea808b1fe60a6c5654129903238da079c129014a403c2db81ab1eae226440e91e110461e6440c91a1233e06140158cef19e603cc8038615013a505ca1c877b233211f449d80db0caa03dc3ab8547038a1bb40f987bd0f8220e442e87870f9a21fc6a292cf09ea505433b40f3814a403c2db81ab1eae226440e91e110461e6440c919f232e0614015847101e63f2c3918fd7055e163ca2c8e890596036432b81530eae4de4168900523ee4ffc44b41ab80ce04ac0294185814a403c2db81850e460cec8c6812b245e40340018ff3062a0a7c0d5881b231e17d42f986350b2a0e6a0d5c0a52cfe403a0c2cfcb01e703cc0d58185201906ae01583e4830b019c0b0c04f00a503ce052900f0b6e19b444c8819104645e43c980f31fe61d9c80440f38096002c027900d159a0baa005c0a5201e489c80185b7010203cc08c81131d823d5c0b084d31032465c0058ff30292013c165900d055e1f147eb87231f95002e040922720060464760816102263d5c13180a5201e16dc079800b1c9a17643918fcb00960a64a96400b810203cc052900f0016026ca968fd705325b147e54161888e1164226900d02c24012052c0a529663b020b8c9e116510296913900300ce0294029415182325cfc11a93c4829f187c5db414985ce098c17540f181e242641618fc4814b029498c412b801248ba090c5c5236d03b62db82c714ea51f2054c5b31109027e8df84551c7901e618c940880db00247ea404f801246ca022d5ef00ee01e44734009862a013c115812102460024022809f00da03b405481e907821d243f787ad116a463411b40a9814a02a404f804f001200a4090822b0256489c8949133032e527c0c281e31f6104ae913806d231a00240268405014a02a402780290242048c137822b06560c546498fb1193a02741ca912c81db489c05280a900da027c022804f001200a4090812304de08ac1958331062a46342488fb101da0e54391912d20be101c04e804b192503b6844839307b60b0c8c68cbe814b02a403685bf013e0114027800900520484045822b062a104c2dc812b01da020405288b100ea01e448287b112050296115808b00da16fc0548413062a013c09080090052011404f812b01da02042238123014a1fbc3d68785029e0f540c88e6e814b011404f8315009e048400480290b72048c3a483c1014904ae2dc8d9e81db111c30585d7227d02a604f804f01da22a44109227238202a2076c3150242011404f85b5047902a618a804f0242002404f85b5008a1c44245806d231a16d40a48fac80db048404f8045009e00240148315025601b42da87110186280a036c12b251604ac01e809f024208ac02786af02a201b404b80a90e921fbc3d68a04815304ac090809f0d3e0114004822b009e0c541c8839301da425c22c81710782253a036c09f009e011400480290242048c137822b062a06ac054804b00da1fa44aa8749066a0e4c1eb908f22d24102036c0290f4e20640a7806d132102a6201812304de1de43c187a711421fb405441ab880601342268b5282a3013c04f8121025606143a487e904561abc0228009062a05420c2c045024208ac1c8839301da42220a8c03d0d3e00a409187a71142054435c81df07aa0e5c84492f3035504ae090809f0d3e011402780090052048c137822b062a489c35781d3030a07a409591370362054484487a7233e078c8948405009a172c9ff8c930f8e123423a91af2259078e027804503d2027c00480290242048c137822b062a06c4184815121120cd43d5943522d244b482f8407013a012c3c1412b830a07a409541858d3e00a40918fc31f6211640c29205083605c40f388190e1a4cac23041d38456489c3578121013e1a7c02280090116013c18a87110292269c1588fad07b23eba0b8c4590561052638881d281e30b141648f7a813f03c404f92272269027e0278009032e05c4078804500520484091832b062a489c0f1803d16be044c89793ef01a6422c0ef809f0fba05220f1c1231f6607a416481490f4e1ea48cb87952312422c1ca942f225d05c6078822b244e44ea078c04f00120484091822b062a03c48a6819708ae3782078c4130012022c078844708ae25c48a081178b7e45fa078c04f0242002402283150b6e00a4091920524ca106c0ef81e9032e20647de9197007a0e5c84a809f25e6451a022c045244e022c027832b062a0be402292272216002422b9118808b489c18a804f0242002411582b3005205c408b9227062a013c090800901e208ac1598045032e441208bd227001208ac027832b0662445c884819708ae4b02078c22b01e23e9c945822b01e2048434f804f01160c548848117256a555a08bc22b01e246347d340f1809e03c400481e3032e045a0f1c5b50242013c0048029062a05c60918751029d045e8c68fa081e3489c090804f01160c54078930b273103c618a804f0242002488383d9220902963a88150808b318c71b4009811601144f580091e1e3c6c0278315024208ac1598c6323810026045804f02420114052800901e20c544f58f2b02460cac08b82008257048c4c7411781e20c540f48eb71dda0e4c09189eb022e0b1401e841881e327ac18a869f0e222824018841c8013029402289eb009e0484091808b06560cc418a80f1022e16d4388812b2b8e0024792820d05f9)) (q (ReplayFast.packedGroup 6 0x32da046c5c3036202344f5800b000210cc26e821d1bf21324423883318920c646ab421d8836170c1568001001627ac04681b10866137419d85df08a6331c66084c9043a211c383883328de31246c08c9e886733e42298c9488371a2438f864a855b19f4332421d8002002c34e84c91092210c40f88a11c4e456462d8b51199d06c61568001001632ec4f58df3043a00bc2e18e3b0426390c3429418811b27ac156800b0002023420d802d036237cc71d82138ad6159c10941b18002002c15689eb011a16c420d8397036220d462481291aad06c620d808d0b620e5c04e856d0ad221ec0d8883708fe165c6e58327292d06c609481b086331a34a4141b18fbe16c41cb8d5710ce14147008569109246e46fc8dcb03d20c9c0d882c3140235fc91a85c3004e0e44325864d0d5634bc34484330632154c36a8bc48a0b15a42b396068837023465980310b62141440f841b08aa331a282c68d10f6192c3838cad064e1ad2046c56b0ace023465d8ccf0b761a144d094830cca18743038c9f047631246638ca7106a066442b8514898f327c3838e82811b131c72186850b762684332861d0c0e08ec71d8dad064a02346e844c788a6027470386850b7615b42b4942d1342199438386130c3a181c23f823b106a369443d83250d69114e2dc8396886715b42b48567166212a459e4397a39e11e210ec56b0ace16e401791ed1032207c8d0885708f238ec70b84490a21084e22a814d92ce5aca046c56b0ace07a40cc851526220532005c1130015009e2b485670d21002e346800b016a18bc692864b0e6a15a4109821d0e5e159c2af9467189a482c4a3400b8d1a16f432580d30afa0bc2000c0011d2e002c0138cdb0d1a02320b8c417198a161c1cb4027804e392c00082ad1d2d04a6346895e804f002c0138129191e002c0008e9708f220c48d0868d104e206427a84c71c622a247484129800252cc74b400b80023a5c2e185670d1a4af404a8cdb0016128c253864b022e519c0b841178ad2159c613400b8ada15a460c80011d2e002c2a88c44801715b42b38c1a800300040058e4b16be336c24b856d286a35c41638b22808f016c23281f68017002c0238e130b6e58a423b8cdb10662074955811315f6000a023d17b0001002e0008447022e3a440058c8f08b639f2005c44714420006718800100163a4422584531c262ed4647400ba67e38c400084470016323c226802793d6384a005ce310002111c2b6856b006e460408c91c71c2657ec0238d4f0ba210cc8cf81288003002c6478505233e20640009181004d0a1e01784f88003002c64785171a9e00dc74880010536371400482728003002c6478505233e220c28b8d4f0ba23a442d78001105a1e2414385f1059619b40a445178016323c282919f1032016424280279c26009c73e8dd519b500060058c8f0a0a467c40c8001008e121427c8e128a0b00dc2b6856b085a10ac0238e9108da471a013c00b191e15b42b5810d15f6000c0138819233e10b421580470d363a42013c03109f1002e2b6856b009a10b441488330016336c23b8b5f1c95002e2b6856b009a10b48cf88191056215c2b3802709f2384c73e8513032e066c0058dc489f316dc20d44f58ada15ac026844d085913ce1ad95a70f021b2caea44d9a40e556c35d408d82260232269c01300362fba07ec24f01f913466b981cd0b9113365fb8bd3180624c458980db0eb60f2c50744b79e5a12ce25b8455096512de25b8451089e3c9a25bc581224d10fe02f843e874f0e9caf6449180ea092443788710f6a1e840d1821904950a9e3b195d10461079e40787d700ee17b41534035830609540f3803523d5122e31a92de861737bc185439983860e62122ca01048a090c48542e9828e001201cc2e90071029e17480a688eb0ba4640412d85d204b2230c2e9171d10e6174843888bf0ba459d442f85d214721acc2e906b1108e1748b1085cb0ba4172441d85d223a2056c2e9015904e6174813888330ba42ff439d85d20e72147c2e9051d07e617481f8880f0ba431443e785d22a621f2c2e911ed07fe17481fe87b70ba4a12413785d204da1ecc2e90c450f5e174946887830ba4a0543b385d228ba1cdc2e91cfd0e5e1748d9c872b0ba46ee405d85d2017219dc2e91a1d031e17480c681830ba4060405f85d2017a199c2e910f90cc6174875286570ba43a0431985d21c92184c2e90d610bfe174866685fb0ba42b842f985d2133211dc2e9047508c6174823085df046495c42c1838a352a15bc00926310ace170937885634edc267853a84f7016c3f8427991120024200424b84924d2a11ec285047908fe14682e6847b1b2c1be817f12fa0bc211cc24b047108de1d989ac846b08ac03183271fce3af422c8fec84570c6c18e8002845326ac0398a94840309341208a4283db090c12289ab02fe24a20f3c2e904aa31c200cc1810031078e2c484ea83a71dc42b741ab958a30020c2c4971351054e004923081e70024511827a817f002419940a580124c02045c23f1565002e13c9230800b02fc0798ec10016022cafd9009006e572c802844724d6104c052900f0e463f5c30b80051eae17640178dd50c7220643369197055e0b2c99795fd15a60bba002c797000a48ba045c0f31d8238bc0798ec1006e002c806808b088e112cadc900481173f2c80685cd01e6) (q (ReplayFast.packedGroup 6 0x400582910056115c057808d25a2587a148c21d231a321a08bce172d8633f203fc02d0066043403f844708be1b4405280a708aa112408b8e4308ce385a08bc10d0da2045c68b81fd973e33f208bc033001600c40468e8b018f119c71640a7801639dc6868e3b00620232052c10d08be2b0c21c8b6d0936105a03fc00b014e39dc016810d0066000403f8d0d00624b440468e51014a38ea053c02d021a5344063800b1a3a029c6808477238a479a053c02d021a00cc56180a709cd031e000802d021a00cc005856b0ace04fc018899125a2084c40f88570a26064422f846d1d16396c0468e43014b029c561402d804e002c0008cd5196600b464a8031011a32ec6638213199e139c29482fb0932342c05780a518b502be2b585671c4e065c22b94d6814b16fc013856908da2e7c08c80a5196e57ecb9f89fb0892326c16e8b9d154609fc5a7408d99a211da016c02709ba33040138cad0002132442188a10d3a009c0058cd50b6a1c44abd8323194e37648ac8cce804f000401381170b6a00b4017961123da0e5c40f88672c26023471a8e550ace394410e8e5b0d2602bc2a78bfd0982115c08c8c7a815f15b42b48bfb1832112424b8e1a811b00b400081170b6a0e5c01380af018e023426e8d00811b15a4294808d17f6125c26e8cfd08923432063c02f0b6a47b440f88672c26215c40c919f0ad6159c735821d1d02031c64184570a2102be0008117005a00bc2da91ed103e219cb0988571032467c01381fd0002045c013802d015e0234148854f08350a462b48567184e2c9c2548c28815f00bc2da91ed103e219cb0988571032467c2b48567015e07f42948c2d0ab6309a0fec56b0ace39ac10e8e81018e320c22b960a818f2e7c08c95fb1c4a0e4c6a140af805e16d48f68397103a478440f887b015e0e346e840af864e3742028c45b0a2100b618c842b0002045c2da80270ad215ac2b38df3005a37e4204869d0992213442288490fbe209c0288417092e37b41c98d35015e421446b8c431aae141c30b82af0b360b2c2e38290815f10ac6f98051004e000408b802d1bf2105c24b849b0992211c43296131c0214c4240856b0ace30846f68df90992211441385072c060e4c69a856b00ba14acaf9864f1c0e00dca0a8c6e80a3045c000802d1bf2132442388652c26380400085690ab6153c61687111b9500b62158df3022e002c000856b005a3804387961310ce223ca358d57083642142c584cf184900b62158df3022e15a42b3852905f6355c1638b3d085637cc17d8d570136045c30b82c70a52126468580010b6a009c2c385891bfa031c26e8cf9005a02bc24b84a91bda0ab470383d703fa35fc0288d3487af38243668009244636944ec96ff1a6502be05783d709fa14aa215c001022e15b4a0b883510ce584c01389eb1c0221242648df9011a15a420d855b0a9e12a46168c29164d106e2b4856b0ace58c461043938ada15aca5842ad8ad6159c22782ac822f002c08b8e0d0633009c4f54117804e002c00085b9005e39dc10983971d16391c0a78e2d2c9e045c6458e6103df115c968414f801600042b5856708925acc40c881f233e215c27a8513191604a60c892d8822f15b42b4964f0bae125c645843d08ae133c602404d8ada15ac026882b022e106c71441178ad6159c21585112c1e386a026c56b0ace311a013c027088e00042b6856b0252053c0f7846908d638a4643804d085a20ac42484690992045c72d41ef9c0e11b40b0414f88ba118c7034129829e117400080270252111c2b585670a22214c42184c9022e37e20a7c001004e04a4223856b0ace053c28888531086132408b8e1a829f04a4223856b0ace0ab2094d2271bf9009e01381178ad6159c04684a3022e133c610408d8ada15a42b5962b182d009e2238001005e4b440058e6109f220648cf80271c36118c72d82131ca1009e223842b09ea396c2368c7a8017002c04680270d1a111c2b585670b86257c6638649193e187c2888cbb10a646846244027811a009c0a7856d0ace12942578c1a804f1a34000812903de16e404684472c5200bc3258dd12d6620648cb85c30c92520c3098d5d0586492401383931402361c0f493bc8253170404684470016000422e84690252025418c412988d211742e084470ada15a42b585670252388465b8e29013a144442988552342228c624847f1ab6165ca42870722b104a62e0942b0ada15ac094842b083710b40268c86825320ac414885710663124b0e81291ac90c662b585671c86385c71d82ad989e10aa0f7c08d088e15b42b585c303de11b42318c6f1bda0134216882910661a14a4191cb1aae31246f941ef811a15b40f784b109462fe43718c1c83df02342b381ef17f21b8c61841ef811a15b42b38081094e192c5f99221188106c608c8c5a811b06c44f5800b0002170c04681ef0b720e5c6638ccb043a333c34282ad1c4e38bc62d42ad8ad2159c40c881f2342219c62484c70a9508762b5856708aa1444a6a8a1283df15a42b38cb31c0211e441a88670a9a07bc6e5408d8002002c4f581b10b86023410e82ad196637f418c8dfd089e11447038e2f18dd0c662b585670632355c6248c4710690c6635286212d2644f2156c21d0b8616e42298cc708920ab46248319193d0ab62b6856b106246844138819146a10b210ecded08a6) (ReplayFast.packedGroup 6 0x5a4450b88410fce57a21fbc65902fe23d403b8b8d10d2538c50b43db948e0f5e500866d0e0e18d432583d713e2488cb35837b1faa46cc6f1905a87af0f44b358a1087830d6c1c2837b12a6285c4f8807325850ed61ad8a4703cf1b244be81e6872f28a4523966103cd0e4e12f8183070a45ac4308e1483cf29140da96db084a05fc47a818314860e4c51e916b14620e5c1ad96d703ce27c21cbc39710ee20540bf88f5076a1d8cb7f43b5849e29245e58a00872f05fc47a8a430d924afca7c93f32e350e4e127875f01b619546a283f723d236f442085e7102a5b5cae0835b0e2a1b9452441b5abfe09848ea86c90306137468f81b5243e4aca1b0c17f2cf10d7e36484a90ed6290c11888af29f25c6cada95d286bb093c06d96d922a61cb43cd8a4710724d9cb6d433b923e5142191c16913ed0886110969a836f38bc029410182fe060c8f5923b036e016c56c8100863302042e942ad855a48ba162d62517d90aee20b809315b22db49b742ad8d260a4600486e2847f0dcc651421f843e115c22a8f48843f44dc22d8f28843b1d14364841c842736147db84511d65080e04087ba83fb015425041ef92b627320decc011862142461141b184621bec1ed41718dda03ca0a7c08505d505362588134826302040a44127828e0f140024121915a105a08bc23f06ad044624e843c820706a40d38052800300044a640f3800221e2065c001043d031e0008786818300043e640af80ae4eb2053c1310689023680983b5011a08f41af8a6306ba297a052c05d0529023652e8adb20260ed41b1823d15ad01fe91f83c080a35c845f1404d9256149cb788bdb124e4ecc4b7886d042e4e32021cbfd14621524601403b982224cc51b8bd716361d6c879821719d500e63a2808128fe034c2ce9465067612fcaf1899905ba00ec4f6402d84be4b22015c6950461009e2fb873d0e760ac2008c49700b605c2005c455002100060138039005a32540058cd5005600040218cc109b6331c66596051976323465b82ad009a333c8c08c5a8087009c01c802d192a00040058cd50ad246e442188a1247232b2016c027001600e466a802b000200b4660869d09c2132466588430e1e22848ac8043199d00e6015800b000200e426d80511cee39acb028b5f1c750146015803909b6023403f800b00020ab405380511a22347467e9605191a3402028c02b007e0294000805110aa228ca23845b10ae221c15d82ad001638947168d391b06237407985911b51029e015803909b6023415680a7005600e426d800b000232340578c8318ee581464540af805600fc09340a780562ed4639408d80fe00ac95d800b00023a2c68b8e711d0258147218c8d1c520134b108c86809b15ac2b3819708a23524046403980fe00ac95d80010ad200e40268d171ce2396c0148197014e0d82026c02b000215a42b5804d1ca21a7470f80a51c410136033802b2576000422d804d014b1174090403980fe139401592bb015e396c7288c7b055a11aca158e1b014a167401c9430815f00ac00084c910862284057846b2e4902be000869d00564aec6439497014f0c54916407f822601fa028c56b0ace0142046c56d0ad6580203fc1bd005500b626f802b8182032c015807f005a032c060802b014e02bc063803b00163a14046961b1c7d01fe00085b923da207c433800b0ad2159c03f854b0e26379a065c027196602bc57d80c7805a13aa060c0af005a009c0058001018232cc7068e0118de58145b78df281830304057802d018e320c0658afb1a21032e005802d1d0a02bc018808d16de38fa063c0c100160004065803100fe322c01981031d1611b473b814f018d040e000803100fe002c1098e768197030405780cb15f63432065c00b01962bec68e40cb800216e4b09821d10ce207c20a84490196040c57d8c5e82072bec0fe40cb95f6345a060c0010b7202bc0168027001633546658c5b2c26218c433919f2342207c23b84151976111cafd8c9b0726331c65b821d2c9e333a057c0af0226009c0d840af805a009c05780c080ff16e403f40af805602ba060c113196502be08980a7800216e4013800b19aa332c03fca812c2500b62b4856b0ace00b403f8dfd015e030467c80a702fe043463781970196276c26789d6819705fc2b685690956153c4e840a7814e034c01640c189ba02be000800b00fe38342da802d1bf2132442188a1015e33e46e587112af60c540818afa815f000403f8df90992210c450800b1c1a48e46e540a78002002c03f8e0d1b961c4405382c51aae00b40898db6814f15742b48567167a15645a0407f805a000403f80af18fe00ac0608d0d014e032c96889911ca22064294919f23fa13d424b8e208197111c22684591c420c8c73840c198fe00ac0058e770196111c22684591c4239c42eb808d1c765b0c24b81110181032e00092d12c3102be03f802d0002045c14880af0076080c26e92f318ee38d401581ee815f0a44000814d019631dc0578d00829b00ac0188c5e81970444000856b0ace084c0a6844708ae11246438c73092e175c060c0cb0181045e000807f005a0a4408b8c772d86317c0188213190e0c64223844918e60c8e24b86db0196105c2c4805e863300042b5856712ce264208bc0010056389c22b80af10324b448cf84f5022e0c646808cd31a0d0c66b6186fe8523))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc0bc97228023119400841179fe60b2401789dd1d7e38bc7fe818709f2207c40e8fd510f6478408b415580a60dd47ff84d71eaa489c7fa802f036e3ff40c3815509f1061e22c844b1d7e011c7fb403f807e18da0bccfff08d63fd42328ff71ff605e47aa8ffd08d63fd42d98447245e0c540018415103e21ec35a87111fe505e66ea8155903e207443d91e1006e09cc0018315071a3fca08bc315045e000a032c46b1d7e3fdc2f386e30b623fe446c8117086e1404032829d03160a547e441179cae466c4d740fd84fe173c399833e81bf1a7c18f955680730d6c01c80fd010259b434580de81fb0d6cb3683a105e1037e2b087630e4229bcada82f08073158407e80df06b659b417382f10e4e2a4c3b2865f046259b45dd8117051a00e48af40fd86b6037c2b0966d15260324009801b081a4cea064c25726d60324539820c81bf0d6cb36812f16b9026633682f1130218d403481ed13560f5404c93510e624cb204cc5490a8e27244e38265139901be0bb824900ea213a034ca47047215dc0348a450eba01bc04c80fd12a60804285850f147e28c44f88155113a227c439881524361bf406f8a2882ab070452382390aee01a4037809901fa254c2858a3f0a1e28c40aa811902f21b241ad8a450eba19dc2f38d31039222bc0c38a288383055411c809901fa254c2878a3100d2291432a8a54830f1dbcaeb4179830e1b24301841f1a6211bc1088009248105564f8823900d2291447a8a47013203f44a9850b147e1b242878a310aee0804037835b0eba01cc0aa8a3d07ee19548a980db14521e8c963876f113a226c33b81c90bce34c20aac0fd12a601cc11c8069148a291c04c850b147e1b242878a310aee0804acf9511142e130c2678a8f148228340e08669054e292207ec06f00d215545234099813223d407e817f12a503f6037835b047203f49b08a2881fb01a4522823900de291c1bd8a1713e20e0450885770402026447a8af910de1fd407e8a3f2a360b7c50640fd80de13ec52340df8ede226c3648541039234c4412850318d10266037835b047201a4522875d148e0bdc1e08a2880df03f40bc8a2900de254c0348a450472026450b83652d52204c43980df146215dc100875d148e142c51f86c902aa4fcc2c181c98a825c6c15884cf086e1bea07ec0fd02f3291cb588a470ede01bc4a9823911ea05e428596ff147d05e611c8069148a01bc4a98099142e05d43ae89f106ce13fa04cca4716ce026407ec06f12a608e4514936106de27c204cc2390aee01bc4a9820100d22914523850b0a1e28fc5188e09237a4e74acf9539084a130c5208a3d14925c6c376865527d2552c292886a80df01bc034821a80df08e40348a4502fe23d4128875d148e01bc1c98a3f013228f406d8655047a014c50b8067010e020c1f1817b0d86454c963879b0a8220e406380c125f21ba4291847103aa290204cc06f148e01a40bf82eb04be1dbc0bf80ef0cd208f4029808701060ecc04c8745072a2bbc232814e81331dbc42c406f847205fc0348577098101a6523806900de0a144a9406f813228f4252819100de080a04cc06f13ba020447a823900d2094452391530f3647dc4f88099142e03f411e895281fb291c034806f010223d411c825122a61e6c8fb89f10132285c365879f0f6a036c1708a01141a196416882cf04fa0aac8a18357143e28fc0b983550a16229c50840998102026447a406f810223d40348a4713e20e144a9807306f6285c11c825100de143c51884a5147a454c04088f50f3647dc04cd5e9013101be0348a4706f6285c1c2895302ea020447a89f100e60d6c11c93d70f6e1e840378a310496036404cc2e1141901be04088f500d2291c4f8838512a601cc1bd8a1702ea0d6c11c93d70f6e1e84128915300dd01a611c8a2900d205643498239145201a4aad8a4714020f2c4c28a4880df129451e406980d228f4514809900de08e4523850f0a12254c0f38a3e813301a451e865d145208e4523835b094a28c45c5850912a60d7c51f406f894a28c2034c08111ea036c11c848d14521d841ef8251148e231446389f1260a254c1ae8a31072e181451f836100ce01a403783b521ee22bc07e880f10261fd4b838a1106761b8c1be8a1702f61b0c9f293a305ea05e4065829d05e6287c0df80990efe07241d28521235e44421dac35b06c657543658a1686c3291c06d82392d7e0d6c371435d81b61d84982895300ee15ecb5f8509076a28fa11cca4714860d84349808111ea12bc51884a9147a0d744a980750492454c3cd91f701b608e452483d714520b846d18a0d142e57a44f843d786ba254c3ad92e706b60f5a11cc35d12a6020447a84af146201d4124855b1a8212a451e91530f3e1ed43498a3112a608e42869221147d08e65148953010223d451880750472285c3658683012612fc4ff8f1286c3291c5218a4506c227c41ed82f087ef23d4522875f2db228f21edc36114521d7c1ae89530dfa204443f84b1146239642558a3c87af0d946be8a1686c3099c1eb83f686bb09841ae8a4506c228a41ed83f7a6ba29221b0c36106bb27c40bf88f5095e12a45188a3d00ee0fdc50682e114524c543cd87a1107220441ae83632bba285a1aec17f11ea093c06d83f906ba1cb49778a3e87ef12a451e84af146227c40bf88f507ee28a43548a3f047a) (ReplayFast.packedGroup 6 0x1584b79407d81a6272403495d1044e26041de88751302008c4e5854100fa47d447340d38ec6035c2ad95d10e41029e05380c9a6321c9a053d22f01da03243b48993130215040aa83fb01a60f3c1db8069134a1be430892a3014e08c2069c0c91302150401189cb2632158403485dd01a627220aac7690046272c9118d2d241a272403488e7079e47d2076d3192951034e8fa80d2819326044c989ab0786008c4e5875f12b20fcc408887f10161ffc17382f112d6046407689c9115e15040298aa1070e070437c86f7134a271c2a2932900d20aa4064828b0e9d03b601189cb096212ac4db8e591385034e13188e6804705540d0808111ce19b4170896b13021a4c0d3868d246248bc7ea9161270e1c6c65080d320b603b401141a783422604170824f02aa264c3b983b7079e269403486f927821b6433f86430c82069a127c155132606844e7824f04fa25ac4c083d123660b84223866d00ce48c4917931922c24e1c38d905b1942357c01140d383be02f406991b322c2328213ec1551faa273c0aa89930342020447382e113020f44918922f26324e1c38d8ea51e323b7c05e8e2a849f27340d080810126093c13381a10102011404989cf02aa264c127825900d20f4c170877313924f2438c8f15134a158c3dc853f0e06147a127c1a112d6273c0aa89930ee610041bd898105c202261e8808882ab0684040824f02aa2732127c4af1392068425289c3049e0e044e6424f8102239c06d81a10ee634b44c0806905c202f44b7898d26f6273c15482ab0c7626920d0c29f09e62734349891f053e06844e489ab21ee204c1589519138a1dac41f880f0fea1a4c12785412792277c26a86e318ba515441280250c4a4c5c4ce8421083e11c493793e5094a09f44e1899909262632127c81310e626ac0d089c90ec20204473824f0b050ac6b30829e854b0f2c4c0429f939a068434989ab0ed60a7c1ad94b70f010a7e4e493612bae260a0d0c9cd0102239c4d584af136e12a44e1829f0d921b2c4e2899d084e06844b5429f810212a44e184af053e1a4c4d588e701b60114b4a8d31139d0a7e349835b1afa1e0214cc0732db1050e3b88081095e12140498057028659120fec46b2856121420b8ad90b3e37ec0fe421d843a1b72144c9cb138626acb6a89c88477034c7d341a7a6a64d6430486f9003e0c2a0d0c0db00ee0d8c98a92e70f361cb496b419f9b9a25920cdd5a72d121e02047c08f0d261dbca1f408f833e0464049856f0d264d2456c84890976023c9a386e105623eaa047c119011e1a4c4068093033e57fc2ad95dd0ade4d2456c8489097646040d7949123ae5b6c625849f047611d40cd8704833f1a4c08c84c083370e8c53f41578d3a13bc2654131885e055a057c1a7015d04361ba87f281671a54178408d8eb20234086850f0342280409882630166066c1bd8918833706442238e6f0eb202cc47c819b228609f4b5289171aaa17b4152886e833706442238e6f0eb259c44894131811a098c0868759016624240868191088e39bca7b410d811a0db4086819b026223e20cdc2df11f104361b6808d0eb2143c03a88b92536537c4358871016a28043ff87a10496085c10c819f027e0c5c190894927da2982046c759062a043404680b2821b0c54046850f021a579c584410d930e2c34040890a8167143c24888b8813f2cac040890e81134e1c950922f2632013c1a5402387521612006cfa50b623e3c18a800d000a06640448ea5006e489c7ce803108aa5acc73a809f021a4a6440f81df1ed20474383885700b20a9c01185190e4636ac11085770a9202cc9c18fa2811300147c781990dc63e94033829f037225ca006cfa5062a3e3c197800d1efe3a9434f845b05323da47d2829f08b6066ca4b80891156172c3fe8f9f09060dc2006cf8f05ee3e748c08fa51f520cbc7bf869f062a525c450800d05ea3da2006c7e922f20cdc14d8c57001a0a2217bcf8f1f520cbc7bf83150b7201e4451918f05ea3da48df97471f4a11245cf8f9e85eb05a493f42f382fe488c25c84c083fb016c0fe42d183ae05a44e942cf83725a740198306856303a46d542998532066c19b83710ff21fec3f48791234e36fa153c11924d509fe05d86e3012b09fc5839257044a16ec1758669012a2ce213fc26304fe2fe425d427fa44612f211cc42f27750596346823902ca1b8c2b0827f054e44f40698f8f163e28e41e48b0717b10a9e13f82390dc600840bf855b035509fe11c86e30d1a01f405d42398d0e08e403e823901761c7c38e82f90b764d1c599851f0c42014c930811905e20bac331925684731c7c38e82f90b7651b4343855b098208e40bf83090d922b5401041658ab61a3422384c1004205fc56286e312d215842ad871f088e0084b7f86e10d0e13040bf920d023206cc0b28579079235d211cc3190f7100864ee8f0700422eaa117d73f00a5086e4d589cb11ce2d844e1421184c24b22101c32915bd009e2a78026808b57bc0228a8d12d508063b1919083cf238c47d41c982160cc20e0d413071d035e2588c450d1a035a0c3c58d13d105e611687d282ab0e043dd4117920624b41b18922821b16ccba24065822e3ff40aa810d1fea136c4f58ffb08ba01940014117821a25a47fa410d821a0dd47ff410d80a6045c7aa810d02f23ff4236972282f3045c7aa85e7021a)) (q (ReplayFast.packedGroup 6 0x1460b2817f029a098c12983050102014409786bb17c24f645f1412f915e30bc903812e80a3044c131820d02ca05fc0a68253060a020491e80510c6a0c1c2f3831704bb098c17c825c862f461c3714165860a098c0a6817f165a2cbc59489770d4e455c2a0854302ca2c9a182c11b02260c2413182f9029a0ec49278541060a27e2046c023165e0234594430b8ae6073c1d843098616098c17c814d02fe008c5b48b8306121914a8f93610a822e1c285816516fd0c2e17c8ade86132f345b483cb171105963648165276d0c1eaae867285f304640f342f5829a020417a42f78232054c02942f589b2518a0a6c14d02fe0e84004804f21cd0ba61fe83fb080e0b541b980ac845f013c11742e587d608ac03183271fcd08be142822e85bf01cc53342c385ae101a0b0c01b002a5302047c08f02c10b063b89268856b00241c742b191822a42155c16309a102a62e680a8854b2b949a0930a80d70e04035429f87a60ba204ac6e3012a0bc2026d1dd2dc900ee1e680430076563c02688af144d029616c8b7501490a2e116915a80570dfc015827284fb0e14652402b80da00aa078c27d01e23ea212bd06f05863e2a015c25f02ce4b2400b837f244e09d42d091d706f20e141bf825f02ce4b2412b801704ea16842ce86d7244e05fc4fb802a851347240b19666805713043dc802a84fb03c4705423984724e0a132c3fb027101ae55a82e1270e2ad412d868d2d4a0ab43b5806b04af489c012406b8c02093caf2806b0625093e536896314ba29c40468a6481db15240764087a9e203fa00fc053010e007c3028053050a529200fc053047a4ff4041824f298a266416e801f044a14d2127d2d5084503ce0e186ef01e5023e349808e84771b8c55b4237856e0e82064c561019108ceb508aeb26c9082696c805283a30744b6e825915d60822113c6cb06ee4da2111c22302fe0284178422382c635cc91b806d2d39086e0b1817f041a599c0e597110fe258ea10bc7a101f5081e11581f1245e3ea20f8c22b063e0012001c1ed0006001418e8fec83db07b4855832700c507b618d86c4811f023c307400d9f5200347d041e78012014a0f1c2c915d102869178009010200f406880a108e65a949f789b50f2e014a047c46d011d01be286806e8383440c11b4165844605920dbc3d906d1042e08592088223176c08841a7809e06da0d0c24103d9066e08c95ca832738cc1f3417986d6064a0b2c23305c905761098dc6825b04b405f41559faa014a09ac10f165904be9cd92ec81db25bc9d982172df621b204ccd91038d01f60f3891b14f1008e03e89cf0132272407689ab004601a49e4969e804702644e4807d025e008c12b81350a824dcc4ef41358046026407689ab13922574457412f8226008e01182f101db02644e4807d139e008c4e589810c6a098c473917300d204bc4d286ef077e4b2c2a089df03a25cac9178135130202644e4807d139e008c4e5826311ce45cc03482590c6a04bc4d283bf0dde4b2c4ef854103a203b44c6820702aa057402e85a282ab02644e4898104c6239c01189cb00fa273c09789a5077e18d437792cb0a8245cc03480ed131a05e409a89df12a211c42408675138504d64c08099139201f44e780231396098c473917300d218d409789a5077e1bbc965854113be074412c924d262e1d1439d874711a2082a097c0ed131a260404c89c900fa273c01189cb04c6239c8b98069026a0ad409785412d424d94b88815c825f260404c89c900fa273c01189cb04c6239c8b9812f00d104d64c08099139201f44e780231396098c473917300d2528c4ef812fa43a264caf089cc81db260404c89c900fa273c01189cb04c6239c31a86570fc222ccb3982a9134a528c4ef40bb87aa091c2a4863509161cc4b2a4099817601a404c89b700fa273c01189cb0962128c47389c30caa036c9a68980814f0d6c0cd409980fa273c01189cb014e273412d8098814f1dd405380d79b7201a2053c0a711ce008c4e5807d139e26040ef863507aa02f4325823a814f111c05381351355029e05380690177096c4e640a7814e0f7c01189cb0956270c32a807d139e1d5c73192f51016179c4e6876d04ca271c37680c10d7a1b72053c07d054a273a03ec981014e26ac01189cb00fa157c0348e8710261f0c1e481ed0ab61d7c9ae88f111ce02f4879821703e204fc91381e280fb01f44c080a71356272406b806907925bc4aad854503562b544e386c910bd01f603e84b11302029c4d5802300fa157c03483c911ce02f4251821a80fb01f44c080231396029c4d5875f1392094c07688e7017601a41e48e8721e602f48fa955b1026085c160854122ba1f0c4e381f1099e5b3a076c9c900fa260401189cb014e26ac3af80d700d20f24743881310e603b48ae84a70512460c31796fd138d03b606b80691392260405389ab0792556a053c0ed07f62734b2080a681db488c011920d139a01f426040bb804601f405d860081af04bc053407d81ae03b403e89a481af035c0aa970b014d05564d580d7096201a401189810792089c31784a70511035e03e89a50df201a43b180231396239c0aa80d70b161c84a2789c70a8226ac4c081c50ebe33aa0aac02311ce01f44d286f91392272c11388750c5e2fe42a08e110bce1b8a076c6f900724f044fa88750d4a2fe40b2407d80fa) (q (ReplayFast.packedGroup 6 0xc602882f080230144260400f82ea1b0406086a306790006018911b00524384028800900024484008800e8003489c985800120b23c5c025826b0052438400482b7223e00e49139107005e100c0288287103201e43bc811d006a16144448273270e09d4002801505ae167c09182bf21560e7c1a282e9016608c201ac0391e2e489c883802921c20adc88f82870002416403c840304d62064017804b0ef200242db8ddf006a04fc49d8e4d009207840f280f5024a051409181410196444c8558813041e0fc44bc8e4f15b501e69139107007200a487082b7223e0a1c40c919f013a026c8889081235e50d42468d27221d00d60028029230e4382000c02921c200c415b911f0072489c88385b708060d04855826f0e4642042c2809b0c2e00d478b8001027e448434f91152616389cb5c8d5f022624ec40c87d90e162ec407b928527ba19da000c0351e2e00e439190810052438415b8585244e441c88f8ddf000a4c2c04d85b7000224ea01ac02921c2531c01a403180524384004803111120012018c541027e001401c80b5006100e67d2802902564382014c029000a0d6c88a8199004606e401ac00f224100c60f5820d00d100a65719227220e0144a59911f0b6e2bec7d29121005e00a2008c1af051d003e03d8005244e441c007911b2966447c3878aec801f003c00294b30021003e9139107001e00bc01a8029805212d48554029a9da01e2008d11f244e441c007802923820c9466c91131032208c85591a10f3200e400880bd00622af2008d227220e470440e91e1103e215c41187991032468466c90ab0052444c007802f0022444430a809d262650bc8cc847d0e12146c14194b9222a13b40cc8514802300a48899227220e470440e91e11032465c007802f0a8200d400882fb21020abc715947d222a2b9401881e50cae536cb4c4039a23e489c883802f0072444417d90810b0a516201cd227220e00bc01b8615013a11f428d94b90062445401c85fc8063066488a4029824a00a478b80b70062438205bd227220e003c01b82b7223e445401c819b050e443c40c884302ad01ee03690e08063489c88391c110461ebc018832519ae445201ac5b90b6a441c3bb911e8053489c0148197222900a60929107019a438400491c11032210ca2484ed10461e4c3d7802900ce1024b96814b03da0d0482c826b00961de401a807b088e32d446a800f013a125c8884035816e00d47d240cd832a2b8204bc197000900e69138302801f01447d28afb000a00c401e91c11032208c8d087af257a2d7c88f80a12222185401a800f08f61234692805108265044275400f801e025c0ad80cc806b0c940f6848f21c100667ea8115006a006401c408385a2008201cc0c5167d006601a81150102246401a81152d4a006401c8297020209540b1938a8073031408a810104aa00d416896a51079006601a81152d4a129400c816304aa072c9c582970a8222bc5f34019806a045400c80c500ce020c8a19445004200e459a89110af5020e01a81152d4a019c6998b35161e0166128938122a500d6349816d0102002c02c8035187a00648a196a5022a2e6434684ed00ca00dca60805b08d603444cf800b088e1a3407188171032206c8cf918f0106413c3be90f08107002c223866d1c4617ba01ac163010600d202cc0592d4a088a02cc0c5022a4574010800b2d4a13ca00cc2a700b25a941738019251901560868b2c808f56bc0f490dc8017364408080810972002c00ec1f717563f5400d80550b3e0d4c15f89b4801700dc913810109720284349800b010200740b186e31802287408b89e5017a067a00ec0a10202007412a92a3154e09dc13985a102590076913810109720284349800b0d1a020408481f71faa1a0c34a8047003a02fc17f86d90f1a0f340c386e313ce067a084d2270d26011c57286e31801002eb9281430202047c0d68225018a105c32e848d022a05ac04084a1244e0434214802100ca1b3c89e8f931f223e5c0308031001604247b3411f823e04040408221006e0bf20b5c10102c65a720a1c0811439047e90881018102024a04fcb131646027c0378b24818b04542148081095e12a415d8093022a3f545b6826115b2050c9118101023e30040cf80c5052e279405e8116818b02049c580c500b20cbc0c44101810212bc049826109524124a5385df0201047e3678c008093012408f877882cb093412888e4806b36ac01a414d82a625a4371412f8386032a089c02f1ce5041e556871680a309744ae810700a208dc0b28051046e04bc4ae810702fe008c040814d185e5aa440587ff1026202417c8b83165201443b1823705ee05ac7478113177e1584ae786f7184e178c37882a9098604348c384e882d72574083817f004602040a68c2f2d52204c3e182f917062ca41e18051046e01a40a3968b0402309a0b2c8af025f1504393411ba6c230c208cc2c904ad041e083811900a21b2c3b19455009e1b8208cc26317cd041e13182f902320fd2028c95d04c60be40288573061205fc0118069028e0014083811b00820caa028c263029a05fc040830504a605940288541025e22bc35d8be917ca2ab4990412f97c604bc619405184c60c1411b805105ea445a028c11302d6281c028416b822608340b5811b02fe008c0a68c330a1e142c61c8c03184a1b24208801b1741) (ReplayFast.packedGroup 6 0x21c4049821682ff008c0578be325b22f4c04a8be915c601d205bc191016e2f9c04a80ce816f008c05b80af01c21e945f240b7ad8e02dc14c8ab4824f5744ae7409f87de0c54093809f24561b8a04fc1df056e17740a38a5102fe0d6c1f888130f86027c59381a52d15027e04f81ad8cda00c204fc027165612bc254809e834b151c597419f817a2c2209ec13d1651026603980c0812b02544fa86f30dea17e404c8c5c812b0adc34680948307058c180418183021802092c163024906062af819482fb058c97d4109848252b2070c229015d01d603a80e08017058c005812b17a900fe223803e81cb03bc084403f806200ce0b18033055a1a4c12a93cf0ed60534341839b058900ce004803302c6095401f80e503f6017c0c0817d0306110c2ce85a7236e2fb20c0c03f01ca2db420b8033093e0f92072c01d26d9012611a82e500021164017403f96da105c32e8163009200fc6b9828b0b3e50ac91b403f80922db420b865d11d600fa024c02b07122db420b865d02c609540248d73279e2a9c0e684a11c120c32024c18116da105c019802b01ca0f92019c163041a01243498009005600cc18595bc8067058c10682890066489c18182ad02c9066e0ca868d065a00c20ccd2c527cd065e0348b2d017a012a0cac68d0022061e346864b0d1a0adc0c38030832700640dc418d80460b7c054418993822aac03980dc82cb008401d405180a2059204ac0510129007e028801e830f014413f414f80a2053a045c051011505fe028824482db0144266416b80a24ff20adc05107b9055e02889b482970144296414580a2241a0a1c051227904f602889e0825f0144b88412d80a2230a092c05103fd0116028804482470144722411f80a2237a08ec0511cdd045e02895f082270144480410980a20bb2082c0511241040602888f881ef014447e40f580a223ba071c0511229037e02888e081bb014449b40d780a22432068c05112710336028893c8197014449a40c180a2247205cc051120902de028893e816b014425e40af80a224a2054c051121d021e02889428107014447f40718aae0742032c573005d011e1f0812e803b4b64005cfd500a2002417982f100e200240288ad9059e0bcc9138009001638bc0418037238e014450e8d91003a50ec5008297163e011c03240839c5e0a42038c1af05e606b402880af1b2238bc3718fd505e20cbc00580c506a20a5c041402f805e489c787402f80e23a9402982b71e3238dc40e91e1005e069c00085b30826021c2c78edf0e463b4c2e6930b1b81021e20981a7261619b40298f1b016a00140388ea5056e3c64004802f034e000402880df1de20d0476980a9010e3b7c9c382f105aa0b5c1fd83fd015a064a05ad18700a5026e02884ba80e3026c9458f0f02563c0c0288afb000a01c40508f1b186a1b9c5764071825601c204dd2bd1e3101c61568070813308bc01840878b5e0b1c30b826d0cda17b42f48051010e024c78782eb059622fc20288c908ba3c42043c0870d3e3c6a043cef10bda16bc163809b0c2e014c0a983411e1e3b4c0178287117a24ec08988190dd6090c8cb82af24ba0b3404383988127100c93382868103014c34691630dea1b642ee807d05ce024c0408ad9082e0afc04c409381021a343b285dd295207f46e191630c0201f42328037012609a47228c3d178e0cca049d3a7064604f45f5407d8d2601e4346944f0eca020403e8093295202fc6e180b500a600dc7228c3d054e4cec17f40b58012024e913807d05c21a34a2791630de61bd42fc8155071608fc139801713ed01f6170868d289e0124444816d1b92458c6e18a25230e02e4a39859d2a2a0a4c02a404980920204a0d407b8216014a01dc38b00560e2201cc02124460dec01c803b0096036c125879b10720d6c1708773032201ec0f78e09020a2d5203dc1a501ad012e02889408077488c1b9837b170d00e6911837b09523072010c03b0042488c1bd8c008043008411e8c0080430144003835b0f75001e01c8bd30042001c015804a800f01ec0108051163e01f48de8e09031a1b543b9880104b21a0c159800706b2127c20b407d81261dcc400868d27a202d403e80b707a20edc60a86d901b902de3b98801066a1a34336911705c21a4c88a85af22c244541f693b520a902d678980b38d1a3d0416480a11d5d01ee010837b2d490086010823d007600841bd820880432ff40108a3880f300ac25c402180a224d40108b1f0076014405e807927a255cc3dd939d06e62e1c1e7807b01f61e748f98ce1181901ee028927480f3008458f803b0ee61a3403c89bf00e62ada03cc0ed017a091c07d8c150f4221c42bf919109e1008601d802b05c200840298a5b0016075a01dcbd3007300e45fe807b00760d6c254809d00f21a342ee409d80a224c203dc03b06fa300203cc051008a2fdc8da8c02807730044be80390d9608240c0803b181d012e0c0804a8077098406281ba807300ec457854100720126346872680770d6c6008693296d00e601c803b030201241ad804b80322012024c03b0aee4d8401a81bd007200ec0c091c9180622bc2a1854102c6382413d94ff17f500ee600876b0d9600ec1ad86930dbd00ee60188af0a862fec2bb83ef273a3ed201cc57707de28aa01ac2ad00a2300c2bb83ef115e150401a9309007500d6457854317f5)))) (q (q (ReplayFast.packedGroup 6 0x4cd40328a6d00ee038a010c35b06f60df4010811d00de0ebc04a8d090e0225b403a8b0b2d2a0f1c10c959c81570fc440987a326c256749d280cc814f046c007409d80162cb202ccb29001e02a402c8b2280874fc41c7401b80360024907401b80a6483c64c9227006e09dc2cf8487003605840988bf48017010c00581148087010c005809d001b0284040869303ce00640cb9201001902760aa800b8086002c050868d244e01b4004804f04ea09cc2cf8015090e129424b849b248e00846f1815680871dcc02183fb04f2489c004827504e6167c00a96388087488c03e8773244e0554696809b094a014c5d5859f090e006c0b082392b51002e05882e1001646bc25294350d2a1a4c04d804328aa02740048386813b0074019814302a612da021c2b50066065a005d1af0016129400e8ae2801746bc252801d095250d405880a105c2003c00588af013a2ff2005c00f235e129400e924d210a1c0c254943501421a4c0058a9f1566084c9b0400b8a820284346869300c20d3491380091bb60594ae780210086002c1c3409d8d26057204dc01d00a5024e58b955a809b01a40a18b13013a0f24026406f81c6037c287812c80bf02542b94027804e098410895ba80b70bcc104404780e60c541b6804700b6017c1e783b900de06545978095067101be0c8922307160254597405f80e60db4023805b028e092402f930d175205d40ce87b30f6e47cc3d092b1165d017e039814700be08540ba8a5315e5017e02f8073028e0db40238249033a1ecc3db91f30f42344c9588b2f032a2cb41008b2680bf01cc1b6814704922e940ba819d0f661edc8f987a125622ca202dc1df0492064400783c502f2047c10c9306808f0f4c18a81df00e6064414f82ef005d009e0b480ab00de016c5b680af115a024c04d8573004e011c053896900bd026eaa88093915a02bc055806f16da01a4049835b00b604fc13080b7018e09f46a0877528ae138404d80a701d22a6c24e8139156e4c2c1e9831d010e01dc77e40c780d2003c0d080cf0ae60fe440987c318565b4461c40b796da01a40608b851712080c5c040af980202ae0378093035209841c2809b015606fc072852a81572db40348093070a068400795ff0a820e0c037835b027e22b4067857326fa0fe2037c09303520b04055806f09ba468a037c09301560e0c160854116da01a401581a1001e0d6c037809d10a20fc4409814323b901be04980ab07060b04270854116da01a401581a1001e0984254835b00b604fc456857307e2204c3e181f3037e10fc03740ab82d2024c16084e1095200ac0d4805b16da059405380ab09ba0a0421d8693115a15cc15240ab80b6024c16084e102ca029c13084a900561dc44b0843d022210fc2ce85a5045a0b8a053cca5096d024e130805b020606ea037c693096d016e0d780c5006206bc9114047808e128c2b7876d0ee22db402d940f0a9e061433c89ff00bf515c000405b8ade1db43b8873b0eaa2db403481a104c2003c009801b00b6017cab796f7037e076c1ad813f13fe0fe440987c303e615040c2853909be3004307930a808f0984023854f0295011e075856f0eda1cf4130854f08ca117402380130036134c02f956f03b605a415884e2808f153c075856f0eda1cfc39d8755088a01bc2d28b6d00d206841308a4b001e4eec0b3816903b207542b994350156459c45b852b16ea204c0b9812700962f045ab804680df16942a7846501d615bc3b8873f0e7648dc29e9435116e0522007c1ad17ca024c007802309522f7403781d317c101be0378bd301c22f7c21380af01b62a5403b8093001e008c5b680690342454c3cd8839092a1cdc0e280c702f603f45cb406f97ce024c0078023095e058c0678be917ca2db403481a101c22f7c057876d2bba128c5cb8bdd07c605ec36180db0caa15bc5f081c502e1003e049806f001e034c5f3400f81f6064404980a700d202bc07f8bdd01b62a54039800f01f22c22007c06f17d202bc07f8bdd01b603845ef8177152a01cc1248093119e1e7c3cd87a30f6a1fd441c889d2cde04240a08be716d212bc1138be5019e02dc5cb865525f24f7c2f485eb07c61b0c00793a30c2a03cc3df40ff8126128c037c03117a602bc04980e117be01bc07f41278a9e28641d68679094646ba07fc4a917b903f6aee8be681f7024c12d8be681c3024c013816301c21e748f980fb17d22f840a880ae81c3024c070806901f75b8c01840e1824e02bc070819f01f5036606c80ff0f3e1e6c3fa91f701f903ee07d80ae82c702545f3415180d2255c0e281f51611049e04981b517cd024e5f38093024e00c40a88053070648c401241518126049c01886051faa0e0c3714127802202bc5f3809517d22f8c093806901da2c22093c09302c600cc0c94093812605fc5f3409381c202bc5f1825101262f748a987a110e22f9c0939593016a59845f34127815e2f8c128819503ba15fc5f48541024d024e0498be3015e008c2528be517ce5b845a580e104a2062c57c819910de08643da81a306b6014c0a886e283171ca405784a517ca2f9c07095932b921b24acf96430316130c9e58be1210a2eb40e38be92be634c2049c4a517ca02bc5f1844701c22a540118251032a23342128463086a125c232845d17be564c7918f3f1e823cd40bb84f715f216dc2f486150d7e) (ReplayFast.packedGroup 6 0x2e2200dc0250eba02ec31a80c104a200a401b92bf25ca59cc708810710de4d8c1df87330caa194c32885b10f6a1fd403488cb16922d8c00d825901de29ec2188173170e0a1499e8e0500460d6c5ad966f17720cf201bc7070a8219140e8951e80530094060870716d20f2c1d392e52ab6179c2a086452a3e086c5c380230a1636645bf4025970e2b9c139801704ea16840149187009e003c9188a7d003a00dc2238025020a065404a838506f62e4c4cb8de3061e18d4039905b07aa0a8a01bc04316ee009453e85ed032a2b9c0078037000200747a482c9245e3aca021cb7700860412014c05300520042021c07714f90086911801d0702099c0af8021070a008c12d806900660dec918822f022e128c021846f084a012c02380190182014496d8b7c808f0a7c023808680972ae414f8a7a808711bc0fc92b280430e1402292d9070200cc017825b004201a201bc22f19490076014801c8067156c6a0800e805338bc0369227006e061c13b8fd50b3a1684006800f2446012c1538343024653040738057006609642188029000d00ce01b8187244e01b47178fd504ee16742d0804b06860a9c0079223001a1b8c08580430066001ca27808480871b8c55b81970085012e007800d0dc62adc0b48b6b04be351c110813713a602945f68033032e3494021cf991f860a6c7b7403f8012378a002c03b0c6a001201dc00f007300e44e0805b070a305201cc00f007630540c8818925b22aac59080dd07020dec5bd8ba302ea35840178a3b076e2ef409580391822099c9c4403b8252014a01cc577002100160028bfe806b001455a4033800a04d2018c005165500ae002810e805300140a74027800a20ea012c005172100460028010803f001461a4019800a2e12007c005006100360028148801729445008b0f07720f4c581944f1689001e05a8005801a00240068153000a009400e4005801a054c0128695001600340a980050d26001c03e802b07f6008c13c8adf1626023401c8049096612a465e4007801a0d6c00780190952007c0b2800717fa025401a8386803f1a4c00c86830d2a00340a9930b001a007c01d8387007e017a00fc4a9000a003400f803f06fa15cc4ff8b190379007e34984a9000a00340218c5d035500660068153000a1a4c20b80190966009c87340199626002e0068153230e01b41398013002e002c0028693001a0284346802502ca087c4d382c92a69002e0028693001a002c3b5962529a6009420c821d15aa2d0c0ad40058d2600341ad80190056003c002801f095212bc5b695ff003a01a42a0814d004e068425b804c803f003400c8005070600ac00f80291566012c00e803317fa025403b8064809700640028029003e0254006802b001e0e0c5c184a51836036c0508c330eb60f1c50782ab0279007e00680190056003c1ad936101990016006835b003200ac0078005095e046a002c005001a0064015800f06b600cc03480931862007c0258019000a00341ad802b001e00cc034809300b2068465883f9186212a440987a300a90166006801900560d6c02c84a9014d0166090801880ab2adc98a8c1c8053003400c802b02b2003a002c005230e0032002cb2d0052003400c802b001e01a41e480048053003400c802b001201b40be401f895e00340158b6d0952050c456816c80372c8c1e88b7c8033006c00c96e300d1006e014801b05c2003400f8b2c80a3026453d40298036003400c8069004619b4035837b070200a4028805500ce01645c183d11651019e006807d01422e2459783b70b562f0a02cc00d06b601d43ac857b00b20f445be84a516e1016658984a516450156036802e80a30b84006801f015100a6170800d00fa008c033818d00e6021c04480c08037008c006835b001e006c0078253004600341ad8029071e4d840558b83078e025461940298012003200cc00d00120144014800f0032045c0ef8023001a0d6c02f818d15be027c0554051801a00a4007809106b60f249b0802f00460114257808a80530064011800d05c20dec1c0801f14ce02a40238ade804327cc1ea83cf1711006e9b0808a8033006400682b50036003403e82e1095e007c59480a9122206342bd401f81421a341898009270d006e00e8045005e02cc5964019801a006417082b48033077c05082e700fa0064252801d008a065c757401981a2307c59180bd07aa3e82006c053001a006400d801d094a031403380a109e6008200cc01b00320b9a006c01b05ce003400cc2d3003600742528019018a019c050800f00d2007c02c83c91f1e04540cb401f8552045400c80690036007423680c5014256ac3138353010207044018029032e0a6c7b4400d8036007425280c500ce028400f8021001a189a010c10d00b1006e170801d08ca0314050868d022a006c03c816105261d0c5968e0906aa457415c831280372eac08a82e10142167c03c805502c20af2005c01b094a026c04e802107060e041bb801b0d261dac254835b094a002c589806f012a0144684896d00ea2c2c5418af480a306cc36e40218036027424b84a906b612940058021015e01f401582e1049e04740a2808d1636035c578897f159e01440ba80d8815f002c00d84a51626027400d84a5001612a424b8021070e00cc02f96db06b6007400780af01625c7459240b1812a2d02057ca010e0e)) (q (ReplayFast.packedGroup 5 0x480c04140098082003c0048007140200a47028ab68087007402940298082008c0078009000e28040148a61006a4afc43587ff14be001c5008041001e2adcaf0807100324274535402984b2073c014803b041604fc092805306b613145348ab70ede08bcaeb4009806a4afc438887f243a526c00c85e7001208ea020c02b1571001e0158041003602e40038a708083006c55980f701da299a00dc01b001d00ae04a8ab6800f001c00e80bd0186003c00680ef0cd2014c8c38009003200ac10383cf1efd009e00e905a803f00040178027003e032a01fc447000a2cb201ec447008900ae1fe82648027002400c4005800a003c0108010800b003c00e802b07fa0fec04780050336489c8c3812b001209d4139800d248a00642ce8013009211046b480ef027100ae55b8ca5002200cc00e802b007900ee0148948800b0074008800f004200ec0198005194a00f455b403b802200cc01d8005001e008455b801d033600dc027800900320f4482d403d833600dc76c816e806f00dc0199493006e003c133877504f21c8c01e922306820024078801903e200fc08c90ad058e41aa01fc1f11efe0c9c7a94037807a065401f800f034e00dc8b4801d000e004421a90f51b464574189403fac5e00de01f8037000d00f6007803d04b2349201ec7eb007a003c020800d05b20b6c87e859d245e00f43f58723025e035414a840f017d010631b8d250146597a01fc1a7003a00fc0f38272807f2d7c021800d05b20b6c0079227003a01840098015002e010401f83fd07fe05ac0238de3052a02fc2d283e908c1011e0cd87f3001a003c727802319ee02fc1aa813b081d00fe0208017002a004c5af800d05b20b6c007819b00c200fc0118047051a012c13a859f009a0d1c1ce848907f614dc295404d801a0b6c3f9807f19ed012e0208015017e09c41a781b0808f378c14a80bf0b4a178417f8db5091100fe00e8e4f04be00fc2004043803a014c0078259001a0b6c09583fd007e0d248c381b7040900de394800c805300a40e78d24805300a4029803704b234b40e4873b03060eaa01bc02900a601ec672825f2d460eaa014cd25245e00a400682d5005208cc1f28aeb017e32ac1bf8373025e063c09983fd001a45d4161402984b200dc1bf837327821cec00694a3046636e4b4193c10e8e00a41f282dd00ba3144a5f91cd09b628b40ad4037a7821cec12c87472d0604e46dc800d005303bc0034025803200740f3401f804a128c01080331872008400f8021183a036c32a934d165900960108c0100ee006e0108ab68033006400d8b6900422e1a00cc01915bd006e1f7800e8033006400d8b87012a) (q (ReplayFast.packedGroup 4 0xc540959227007e0e1401e802f04ea22242d0803b279e0c4411a40018006003c0008013062a001401f8385000e00f401780310bda3d240958eb31112078c766400380260c5400180c900060004002800f00260c5401c80091112047401d802f07762bf2004c385163d000e00180010021000e0078001002600cc01c8021000a0a8400f4001803a04ac007800100260c54444831500e2489c237818100120aac0038949000616b4273400987fa378c391834126f20e74b41922504e9000600983151112054c009800f003200041c2837b000e0c5455280028003004c00c8023001e00540038003001a004c18a800f07f60e2c0038153245e006413a82730012168400b83110722513c000800b079e0f4452c40018002186401383a90fb241da00ac3fb062a4c9c1bc802d246e134c00a800c8007000c00d822b00c60c9c62a829d1d79006e017829d18ce417200ac3fb07fa054c205813908de006c13a82730b3a167c00a8a33142a0afa011c013062a22240a984ea8033004c18a8889006e004c0a9834108de45a4007837b21ea12b400580191311006e8b493aa8033025c017400985aa02b2003c01b1566001c0348009001e00ac0388ab08013010400380230036003c00480f5020200a400c95e1156d00a601a8635022606541e8911d0aae) (ReplayFast.packedGroup 0 0x2500860adcba5801d0002000c00783fb0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34934 : (runProg 6 (evenMask 217) (s34934,get4 s34934 0) p34934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h60 h82 h84 h86 h88 h94 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7117 u122 122),(R u1 Z3 1)⟩,⟨Z712,(R (R (R Z5079 u38 38) u86 86) u102 102),Z712,Z712⟩,⟨(R Z1655 u94 94),(R (R (R Z5759 u38 38) u60 60) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2685,Z6555,Z2685,Z2685⟩⟩,⟨⟨Z172,Z3774,(R Z7441 u94 94),Z172⟩,⟨Z926,(R Z5236 u84 84),Z926,Z926⟩,⟨Z1912,(R Z6012 u108 108),Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z6691,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4780 u84 84),(R Z7687 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1262,(R Z5359 u86 86),Z1262,Z1262⟩,⟨(R Z2237 u108 108),Z6139,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6817 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1433,(R (R Z5554 u38 38) u102 102),Z1433,Z1433⟩,⟨Z2477,Z6412,Z2477,Z2477⟩,⟨Z3322,Z6961,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7149,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z5134,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),(R (R Z5803 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2733 113),(R Z6583 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R Z7577 u122 122),(R u65 Z221 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5271 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6718,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4822,(R (R Z7731 u94 94) u122 122),(R u1 Z411 1)⟩,⟨Z1300,(R Z5381 u86 86),Z1300,Z1300⟩,⟨Z2304,(R Z6166 u122 122),Z2304,Z2304⟩,⟨(R Z3224 u122 122),Z6842,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z588,Z4991,Z588,Z588⟩,⟨Z1492,(R Z5615 u60 60),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6452 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z6987 u94 94) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3688,Z7305,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z759 15),(R (R Z5160 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z5833 u60 60),Z1814,Z1814⟩,⟨Z2781,Z6616,Z2781,Z2781⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z7604 u122 122),(R Z270 u38 38)⟩,⟨(R Z1075 u81 81),(R (R Z5301 u60 60) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6079,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3031 63),(R Z6737 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z460,(R (R (R Z4874 u38 38) u60 60) u102 102),(R (R Z7790 u108 108) u122 122),Z460⟩,⟨Z1369,(R Z5414 u86 86),Z1369,Z1369⟩,⟨Z2348,(R Z6276 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z6876 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),Z5020,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,(R (R (R Z5678 u38 38) u60 60) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z6488,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,Z7032,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7389 u108 108),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),(R (R Z5196 u84 84) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6667,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4735 u86 86),(R Z7640 u94 94),(R u79 Z331 79)⟩,⟨(R u88 Z1217 88),(R Z5332 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2180 106),Z6108,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6783,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z497,Z4920,Z497,Z497⟩,⟨Z1397,Z5522,Z1397,Z1397⟩,⟨(R u106 Z2393 106),Z6328,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),Z6899,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,(R Z5052 u60 60),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5720 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6522 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7080,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R (R Z7123 u94 94) u108 108),(R u1 Z7 1)⟩,⟨(R Z720 u94 94),(R (R Z5086 u60 60) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5775,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),Z6560,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z185,Z3799,Z7451,Z185⟩,⟨Z941,(R (R Z5245 u60 60) u84 84),Z941,Z941⟩,⟨(R Z1922 u102 102),Z6020,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6700 u122 122),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z390,(R Z4786 u86 86),(R Z7695 u94 94),Z390⟩,⟨Z1268,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1268,Z1268⟩,⟨Z2247,Z6148,Z2247,Z2247⟩,⟨Z3182,Z6826,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4950 u60 60) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1442 u84 84),(R (R Z5558 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2495 104),Z6420,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3328,Z6967,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7162 u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),(R (R Z5139 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R (R Z5808 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2744 113),Z6591,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7584 u94 94),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5275 u60 60) u84 84),Z1023,Z1023⟩,⟨(R u104 Z2064 104),Z6056,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2953 113),Z6722,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4850 u38 38) u102 102),Z7739,(R u1 Z423 1)⟩,⟨(R Z1309 u18 18),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2326,Z6244,Z2326,Z2326⟩,⟨(R (R Z3229 u94 94) u122 122),Z6846,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z594,Z5002,Z594,Z594⟩,⟨(R Z1496 u94 94),(R (R Z5624 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),Z6459,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R (R Z6991 u94 94) u122 122),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R Z7332 u94 94),(R u1 Z90 1)⟩,⟨(R u15 Z763 15),(R (R Z5164 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1820,Z5859,Z1820,Z1820⟩,⟨(R (R Z2802 u86 86) u102 102),Z6624,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,(R Z4275 u86 86),Z7621,Z275⟩,⟨Z1096,(R Z5309 u84 84),Z1096,Z1096⟩,⟨(R Z2104 u42 42),(R Z6084 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6743 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,(R Z4899 u60 60),(R Z7846 u108 108),Z480⟩,⟨Z1376,(R (R Z5422 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2364,Z6286,Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z6881,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z643,(R (R Z5025 u38 38) u102 102),Z643,Z643⟩,⟨Z1514,(R Z5700 u60 60),Z1514,Z1514⟩,⟨(R u49 Z2596 49),(R Z6494 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,Z7056,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z147,Z3756,Z7411,Z147⟩,⟨Z810,(R (R Z5202 u84 84) u86 86),Z810,Z810⟩,⟨(R u104 Z1856 104),Z5984,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2852 127),(R Z6674 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4747,(R Z7647 u108 108),(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5337 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6120,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3124,Z6790,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z501 106),(R Z4927 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1405,(R (R Z5533 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6921 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,(R (R Z5057 u84 84) u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5724 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,(R Z6528 u94 94),Z2654,Z2654⟩,⟨Z3553,Z7099,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R (R Z7127 u94 94) u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R (R Z5106 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u84 84),(R Z6566 u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z3816,(R Z7480 u108 108),(R Z191 u84 84)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5256 u60 60) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1990,(R Z6028 u122 122),Z1990,Z1990⟩,⟨(R u88 Z2903 88),(R Z6707 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4791 u86 86),(R Z7709 u94 94),(R u104 Z394 104)⟩,⟨(R Z1286 u81 81),(R Z5372 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6155,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3195,(R Z6830 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z565,Z4969,Z565,Z565⟩,⟨Z1447,Z5581,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6430 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6972,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7169 u122 122),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R Z5148 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R (R (R Z5812 u38 38) u60 60) u102 102),Z1789,Z1789⟩,⟨Z2757,(R Z6599 u122 122),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7588,(R u65 Z239 65)⟩,⟨Z1048,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1048,Z1048⟩,⟨(R u104 Z2074 104),Z6062,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6727,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4859 u38 38) u102 102),(R Z7760 u108 108),(R u65 Z440 65)⟩,⟨(R u82 Z1328 82),(R Z5392 u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2330,(R Z6252 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z6854,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z608,Z5009,Z608,Z608⟩,⟨Z1502,(R Z5652 u60 60),Z1502,Z1502⟩,⟨(R u49 Z2543 49),Z6470,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z6999,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7341,(R u1 Z104 1)⟩,⟨(R u15 Z767 15),(R Z5185 u60 60),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1827,(R Z5868 u60 60),Z1827,Z1827⟩,⟨(R u63 Z2808 63),(R Z6655 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4613 u38 38) u60 60) u102 102),(R (R Z7626 u108 108) u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z6092,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),(R Z6747 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4911,(R Z7852 u122 122),(R Z484 u42 42)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2377,(R Z6292 u122 122),Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z6886,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5031,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5707 u60 60),Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R Z6503 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,(R Z7067 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z155,Z3761,(R Z7422 u122 122),Z155⟩,⟨(R u82 Z910 82),(R (R Z5207 u84 84) u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨Z2870,(R Z6679 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z349,Z4757,Z7657,Z349⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5342 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2197,(R Z6126 u94 94),Z2197,Z2197⟩,⟨(R u63 Z3140 63),(R Z6807 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z506,(R Z4934 u84 84),Z506,Z506⟩,⟨(R Z1418 u60 60),(R (R Z5542 u38 38) u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6347 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6933,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,(R (R (R Z5064 u38 38) u84 84) u102 102),Z692,Z692⟩,⟨(R Z1627 u24 24),Z5749,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2670,Z6538,Z2670,Z2670⟩,⟨Z3561,(R Z7106 u122 122),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7135,(R u65 Z23 65)⟩,⟨(R u15 Z735 15),(R Z5125 u60 60),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2719 49),Z6572,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3829,(R Z7488 u122 122),(R u1 Z199 1)⟩,⟨Z978,(R Z5265 u84 84),Z978,Z978⟩,⟨(R u104 Z2006 104),Z6038,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2914 49),(R Z6712 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4797 u60 60) u86 86),(R (R (R Z7726 u94 94) u108 108) u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1292,(R Z5377 u86 86),Z1292,Z1292⟩,⟨(R (R Z2268 u42 42) u60 60),Z6160,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3200,(R Z6837 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z581,(R Z4977 u60 60),Z581,Z581⟩,⟨Z1470,(R Z5606 u60 60),Z1470,Z1470⟩,⟨(R u49 Z2521 49),Z6444,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3380,Z6980,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7295,(R u65 Z65 65)⟩,⟨(R u79 Z754 79),(R Z5155 u60 60),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R (R (R Z5816 u38 38) u60 60) u102 102),Z1800,Z1800⟩,⟨(R Z2776 u38 38),(R Z6610 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z250,Z3879,Z7595,Z250⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5284 u38 38) u84 84) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6068,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2990 u42 42),Z6732,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4868 u38 38) u102 102),(R Z7767 u122 122),(R u65 Z449 65)⟩,⟨Z1356,(R (R Z5406 u60 60) u86 86),Z1356,Z1356⟩,⟨Z2342,Z6259,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6862 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z615 u108 108),Z5013,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,(R Z5661 u60 60),Z1506,Z1506⟩,⟨(R u49 Z2549 49),(R Z6475 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7028 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3730,(R Z7350 u94 94),(R u65 Z117 65)⟩,⟨(R u79 Z787 79),(R Z5192 u60 60),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1834,Z5914,Z1834,Z1834⟩,⟨(R u63 Z2826 63),Z6662,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4704 u60 60),(R Z7632 u122 122),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R Z5328 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z6098 u122 122),Z2135,Z2135⟩,⟨Z3106,Z6777,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z489 106),Z4916,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨Z2384,Z6312,Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z6891,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5045 u60 60),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1522,(R Z5715 u60 60),Z1522,Z1522⟩,⟨(R u113 Z2624 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7072,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3765,Z7432,Z161⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5225 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1893 u38 38),Z6000,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6684 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4768 u84 84) u86 86),(R Z7679 u108 108),(R Z374 u24 24)⟩,⟨Z1248,(R Z5351 u86 86),Z1248,Z1248⟩,⟨Z2229,Z6131,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6813 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4938 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1426,Z5548,Z1426,Z1426⟩,⟨Z2466,(R Z6407 u94 94),Z2466,Z2466⟩,⟨Z3317,Z6943,Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z5075 u86 86),Z704,Z704⟩,⟨(R Z1631 u24 24),(R (R Z5755 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,Z6547,Z2678,Z2678⟩,⟨Z3581,Z7112,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7118 u94 94),(R u1 Z4 1)⟩,⟨Z715,(R Z5082 u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5760 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2687,Z6556,Z2687,Z2687⟩⟩,⟨⟨Z176,Z3793,(R (R Z7443 u94 94) u122 122),Z176⟩,⟨Z936,(R Z5237 u84 84),Z936,Z936⟩,⟨(R Z1918 u102 102),Z6015,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6692,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4782 u60 60) u84 84),(R Z7688 u94 94),(R u88 Z382 88)⟩,⟨Z1264,(R (R Z5361 u60 60) u86 86),Z1264,Z1264⟩,⟨(R Z2238 u108 108),Z6140,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6818 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4944 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1436,(R (R Z5555 u38 38) u102 102),Z1436,Z1436⟩,⟨(R Z2478 u40 40),Z6415,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,Z6962,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3641,Z7150,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z743 79),(R Z5136 u60 60),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5805 u38 38) u60 60) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6584 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R Z7578 u94 94),(R u65 Z225 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5272 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 Z2061 104),Z6052,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2930 49),Z6719,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4836 u60 60),(R (R Z7732 u94 94) u122 122),(R u1 Z414 1)⟩,⟨Z1301,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1301,Z1301⟩,⟨Z2305,(R Z6168 u122 122),Z2305,Z2305⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6843 u108 108),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z590,Z4992,Z590,Z590⟩,⟨Z1493,Z5616,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6454,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6988 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R Z7321 u94 94),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),(R (R Z5161 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨Z2790,Z6619,Z2790,Z2790⟩⟩,⟨⟨(R Z271 u38 38),(R Z4121 u84 84),(R Z7611 u122 122),(R Z271 u38 38)⟩,⟨Z1084,(R Z5304 u84 84),Z1084,Z1084⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6738,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z462,(R (R Z4875 u38 38) u102 102),Z7794,Z462⟩,⟨Z1370,(R (R Z5415 u60 60) u86 86),Z1370,Z1370⟩,⟨Z2351,Z6279,Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R (R Z6877 u108 108) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5021 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R (R Z5679 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6490 u122 122),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7390 u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z792 79),(R (R Z5197 u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1850 104),Z5966,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2847 127),Z6668,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4737,(R Z7641 u94 94),(R u79 Z334 79)⟩,⟨(R u88 Z1218 88),(R Z5334 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6110,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6784,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4921 u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1399,(R (R Z5523 u38 38) u102 102),Z1399,Z1399⟩,⟨(R Z2398 u102 102),(R Z6330 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3291 127),(R Z6900 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z677,Z5053,Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5721 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6524 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,(R Z7081 u122 122),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7124 u94 94),(R u1 Z8 1)⟩,⟨(R Z721 u94 94),(R Z5087 u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5777 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u84 84),Z6562,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),Z3810,(R Z7452 u122 122),(R Z188 u84 84)⟩,⟨Z960,(R Z5248 u84 84),Z960,Z960⟩,⟨Z1923,Z6023,Z1923,Z1923⟩,⟨(R u88 Z2900 88),Z6703,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4788 u86 86),(R (R Z7696 u94 94) u122 122),(R u88 Z391 88)⟩,⟨(R Z1282 u81 81),(R Z5369 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2249,(R Z6150 u108 108),Z2249,Z2249⟩,⟨Z3188,Z6827,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4956,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1444 u84 84),Z5562,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2503 u108 108),Z6425,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3343,Z6969,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7165 u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z5144,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R (R (R Z5809 u38 38) u60 60) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2745 113),Z6592,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R Z7585 u94 94),(R u65 Z233 65)⟩,⟨Z1025,(R Z5276 u84 84),Z1025,Z1025⟩,⟨(R u104 Z2065 104),(R Z6058 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),Z6723,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4855,(R Z7740 u122 122),(R u1 Z426 1)⟩,⟨(R u82 Z1316 82),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2327,Z6246,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R Z6847 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z599,(R (R Z5003 u38 38) u102 102),Z599,Z599⟩,⟨(R Z1497 u94 94),(R Z5645 u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6460,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7334,(R u1 Z91 1)⟩,⟨(R u15 Z764 15),(R Z5170 u60 60),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1821,(R Z5860 u60 60),Z1821,Z1821⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6627 u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,(R (R Z4387 u38 38) u102 102),(R Z7623 u108 108),Z284⟩,⟨Z1129,(R Z5311 u84 84),Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z6087,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),Z6744,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4904 u84 84),(R (R Z7847 u108 108) u122 122),(R Z481 u42 42)⟩,⟨Z1377,(R (R Z5455 u38 38) u102 102),Z1377,Z1377⟩,⟨(R (R Z2369 u38 38) u42 42),Z6288,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),(R Z6882 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5026 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z5701,Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R Z6495 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7057 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z149,Z3758,(R Z7412 u94 94),Z149⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5203 u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),(R Z5988 u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2855,(R Z6675 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R Z4749 u60 60),Z7649,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5339 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6122,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u63 Z3125 63),Z6791,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1406,Z5536,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6927 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R Z5061 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5728,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2660,(R (R Z6532 u94 94) u122 122),Z2660,Z2660⟩,⟨Z3557,(R Z7102 u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7128,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z5114,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5786 u60 60),Z1712,Z1712⟩,⟨Z2700,(R Z6567 u122 122),Z2700,Z2700⟩⟩,⟨⟨(R Z192 u84 84),Z3817,(R Z7481 u108 108),(R Z192 u84 84)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5258 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2001 u40 40),Z6030,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6708 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4793 u86 86),(R Z7720 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1287 u81 81),(R (R (R Z5373 u38 38) u86 86) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2264 u42 42),Z6156,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3196,(R (R Z6834 u94 94) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z569,(R (R Z4970 u38 38) u102 102),Z569,Z569⟩,⟨Z1452,Z5583,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6432 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6973,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7170,(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z5151,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,(R (R Z5813 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2762,(R Z6600 u122 122),Z2762,Z2762⟩⟩,⟨⟨Z244,Z3868,Z7589,Z244⟩,⟨Z1049,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1049,Z1049⟩,⟨(R u104 Z2075 104),Z6063,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2987 u60 60),Z6728,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4864,(R Z7761 u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5393 u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2338,Z6254,Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z6855 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,(R Z5010 u60 60),Z612,Z612⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6472,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7000 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z113,Z3725,(R Z7343 u94 94),Z113⟩,⟨(R u15 Z768 15),(R Z5188 u60 60),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1828,(R Z5869 u60 60),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R Z6656 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4615 u38 38) u60 60) u102 102),Z7628,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),(R Z5319 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),Z6094,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3062 127),(R Z6768 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4912 u38 38) u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,(R Z5471 u60 60),Z1389,Z1389⟩,⟨Z2378,(R Z6308 u94 94),Z2378,Z2378⟩,⟨(R u127 Z3263 127),Z6888,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5032,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R (R Z5708 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z6504 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z7423 u94 94),Z158⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5210 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1885,Z5995,Z1885,Z1885⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6680 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z4758,Z7658,Z353⟩,⟨Z1235,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2198,(R Z6127 u94 94),Z2198,Z2198⟩,⟨(R u127 Z3151 127),Z6808,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4935 u60 60) u84 84),Z512,Z512⟩,⟨Z1421,Z5543,Z1421,Z1421⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6348 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z6934,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z694,(R (R Z5071 u60 60) u84 84),Z694,Z694⟩,⟨(R Z1628 u24 24),(R Z5750 u60 60),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u60 60),Z6539,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3566,(R Z7107 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7136 u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z736 15),Z5127,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1736 u42 42),(R (R Z5792 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7567 u94 94),(R u1 Z200 1)⟩,⟨Z979,(R (R Z5266 u60 60) u84 84),Z979,Z979⟩,⟨(R u104 Z2007 104),Z6039,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2917 49),Z6713,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4816,(R Z7727 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1294,(R Z5378 u86 86),Z1294,Z1294⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨Z3201,(R (R Z6838 u94 94) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z585,Z4981,Z585,Z585⟩,⟨Z1471,(R (R Z5608 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6446 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z6981 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R Z7296 u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),Z5156,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1811,Z5824,Z1811,Z1811⟩,⟨(R Z2777 u38 38),(R Z6611 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z255,Z3880,(R Z7596 u122 122),Z255⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5288 u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6071,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6733,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4870 u38 38) u102 102),(R Z7768 u122 122),(R u65 Z450 65)⟩,⟨Z1362,(R Z5407 u86 86),Z1362,Z1362⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6872,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z616 u108 108),Z5017,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,Z5662,Z1507,Z1507⟩,⟨(R u113 Z2568 113),(R Z6476 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3445,(R Z7029 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3732,(R Z7351 u94 94),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),(R (R Z5193 u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1838,Z5955,Z1838,Z1838⟩,⟨(R u127 Z2837 127),Z6663,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4713 u60 60),(R Z7633 u94 94),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R Z5329 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),(R Z6099 u122 122),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3115,Z6780,Z3115,Z3115⟩⟩,⟨⟨Z491,Z4917,Z491,Z491⟩,⟨Z1394,(R (R Z5512 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u106 Z2386 106),Z6315,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3268 63),Z6893,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5047,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,Z5716,Z1525,Z1525⟩,⟨(R u113 Z2632 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7074,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z3767,(R Z7433 u122 122),Z163⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R (R Z5226 u38 38) u84 84) u102 102),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1894 u38 38),Z6007,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2886,(R (R Z6686 u108 108) u122 122),Z2886,Z2886⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4770 u84 84),(R Z7680 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1257,(R Z5352 u86 86),Z1257,Z1257⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6814,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4939 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z5550,Z1427,Z1427⟩,⟨Z2467,(R Z6408 u94 94),Z2467,Z2467⟩,⟨Z3318,(R Z6945 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z706,(R Z5076 u86 86),Z706,Z706⟩,⟨(R u88 Z1649 88),(R (R Z5756 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2679,Z6548,Z2679,Z2679⟩,⟨Z3586,(R Z7113 u108 108),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R Z7119 u94 94),(R u1 Z5 1)⟩,⟨(R Z718 u94 94),(R Z5083 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5763,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2690,Z6558,Z2690,Z2690⟩⟩,⟨⟨Z178,Z3794,Z7444,Z178⟩,⟨Z937,(R (R (R Z5238 u38 38) u84 84) u102 102),Z937,Z937⟩,⟨(R Z1919 u102 102),Z6016,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2897 104),Z6695,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4783 u84 84),(R (R Z7692 u94 94) u108 108),(R u88 Z385 88)⟩,⟨Z1265,(R Z5362 u86 86),Z1265,Z1265⟩,⟨(R Z2240 u108 108),Z6146,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z6819,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R Z4946 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1439,(R (R Z5556 u38 38) u102 102),Z1439,Z1439⟩,⟨(R Z2479 u40 40),Z6416,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,Z6965,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7151 u122 122),Z35⟩,⟨(R u79 Z744 79),Z5137,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5806 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6587,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R Z7582 u94 94),(R u65 Z226 65)⟩,⟨(R Z995 u24 24),(R Z5273 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2062 104),Z6054,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2932 49),(R Z6720 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4839,(R Z7736 u108 108),(R u1 Z415 1)⟩,⟨Z1304,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1304,Z1304⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R (R Z3226 u94 94) u122 122),Z6844,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z591,(R (R Z4993 u38 38) u102 102),Z591,Z591⟩,⟨(R Z1494 u94 94),(R (R Z5621 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z6455,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z6989 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3699,Z7330,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z761 15),(R (R Z5162 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5855 u60 60),Z1817,Z1817⟩,⟨(R Z2800 u102 102),Z6620,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4153 u38 38) u102 102),(R Z7618 u108 108),(R Z272 u38 38)⟩,⟨Z1085,(R Z5307 u84 84),Z1085,Z1085⟩,⟨Z2095,(R Z6082 u108 108),Z2095,Z2095⟩,⟨(R u127 Z3045 127),Z6739,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z465,(R Z4892 u60 60),(R Z7795 u122 122),Z465⟩,⟨Z1371,(R (R Z5417 u60 60) u86 86),Z1371,Z1371⟩,⟨Z2352,Z6280,Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z6879,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5023 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5694,Z1512,Z1512⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6491 u122 122),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3458,(R Z7036 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,Z7395,(R u65 Z130 65)⟩,⟨(R u79 Z793 79),(R (R Z5198 u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1851 104),Z5968,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2849 127),(R Z6670 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4741,(R (R Z7642 u94 94) u122 122),(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),(R Z5335 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6112,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R Z3122 u108 108),(R Z6788 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z499,(R Z4923 u84 84),Z499,Z499⟩,⟨Z1400,Z5531,Z1400,Z1400⟩,⟨Z2401,(R Z6331 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z6917,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z682,(R Z5054 u60 60),Z682,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5722 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z6526 u94 94),Z2645,Z2645⟩,⟨Z3542,(R Z7096 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7125 u94 94),(R u1 Z9 1)⟩,⟨(R Z722 u94 94),(R (R Z5093 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5781 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u84 84),Z6563,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z189,Z3813,Z7458,Z189⟩,⟨Z961,(R (R (R Z5249 u38 38) u84 84) u102 102),Z961,Z961⟩,⟨Z1977,(R Z6026 u122 122),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6704,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4789 u86 86),(R (R Z7700 u94 94) u108 108),(R u104 Z392 104)⟩,⟨(R Z1283 u81 81),(R Z5370 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2251,(R Z6151 u108 108),Z2251,Z2251⟩,⟨Z3190,(R Z6828 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4957 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u84 84),Z5573,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2509 49),Z6427,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z6970 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7166 u108 108) u122 122),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R Z5146 u60 60),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R (R Z5810 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2750,Z6595,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7586 u94 94),(R u65 Z237 65)⟩,⟨Z1044,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1044,Z1044⟩,⟨(R u104 Z2066 104),(R Z6059 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2956 113),Z6725,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4857 u60 60),Z7746,(R u65 Z434 65)⟩,⟨Z1317,(R (R (R (R Z5388 u38 38) u60 60) u86 86) u102 102),Z1317,Z1317⟩,⟨Z2328,Z6248,Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z6851 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z602,Z5006,Z602,Z602⟩,⟨Z1499,(R Z5648 u60 60),Z1499,Z1499⟩,⟨Z2541,Z6463,Z2541,Z2541⟩,⟨Z3418,(R Z6996 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7338 u108 108),(R u1 Z92 1)⟩,⟨(R u15 Z765 15),Z5179,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,Z5863,Z1822,Z1822⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6628 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4517 u38 38) u102 102),(R Z7624 u108 108),(R Z294 u86 86)⟩,⟨Z1141,(R Z5313 u86 86),Z1141,Z1141⟩,⟨(R Z2108 u42 42),Z6088,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z6745,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4909,(R (R Z7848 u108 108) u122 122),(R Z482 u42 42)⟩,⟨Z1381,(R (R Z5464 u38 38) u102 102),Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6290 u122 122),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R Z6883 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5027 u38 38) u60 60) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5703 u60 60),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6496 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z150,Z3759,Z7413,Z150⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5204 u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1863 104),Z5990,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2859,(R Z6676 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z4750,Z7650,(R u79 Z344 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5340 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6792 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4931 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1408,(R Z5540 u60 60),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z6929,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z690,(R Z5062 u84 84),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5739,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,Z6535,Z2666,Z2666⟩,⟨Z3559,Z7104,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7129,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z5115,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5788 u60 60),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6568 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3823,(R (R Z7482 u108 108) u122 122),(R Z193 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5259 u38 38) u84 84) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2002 u40 40),Z6031,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6710 u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4795 u86 86),(R (R Z7724 u94 94) u108 108),(R u88 Z396 88)⟩,⟨Z1288,(R Z5374 u86 86),Z1288,Z1288⟩,⟨(R (R Z2265 u42 42) u60 60),Z6158,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3197,(R Z6835 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z579,Z4973,Z579,Z579⟩,⟨Z1464,Z5598,Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6436,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R Z6977 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z7171 u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),Z5152,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R (R Z5814 u38 38) u60 60) u102 102),Z1796,Z1796⟩,⟨Z2768,Z6607,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3874,(R Z7592 u108 108),Z247⟩,⟨Z1063,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1063,Z1063⟩,⟨(R u104 Z2076 104),Z6064,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6729,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4866 u60 60),(R (R Z7762 u108 108) u122 122),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5395 u60 60) u86 86),Z1341,Z1341⟩,⟨Z2339,Z6255,Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R Z6858 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z613 u108 108),Z5011,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1504,(R (R Z5654 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6473 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7004 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R (R Z7348 u94 94) u108 108),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z5189,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1832,(R Z5871 u60 60),Z1832,Z1832⟩,⟨(R u63 Z2814 63),Z6659,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4685 u60 60),Z7630,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z5323 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),Z6095,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3063 127),Z6769,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4913,Z486,Z486⟩,⟨Z1390,(R (R (R Z5479 u38 38) u60 60) u102 102),Z1390,Z1390⟩,⟨(R u106 Z2380 106),Z6310,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3264,Z6889,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z5034 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z5711,Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R Z6510 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7070,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7424,Z159⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5211 u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1887,Z5996,Z1887,Z1887⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6682 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,(R (R Z4759 u38 38) u102 102),(R Z7662 u108 108),Z354⟩,⟨Z1236,(R Z5348 u86 86),Z1236,Z1236⟩,⟨Z2205,(R Z6128 u94 94),Z2205,Z2205⟩,⟨(R u127 Z3152 127),Z6809,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4936 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1423,Z5545,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z6936,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z695,(R Z5072 u84 84),Z695,Z695⟩,⟨Z1629,(R Z5752 u60 60),Z1629,Z1629⟩,⟨(R Z2672 u60 60),Z6540,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3575,Z7108,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7142,(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z5128,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5794 u38 38) u60 60) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R Z7573 u108 108),(R u1 Z201 1)⟩,⟨Z980,(R Z5267 u84 84),Z980,Z980⟩,⟨(R u104 Z2009 104),Z6040,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6715,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,(R (R Z4817 u38 38) u102 102),(R Z7728 u94 94),Z406⟩,⟨Z1295,(R Z5379 u86 86),Z1295,Z1295⟩,⟨Z2300,Z6163,Z2300,Z2300⟩,⟨Z3211,Z6839,Z3211,Z3211⟩⟩,⟨⟨Z586,(R (R Z4982 u38 38) u102 102),Z586,Z586⟩,⟨Z1490,Z5612,Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6448 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z6982 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3684,(R Z7302 u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z757 79),(R (R Z5157 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5826 u60 60),Z1812,Z1812⟩,⟨(R Z2778 u38 38),(R Z6612 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3881,Z7599,Z261⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5299 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6072,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4872 u38 38) u102 102),(R Z7788 u108 108),(R u65 Z452 65)⟩,⟨Z1364,(R Z5408 u86 86),Z1364,Z1364⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R Z6873 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z617 u108 108),Z5018,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1508,Z5671,Z1508,Z1508⟩,⟨(R u113 Z2570 113),Z6480,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R (R Z7030 u108 108) u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7352 u94 94) u122 122),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R (R Z5194 u84 84) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1845 104),Z5956,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2840 127),Z6664,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4731 u60 60),(R Z7634 u94 94),(R u15 Z320 15)⟩,⟨Z1181,(R Z5330 u86 86),Z1181,Z1181⟩,⟨(R u106 Z2169 106),(R Z6100 u122 122),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6781,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),Z4918,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,(R Z5519 u60 60),Z1395,Z1395⟩,⟨(R u106 Z2387 106),Z6319,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3272 63),(R Z6896 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R Z5049 u60 60),Z669,Z669⟩,⟨Z1526,(R (R Z5717 u38 38) u102 102),Z1526,Z1526⟩,⟨(R u113 Z2633 113),(R Z6520 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7077 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3771,(R Z7434 u94 94),Z164⟩,⟨Z917,(R Z5231 u84 84),Z917,Z917⟩,⟨(R Z1896 u38 38),(R Z6010 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 Z2888 104),(R (R Z6687 u108 108) u122 122),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4775 u38 38) u84 84) u102 102),(R (R Z7681 u108 108) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,(R Z5353 u86 86),Z1259,Z1259⟩,⟨Z2231,Z6135,Z2231,Z2231⟩,⟨(R u127 Z3163 127),Z6815,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4941 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1430,(R (R Z5551 u38 38) u102 102),Z1430,Z1430⟩,⟨(R Z2475 u40 40),Z6410,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3320,Z6959,Z3320,Z3320⟩⟩,⟨⟨Z708,(R Z5077 u86 86),Z708,Z708⟩,⟨(R u88 Z1650 88),(R (R Z5757 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2681,(R Z6551 u108 108),Z2681,Z2681⟩,⟨Z3587,Z7115,Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3604,(R Z7120 u94 94),(R u1 Z6 1)⟩,⟨Z719,(R Z5084 u86 86),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5766 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2694,Z6559,Z2694,Z2694⟩⟩,⟨⟨Z182,Z3797,Z7450,Z182⟩,⟨Z940,(R Z5244 u84 84),Z940,Z940⟩,⟨(R Z1920 u102 102),Z6019,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2898 88),Z6696,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4785 u86 86),(R Z7694 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1267,(R Z5363 u86 86),Z1267,Z1267⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨Z3177,(R Z6824 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R Z4948 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1441 u84 84),(R (R (R Z5557 u38 38) u60 60) u102 102),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u104 Z2494 104),Z6419,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3325,(R Z6966 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7161,(R u1 Z36 1)⟩,⟨(R u79 Z745 79),Z5138,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R (R Z5807 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6588,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R (R Z7583 u94 94) u108 108),(R u65 Z227 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5274 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2063 104),Z6055,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2952 113),Z6721,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4849,Z7738,(R u1 Z420 1)⟩,⟨Z1307,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1307,Z1307⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨(R (R Z3228 u94 94) u122 122),Z6845,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z593,(R Z5000 u60 60),Z593,Z593⟩,⟨(R Z1495 u94 94),(R (R (R Z5623 u38 38) u60 60) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z6990 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R Z7331 u122 122),Z88⟩,⟨(R u15 Z762 15),(R (R (R Z5163 u38 38) u60 60) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R Z5858 u60 60),Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6623,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4155 u38 38) u102 102),Z7620,(R Z273 u38 38)⟩,⟨Z1086,(R (R Z5308 u60 60) u84 84),Z1086,Z1086⟩,⟨Z2096,(R Z6083 u108 108),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6740,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4894,(R (R Z7811 u108 108) u122 122),Z471⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨Z2358,Z6284,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6880 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5024 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5699,Z1513,Z1513⟩,⟨Z2594,(R Z6492 u122 122),Z2594,Z2594⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3746,(R Z7397 u122 122),Z141⟩,⟨(R u79 Z794 79),(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1854,Z5980,Z1854,Z1854⟩,⟨(R u127 Z2850 127),(R Z6672 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4742 u38 38) u102 102),Z7643,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5336 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6118,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6789,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4926 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1402,Z5532,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z6920,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z683,(R Z5056 u60 60),Z683,Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5723 u38 38) u60 60) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6527 u94 94),Z2647,Z2647⟩,⟨Z3543,Z7097,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7126 u94 94),(R u1 Z12 1)⟩,⟨(R Z723 u94 94),Z5105,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5784 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u84 84),Z6564,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3814,Z7459,(R Z190 u84 84)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5255 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1989,(R Z6027 u122 122),Z1989,Z1989⟩,⟨(R u104 Z2902 104),(R Z6706 u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7702 u94 94),(R u88 Z393 88)⟩,⟨(R Z1285 u81 81),(R (R Z5371 u60 60) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2260,(R Z6152 u108 108),Z2260,Z2260⟩,⟨Z3194,(R Z6829 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z562,Z4968,Z562,Z562⟩,⟨(R Z1446 u84 84),Z5574,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z6971 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7168,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),Z5147,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R (R Z5811 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2753,Z6596,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R (R Z7587 u94 94) u122 122),(R u65 Z238 65)⟩,⟨Z1046,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1046,Z1046⟩,⟨(R u104 Z2073 104),(R Z6060 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2958 113),(R Z6726 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4858,(R Z7747 u122 122),(R u65 Z437 65)⟩,⟨(R u82 Z1322 82),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2329,(R Z6250 u94 94),Z2329,Z2329⟩,⟨(R u63 Z3235 63),Z6853,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z605,Z5008,Z605,Z605⟩,⟨Z1501,(R Z5650 u60 60),Z1501,Z1501⟩,⟨(R u49 Z2542 49),Z6464,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7340,(R u1 Z102 1)⟩,⟨(R u15 Z766 15),(R Z5181 u60 60),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1826,(R Z5864 u60 60),Z1826,Z1826⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6654 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4519 u38 38) u102 102),(R Z7625 u108 108),(R Z295 u102 102)⟩,⟨(R Z1153 u24 24),(R Z5317 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),Z6091,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),Z6746,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4910,Z7849,(R Z483 u42 42)⟩,⟨Z1382,Z5468,Z1382,Z1382⟩,⟨(R u106 Z2375 106),(R Z6291 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3258 127),Z6885,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5028 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,Z5704,Z1517,Z1517⟩,⟨(R u49 Z2609 49),(R Z6500 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7066,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z153,Z3760,Z7421,Z153⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5206 u60 60) u84 84) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u108 108),Z5991,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2860,(R Z6678 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),(R Z4751 u84 84),(R Z7655 u108 108),(R u79 Z346 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5341 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2191,(R Z6125 u94 94),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6806,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4933 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1411,Z5541,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6344,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),Z6930,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,(R Z5063 u84 84),Z691,Z691⟩,⟨Z1606,(R Z5748 u60 60),Z1606,Z1606⟩,⟨(R Z2668 u60 60),Z6536,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3560,Z7105,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7134,(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R Z5118 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5790 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3826,Z7486,Z194⟩,⟨(R Z969 u81 81),(R Z5264 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2004 104),Z6032,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6711 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z397 104),(R Z4796 u86 86),(R (R Z7725 u94 94) u108 108),(R u104 Z397 104)⟩,⟨Z1291,(R Z5376 u86 86),Z1291,Z1291⟩,⟨(R (R Z2266 u42 42) u60 60),Z6159,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3198,(R Z6836 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z580,Z4975,Z580,Z580⟩,⟨Z1465,(R (R Z5599 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6440,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3670,(R Z7172 u122 122),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z753 79),Z5153,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5815 u38 38) u102 102),Z1799,Z1799⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z249,Z3875,Z7594,Z249⟩,⟨Z1064,(R (R (R (R Z5283 u38 38) u60 60) u84 84) u102 102),Z1064,Z1064⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6067,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6730 u122 122),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4867,Z7766,(R u65 Z447 65)⟩,⟨Z1343,(R Z5404 u86 86),Z1343,Z1343⟩,⟨Z2341,Z6256,Z2341,Z2341⟩,⟨(R u63 Z3245 63),Z6861,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5012 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,Z5659,Z1505,Z1505⟩,⟨(R u49 Z2547 49),(R Z6474 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,Z7006,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7349 u94 94),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),(R Z5190 u60 60),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1833,Z5890,Z1833,Z1833⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4693,(R Z7631 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),(R Z5327 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),Z6096,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3068,(R Z6774 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z488,Z4915,Z488,Z488⟩,⟨Z1392,(R Z5486 u60 60),Z1392,Z1392⟩,⟨(R u106 Z2381 106),Z6311,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),(R Z6890 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5043,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1521,Z5713,Z1521,Z1521⟩,⟨(R u113 Z2623 113),(R Z6512 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3510,(R Z7071 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7429 u108 108),Z160⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R Z5213 u38 38) u84 84) u102 102),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1892 u38 38),Z5999,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6683 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z4767,(R Z7673 u108 108),Z364⟩,⟨Z1238,(R (R Z5350 u60 60) u86 86),Z1238,Z1238⟩,⟨Z2214,Z6130,Z2214,Z2214⟩,⟨(R u127 Z3153 127),Z6812,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4937 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,Z5547,Z1424,Z1424⟩,⟨Z2454,(R Z6405 u94 94),Z2454,Z2454⟩,⟨Z3316,(R Z6941 u108 108),Z3316,Z3316⟩⟩,⟨⟨Z702,(R Z5074 u86 86),Z702,Z702⟩,⟨(R Z1630 u24 24),(R (R Z5753 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2673 u60 60),Z6546,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3578,Z7109,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7144 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R (R Z5129 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),(R (R Z5795 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2732 113),(R Z6582 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,Z7576,(R u1 Z213 1)⟩,⟨Z990,(R (R (R Z5268 u38 38) u84 84) u102 102),Z990,Z990⟩,⟨(R u104 Z2010 104),Z6043,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6716,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4820,(R Z7730 u94 94),(R u1 Z408 1)⟩,⟨Z1298,(R (R Z5380 u60 60) u86 86),Z1298,Z1298⟩,⟨Z2303,Z6164,Z2303,Z2303⟩,⟨Z3217,Z6840,Z3217,Z3217⟩⟩,⟨⟨Z587,(R Z4989 u60 60),Z587,Z587⟩,⟨Z1491,Z5613,Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6450 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z6983 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,Z7304,(R u65 Z68 65)⟩,⟨Z758,(R (R Z5159 u38 38) u102 102),Z758,Z758⟩,⟨Z1813,Z5832,Z1813,Z1813⟩,⟨(R Z2779 u38 38),Z6615,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R Z7600 u108 108),(R Z269 u38 38)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5300 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2081 104),Z6078,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3030 63),Z6736,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z459,(R (R Z4873 u38 38) u102 102),(R Z7789 u108 108),Z459⟩,⟨Z1366,(R (R Z5413 u60 60) u86 86),Z1366,Z1366⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z6875 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R Z5019 u60 60),Z618,Z618⟩,⟨Z1509,(R (R Z5676 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6486,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3452,Z7031,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z7360,(R u65 Z127 65)⟩,⟨(R u79 Z790 79),(R (R Z5195 u84 84) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1847,Z5959,Z1847,Z1847⟩,⟨(R u127 Z2841 127),Z6666,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4733,(R (R Z7638 u94 94) u108 108),(R u79 Z328 79)⟩,⟨(R u88 Z1216 88),(R (R (R Z5331 u38 38) u86 86) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2171 106),Z6106,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3119 u122 122),(R Z6782 u94 94),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z496,(R Z4919 u60 60),Z496,Z496⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨Z2390,Z6326,Z2390,Z2390⟩,⟨(R u63 Z3273 63),Z6898,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5719 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6521 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7079,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3773,(R (R Z7439 u94 94) u108 108),Z165⟩,⟨Z922,(R Z5235 u84 84),Z922,Z922⟩,⟨Z1897,(R Z6011 u108 108),Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R (R Z6688 u108 108) u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4779 u84 84),Z7685,(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1260,Z1260⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6816,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4942 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1432,(R (R Z5553 u38 38) u102 102),Z1432,Z1432⟩,⟨(R Z2476 u40 40),Z6411,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3321,(R Z6960 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z710,(R Z5078 u86 86),Z710,Z710⟩,⟨(R u88 Z1652 88),(R (R Z5758 u38 38) u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2684,(R Z6552 u108 108),Z2684,Z2684⟩,⟨Z3589,Z7116,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34934 ok34934)
