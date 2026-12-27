import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s28666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 134148203872324) (lf 57349)) (node (lf 125906229502117) (lf 1080943082922934288) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1135006070465986612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161873) (lf 738667309266403340) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624270987) (lf 107214463729688) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 6443073560) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 113257751363660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 107214464286772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 927827290917290012) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 1004396185324437524) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 90166933291044) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 756683904919994384) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279021593) (lf 819749694476828716) (lf 66524279021593) (lf 66524279021593)) (node (lf 66528037642343) (lf 122607895085112) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 828760193340211250) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3424633) (lf 134148204068944) (lf 1204363)) (node (lf 12282290311) (lf 810733698323546136) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921925) (lf 100060658925622) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662547) (lf 801717704855011340) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 878294296783290396) (lf 86321394720907) (lf 86321394720907)) (node (lf 130853293572238) (lf 138546787581976) (lf 130853293572238) (lf 130853293572238)) (node (lf 16443482323) (lf 138546787582028) (lf 16443482323) (lf 16443482323)) (node (lf 70926889492573) (lf 81370840268820) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 810733704834072708) (lf 10939367488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 774711501327269928) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 1004396186398179364) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 1062939679261327396) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 702640714760290320) (lf 188431) (lf 188431)) (node (lf 102816351084699) (lf 94564442964012) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726091) (lf 129757338239036) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 1062950674377441336) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 107212047671312) (lf 11074183301) (lf 11074183301)) (node (lf 12416524453) (lf 819749693805658136) (lf 12416524453) (lf 12416524453)) (node (lf 59929625468997) (lf 102262634971194) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662517) (lf 909804095509397516) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 878304193193394216) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 774704904257503260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398212635) (lf 9298239996915272777818) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 1062930883168501780) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1261038683667218452) (lf 131948912148515) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 93696104730988573316399126) (lf 837761897721184296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892515) (lf 122606687060006) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 91264834371622) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 7600833256674315042832) (lf 2214830097) (lf 2214830097)) (node (lf 35738221977629) (lf 1080958476085805100) (lf 35738221977629) (lf 35738221977629)) (node (lf 110016824881924623227781164) (lf 134155384815686) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3211601) (lf 8707854095871248138296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11342585989) (lf 107212048007184) (lf 11342585989) (lf 11342585989)) (node (lf 7315234859) (lf 1080962874132037656) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929432590) (lf 138546787221568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440393785) (lf 1098955282677628940) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956877) (lf 107213927219244) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 8855274910680699322396) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 1004392886252634124) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 801730898994544676) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 131954482479190) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 927833888658145320) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 122606955855914) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 828755796904312874) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 819734302119346192) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8855274923874838855732) (lf 581699) (lf 581699)) (node (lf 7449960527) (lf 1062972122370768988) (lf 7449960527) (lf 7449960527)) (node (lf 3375457) (lf 6979977276) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548869) (lf 3244397) (lf 134148204068932) (lf 548869)) (node (lf 8412490009117514285188) (lf 8855364976076177129488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979623499) (lf 1080962874132316212) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186156) (lf 738667311682322444) (lf 16175186156) (lf 16175186156))) (node (node (lf 7453250302387237781643) (lf 13086752792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129753983303844) (lf 113256140750872) (lf 129753983303844) (lf 129753983303844)) (node (lf 50033618214931) (lf 131948912230476) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 107214598307894) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 122605479100436) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 90165322743844) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 79169132363792) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416630964) (lf 8855256905078282829868) (lf 12416630964) (lf 12416630964)) (node (lf 108807751488355205487820840) (lf 1004423675531460664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 97863514685490) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 85768349646872) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 100062001201206) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 828739302619283468) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743109) (lf 878304192388087836) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362444817) (lf 756690504405811228) (lf 4362444817) (lf 4362444817)) (node (lf 2007189) (lf 981897976518230094) (lf 2007189) (lf 2007189)) (node (lf 68726792364093) (lf 990873288056537108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 119859854393408) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 6715425583125804515368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843811) (lf 122606552907812) (lf 843811) (lf 843811)) (node (lf 3440913) (lf 1098968476817358884) (lf 3440913) (lf 3440913))) (node (node (lf 1319063) (lf 756683906530738192) (lf 1319063) (lf 1319063)) (node (lf 137451504222362) (lf 927836086473424940) (lf 137451504222362) (lf 137451504222362)) (node (lf 15772246187) (lf 14965932100) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 990893079265837112) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 13086933027) (lf 2617434119) (lf 2617434119)) (node (lf 90068884532266470469812234) (lf 927836086473162776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947140) (lf 102262635069498) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547829) (lf 1062926485121695756) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956871) (lf 107213658783784) (lf 9731956871) (lf 9731956871)) (node (lf 102816485367955) (lf 6862999529118679597084) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 138546787582048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204256988) (lf 747687702123823140) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1946378259) (lf 138546787221539) (lf 1946378259) (lf 1946378259)) (node (lf 101717107859607) (lf 92364748619816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1597603) (lf 1004418176765280294) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 91264834388006) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 8855211853688846254096) (lf 4362346521) (lf 4362346521)) (node (lf 68723839311901) (lf 1080958476622889004) (lf 68723839311901) (lf 68723839311901)) (node (lf 139104396091621) (lf 122609103339594) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359063) (lf 5369266236) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92368641507460) (lf 981874338628845584) (lf 92368641507460) (lf 92368641507460)) (node (lf 59926403964941) (lf 100060658843672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 131948912230464) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259515448) (lf 6567779561946705330196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 94568939716652) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 927827290380304412) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057741) (lf 1004403881369075724) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 828752495953510436) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069845) (lf 1080983768276009050) (lf 51129237069845) (lf 51129237069845)) (node (lf 31339772715033) (lf 92367030583336) (lf 31339772715033) (lf 31339772715033)) (node (lf 134156258156708) (lf 122607492366386) (lf 134156258156708) (lf 134156258156708)) (node (lf 3244337) (lf 909820588183748650) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 837748700628860944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 927840484519837748) (lf 1728707) (lf 1728707)) (node (lf 1974511) (lf 129757338239080) (lf 1974511) (lf 1974511)) (node (lf 3490145) (lf 129749620686908) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 129749620490310) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 1134986279256768528) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99740291179273090748661770) (lf 9298140896832749518900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 747674508521160716) (lf 1990771) (lf 1990771))) (node (node (lf 42334217707533) (lf 10939449368) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983951) (lf 8053768216) (lf 11476983951) (lf 11476983951)) (node (lf 12470512453668770955282) (lf 1080983764853276748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846119099) (lf 828743702276407316) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931262867980292) (lf 927848738104918074) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 6641602578033813061672) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555735073) (lf 122605479264276) (lf 53332555735073) (lf 53332555735073)) (node (lf 3219847) (lf 90165322760228) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084556) (lf 79172890460176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860028456) (lf 14965833788) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408193) (lf 1098976173398556722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 810740295393411096) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688525) (lf 1080963973644025910) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867109) (lf 76970377838604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 702640716170477700) (lf 107212853395484) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834153) (lf 756690507358601244) (lf 7583834153) (lf 7583834153)) (node (lf 12618104422856248672326) (lf 1080977168320561230) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672121417788) (lf 909808493958610964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 131954482479168) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 810740299956912168) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 1004418176631062564) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 828753594928267302) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 8855193839290336739344) (lf 1269903) (lf 1269903)) (node (lf 35738222026781) (lf 1080958476085723180) (lf 35738222026781) (lf 35738222026781)) (node (lf 68727060930605) (lf 129757338239044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 909828285167910968) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171591) (lf 878287698908119056) (lf 1171591) (lf 1171591)) (node (lf 102815948431499) (lf 94566053412888) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523139655) (lf 9298239979323086733370) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 909804095912099852) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 878304193461829676) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 122606687084582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 747687705076613156) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 113260637192270) (lf 6107389979) (lf 6107389979)) (node (lf 1107986675685277862) (lf 92367030321192) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 91266445082662) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 810727102059282448) (lf 6510092321) (lf 6510092321)) (node (lf 68723570745373) (lf 819754092523339828) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135039063399416036) (lf 122610311200848) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359067) (lf 134148203774012) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885804043) (lf 1080971122617221136) (lf 2885804043) (lf 2885804043)) (node (lf 4094009357) (lf 102259682131992) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 138546787385408) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056315) (lf 738671708118220820) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 107214463926324) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1134992876326354972) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839492374438441861196) (lf 1004413776973873164) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153058960071049438) (lf 8707691955289546227748) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51129237020685) (lf 131954482479200) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953542169) (lf 6862999537914772619308) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274567) (lf 122607492530226) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 93463857627178) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414894044026257412) (lf 79170609086480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 1080962874132135988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958119) (lf 666609714691473420) (lf 1958119) (lf 1958119)) (node (lf 3195235) (lf 111056043720772) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1098989367538090058) (lf 1597573)) (node (lf 11342766215) (lf 1080943083460100112) (lf 11342766215) (lf 11342766215)) (node (lf 981897982089117834) (lf 1080962874669400116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 8707610877302113878028) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000834017446539126980612) (lf 131952334995480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11409866894) (lf 131948912312344) (lf 11409866894) (lf 11409866894)) (node (lf 1089990970752647314) (lf 8053850188) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732084797) (lf 909808493555843092) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 99516339626117) (lf 1080966176089964602) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 774711499985092648) (lf 134702322573477) (lf 134702322573477)) (node (lf 106390194929471084095471648) (lf 122605479460884) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 8707773020082839044132) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 6862891436130552741904) (lf 270359) (lf 270359)) (node (lf 94902964506261946789871642) (lf 9297996777246626889772) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7449960523) (lf 122610311200828) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 909828284765143096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 92365419511832) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 927843783054721082) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724918087124272316468) (lf 990868890009960460) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 774704907479523460) (lf 1080971123422527516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369155863667114024) (lf 774704902915325980) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 51133398278219) (lf 131948912312406) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 81370840432660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338296188949) (lf 113262784528460) (lf 31338296188949) (lf 31338296188949)) (node (lf 93694038668630720082395158) (lf 819747499211669544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876131) (lf 1099000915631702052) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 91264834306086) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 6715389541134645952528) (lf 1826959) (lf 1826959)) (node (lf 33539064438813) (lf 927836087681400876) (lf 33539064438813) (lf 33539064438813)) (node (lf 110016824881924623630630956) (lf 122609640030278) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359055) (lf 101162049732664) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 98960341893144) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 119852807848000) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 945832893065330700) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 107213927055404) (lf 1187857) (lf 1187857)) (node (lf 8929061901273753084066) (lf 819740899189112860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 122609640030271) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 765702101975515172) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 1080977173353726030) (lf 14698127515) (lf 14698127515)) (node (lf 1515577) (lf 92365419806760) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 122606955577386) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 9003074048749571244070) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 8855247882485865283600) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 9297978767246163886132) (lf 4362575929) (lf 4362575929)) (node (lf 1135037413930598572) (lf 122609640210514) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490139) (lf 111057654333500) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403029131) (lf 107212852920344) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 131948912050200) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750395921) (lf 113255469662284) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 107214464090164) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 85768350040092) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853149) (lf 1062972117002059788) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 909817289648865316) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 1135039058432458864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66524279119897) (lf 810742497369554988) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 1062972119552196658) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1062942977796210730) (lf 3359031) (lf 3359031))) (node (node (lf 99517145063557) (lf 1134986279256588304) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630151012359) (lf 981883680853688372) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129722695761) (lf 6125057699778824273932) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342691) (lf 115454224498756) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 1098993765584617540) (lf 90117)) (node (lf 125906229436549) (lf 79172890886160) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8043708256622689763380) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 738667309400621068) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 107214597963800) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 131948912148504) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540220432) (lf 1135020364117164108) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980599019) (lf 801722101559345172) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 981870486714236956) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 1062939679261163556) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 774698303697911824) (lf 121506572230797) (lf 121506572230797)) (node (lf 101717107974313) (lf 819749695282135084) (lf 101717107974313) (lf 101717107974313)) (node (lf 66527500754985) (lf 122607895101496) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 828760194950823986) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1099008059235991632) (lf 1597579)) (node (lf 15503646887) (lf 85766202163224) (lf 15503646887) (lf 15503646887)) (node (lf 51132727140427) (lf 1080963973643763766) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443662515) (lf 828739301277106188) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 878296495806578716) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362444841) (lf 6346436651858344083484) (lf 4362444841) (lf 4362444841)) (node (lf 16443400341) (lf 113256140816462) (lf 16443400341) (lf 16443400341)) (node (lf 68727329366109) (lf 1062930883168141332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 5100822592) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8855211866882985787432) (lf 134702322458773) (lf 134702322458773)) (node (lf 876647) (lf 1004400584444756004) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1098968476817162276) (lf 3293453) (lf 3293453))) (node (node (lf 516119) (lf 9297861653864642740240) (lf 516119) (lf 516119)) (node (lf 102816283967642) (lf 1080958476085624876) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906726059) (lf 134155384815676) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1098979471933276216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 13086515224) (lf 1105927) (lf 1105927)) (node (lf 101166412513444) (lf 837764092583575576) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132458639373) (lf 1135009369000771642) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980549861) (lf 76971183210508) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 107213658521640) (lf 5301723147) (lf 5301723147)) (node (lf 102816619602099) (lf 8855211860285916020764) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033349713947) (lf 1135026961187274842) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 1098959680724336660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1261038684137005078) (lf 131952334995532) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 101717107957927) (lf 9297996775047603634216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 122606687125542) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 91266444984358) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 774698306516647952) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311925) (lf 8855419034664868462636) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104396091627) (lf 122609103142986) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162451) (lf 1062950674377801784) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1187973) (lf 927831143100301328) (lf 1187973) (lf 1187973)) (node (lf 33538124898341) (lf 98964099989528) (lf 33538124898341) (lf 33538124898341)) (node (lf 130856783569098) (lf 113256140750912) (lf 130856783569098) (lf 130856783569098)) (node (lf 70926621122665) (lf 8707854071681992327180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805715085) (lf 1080958479508570156) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286643) (lf 837755300651417628) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605901) (lf 1004393985764278284) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 8707664933691781955620) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 13087211606) (lf 14698373275) (lf 14698373275)) (node (lf 35737953558569) (lf 8855364989270316662824) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443613413) (lf 1062972119015325738) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 8707691958588081111082) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 8855256889685120040976) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 837768494790950964) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 129749620490300) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 1099008059235991620) (lf 90119)) (node (lf 8412526037914533249156) (lf 927820696129224720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979639883) (lf 981883681256456244) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 8707601870102859120652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 10939367448) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 1080977167783411736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512453668972421186) (lf 8053768268) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315707) (lf 828743699323617300) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029701) (lf 1080963977066709046) (lf 29138736029701) (lf 29138736029701)) (node (lf 93089501971846011145191444) (lf 85769960816668) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827035) (lf 122605479165972) (lf 1827035) (lf 1827035)) (node (lf 17249042672) (lf 90166933356580) (lf 17249042672) (lf 17249042672))) (node (node (lf 720662262378037388) (lf 79169937670160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 101717040857256) (lf 819749698234925100) (lf 101717040857256) (lf 101717040857256)) (node (lf 13282160193960349040680) (lf 122607895380024) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522875) (lf 1062947375842558002) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 85769960259608) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 1080963973643862070) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056519836713138) (lf 8117396131735627300876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293082253) (lf 107212853215260) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834157) (lf 7600815248872875294748) (lf 7583834157) (lf 7583834157)) (node (lf 134155184259220) (lf 1080977167783559246) (lf 134155184259220) (lf 134155184259220)) (node (lf 114852675792889672658419804) (lf 1098959680724041748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 10939531328) (lf 5838675991) (lf 5838675991)) (node (lf 1098977826827436180) (lf 810740296198815784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942187) (lf 122606552924196) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 9003074047650059616292) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 756683907336044560) (lf 1319055) (lf 1319055)) (node (lf 1126002723126591642) (lf 94563771973676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1941613) (lf 122609640030276) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 101162049634360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 13087014947) (lf 4764917767) (lf 4764917767)) (node (lf 12550774955) (lf 981879282806915096) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 1135009369000869946) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135041812513980596) (lf 1098955282677530636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187983) (lf 1080971124227833896) (lf 1187983) (lf 1187983)) (node (lf 133603213615283) (lf 810733699129049116) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 1135039055815180400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 747687702660694052) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 138551552344140) (lf 1946378251) (lf 1946378251)) (node (lf 135802102669479) (lf 981877083783823400) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 909818389563260966) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 774698308798349328) (lf 6509830169) (lf 6509830169)) (node (lf 33538661785629) (lf 9298239971626505338924) (lf 33538661785629) (lf 33538661785629)) (node (lf 132507057823917) (lf 1062972121162809418) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424599) (lf 120952453627964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 89619862126608) (lf 1138699) (lf 1138699)) (node (lf 4094009381) (lf 1080963973643681816) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412365) (lf 1135026961187029056) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164280) (lf 6789140490831622602772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570207763) (lf 107213927415852) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834789) (lf 85768349941788) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555702301) (lf 122604942229516) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 828752496758816804) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 119859854639194) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136297) (lf 1080956277599633448) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 122607492431922) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 93463857561642) (lf 3326257) (lf 3326257))) (node (node (lf 88255274414894044227608610) (lf 9297996761853464100880) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221259950268482) (lf 98961818386484) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040943823) (lf 134155384815720) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 134148204068924) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 990902974870585418) (lf 1106053)) (node (lf 10847144904496058220550) (lf 1080943082923098128) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233316286277107722) (lf 1080962874132398132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 7453232280287582666764) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143932933) (lf 13086933016) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040419495) (lf 119853210615832) (lf 16040419495) (lf 16040419495)) (node (lf 16309248211) (lf 119854821228620) (lf 16309248211) (lf 16309248211)) (node (lf 9298289549712696230074) (lf 9002839851673342902292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626131) (lf 107214866661434) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 6715389554328785485864) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695248) (lf 1004418175557320724) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 1062939679261245476) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 1134986279256260624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33539064487979) (lf 837764095133827116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925227) (lf 14965850172) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 1062947375842918450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 3825541157) (lf 819747494782369816) (lf 3825541157) (lf 3825541157)) (node (lf 59928551710733) (lf 1080963974181027894) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 76970512056332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774698310208405636) (lf 981891931620196380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583637521) (lf 9297915703657241051164) (lf 7583637521) (lf 7583637521)) (node (lf 12618104422856248672278) (lf 9298239990318203011150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792886373586534460) (lf 8117477200926966628372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 10939727936) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796951) (lf 819747495453573160) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925349) (lf 1004423674189283364) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 828753597881057318) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 756683910288834576) (lf 1826971) (lf 1826971)) (node (lf 68723839311931) (lf 94566053675052) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129722466349) (lf 134155384815684) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 8707773031077955321912) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 774708755769425936) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 1135001672419213336) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806791) (lf 1135009369001230394) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171591) (lf 94562295316515) (lf 1171591) (lf 1171591)) (node (lf 133602945163411) (lf 810733702887145500) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 14965850175) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8707610890496253411364) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 113262784675918) (lf 10537361555) (lf 10537361555)) (node (lf 1107986675685277846) (lf 1134999473396121640) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7047258181) (lf 1004403883382341674) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1062940778772955174) (lf 3260709) (lf 3260709))) (node (node (lf 10805813393) (lf 810727102864588816) (lf 10805813393) (lf 10805813393)) (node (lf 532543) (lf 819754093328646196) (lf 532543) (lf 532543)) (node (lf 9298240007368016167084) (lf 14966128720) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391835) (lf 134148203790396) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033385995) (lf 107212048367632) (lf 5033385995) (lf 5033385995)) (node (lf 7315365933) (lf 102262634922008) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412305) (lf 131949449314368) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615731) (lf 8117306064141126238228) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 927848737702264884) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 927827290380402716) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839366271999406604316) (lf 1004418175020449804) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105473) (lf 9002839860469435924516) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 13087211616) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524816023605) (lf 810742495222071340) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274535) (lf 1004418177570586674) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 93465468239914) (lf 3326259) (lf 3326259))) (node (node (lf 99517413531813) (lf 79171280175120) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 98964100087860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1958095) (lf 666609715228344332) (lf 1958095) (lf 1958095)) (node (lf 3228003) (lf 990902974870536260) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1062960569982451786) (lf 1138823)) (node (lf 15503532199) (lf 9298239956233342550032) (lf 15503532199) (lf 15503532199)) (node (lf 1053955576127045770) (lf 9298239976024551850036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 765688906493804556) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017453136398098442) (lf 131954482479128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15973302438) (lf 8053850136) (lf 15973302438) (lf 15973302438)) (node (lf 1810643) (lf 138546787385420) (lf 1810643) (lf 1810643)) (node (lf 68727732019261) (lf 81369229656084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312389) (lf 1080971125435793466) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573461) (lf 7600833269868454576168) (lf 134702322573461) (lf 134702322573461)) (node (lf 12987084341976450596896) (lf 1062972117538930708) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 945846087204864036) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 702640711002193936) (lf 270351) (lf 270351)) (node (lf 94905178124558541550665770) (lf 94563100786732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7181262891) (lf 14966128700) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 101160438956088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 1080956277062172696) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625501773) (lf 981886979388473402) (lf 59929625501773) (lf 59929625501773)) (node (lf 13724936101522781798452) (lf 76972793757708) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171471) (lf 107212853674012) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7600833263271384809500) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 1080983764853325914) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224653533) (lf 1062930883168305172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598996) (lf 13086933068) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855654) (lf 837761893963087912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925351) (lf 1004396186532397094) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 91266444918822) (lf 3522841) (lf 3522841))) (node (node (lf 999887088542466190) (lf 6862963493724590800912) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570860077) (lf 8855364991469339918380) (lf 68723570860077) (lf 68723570860077)) (node (lf 110016382146554406048989228) (lf 122610311200838) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457359) (lf 1062950674377605176) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11342585991) (lf 89619861864464) (lf 11342585991) (lf 11342585991)) (node (lf 3020251173) (lf 98961147199512) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465414) (lf 6443073600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781943) (lf 990868890010124300) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973581) (lf 927848737165393964) (lf 1140973581) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 837755296893321244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 122610311200831) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 8707628904894762926116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 113262784872526) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558581) (lf 1080956277062467624) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 1004413778987139114) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 8707664936990316838954) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 810727105817378832) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241696) (lf 837768491032854580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399366828) (lf 1062972121699680338) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3539291) (lf 1062960569982206012) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11476770955) (lf 107213658325016) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 8053587992) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418129) (lf 981897974504865868) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255332443) (lf 9002758786880050085908) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 98964099989539) (lf 12013756563) (lf 12013756563)) (node (lf 64325524332597) (lf 1080949679992700956) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103053766813) (lf 1099000914021089292) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 90165322678308) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 8855247897879028072492) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 1062942977796407338) (lf 3408183) (lf 3408183))) (node (node (lf 125906229469349) (lf 927820693310636048) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883271) (lf 98962489573428) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584194665) (lf 6272631652368769122316) (lf 7584194665) (lf 7584194665)) (node (lf 3178857) (lf 120952453726276) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 1062970465587003460) (lf 155653)) (node (lf 6641602578041397330052) (lf 1134986279256686608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50033081294923) (lf 927840485727911988) (lf 50033081294923) (lf 50033081294923)) (node (lf 140753663541484) (lf 7453223273088327909388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 107214866432024) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 8053686296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 119852807929932) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 801722102901522452) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 100066497396790) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299813) (lf 85768350122012) (lf 64325524299813) (lf 64325524299813)) (node (lf 778331) (lf 1004403881905946644) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1098968476816998436) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 810727101253746704) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717040857256) (lf 819749695953223724) (lf 101717040857256) (lf 101717040857256)) (node (lf 66528037642281) (lf 1004413779926663224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 9002839868166017318962) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1099008059235991656) (lf 1597587)) (node (lf 8486322021408760414342) (lf 85767007469592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 100063611715638) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880243) (lf 828739301813977100) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049483) (lf 878300893853155356) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020234769) (lf 6862945485923151052828) (lf 3020234769) (lf 3020234769)) (node (lf 2007261) (lf 981897974907617358) (lf 2007261) (lf 2007261)) (node (lf 68727329366077) (lf 1098959680723976212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 13086851136) (lf 1677910035) (lf 1677910035)) (node (lf 828761849185206420) (lf 774711502937882664) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 942183) (lf 1004403882979688484) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8707854084876131860516) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 6346436645261274316816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 137451504287914) (lf 94566053576748) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040943819) (lf 14965850180) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 909828284765208632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 107214463729699) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 94562295316504) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 102261024456762) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 990868890010025996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301723143) (lf 107213658619944) (lf 5301723143) (lf 5301723143)) (node (lf 100617462112403) (lf 774704905868115996) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961290) (lf 131949449314400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910172) (lf 9003074038853966594068) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1261038684137005076) (lf 131954482479180) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 101717107957911) (lf 92364077531176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925315) (lf 122606687141926) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 1062940778772856870) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 8043555114444149587984) (lf 6509830173) (lf 6509830173)) (node (lf 35738221912093) (lf 1080958476085887020) (lf 35738221912093) (lf 35738221912093)) (node (lf 132507057873069) (lf 1004418179181199434) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227987) (lf 1098979471933636664) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1384581) (lf 927848735286345744) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 1135006070465789976) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 1080977167783411776) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077753) (lf 1062926485121990668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970662170764) (lf 1080958476085649452) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398229021) (lf 1004396184787566604) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 9002812838871671652388) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 138551552344150) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953558553) (lf 1080956277062549544) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906676901) (lf 1099000916034355242) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 93463052255274) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 819734305072136208) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 129749620686911) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 134148203872316) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 111056043720774) (lf 155655)) (node (lf 8412526040113556504708) (lf 9298086833846011674640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918146) (lf 8855419039062914973748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17181843694) (lf 9002749775282748817420) (lf 17181843694) (lf 17181843694))) (node (node (lf 42332338626565) (lf 13086851096) (lf 42332338626565) (lf 42332338626565)) (node (lf 129753983303820) (lf 113257751363608) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470404365078690807826) (lf 138546787303500) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846250203) (lf 828743700665794580) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 107214598504502) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025198314593337364) (lf 1134992876326617116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827023) (lf 122605479182356) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1062939679261229092) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 79171279847440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416630952) (lf 837764092986343468) (lf 12416630952) (lf 12416630952)) (node (lf 13282196222757368004648) (lf 1062972119954849848) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 1098976173398392882) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 3825541159) (lf 1134992876326060056) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 100063611813942) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 828739304229896204) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 107212853313564) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583670289) (lf 756690505747988508) (lf 7583670289) (lf 7583670289)) (node (lf 65426781003847) (lf 113257751511118) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419772) (lf 990873288056553492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659603) (lf 13087014976) (lf 5838659603) (lf 5838659603)) (node (lf 1098979476296204436) (lf 810740297004122152) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 876579) (lf 1004413778584485924) (lf 876579) (lf 876579)) (node (lf 3178773) (lf 765703200144965670) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 7600815242275805528080) (lf 1826977) (lf 1826977)) (node (lf 35738222026805) (lf 981879282807177260) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129722712141) (lf 122610311200836) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162443) (lf 1062950674377506872) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 107212047581200) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 94564442800152) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147507) (lf 909804095509413900) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892722831) (lf 107213658980392) (lf 13892722831) (lf 13892722831)) (node (lf 133602810945683) (lf 810733699934355484) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510733373595) (lf 122605479125012) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 7453232293481722200100) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 113262784593998) (lf 3959660571) (lf 3959660571)) (node (lf 100617327796375) (lf 92365419708456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 122606687420454) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 909818391173873702) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 9297933711458680799248) (lf 4362346513) (lf 4362346513)) (node (lf 68723570810925) (lf 1135001672419835948) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104396091565) (lf 1099000918181838922) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490135) (lf 6979878972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 107212048171024) (lf 2885787659) (lf 2885787659)) (node (lf 3020201997) (lf 100063611633688) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434573) (lf 131948912312384) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872528070710259417144) (lf 738671706776043540) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 1135014320024813612) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 1080949679992602652) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 122604942295052) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 8117396144929766834212) (lf 2023647) (lf 2023647))) (node (node (lf 51129505521685) (lf 1135026965952036954) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524279136281) (lf 9298239969427482083368) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 122607492448306) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 93465468174378) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 79169937997840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459208065340948484) (lf 981883680853590068) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1958123) (lf 1099008066416705644) (lf 1958123) (lf 1958123)) (node (lf 3539297) (lf 1099008059235991612) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 111057654382666) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 79172891050000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 98964100350004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 747674509326467084) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 119859854393368) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040419471) (lf 119854821228568) (lf 16040419471) (lf 16040419471)) (node (lf 14698569875) (lf 1135026961187029068) (lf 14698569875) (lf 14698569875)) (node (lf 2072701) (lf 81368424349716) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 981891933633462330) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 6862963506918730334248) (lf 134702591025331) (lf 134702591025331)) (node (lf 12986944728738600452128) (lf 990873288056496148) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 909817290051633188) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 6346382602065745772560) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 32439015923739) (lf 8855274919476792344620) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315742795) (lf 122609103093820) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 101159633649720) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 92363272028184) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1135007169977974838) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528306044981) (lf 909804095509331980) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 774704907479523466) (lf 107212853477404) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583834129) (lf 6862963500321660567580) (lf 7583834129) (lf 7583834129)) (node (lf 12618104422856248573974) (lf 1135020364117508174) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067245805) (lf 945837291111841812) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100065692762246) (lf 13087211584) (lf 100065692762246) (lf 100065692762246)) (node (lf 30239992635415) (lf 819747496258879528) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 122606553202724) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 8707691956389057855526) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 9297915697060171284496) (lf 1237135) (lf 1237135)) (node (lf 33539064504349) (lf 1135001672419475500) (lf 33539064504349) (lf 33539064504349)) (node (lf 68726792233005) (lf 122609103093830) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 945857082321141816) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 878300893047848976) (lf 1368199) (lf 1368199)) (node (lf 15772115115) (lf 819754091852234776) (lf 15772115115) (lf 15772115115)) (node (lf 44535523106831) (lf 113254932774976) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896951) (lf 909804097522712588) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 94562496806956) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9297969746852769595420) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 122609103093823) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 9002758795676143108132) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 1080977167783411747) (lf 10537361547) (lf 10537361547)) (node (lf 1107986675685179542) (lf 927833887450169384) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7047258149) (lf 122606955495466) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1098969576328790054) (lf 3309861) (lf 3309861))) (node (node (lf 10805805200) (lf 7600869285471334072336) (lf 10805805200) (lf 10805805200)) (node (lf 516155) (lf 8855256909476329340980) (lf 516155) (lf 516155)) (node (lf 1080994218402152620) (lf 134155384815696) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440987) (lf 111056043720764) (lf 3440987) (lf 3440987)))) (node (node (node (lf 5033517067) (lf 1134996725959720976) (lf 5033517067) (lf 5033517067)) (node (lf 7315234829) (lf 5100797976) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434513) (lf 1135039055815114816) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615723) (lf 9002749779680795328532) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 107214464008244) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 85767678951452) (lf 64324987412501) (lf 64324987412501)) (node (lf 12839492372788972978204) (lf 1004423672578670604) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067577) (lf 90164517371940) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 138551552344160) (lf 51131384569869) (lf 51131384569869)) (node (lf 31339638497305) (lf 810742496027377708) (lf 31339638497305) (lf 31339638497305)) (node (lf 7449927751) (lf 1004423675128807474) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 1062942977796112426) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552453) (lf 1080943082922835984) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687948871) (lf 1135006070465888308) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 666609716033650700) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 111057654333508) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1062970465587003472) (lf 1204359)) (node (lf 100616656707719) (lf 1134986279257047056) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 1135006070466347060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 765688909446594572) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136196747268) (lf 13087211544) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15973302414) (lf 138546787385368) (lf 15973302414) (lf 15973302414)) (node (lf 2007251) (lf 131949449314380) (lf 2007251) (lf 2007251)) (node (lf 68727731888189) (lf 945837291111677972) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12147990677) (lf 107214866939962) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 774711500656181288) (lf 101716973625493) (lf 101716973625493)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 3457287) (lf 990882084149657636) (lf 3457287) (lf 3457287))) (node (node (lf 221207) (lf 702640711807500304) (lf 221207) (lf 221207)) (node (lf 94905178124558541550665754) (lf 927836086473326636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040960235) (lf 129749620351036) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 990893079265771576) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 92367030124568) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 102261024358458) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980549875) (lf 1062926485121630220) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 1135014318951071772) (lf 1140973579) (lf 1140973579)) (node (lf 32439284441139) (lf 774704903586414620) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278171) (lf 1135026961187078234) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527069) (lf 1098959680724140052) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261025489527685140) (lf 119859854393420) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 93696104730989123407855638) (lf 837761894768394280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1062940778772791334) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 774698305040252944) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 927836089292013612) (lf 68723570860061) (lf 68723570860061)) (node (lf 110016824881924623630434348) (lf 14966128710) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3490127) (lf 1098979471933440056) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 107212047908880) (lf 1187975) (lf 1187975)) (node (lf 4094009387) (lf 981883680853491736) (lf 4094009387) (lf 4094009387)) (node (lf 100948774286038799349235726) (lf 131948912148544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805928259766) (lf 76972793921548) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5435957261) (lf 981891932693938220) (lf 5435957261) (lf 5435957261)) (node (lf 8929061900174174208146) (lf 837755297698627612) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817037) (lf 14966128703) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 6789203550022498926628) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 119859854393430) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 92367030419496) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 1004418177033715754) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 828755793951522858) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 9297969740255699828752) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 837768491838160948) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 1098989367538040892) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13624254603) (lf 94568939094040) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 113254932774936) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 113256140750924) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266907) (lf 8117333085738890510356) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161240211) (lf 98966986227764) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 85769960652828) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353181) (lf 1004392886789505044) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 945846087204700196) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 138551552344184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524816023593) (lf 810742498980167724) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781927) (lf 101161445589048) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 9003074050948594499626) (lf 3424567) (lf 3424567))) (node (node (lf 125905424130181) (lf 79170609184784) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 1080962874132234292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084186193) (lf 6789140486433576091660) (lf 70926084186193) (lf 70926084186193)) (node (lf 3211625) (lf 6979977284) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 129749620686916) (lf 286725)) (node (lf 8412526040113757855906) (lf 927820694518611984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829174317131) (lf 8855364995867386429492) (lf 58829174317131) (lf 58829174317131)) (node (lf 140753663541484) (lf 738667310071709708) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 10939269144) (lf 13624500363) (lf 13624500363)) (node (lf 95119165653132) (lf 138546787221528) (lf 95119165653132) (lf 95119165653132)) (node (lf 63228026216531) (lf 6443155532) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980598971) (lf 8117369114535909539860) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 107214598045750) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299797) (lf 981870487116922908) (lf 64325524299797) (lf 64325524299797)) (node (lf 778327) (lf 81368088805396) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 909817289648930852) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 819734300642705424) (lf 121506840682637) (lf 121506840682637)) (node (lf 101717040857256) (lf 819749696624312364) (lf 101717040857256) (lf 101717040857256)) (node (lf 13282196226605860044900) (lf 1004418177973239864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440955) (lf 97861904072754) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 981870486713761816) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1135007169977516086) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315699) (lf 7453313345080875483148) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 878301993364799516) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583670313) (lf 756690503600504860) (lf 7583670313) (lf 7583670313)) (node (lf 1810581) (lf 8855419053356566134862) (lf 1810581) (lf 1810581)) (node (lf 68727329235005) (lf 81369229721620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 113262784528448) (lf 1677910023) (lf 1677910023)) (node (lf 1098979476296319140) (lf 9297933724652820332584) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 843843) (lf 122606552842276) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 1062939679261524004) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 6641584550441164013584) (lf 1319067) (lf 1319067)) (node (lf 137451504287898) (lf 1135001672419377196) (lf 137451504287898) (lf 137451504287898)) (node (lf 16846250187) (lf 122609103093828) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 101160439021624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 13086752803) (lf 4764852231) (lf 4764852231)) (node (lf 10994736873683535806474) (lf 94563100622872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59929625468941) (lf 1080966172667117626) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980549813) (lf 76972793823244) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956875) (lf 981891932425502760) (lf 9731956875) (lf 9731956875)) (node (lf 133602945179827) (lf 9297933718055750565916) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 1135039055815114848) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1139548161054703836) (lf 6789149506826970382372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269787) (lf 13087211596) (lf 1269787) (lf 1269787)) (node (lf 135802102669491) (lf 927833887450071080) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 1004413778718703654) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1098969576328691750) (lf 3473695) (lf 3473695))) (node (node (lf 2214797329) (lf 774698307187736592) (lf 2214797329) (lf 2214797329)) (node (lf 68723839311917) (lf 1135001672419639340) (lf 68723839311917) (lf 68723839311917)) (node (lf 139104127639725) (lf 1004423676739420234) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277139) (lf 111055641018428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1384593) (lf 107212048089104) (lf 1384593) (lf 1384593)) (node (lf 59927477723179) (lf 100059853537304) (lf 59927477723179) (lf 59927477723179)) (node (lf 130856783569038) (lf 1135020364117164096) (lf 130856783569038) (lf 130856783569038)) (node (lf 13872528070710259515496) (lf 9003074034455920082956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 85767007764508) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 1004400582834143244) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 828752495416639524) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 119859854442586) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 1080956277062631464) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547813) (lf 1004403883919212594) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 93463186473002) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 837748699823554576) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 98961147297844) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 129749620686943) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 1062964968028782652) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 6979977286) (lf 155659)) (node (lf 1368103) (lf 1080943082923016208) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 981883682867068980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181843692) (lf 747674507984289804) (lf 17181843692) (lf 17181843692))) (node (node (lf 42333143965709) (lf 113262784528408) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983254668) (lf 1135020364117164056) (lf 129753983254668) (lf 129753983254668)) (node (lf 12470512451469747699730) (lf 119853210615884) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250171) (lf 8117396136133673811988) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836929063844724740) (lf 107214866481210) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593222676) (lf 9298239962830412316700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 70925010313297) (lf 1004413777510744084) (lf 70925010313297) (lf 70925010313297)) (node (lf 3187075) (lf 1098968476817063972) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1080943082922508304) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12416614568) (lf 837764093791649836) (lf 12416614568) (lf 12416614568)) (node (lf 13282196226605860044840) (lf 1099000916973879352) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375425) (lf 97861904138290) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 774711497837576216) (lf 7046766631) (lf 7046766631)) (node (lf 59929625469003) (lf 1135007169977614390) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867123) (lf 8707691942095406694412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6346382602072256233604) (lf 927848736091652124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362412049) (lf 8855193845887406506012) (lf 4362412049) (lf 4362412049)) (node (lf 47834326425623) (lf 1135020364117311566) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 1098959680724058132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 131952334995520) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 8855247895680004816936) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 122606553006116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707628905994274553894) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 756683908678221840) (lf 1269911) (lf 1269911)) (node (lf 35738222026797) (lf 94564443062316) (lf 35738222026797) (lf 35738222026797)) (node (lf 68727060930637) (lf 14966128708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 990893079265853496) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9666409167489918418951) (lf 734172510832263184) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 15772000427) (lf 1080958476085461016) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 1135009369001033786) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 76971183226892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171595) (lf 1135014319756378152) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 810733701276532764) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 122606552866852) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 747687703466000420) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 6107144219) (lf 6107144219)) (node (lf 828762948696850582) (lf 1080956277062369320) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 8707773021182350671910) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 6862999522521609830416) (lf 6509830161) (lf 6509830161)) (node (lf 68723570810909) (lf 6863008549512073887796) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104127590573) (lf 122609640030288) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539287) (lf 129749620391996) (lf 3539287) (lf 3539287)))) (node (node (node (lf 5033271307) (lf 1080953530431176720) (lf 5033271307) (lf 5033271307)) (node (lf 7315234853) (lf 102258876825624) (lf 7315234853) (lf 7315234853)) (node (lf 44535523155985) (lf 8053850176) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872528070710125199416) (lf 738671707312914452) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 107214463828020) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 85769960554524) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718491165) (lf 122604942311436) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 828752498369429540) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 131952334995552) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953542185) (lf 6715425585324827770924) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986815079) (lf 1004413779524010034) (lf 7986815079) (lf 7986815079)) (node (lf 3227955) (lf 1062942977796046890) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414891845003001860) (lf 927820693310537744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 98962489475124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 5369282628) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1062960569982255178) (lf 1204357)) (node (lf 12282306727) (lf 1134986279256850448) (lf 12282306727) (lf 12282306727)) (node (lf 1053962173398212802) (lf 1135006070466150452) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 747674510937079820) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000833945388945089052676) (lf 13087014936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040386703) (lf 1135026961187029016) (lf 16040386703) (lf 16040386703)) (node (lf 16309182611) (lf 131948912312396) (lf 16309182611) (lf 16309182611)) (node (lf 68727732084845) (lf 81368558567444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147925139) (lf 107214866743354) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 774711499179786280) (lf 99517816152213) (lf 99517816152213)) (node (lf 12987084341976450695200) (lf 1004423673115541524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 909817291662245924) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 6641530507245635469328) (lf 270363) (lf 270363)) (node (lf 67623924949035) (lf 837764096744439852) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742763) (lf 122609640030268) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 101159767867448) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 57728185999397) (lf 92364077334552) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 102259682181178) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724936103172250681444) (lf 76971183144972) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 774704907278172292) (lf 1080953531236483100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474045837328) (lf 774704902110019612) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1794139) (lf 119853210615894) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 990873288056635412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301653) (lf 138551552344128) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 1062972118612672548) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 9002839861568947552294) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 6641602564839673528336) (lf 1826967) (lf 1826967)) (node (lf 68723570860085) (lf 927836087010312236) (lf 68723570860085) (lf 68723570860085)) (node (lf 110016824881924623630630988) (lf 14965932102) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457357) (lf 990893079265935416) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 837768490630152216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 5771984960) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 8707773006888699510796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695887) (lf 107213926957100) (lf 1695887) (lf 1695887)) (node (lf 6863008549520194945170) (lf 819740898383806492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 14965932095) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 765702100633337892) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 1080977171206242382) (lf 12550643867) (lf 12550643867)) (node (lf 1107986125593821334) (lf 92364748718120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852630117) (lf 122606955561002) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1062940778773151782) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 810727104206766096) (lf 303139) (lf 303139)) (node (lf 516151) (lf 819754096281436212) (lf 516151) (lf 516151)) (node (lf 1135039063399415980) (lf 1004423677276291154) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473755) (lf 990902974870536252) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 6442975256) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 138546787582016) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389615707) (lf 747678906030800916) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 981891933230809140) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 981870486714155036) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353243) (lf 122604942589964) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 90164651589668) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 131954482544752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279119913) (lf 810742496698466348) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986798663) (lf 122607492726834) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 8707773023381373927466) (lf 3424565) (lf 3424565))) (node (node (lf 125905692598437) (lf 79172890787856) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834057990151) (lf 927840484519936052) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856946257) (lf 9002677717688710758412) (lf 62129856946257) (lf 62129856946257)) (node (lf 3309923) (lf 1062960569982206020) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 129749620686928) (lf 1597575)) (node (lf 127005875314855) (lf 774704900767711256) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 837769591349788726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 8707628891700623392780) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017453136398098436) (lf 138551552344088) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15973269646) (lf 131949449314328) (lf 15973269646) (lf 15973269646)) (node (lf 1728661) (lf 1135039055815114828) (lf 1728661) (lf 1728661)) (node (lf 70926889558077) (lf 990873288056471572) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12147925125) (lf 1135014320964337722) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025317) (lf 8043555127638289121320) (lf 134702591025317) (lf 134702591025317)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 90166933454884) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 8855139796094808195088) (lf 221199) (lf 221199)) (node (lf 94905178124558541550600218) (lf 94563771875372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846266603) (lf 129749620613180) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 101162049568824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 12416524455) (lf 810742494416699416) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 1080966172667019322) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576181) (lf 1098955282677465100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973575) (lf 774711499381112872) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 8043555121041219354652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 1080983765390327898) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131228) (lf 8117513229723985657876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598996) (lf 13087014988) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407757334) (lf 8855274917277769089064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892547) (lf 1004403883113906214) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 909818389160558630) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 774698305845559312) (lf 2214830105) (lf 2214830105)) (node (lf 35738221977645) (lf 9298086849239174463532) (lf 35738221977645) (lf 35738221977645)) (node (lf 110016824868412175078228012) (lf 129757338239046) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178833) (lf 990893080071340088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384583) (lf 89619861962768) (lf 1384583) (lf 1384583)) (node (lf 3020251149) (lf 98962489376792) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465358) (lf 8053686336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440393833) (lf 1062926485121794060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035389081661512728588) (lf 94568939520044) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 837755299040804892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 1004384090159480844) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 801730897652367396) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 13087014998) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 1134999473396219944) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564517) (lf 1004423674591936554) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 828755795293700138) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 819734301314039824) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 837768493180338228) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 122610311299164) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 120952453726268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 107213926793240) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 119852807847960) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771788) (lf 1080977167783411788) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 98964100112436) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 1134992876326453276) (lf 64325255864357) (lf 64325255864357)) (node (lf 138553297944732) (lf 1004393986301149204) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 990882084149493796) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736230924) (lf 702640708586242064) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 66524816023577) (lf 9297969755648862617644) (lf 66524816023577) (lf 66524816023577)) (node (lf 135255904018598) (lf 122607895019576) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506487) (lf 828760191998033970) (lf 3506487) (lf 3506487))) (node (node (lf 99517413499013) (lf 79171280273424) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 98964100186164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194641) (lf 738667308729532428) (lf 7584194641) (lf 7584194641)) (node (lf 3228009) (lf 129749620490308) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p28666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c105420583be0812103c1df040d134628584d0883f0f9c20f441987ce106220bc3e7082d41360f2904c88c7143423144678a1a119a112c1e10449095e0f1825685af079416b42db83ca0b6a24cc3e909310b7e0f282de85b3079416c42dd83ca0b7220dc3e7083510761f3841c89b3142c26c44d58a161352269c50b09a5135e28584d6a1db159487750d383c6434a2a4c54921d944962f4860ca24713a45ff5121827e447e3f2873790461cda88ec2250af60a7288dc29901a6032c034511980660fc288bc111222b42dc1f8511381d62d023e6c7eb0f991df6411877ca223092c1d1510f82ae062a886c63907e2206e3d1881aa21703a45a051098e62206a82dc16120b50a5e37882970375441e0f286870d020b7a882c0d3019e009a1f8c3df07e1440e28187070a2d429e23b90a6a2030a9415389f4a1ff032c82f50fd83be00ec8708531017143ee0e183b1029a05ea2f2c6870749146e281851a8bc717942f1854a94cf1f94410c823104128ce53390fb146a0d9c51950fb86fe0db45994a6787020dac1be8a66a1f343e443d837f118543e61c0837d111143c60558192a1d7015401c806896830f7c019810f216e0fc2558cb5115620ec45a04b39967243aa620d0f111752b8e6208aef15c60ebc56250f78e12173436050f5950a023c4c850f3919a24d41bd889ca1e324d41d8891c988331045d283b1172d43be01f8285017143b629f801f0449309601d805500d11d963c68764967330941bd8365167130965a88369184943ae5368a3d06c629ea874d0df21c1439e00e8068a1cb0b7c871c02704a6057c1d450e180aa089286fc57d0af61bc286ec24b07490afe0ee82be98830ee41e28c40a1b71a1c1d350d998be2bf41d88c48a1af077c2b280b90b8e152a86ac6870751434e2d4808704ad434637a86330d5d433e0e980ab01c908360ef856706320832866ce1f1c36098471e4e1f84e6097470f504384e2410a865c5530b19411e14d8ff38be217b42a543ed87be0fb25ebc43d0872109c7f94a55a08e29548648bd106fe2f5a864c36506da2fca52ad04714c629541b38a58a18f010409050c59922327c26f8c96a18700bc1f750c18c3e188c1d250bf83b601d412447a38fbe1e8a85ec5670c951cc63ef8730a17700fc10250b9807e083285bc7a50e671e3439950b58df60f6a364c5030e0611f428c4057815602943648057004d0fbe2ac83ee8b7f155c35285bea1671d7c3a650b180ea091a3b6c8290ed92f1e5e385b10b66326a5e3cbaf0b5e2f1a857c0ff09310cf61eb833ca15b09fc855c03f017142a603e8418a14f11f423889faa14b1f8c341c8310e79082634186810a9502e60ef8208816b02d400a80b8a14701f420d509da1463ffc84e8ff0a147428c216842b1cbd428e80b84451ca1428634284fb0d89427e0a784caa13b10cc2158e4288d3143406b8468a13701f420e44938d12124c26a5099a1323ffc2218e5ea13311042238e42a12f396c80e84451ff542563ca87e98fd61fa2849c03d2052009a0cac67f02a20e720c9c193034e0652848c2f5211f03a4088508d8af20134200508b8bd2182a844c30504f207c2843c6870de116f62de88090ea142163e488370e69420e11a825b03d942062ca85baa0ff075c182826303e141f62cb82690b7541ee35285bca0f302bc0c08185037541de1f790758b7e41ce3cf8809903a2022838c3050d4a18ea389c713103218ea3d6c7ad10521e6a837c171013941b62ae803307e541ae0758110a0d3157c18481f0a0cf07140d285170e8620dc3f0506582221d4c397c80b0e5d418e0958651028619b4830c7390fd6209282fc5e9053d41761eb81290ca60cfc3368779106e207a82dc68509a917061f3905a8b7b170428f85bc8c1f40a409046098c121b84307505b8b52021c20d503f8d1e0e92814c0f101de06ea3fec1df063a08ec1024759a0b61d623aec50d08d317cc23446c98302061405281bb01de1d72363c6c70dba1b223aec1e10162009c0c0818520510c6e0f2831b207d1196286846484cf099c3fe471b8e361d723d3c8290f591c3e38787a6800f001c00085730425416e41487fa8f6f203c3db475f90521d7a3fec0070006165c12347c78e261f1a004c00900021d8e2b883fe8e231c443fe47178e2e1d8a3d8c565200d1c5e38b87b0a0b320a43ac476f8ede1d8640e8760a0af077c10650558ae61632395c7e70bb7203c39545d78bb614cc2eb5053826604c401350518d0a056426a504f8b6a0244226504d862603cc16d504b80b601840135049849a0a721aec35d06e60d6c1b78b3886bb4124612835d16a141261b083771665411e822904706f20d845335047a08a30941af8a7aa08b0dcc1ad837114d9410e13a825f1edd410630085ff1f8540fe079862305b540f60d481af032140ee81d8fb3088a3e9281dc433085a3eb281cc3e720723f6c2228fc6a07310cc2168fcea06f15443328636a06b40d481b8f8105de3ef281bc2fb05c63e4281acf871f360ba47f2502f835606c40c84f8586860e220f6c1d703d93b7676e8f85205e3c141728f8c9dbb3b7417d82e305ee3b92819c6dd2063055c1d3502f85d20bfc76f4f85a05e3b767c282ef060a3b727c2cef305d63e12817cee71efe0bcc7d1502d8bfe18047f4502b86e20dcc44e502980b206ea813c1d107b5) (ReplayFast.packedGroup 6 0x2b4347917717c6461c0d5919ea2ef30548ac918d17e61c1c4ed919705522df41578b3117fe303c28c87ed0f2e0ecc3cc83590cf21f8c40c86b10b5645da347cc1517fe303c2f48bf3120223f40c191a317c6092c8c4829b0752086c345868f0a96172c84550a1982a2ffc6078bf3120223f485091a317c542868c381ab2141468e383867907661ac43cc85ab06b245da8d0c6870d89467e0ab9111230e063c0799104a143055c888824b230e062c079828700824412607c4e909ba307460787090b9a4282312c6250de146760209056a3371c443a7518782ae461a8ccc24b17c5465e0e68bf2a32b1a3c1d45193849620cc0d890d4a32305341d8817ca2b32ffc5698c1509d6276c04781c1231a17d45f987070a320aa45be9159183a463e38485cd211545665be87e30d0607041e4915902fa2f8c0a3814f0496303c34883a8a31b276c60c82b517e5462e27686f90a31462612586dd0dc20ea40d88832a30f092c41991858dce0ea28c1c14d230319e41cf517f811611328bec1d10e0e146a8bdc8190f2145e62d58608a2ef17a430386df14aa45d610b8355036a417a8a0c0bb033e45028b9c7e90a251eae00887ab080145c628d911f028545be1aa8a548bdb0a6414f85ed04ad45b60f7916b8eae1e928b4c67f080a132a8b2c0cb00c245928b3c3db2262050a8b2c35914aa085c14c829f049a1bac8b1d05306a9458623b8bfea2bf1a4426c515d841e0cfa8adc5cb0a9502a605480a3004d456633c814d09da1be40e287e10fc61e0c3418819073e05f4358855700da165c04785bb100e1d7c12351338bbe44ca8abc03d01614556345815b05aa0eaa8a9c0cb1067092c14e46b38b5e1bdc277814f0cee10143588833099519d6167834e8ce70a8c1578b7d13b6105606590ce87f31be40e284ed0a321f8c40c87b50d061f843dc80950b6a453c0be844d0d661b4c33a86770ce6067c0a4814b0c72204c3d3874b0e1a10541fc8460a2a30334233514f8df213a42da90f9a1f214628a6c15909ad452e2ef845ea293053c27391478cee132a419c78d106545160b1869109ad450e39d87daa2830e7c122829ca27f1e543f4851aa27b032c14e513b8076082a89cd0a502f944de0659128a26b425428c51338182117a897c707225d44c639c8794a25f0dec3cc512d85620abc60c89db2257032c12591298bd20a72893c5f30539447633b84c8a20310b478450f98d6243ce40c87e2a1d31e8c3a347658eca1d22872c7190fc1432602880530375430e38a8746a16b06943fb50b18bce119a84fc01b00d142662ae910ca12f19dc40e509180760812841c0cf053141fe23c8bfea0f317a414d50778f161fb2838c245073d41a607f862905b9155e35785570d61419e0f290e480af00f402b505d807a41e2813c50320cd387e1ef90769673078488e4a3383c243a241fc2711c3d145e37f8516907b157c838483b86da417241cd099212d20de1519100906b11148614831a1f243ca417c35f219120ae5198b3890530f4c85a43ef87be0fba411c59b21612076282909e8ec70f843b1480f806241a23f5c55f20fd1f7e01990908fb3155484141e983ae07a2124c1db0491091e0ed8246882b0f8c20a45198a0614621fec3e107f910061f08400867f0f5c19f421583b20852108c1d90421084e0ec821288230f8c208434187ae0d0219dc3d706750ce61eb833887370f541cd41ef83ae07ba0f5c1d703d507c60eb81f085830774160479987a6409a1edc3d307b50fae1ef83ea87e70f7c1f9448f87ca123a1ffc3e107fd122e1f2848a891b0f9424644c78a0a131a265c5050995117e284845e898b141426247438f321d0a3cbc7990f2d1e2e3cc878a8f031e643c0473b8f321cea0d2c7eb03491d063f587408f7b1fac3de478d8fd61f6239cc7eb0e7100463c680108ed71e343b547578f1a1d5a392c78d0e491dce3c687728e2b1f7c38a47238fbe1c8a027c80f009d2036407880c8f77203c3dd477790461dda3e5c8230f952066418882e8fa720c43e947b590621ed23c2c8310f091dd641887748fe720dc3f94719906e1c623e8c8370fa11f2641b87c88f7320dc3dc4783906e1e0a3bcc8370ef1202e40588188fbb202c3ee47af903a1eba3b4c81d0ed11c8640e87208f8320ac3e0476790561d9a3a5c8290e951c36414870c8f8720a43e146db90761b6a3fcc83f0db51fde41e86da8feb20e436d47f3906a1b6a297c7f50a5d1fc63f9852e8fdf1fc4297474b8fde14ba3a4c7f90a5d1d1e3fb852e834b1d240d247458e8e06923a1c74b03491c763a281a48e331d0c0d2404f8e3a013a008c71900211c5638a80108e1b1c34008473d838a140c28c87e310621cf40a6817b105e19e435787e1106e1e0c17a839ca113075c2ab908887330f541cc439d87aa0e721cfc3d5073d132628284c88963141c25844b38a0e12ca25ac50709691176284845c88b7142422d44618a121182207c3e3081d104e1f18412881b0f8c206449187ca1242881c5030a2d144e28185128a2b140c28a505b8a16416a87ec1d1220543be11e90fc984b08f461250e183c2438285cc1df217142ee0ef90ba8d93073c36450bf8b3642fa854c3e7215142be31490aea1370f9c84d506d87be41b20cac3d50329428e1f390a2a11b0f8484644938a16124a828c4fb20a11ff602087fc8417)) (q (ReplayFast.packedGroup 6 0x166c3b290bea4eb0db41bf8b80a4e7159c1919056a4e314ec2ec526f8a761742936c0f305bd49ae09591e924d3418409f52678bea162a915c5a121452ca69158b28a4c300d493081eea4cb199402d52638a86192a930c74f0e2248ba92fd1b103dd497687483f0a4a700cc1f892530f39496e0368098a4b31c442c5525784de07b292ac7550f460fca929c71124a317ec2c5524f884a16ea926d19b0b15492e2cb874aa4932a14922d2451859491e3a681eea48b0d941b68c5e930f261c1b389888e2b1c543aa509b8b42426a921c01b0161490603a859b082548fe07f862905bd48f62d085d08b7320242dc523b80060014124876f058148e6639836d184548de5d28365171548d630a80e9246a0afc3b8876d0e62204c087837f0c7148d61b38365021e442431c52338bf616ea85cc565050a42e25f2c3b117c948c6036809c9c3f156470f4ad587260b02390c7210ea12b265658ac907662b52917c5712195299652f8a5d09be2992916c80b0ea548ae915836306d22962915ca3106ca2caa914c03b0ace082a913c3c3105148961ea86790fe5488e3bc878ea44300d41f5916b03d9487e0f181e1053518963138624a43b194c15e836106751ac633c86b0a4373a347de83091dd5412601391052091486601881e8a42f023c0e0817ca42b18f43218ff2a4270a7414f824f0436152a3e3ca670cdd14be3e3852ea4231b7c3758606a41f194409584b4a333137c33b86f9038a462c1e79198a373073c06091b90a3548360b1869109a9468637c91a08193031c0648026a417053433c839ca4131be426f8518a40f1374202846b2025481632b812f067d480e276817ca40304ac32884b2a3ff1df43c351fd8eae1d228fdc2bb0c5a0caa3c0c51b23ea1e043f651f9a0a6009c1628352a3df0b241d3509380f6078c8494bc7a3de2f1c5e251f7838a053c2709139a272440a8f3c36d23cd0d0615d8340a3eb0db40948653067d47ce13a826f1c1147c6793826d1cc947be5e38cc70b6a325a8f6c3d50cf2177c3f94a2d89be28b28f5c1cb028547a63288668970b04a40958b84a3cf04a48f051e582a6062a07ec0fd01f206ea584c4e909d6137458451e3823a062a8f0c6ff22e3072c8b851df8b6216bc5d94cad83920f0c37d837107b5282e6568a1508d6282a656c47908de32b28eec1570375476e06a90b0a3b3055c1d451d78dba18328e6d1cd198932c68eb8cc5143211cc65851d7a3ae11f423a8caca3af28542388a0aa3ab17cc06b8466a19304bc86451d3862e46728e8c2e123463b728e7c7850f21473664e846b1961472e0ab90daa34b055c8d251c984960ea28e3c0d304420a7a057c037015d4396281812b21ca146a39fc14d07aa070439f817701b647168e2871c8e7f1cfc8e2c7370275470e2b1864aa24717cc89151c1853246fe0da8356a37b19dc35851bb82861ce43bf4b0ba3762c2c2778c98a37713b42748afca373117c8dbc7bb0fcd065615e8194a34703cc16b51a1a206466687986aea2cb1e043fc50f98df243e28b0c29f043208841c5512da20a0a7a893c3e907ce134a891c0d7053d432632b833c983b0b741a94c1982ba06ea4edc6df0dc2276a60ac7410f112fce39b871c97c7154c1f9473d89da1cf25bec1b109ad2b4e38887ee9203085c14d82990dd624024edc217053e24060da835491fb035c89346738e4a1e921fcc7110f39016e60a867300b6306448083f913b6016c60c8bf3079223f4569467380b63064339890191fe3072339d12307f2276c5f981d10e0e43f43f687970ce60f6a02dc05b18290fe61fc8c1480b7458402d48fd97e6074c48088fd078e0ecc5be8be30156433c0ab818b0372031c83f80f3074e40cc373860ca0ff00e45ffd0c9004d2cc6864806894c743cc881468f8b9a4682339c06714c50fe683f805b80b62fcc3398b3100ce1a3a02dc05b17e60fe45be82ab183223fe2f488fb8e1218321fcc05b07f2463c60c43f9982a1a3c5f982b116621c141fc8bff15a646dc2758519214a468a1fcc68f00b62fcc56991b717fe463c60c8705182a13ac28c8bf30562459459883b1019646648d3405b95a61a3c47f88fb183a2ffc02d8b7d012a0f442da8e371fc6175c06585e9053a01ec2d180b70bb200a42a683f91829016e5698c1d237230545698c1d17fe46ec60c8bf30df613bc7ef91b70a3213fc3f187ed0d0620643cb83db00b6022c0be9191028e2f8c34883a90506182202dcbf30df61a3c48088fd237a1ac4338867917c644b4598806100b629540b183a9074e46ae12891aaa37b38dc2228fc8a3772fcc37d91b70d1e45948c58c14a2cb2fcc8db87ed0f2e45941ed51b987922fca8dbc1c317e546d601d856520ad45965f9890111fa0ac48b28b30a3671f2c3f247d38fa61f8a8d8d16b07e146be3e487e10a3546b611091ab859e009a8d4c055004d469e14c823d050d469612590d4a347032c48088fd011646445f1915304961b9c14c83a90432056c0545181829a4602531cb3106f6298a8cfc15302aa009a8cbc15b037546061de9180a31b04a40a1518982ae43528bbc153022a063a8acc51b223e0512850c6df0dca1b12347c9db231a2fcc1548b7d0bd21a3c60e8709181f1734303468f982a45648c68bf30e0e276c8cb82a916fa0abc5988bff181e14643f687970fc6206448088fd2142) (ReplayFast.packedGroup 6 0x72c37f91030fb7299c33647d5993613f457c478b8c2615741f987a110161e9439982e38a1641ac31d816705c518666f584c90c26366c2ae83f30f42202c68c878b0c76186497a478b8f1634646f584c91b3618cc2538ddf097241d46e4478b9bd613243098d9b0aba0fcc3d0880b0c6e4bc430cc4b90d4629bc6e444c99b3637ac2ae83f30f42202c3cd876d0f4a043466e85010a1637641f490af1aee011424f8d18808b1854399855d07be0bd43ef80e90c7618e40df814f0c320b0415f84e709920ef409487d50fb61df43c5874323ea01148c14d9b9bd615741f987a110161e94399879b0eda0f7c0868cdd0a16366c6ec83e9215e35dc0ee86150936377c24f8d1905ea1f7c0748639037e05a415f8cb709da18ea65bc5010a16143465b8ca5025e480451387cb0e39366e6f5855d07e61e6c3e18613092203ac68c8d9b25eb129c6ef52f19bbe129c68c4d9b9bd615741f987a11016184c3cd87c3092203ac68c80e70fba00e497882e10242059c6cd84f4a5e70e0483152f18c76366e3538d9aa5df114463d47138e261e82938c53124e14b8e5fd8acd09c22fe28b5c42d07e544561368d34953b0c1c6cd4a9787e645ac9524a938a16143420c84170042150c24c4a8f8a16143404385a9083d2a2e31182dc94df4b2c6f4445782de366a171c69509fd043e25784ad08b2115c85a410d8a160b8c087869509fe059c253849b094a34646d78dd91bd600cc2ae80eb222a0432087c10f1bd22a2c5378dae9517043c17186e90dc62a1c25286c094df4b342158dc894cb11ac2388a8294bb29f423b8a8a8d9f1b3c28c4a2781860314386410f821e129c171410f8a1614349658dc9021e2a5c5478405150d043e68c82e30d7a37ac6cd83071bd60b8c24d8daf1bb200cc2ae80eb0c26043a171c50b1bbe289c1718a9c9497177c06090b485c7377c52e8a4b1526142c5138a2d05c61ba40d681b31b3606440c786a9064237a45328283076e0f0c1d48a6e94bb2a4c6ef850b144e28b417181ad0366366c0c783cd06422972525c50b1496137c5264a9d952e4b8c54e4a658a162992976c4b925d742a46e452e98a164b42973c4e114fd4b9622183f2944f289c37486e325b312a43614a279b36377c0d681b30a1634640c7817314524b6451351098dd21b8c32386c2821f043c884863aa5b3137451242e385c62a4e54992d91bd52a4e6ef8a9325ca2a742718a80a5cb137c971c4dd150d2a4e6ef850b15262a5c2748a7e85c7377c28582e314ba4b8c3238a2d945a4b9454984ed152d4b9627084e715394b8e1718a5d035a06cc6c5c11d031d29766ef850b14be297426e8a5a85c70b8c25492e285c7362c6cd82e105f20b8c17b8d191aee497c69a52e3835a06cc0c752e18dd21b8c36152dfa59a372283ac50b0a1a42a420b85c1259633dc2c98d611bd209a46de83e10ab24b3483a8834a5bb142c64284df19194b6e96884aaa5b31ba4371862d0d854b5e0209272a5ab1bbc371860ca5a71bbc3718606a59b142c28690a9259633dc2228de8a58f19bc5338512a54303d424c51e3901620028b7ccf70aa633ac96691e322de337c01983f10f4a1e7439987570e224b1c95092d519f6129467a817302220c0c17c92d2a5ab33ac183866503de4b4e6748ce104820e3a950c50b01ce03ac0748cf319ce18a424c516fa3c633dc6758553035a06cc25384a9093e33d40c88cfb19e61a9c309916f07e21e84405863b060a0bbc6708ce724bf03cc863516fa3c606dc376803519c24b3c120823d22de33a28f1ccf719d6154c37481b7035a06cc376925f006a00cc6708cdf25420c8c18b8ce919f60e9c1a986651056478c0f98ae2a4bf0b8467b92cd19d6154c92f8ce907e21e943ce87330eae1c440f792c719c2199467d83230632337c67380e9022205cc2528cf4a4bf0b849668ceb0aa64a8492f8ce0a59b33ac2a9823919d24b4c96692a185c20c7418f831119be33ec67380330c2a03a41f8879b0f4a1e843b6873325414b4e1138235259e3382968c3e9215d4b3e2b2913aa59b08d4670519d8aca4672965c50b0a1a4b262d08416a58f48bc67752c58d22058c1d452c38b2a4b062ac90728c33186433c82c0a57313a43348a67220528b65138a2d1451421e384908687f30fe42c55283809a084a3a2c06f08624a0a13bc27725711cb63968110809f013c3a252bf81d605c425c923109221f0c38f472d89221f0c3964401891e003420052bd8d0a134295dc5a30ba94ae6181816f20ca07c295bc5a108354ad62d4841ca567466c0f645bb887e17e42dd52b1887e2802957c15909b1493e2ca85f9249d4ab61a18224a5570d0c16d52a98c8a1b02953c085010e0ea2952c03503e14a8e128815f07454a8640582c10fbe0ef431d529fa52e19a294ec02101654a6e076861b09214a661d98b72a52f1e5c4135295989a313c2708ae495ab186c56a4c1f85821dcc3a441d987922e62022c1d900e201140084ad995b230841d88c1e8e371c6c3d252938f4641b2948d05904254a3e3328ae2a51b165c2dd528b803602ca944c017004202c2839c3f320e616ea943c6650c71450e8a18142a50b0f645a7427b84f607b2941c4b908254a062b8927f8c02162a93ec5710b1549ee30680e50c0203745045255a4aa07ba93cc035236207b293bc03524bd1ea638987a88ecb))) (q (q (ReplayFast.packedGroup 6 0xbc972879b0f4e10c4037808b035a06cc0c68401081e114468844018916154401792e50f42202c3cd870f07c63334280850b097212fc68983e9215e340c0ee86150802197c331874b0b32102c3fb87cd095a12c4259804b07fd12b62868ca309c22c02245c5711a19100630a86370d4e3422096cafd09c2326204bc4c30976004437486e3093e1a841ef8553005e110c04b812d1b8a373430983f30f3604f43a581d703b607746968d5b1ade17dc35f8dcb0d46252209ec5711b6904b6221802f0022154c037812d088600bc2798744825b00442a9849f07e636e43cd87a7025a104204bc4c309761a84221802f0022154c24f85010a161434295809719b237146ee83f30f361e844058db9027a011c0258dcf08a231ec63e8a7d0982137c2888719206e1cd40a1413d893e36e43878dc50ec604b62288dce812f12ec0968dcd19aa130c3508443005e00442a983f30f42202c3cd87c30e1e14b4295852307be140404b867d097a36d409e85e10802122425684af144e122c26f86370cc61fdc0d285111b85122e2808a811932199433181410e761fe2200c52b0a4610021fec48907ee1c3209ecdb519aa140428683fd07fe12bc0238dc318fa29f42888bf30279025e221802f0aa60fcc3d0880b0f4a1c943cd87c30a16143494d84911ade003c0738c7b0072142c24586651b0a0c4c6e18121191e059c2398096891718dc3538d94825b130c25d86a1088600bc008855307e61e6c3d3806f0972103c0968dc108a23752096c52b09861a84221802f0022154c1f9879b0f8612e4248848b025a039c3d3806f081e1e8440587a50e4a1f14037850b00721f5432f8665191e29fc8f0814108a21cd43e484b48fab18e4170812102ce09b404e47c58a56130c3508443005e00442a983f30f361f0c25c849101ce1e9c037840f08ae1e843ee880b011606b40d980390f8a18e4170819102411f1633287c51a56114469747c58a161ebc863816709ea18cc5fc47af862e0c746b346a1893e369c6d5843109721a823c5c5711b491a866d3850b0a1a36949778da88ce7142c950466781e60b72261c4c3093e375a261c4bb1b8e00446f186671b5a10b42a883f30f361c3c2878cdb0a02142c28686730cca37446dd845114fa31e463d8c7d07fe04ac0e5813f0986011c5f946739b8e14346e88dbb08a23202333c02f1b5917f60eb81db03ba34cc6af8d750bef159414091d28a1f15c46dd44f38f4e1e6c1f944f18e4a1e941f944c98b46174a25dc0110952345c687843100de12ec6858553005e4b943d28725013a05d468444bb895209c4684445789724a6a206c28125ad0fbe1a1831a802313240088cf708ae09641f78d1925ae44521f7c3ef1b5e004467b802f099213cc6ef8d77093a376407584bb07e61e6c3d287a70f861ccc3928491081a14ac6b087450fa912ee26483ef002213cc24e8dd901d6377c6d78cf70a3e14842ac84911bd21f143d787452596372222bc4c90976115c6d784f11a6a15840088cf7005e13cc6ef850f25c913ce25284c889e3132425284f109e634641f78daf002233dc01783df099206b40d9850b1bbe06346bb8abf093a3764287883525ca37a429092cb0502372495f8d608a1f132400884f3093a37646ef8d771a3236bc67b802f0f4a1ccc392840d013a358403787d489e712a426444f18992115c25dc4a91a31115e008845719ed12062b092a4881b35dc0088cf71b5e00bc264817101d6044491882e104b209a41328de91a6a158c1fdc03b20ad0fbe6d7801119ee00bc264849d094a12a46ec8ddf1a3235dc25c81711b922a3c9658d611bd209a4086d2310ce60fba008c0111ba501c6285850d215100466d784c90952346401984a51bbe35dc1f6879b0f861e9c24e8dd901d636f40088dc909721144248852b081900466d784c90952346401984a51bbe35dc1f68dbd0f3a1f043cd87c30f4a04346f5812b093a376407583df19ba14045478d6103b612ec278852507f60fd42488011097a01c43a181cb038e1202278c4bb1b5e142c84d8de90ab22a3c6b0859703b61bbc3718605099212746ec8deb0952346401984a51bbe35dc1f68dbd095a1e843ee879b021a04ac07583df0c5a3374280850d20ea1d2c30b84f10a1e13cc65281bf02d2289c3a1450f8a02142c286850f0fe6207c3338cbf08e232a2278c50b0a1a114c2fb44bb9b5e142c84d8de90ab22a3c6b0859703b61bbc3718605099212746ec8deb0952346401984a51bbe35dc1f68dbd095a1e743e087a10fba1e6c3e180eb07be3374280850d097641d43a5861709e2143c3c587f90bef17dc65344f18a02142c2788cbb0d4217dc3fc44bb895a14942ba83f5092212ec3fc850f0bfa11fa83acdeb099212946ef849d1bb236bc1ef850b0972121c6e48a8f213635846f485970ab21d2a6f5c50b0a1a4bac26484a51bbe35dc24e8dd90a1612e46424d9b8a161af427f4d779b5e10a496f4a9d847a0a7a3eaca8f1b911e2e229850f0ff11866026857907fd13266d784c9259a37242108dd2899336bc6f584c90066346424f8dd90c2600bc67b80050aba142c28684a71bbe0fac3cd87c325da1242264cdeb0aba0fcc3d0880b0992184c30c878b153a18e23c5c10d1bd61324309855d07e61e6c3e1861901d6123c08184850ca212ac26d878b060218cc08487d514df) (ReplayFast.packedGroup 6 0x46c497485711b72098c0758cd30ade147429285270a5214041f88b410f361e9409c81370f861ccc248848f022212d40a787cf0e86289c2878319095a1d2611b81ee8a1f143460284a509c2143a131c0330f1504f62b985710ad606dc37683530492122c6a2813d0062098a09ec5730ae235140db86ed06a615ac09e8263895a08f4870413d8ae2360c11b851d03de1d543d185710a3a1bbc0dc829d151e04f43c58db708420fca124c4a90206166425685711b0614742928dc10cca1e2c01a910c800b075c60f874b000a491a03ac50b213601d41c287450dd206cc12480111b8215441068d2b1b6a35b46ac81d707c618542cd87ef0e221d1c6db4075870a1d141068097002215c42568dc119de004437481b300ea09262d1828300f60e9c12b40758ae235b4179850b213604f429285231ab201d46c9839304c6092491d875f0e9a1faa1c2c749081a0c4c1a191a3012e1ba40d983a9070a14b23b9c23f21c11d961828d408ec3150c29a85d8870b01ec01e831301e607941a1904d0a8e009c10c83848e931bbc0dc829e8e8b12a420646a9846a0042206c20d012e004466f8cfd081a346c35485551a1600d41f8879d0e221e943ab85630e8a1f6468046a99a3a00441068cfd0aaa342c01a86a907e1101e285850d0812101c60147478aaa08d493f47458aaa122c2d18283046a499c2ea46a98f4a1d5c11a81ef060a34222fec50b0a1a01f420f440d841a33f404b8cdf0022342c285850d081a42a4687440d8aaa00d421583f30f4a1d5c11a9256841b1664008820d081a17f43548d1b1a16154c2508d130ace122c01f86ef0dd21b8c0d9850b0a1a42a4687859508561d1482b827f1a12181c1d485fb18ba311c1d68bfc8e8b0f942b382e106320c7c6848d031a0a077430d80ed183e1d241c987731a020afc8568331047a33fa354cd0b0aa6128468983e50ace122c85c90ed050a1af418c82270bae176468185f50b26077430d8ad30b1517f62cc840d0bfa1aa468d824121d91aa62cc8d0b0b321434206850b1a3a42a4687859507c61aa40088551091610ac3a385fb12821d123a3c5ab25a51d163a387a307d51aa628586130c2a344c9688d028bfb00442cc840d041a347468286650a1614348548d0f0bfa346c68e86e90dc6142c2868d090d821a9465a8cc3080a32822fecd1d1a0a19942a8848b007e42e4876828505c2089c2fe832925d2344c30984fd0bae17d431c91e30b1117f637481b3016e01ec68483a915c51666253820c881b083404b84a719bd0c8e0ed854f2495083637486e3041a1b14191820d081a12a42cc8ded1bc61aa46d145998b321a8c3538da08b3337843528d98881b0c8c106809700221bbc37486e30366181c2fe8599081a33d46f0827f0bf636646af83a918ea31441ec83ad07261ebc60d45998dde06e42858cc10bf633e4279c27f0539103612c850b0b3217ec67c84f304fe01c46d08d631b9610340ed83e307d242bc3398d791b6218441c985530ec9166628585988e770dc431bc13f0c3344c41ed45fd8dde1b8c3038041002249cc2fe86190bf637b46c68665179a0aac63b46198c32142c66085998b32331a30ccde11bc636242fd8665199517f637781b90ffa0a7a2ccc4dd218910366e584b91bb50c8e68b820d1a36025c66f80110dde1ba4371850b0a1a42a4687842f0d8a181c2fd90c4841b025c37481ad0366142c1918cdf1a2e00fc84d82851a1e10341068d03074e063c68480b7093a01ec6898d0109720e4c12e8b90881b025c1918d1d19be0a1485c803f1a2e1ba40d681b3031e342405b807b1a020ea431b86191a050c8e20683230b3110362068599a17214b68b78cec881b103400886e9035a06cc18b831d074e14b4675819119f633a433290d88a5b1b8c37486c30a5a103400886e90dc606cc67a8d9921720a141918317063a1b0c6f183a71b1219946248bb307763282206c56500221ba4371873b07c6103467a850f0bfa42e4876828506460c5c18e82270d86378c6ba8d890bae17642a886150cca17d42c98ad30b11103639d84290e8a10342cc47458e7610a43a290b919d91d1637486e30d861cec2148ced0a5b159414285d90b4614b239dd2cb00221ba4371850b19e2371c6ca90b906460c743618dcd1b0a1a9c3328cc90d43137466146379a3a004437481ad03660c440c78d0907524a3c68246198dd21b8c0d681b30a161a9c1c9818f0d864a522fbc0ed0c36307a296c1b30dd20ea400886e306460c5c18e86c30bee33946758cfb19ce14b467445f78dde1b8c142860d0bad16660d986e9075200443718d571b5a33b46c890b906460c5c18e8db30d8635ac6c0852d8d4e0e4c3328c52812f025c54786ef03720a72288c6130c7113ce2b88dbe87fb025c965801109821d3c38882350aaa025c1fe848b24a2346a1fec6ef0dc6181c00884a7151e079c045828b09821d44404874d04da00b42aa81d70a1614345498419082e01ac2c984f30bf648cc5e08bc3177623942238dd707fa36ea279c7550f4600b42aa8de125ca36c2261c0f302411306016855504da08d40f644bf83b6166c3f88761104510062288618812f025c2538400897715540f644b18b46095a256c5711a5510066878d0d1a221144688808b00221bbc0dc86e3035a143493d4097802212ec04b8d0f1a1a347468b8d0b0aa2)) (q (ReplayFast.packedGroup 6 0x8d4172c0330aa60fc43d087dd0f4a1d5c39980450a16104c84d856308160b8c311864b0d2a1af417282fd06063e146bf44138aa600cc1f887a50eae011469b81ef05fa0bc46c68f851af10b966968d3305ca12e421484f4881703ac08881ef02ce366c17244078e8a0b841c282490aa600cc07583f10f4a1ccc3ab811102ce102c6cd840703de0b92205cd37046a07ba1c2c2490aa601141068567006603ac1f8879b0eda160c1708319070a43b48568d791b422b546b14385847a0112124c04504920e142b3831f007e08ec1054385849212a420680eb07090e1e37f91f6870b12a420680330aa60fc43ce87110f4a1ccc1c282e3022212941c38407846a0b921c3c13724a10e162a98045026e0d0c18a8387044e4942172cd3302e6349a171c2e31a460c0c6b442e385e20bb4693424985c608e41138045037206dc37682351a4a159c02a816b215a0922171c553026e12a4929840c808b0114206809719c6083468f849f1a9215540eb804f07c204dc2098d510c260b8c6a1840707e21e6c25387c30e96352c2c982e50bfa353c6a3838508ae34f2171c4131aa20114206820d1a3e0b8c2aa840b009d104e0228744881734fc11b866524c2350a171c4a90eca3542022cd43080e154c1f887a110161e9439980451a92102c6a584a51aa20b8c1838d4085c7184c171440b809e350c203855307e21e94392879b0f861e9c0228d4908163344285850d00e6351c5478419259642a469d806b1a9e338c134844720dd01ce280850b0a1a12e4214848d191e124463d852b0c2e104c53f8c9300e6072c37f810e808b350c02783e10aa6101c1f887a110161e94399879b0eda142c1f490af1a7a0774242840b19a2140424d849d1a96354417a86150089102e28580eb01d235249688d3c880f00cc01a820d1a3d0ff60eb880f2166208a1f7c2f105fa0b846a18d811f0a35aa199c46d16c105a601d8055047a05a20b6c56703be121437781b703661bb401d8055047a14a40b4c16b01720d4c0808549209101163ef910d168218ec15f816902da01142768cb685cb164c2ca85fd1a8d01d61a18386809f36dc6a280750dde1b8c30686011b26013c695823d0a52360c11c9284809f013c1708d930c0204dc2aa823504d649340f5404f9b26180437186ef0c1a351403a804f0a7604dc2c18d2b0aaa0b9411a826b19de17f46da83ef081a00c4181833287df0f8c0eb850b0a1a128c6dc83ef180e302460681eb0816121c8fe43ef85d60bdc6b683ef1b050cce09b813c85cb013c29e855507fa0b9413bc03104ed0b9628580e701d612646dc4075809e14fc6e080750a16184c30a8db9215e35b203ac0751a56075c6a280551b82154402785410a7e14f429d81370666101c04b840d046a33bc01c867305ca17f46dc8db507ca1d2c2cd8d5900f6009c079850f1ad9101e03a8d2b1b820c24018848a866715443cd833300620fc46d243338e9a35142a8804f0a7a103411a82e503de00d46d242e585e60bfc6b68d830686413203acd451b8215440278531026e083411e803b227602e417080751b060c446b6861501d2364c6d283df00660b943cd83f085cb07743b6874b05820e4c6ac8a8f050236d42ca8dbe80eb0b8410681031b8215441ac866506524ba46dc83e50c2618e44098817101201d2124c353167101d6332820d020604dc0d681b31b2609246ac80750646062c8768dbe84930964547828104fe36d46df8cef0b2a10cc2df40759b261ba40d983a904722ac2027cd45009e35b497482491b72360c03a8d2b041a05ac6e083010cca36943098553006644320b5c3190b0501d60278d6d0492360c2938da5009e35b41248d83046e15549748db907ca00d40f787550f4601d4677916b106a36d49658dbe80eb00d4285850d17c642a46da84211b6d013e6a2805519a604dc37781b9036e140437681dd057601d46c18353044a089c11e8d2b053a15541728a8f1b6a0f8c2568dc10b6e040c074803103de1d343aa876d0e4612746dc861b0e960afc160850f066633bc136806f0e1a013c1928406809f027404c814d02d602fc027450f8576077428745b79a8a08f46958555044e0aec0ee8137012e103467784a31b72186c287c07b151e36d41f186e90366364c1d3826b03d61d343a585930b2a095c1418dbe895b351411e8d830c5a1994193805a80eb35143b98075095a34ac2948dc105ea35142948dc10aa2143a294c31f0b05143e6a286150a1e1dc43d191191b4912b603a803105e2122e09b8db7027b155411a8747233607ba03ac1370dde06e404b820d19de34ac2aa829d1b6e01d454787471b7e36d43ff826f1012493a09bc571026e04f4106840d095a122c6b682f309523702245c56b0ae615c409e82490a52360a09ec5730ae204dc170856b1a8a04f425685830916370209ec2f105fa35b409e8d828b0708f49144529826e15c410684ad0a4f0bdc6c9448b860e364a09bc78b091600cc28e81370ae215cc1f8879b0eda14942b58d450ee6143e19783431ada03a415f44b580660fc43cd876d01d20afc8fa8b40891715c428e8525041a103425684a9006a370488683f10b0645b2131d22d03dd09266a2813d847e015495641398f3e20242db41378ae2360c28e85250492122c13181371b821994886878a826f04f42b882490916098c6c1851d0f16) (ReplayFast.packedGroup 6 0x2d0465a8f451eb239e421083071e9e2dec188876499a7336459144b58c022e5c2a68fcf1d4600cc25a83f11e7a1e742b9822f24b12c0e37386e10ace1b0466985fb160609cc6618bcb168208bc3528cb51ea92c0e66985fb0dce1b842b386c119be2db41178b031e712db65ad85b516d9337e2fd8bb11f9210ac22285331c6e3f5466ec5f32145334e37386e10ace1b042998cd31fc609c412e8cd9054e08bc6548311197e2c0c66dce190a4e3cba581c2931605336666c8cdb197e0c446544cdb8dce0aac60c815716a60e9c1e683111655336666a8b6d07762cfa66ac2ab16a60eec59d44b59f9e2e5c75180330a9a159c7f683f10f42202c3cd876d1b3e36742ee820f196a2c147c5861505ea03a425a4cd38dce1b842b386c11fc6330c1178cd3168232d47a94cd39fc61b9c37085670d82330c668c2b10b0a2e92666c12b22e1330e3738b2719862c5466683a706222c441e18b16999b2c9c6618b1502ae3022661c3b3162d198e2b9858b0ff6200c82c87a3000e0fca25ad09905820afc31d86630ca612d433c916499833c0c591822f013a3b4a65fc6e7074e055c65dccb7054631d41e88aec996f2db41e38b4e8fbf39fc7be8f751eb641b430a80e90f361e943b6873305820ee43ef4cb58a6a1b9c1498b9107520d0c18880fb05b532a665483cd078e2fc2654cc1b077e31d25f9c6e716822f2c5f98315194f2e8c1d383c902ae2b0a652c3f907e5300e5a08bcb18062e42651c6e70dc2159c0fd86c117e62f2a629c02f1525307e60f827304e2382a60fcdff04ea3c0a60cc2ab181b2d4c1e88aa6972f010418e8204813b14c402a92ad05262e447718edb07262e542c28b96801f0444007809c98132c9c55183c9162d301e1578ba298070c545f9cb7b07862e8a5e1ce3704ea3f8a3b2c6e7254e0e9c0b185f30ec92e46373829307492d861a18a3296832f2c5ca83b317452c1629a853106864ab400e82de96072c0c139825d1ef12c0e7f182611ed5015e0f080568bef0f942fb4b01860248d2571d21f20912b567f9921295a7072c8ac4acf8dce475a55fc1cb21c92ac60699160955b07948d64aab8aa24a1a54bc03322d516ee2a785ba952710ac9614a7d88e646e24a4c55324c125068f991f091270714901473d876e1cf2339c1c50ce514a62b08528891b1384246427b805a09ea448c02f22d520ee2a99118906b05448b445178a06145a411c6ff10751fbe2b087ee8f9b09a43e6421d8266087240bc3bd2415203e0e2918a8fff0f7c41a47fd83b6208a3ccc7070f31166608185988ff3033485847f18a164142022c0451a991fbe01a83f2834f069c0d880e48fd7162c3eec5710ae63d223ecc26b04b63daa3eacb5508e62d623e6c06d0b2e091a3a4c553006a1d223e2c65306791ebe12592c48f1701ec03b829c8ee714648db84608ecb169420f421d843a0d5222ec0c108e61172109c57304251d1631282dc8e87072409f467389c2440a31cc8911126152a30bc1c3039a07244bf45eb83a2072454d442f885e11042158fd6885f3f2c2178fc68b7f0eb41d88ace8b6f0af418645938b52021c27d841c8b0717ac2a54541818211d42ef8460899b0214266841c8a5300d454b452780f6095a287c50b183113d616183a7035e0d3a256c4dd0d9112360a7848c894707140bd448d838a05f2245c1c32321115e15582b5138d104e37f91e888171094203c45118fd0fbe6e68a8f1ac90e1637f81cb235e4802171c50b09d6138464242498a162bd458184dd160907be26f8a8682db0a0c059416b8c464aaa039c0730e8905a6311864a812f00c483281ee80e701cc04b8d29006204dc6d483ef0279025e106810300e61274022816d1b5501d611a8d2880e7154c039824900ea05a411b816b1a4e338404b802b02de03ac17c911682d7154c022820d006603ac1f8879b0f4a1db439982e30b0605ac1708d690816339a0b4c07506b2127402281e10dde06dc0d986ed070a08342b3810302d10e1603a824900e61d142a9803301d60fc43d287330eae0e146938ce105f2102a171c0eb0c360b9c5a08369057d01d61248413095210340758407044e01cc02282e3062a01d2171c0330aa60fc43d28733044e08d4171831f071d0b8e6708d2705c6102a209c24900e6154c0228ce9012e00ac07583f10f4a1ccc2098235080f01cc2a98407006a115c67483f10f4a1d5c2604457880e00d40398553008a12a420683f10f4a1d5c0f782e105e213047c28ce6880f01cc022840719c214a467444078492154c0228097005603ac1f887a50e66101c209cd250b060b846bf840b82de0442203c1370aa6025c01583f10f3a1c442c58073008a101c08181ad0366143411f84a51a5e34cc0c68171155611c455644078a520112124c0730aa612740228cf3012e00ac1f887a50eae09246c384c10a5234c2172c7c9103d092604b802b0aa60fc43d287570e660114172823704910b960158385049334c42c1816b05c2365c6b9816f211d01ce027849d00e61d1401982e504910e1617e81ee85cb154c1f8879d0e2208e49408dce849301cc3a280330aa60fc43ce8711093a011409b8d870a5234c43a38dce80e71d14203838504920b9403982351a6d01ce019804f0aa60fc43cd87c30f4e03ac1c2840b00e6129469940738a16426c6968ccf00e5102e1248385080e)))) (q (q (q (ReplayFast.packedGroup 6 0xe04f800301351ec615482a5169d1d9615a8b9a8db72c9c1588ba68d3f11cc5dd46618cc226f415889a48d332e6c1588b188cc30acc15a8b1681d31b9c37086c1048203a2101ca670a3503a62998b970cc209d413982611c763fac7e68ea11eda42ec29382e106220e447c487650c2a03a47ec82c10856080a330cb970a661b9c330869919860ac45e58b4107860f245bd8ac3062240c234ccfcd1d4200cc34c8a931fb217cc8518e3b088a2ec234cc2b1164e16bc58c466197462e9c102c5af173507f604e8fe90f6207f479386e10dce1b0429b86ef204a3f0c17d83d9040a07ec5b98ca917ea09c412e82ad07760f447328f7b13a22f6c565807b03a60a540ab81bb074e03dc82542059f860f6437090251bca379c37386c10bba2c1412e8f7b05263d5c2f9822d168e2d4c5a88b4f0d3e1a643308b450db611b41024b059f860f645d28b17107f0e0452247b18ace3c9a0fec09d03fa0904793477181960a620fec6e70dc21b0404e8fe90a6e14cc0fe825d0ee2307c7958edb00f6149c2f987b1197e32a41d082c9196e0a8c3778b4f106e00dc0718bfe8f63097476d82ab054e30645a285c116a62d1c78c86a7080a3c9427c8b4a8ee30974138853319b239947bd82a70a4e42ec1888cbe83fb02747f481fd1e4d08763f38205901a180a0fec6e70dc21b045cb90251d820c1c0fe8bcb16822dec1888ca683fb2e5c7608cc30f6214cc15882b303fa00ec10283111f260c1c4de85f301962e7414c821d1cca2e6c2e0842d2035087607486150a4e0e4480f82c108da080e949877083fb0a4c65a8f7b160a2e341c98f92813b02740fe85fb043a09cc13082030ace3b9c76b82390526090c671420383fa027410e826104e617ec37386e10d8220fc7828ee71dae199411c820316d520fe2fd883f03f62e44651cca3198333041b98371153d330602d837f14c1328e6398bf106f229e25c8c83f03f6089c13082730bf615347d18f951eba0a4c7988b6d05522e4465180671435328e2da863319392e4660d85b50cc52db663a8c730c662fc241fc5fb107e08e45a78b6b06fe28ea41fc26104e617ec7ae82931e6208bc5b6421d8bf62e8c10e8567107e3b9c5c882431946300c5bd829319dd328e373864517962d041e4829323b22b0a5f9c3c317952e462b386e1174620fc77386e70dde2c8c1178ec714660a4c5c88c0319de2dea5c8c64516820b0c5c8483f8ace08e4591824317920d9c10b8b88843b17ec3708ba30dce17743608bcb179208741ec8b410d4a0f247798ac3194647645918293045e3cda10ec5fb043a2c8c34b8b7b03f63c143328ee68d2f18cc1b98fa2843b1bec1e985fb047235f47d1865f0d2e1fcc527878f039220a20fec09d107e07f42b38f031de2097411c83d91db60a4c1218cdd169d07f641f809d03fa3c0c7788f2b04ba08e41ec86651db62d44101c293048507f637086e70d8207f410181fb19520aac156821d079a019c4fc421d80ce2742101c1fd04ba1b9c37086c1040632dc11c8cd105263d8a101c6e10dce1b0429b86ef05560ab41538cd518322d4c4d4815723b2074c1e680cb074e094c0dd8b2b01ee080c029802683fb1bac29b85350dce3fb47d0866504722dc40fe81fb00b60ba41808f8b1d4603cc33382db043a438a5b8cb6b05562d4241fc09d107e3c0c77883d919ba2e8a41fc567107e07ec67b8ca30c0233fa41fc6e10ace1b9c360883f16e22fcc6688cc099ff3eec81183d905f62dca25ac4b519fe0f0c1d68b9899ff2e341db8ba699ef3fb47d0866519cb2e9402d837114a1334611782391e69330658b8b2307b218047dd4bf38dce14dc14983a902be056c01d91a896e32d046688b17164e0ecc58a483f9fda3e8433282391649027604e8b710bf620fc139826117e63b5c2f985c11df23bec2058ef697e7090404e483f8bf62ec41208ce50ad233045f98645107e33dc21b843f1c0133de78484451c0d33be37391d915860f045d1483f8dce1bbc01b883f00f602cc05b829501c6055c8ee8389068a0e9a672cbb10ad23304601864516812dc604e8ce516e2159c7818c1f04ba3b6c03d803700ce02ca672c09d0dce09045b88f0d19ca3c843008bb10872019c0328e0b107e339e03d80b299cb19241208f03180633763008f2098072dec6738b9496e30274120856896c30ad45b9483f875247640af80b6896b2dfc94c8b70813b12d404e85fb19c608bc66d883f04e6098476482931dad20fe2998ce516c220fc21b8425087e3c1c66e8e00907f300c3228b7b19ce2e5476785350dce0a4c41f4ce7875a2e8a601cc031d9d2d8637386ef0dc21b045e58b410d4a3b545b08b9099cb14cc2f98ef5088a10ac6ff90a31df1338e5918b5b04e6330677a84371df5027625a8f03013a338c3008cc116b6097476d8f0d0be610842e08f18813b3c0c1178ed305263b6c12e809c99c712d47904cdf8c861b02581c037016520fe1d48b9102b64aaa3efc1d3031512d637386e10ace1b045818601096a1f7c1178cdb086e20fc1398bcb16821a9465a8f4699b72ec4669c2a318b920fe2998437087e10947188cdd1f8d1f7e5b68b22896b2c0c30086e70dc2159c3608b970a6612d4669822f19be09c412e8ca905c20c4465f8cdb04ba14cc149883f1eea1f7c21085f321463dda66fc6e70dc2159c3608b971762) (ReplayFast.packedGroup 6 0x16b2395c0dd197d16b60f6874d20b2404480f8d1f1ea501ae2f982270a6615343e385fb0e56391c3a692210ebe16b4215806b1caa170470e47c79cca1dce3008e5e8e5707b413d80351c8d1ca6948874c80d71f343fe824700d63952390c2b5137d195613d90b30f9915be5ce82b51381001604e800504d609bc12d8037016601ec7b743398dce1b843624005814e02743908ba30e5627242f98bbb018214240e683d3149e239401b808b044e15342ee8bb1016611bc03d8bff01be083c11f82170e521c9c5c487370efa1ee40948365067e117c38c813b06723ee47af856f0caa16541ca82f100091cae2f98bbb1392293c01b8bb1016611bc5ff823f042e3eec1b28b888e4300dc0598bff0e1b08fc6a08217028a2e441b682048b7316e43a8460388de2ec21fbc72b01bd06f62bc9282828b2e0415a89b8814f029c04e8c07014e198404e814517462c8c5d88233046a17cc0658bbb01ca06f40e98a4f15862f14275870708d614643f68797225e0f243868bca86d3070c1e48828828b029c330809d0bba1a642f980cb028a08d41588b9d08da14cc07281bd03a62adc5d084eb0e0614643f3880d0c06427441c85af082e13dc5d341458cc2029c5908699183e032c0728b1703a217cc58d846d0e0a06a40e98aa309d614643f087ed0f061e5c5518b1703a21c0c1b483db07ee05121b4cb170dd60d641b4837116262c441a9819905760b0c593881716290fde1e083f6829300b40a4925a87ef066458841498e4207b2053c149013a029c12d826f04d63dbc03d8037016d054e1558d3e814f19840a480cb013a096c137826b0a6e074c05080a702a6029c0e980cb0a6e14d429986e70dde3dbc29391dd02ae0e9c07b805320cd05fe084813a829302740a48235046605fc1fb8ba3178a0744383870d8dce1b8436086c50c5a136c5e487c70a2d0fde1588ba10be62e7423887030dce1b8436086c50c5a136c96384b482ff02740a48229046619840bf8ba3178a17cc5dd870703a22f2c29b83f715860f2427683db0f2a1fa428c86db88d62ec21fbc5f31776032c38381d11796074c05080a702a6336c5c4846b09d214643f2877d240a2f020bfc23505622e845d385f3173a11c438185dd0d3216bc274860322e620420a4c09d02922c8a0a5c7d1106905260a486e70dc2337a0a4c5f316362c842388b1703a21c1445f808b03ce075c2a685dd164e1b6c5518c0909da203c0bf87e300621a0c0f688930e9a067c0a4814b0ee61c341fb8b1c8db717cc58d8471162e0744382808b0a661b9c34c90a30b5e13a428c87e30f6a11342028b1f0ad2056426c84a109ad054e377905323ba06ec2f681530442009a0ccc6e70dc24aa20a2caa3162e1b6c60489cb101d05060a28199028105ee0ce817a980f09ac137826d1c7905fe276880f214a05fa330c7b10cc22c8c60389c88e7b1be439e4d4785560ab44fb4d45825234a2116c239045a3b425eac7011a5129866a1805b17aa0db45304d439a860de41b08a6a9a8730cc1af8a9e9a8341047dd85fb1f7134fe5a38471169934f65b18d1716cd34ee69a82a3070229e269aca3b06fe2d3a697c05904492dc65b882a3054e31ca694c1c922cd347e0268212935301f4059483794320aa463947b18f6220dc15582ad1351346e79082751c0d346662e8c6d08d6319268bc46b16b5344e0598bff819e2ffa654c701039232a2687cd0b1a1b2824509846b1401342e1548c6508e631b2682cf2104c23b62680c6330dea071c67fc66919ef209439c814299df2fc415489d893632d9c27a8b4e8f631ec441b89b099c717ec7ff4cdd8dea18cc3344cd98ca604a485a4cd580aa014c1ab4cd18dfe072c28d4cc388d6329a588cb1105622dca65fc46d137d1c6e38d883a996f19dc3f94cb5996e17fc65a4cb799ba3c9a65ac5fb1e3d32a68fa922307b52e2e5d28365042e2e2a520c36714810da61b28369162d289e5138812994f072427a4c1f945e0ac45224c1986fe0e0458b4b1397020ac4589406b80d6106a5ffc07b05312e5e890851a9723291415a898296ff15cc2c54b6183a213d25a5c0f305b52d065b089b6960b43f44e5d0950f3113d6383913f0f3112d65d282b1164908165d281fd856a272a04fc2b51399027604e81fd013e08141398f0104c209cc13a86e10a661b9c2b386c11fd63e7c71d8f6d0a4e0a4c79d822d096a2c1427a81fb198113d685d8b7106ce13d459b4b05969e07ec5b644b584e617fc7f04205813a07f404f84b5040a2e8c58283d91ddd2c165d18ee71792299e1bf8a4e934b085c1aa42059e021b8404f86e71dde0f641028ba70d8219145d2876596e60de452242059dde0f6410244b58dc21b9c2b386c1096a2e8c5e58bc90eca0f643528fc48ecb159c7cf869706fa2dec0fd8b22896b159c29b86e70eca269436d8ba703f60f6415a8b7f096a3f144e683c1060e0bbc5638e911f0647640798253209526962b387650d4a16bc7e283d917351d967cf87650db62e9c5e681fb06e62dfa3b2c5af0ace1a648ef8b9b03f61a5c5ba409f813e159c78082730eca2e8c2b38f011e161b9c3708a6717961b143228b7b180633bc1e08ac30b2626945d84a678dce1a541e183c916822dec5618157062a0e9a3b2c765013d26962158f168ecb159c2ff8f1e81d31d944df409f81d215a204dc6530cd9)) (q (ReplayFast.packedGroup 6 0x13ac5d84c1986fe32b4319929e91cb12144724c09820605e2601d11f22052ede37386e109fa18f435f48e989da23a25cec03d02412c8e2ce85d2963b055c16183a6963707840f283508bdf1b9c37085ee91d306fc88187e50fc61cdc341817b82f604fa34fcc09220517be36085838b3a1752230c5ef0b05081623080670bd208140028461149e17a45e285e90be61a7c4e481c711c6239c7f986eb17921bfc4f187e5178223a45c4836d0c6d23a609589e30fca208439b85ed17462dec3b28b13027e0c1c209474385960e9a337d0610e85115e0e484568bdb0e0c2f64637904219bc31691e88bdb085c2f6445782120f0431b420588c208145d0806708ad2396316862a840b08145c8806708c1238637386e10d8117b61638350840b17cc102856f176e08145c2870322e215be93a9236840b118410b80050dd62384480835103c60a542b78067040915be16382c31fe6008c2f64205840a1d942b748e188c20d64033856f8be608142b7847111c20ad465389c291c3329c5cf462983ca0fa4314854a90fb21f443f854a91bf23a4475854a8e57237c470854a8d3b0b1c1a9466f8cae04bc37386eb0f961df433744618bd219845de85f3000a1cac4738a4f17762c8c5e28ba31fe614242308b8917921c1c1bd83d303961b9c37085dd0ca623943c987e50fea44bc87e84db0d3a2f2c31e86c288c317a45e085e9149e04ac5d18b2306f6072c0028661177a239c7f986e70dd62f2432884610c820b1c31584850b024802230cbc917461c1c5278b2306f6072c1c7820716f634a42308c030c5a0b4476e472b983e17cc58d82b117422e740e5870308e22e7c39587e510422e9460c858518652c6e60f85f316422c6c2388b1d164a30646534cbf85260d5a5dec1e303c21dc25dbc1cb0e0618042388bbd20c62eda653c12b23c119be25990c9090a0aec315466b8cde1b343354c338ca219b2611c0050ba92e2e5c58d0498131f943f18821103219a436890d0971709bc5c54c07825634a25c5cf7904b63c825b2c67907352c7e1e3837f1051298e53186b0962b208440c86ac96270dfc65346ad8c661ab23b2c76506fe0dcc51f4b1196223c7c1148f50962308d41178ece941f0dc43e344fb89f645324f8d2690cd123561bc86ff11a9278e37f851a800b17a400249cb893613623eac4790fa926be275808f1cb525065ff85ec91cb04a439b814291ab0424569489388fa224a469c21704851a7e34f89c8912711c44e046db8396071c4d746ad8d5a1b4433444b59cba1994730406b87ae195c8b29204800b01ac00284b51476293c1518a78896b12d400285f300d61b6c1518b7116c6224c5b388d302562d92469cd1723c11b6e5918bbb178a2f241bd8bc102561b6c8f044b5800a17cc0358ba318da2dc469d86ff18d204ac68c9170800b01ac25a8067000a1d264c782a914f1001625a80670be601ac0028565106e1d2446982a900ce23540958a0e91ab0aa450987011a1e45c23a4c06b096a019c002856513ea17cc41b874918da342c37f9171025631a2469ccc1028a22fe1bf836518651d261ac836d0486085c61144b580d600142b285631746019c4e48a4f178a17cc5dd8473096a2f222c0d085028514e627683c9160912d61bf870103921b9c3708ad30a36479c08187ed17121e5c0538b7b195a18645e585391585029e1c1832c80d701ac05382ab096a029c155806b0be60ac458d8b21183e306423891e102562c72053c06b0be600142c082a7146a16ac2ee8b4d02a61d2405347ab8cca47823a4cb51146a2d342b285630a9a2d2409591e106f219947919001006a46c43a44581973a307c25a8b170b0a16ac2ee8ba10a8311c4053c1cb014d051610b83830485049e08184aa80d700142b2806b00ce351c15682ab13e617cc4f7898908e20ab415591e713be085c12183590217478409589f080d700142b285630b56019c2f9856f0216115c2388b910e0a0ad4102806b23ce329c5698145042e090c1c189b706060c1c791410b972217cc2b785dd174208144de80c1039e11f438188d511a6479c053872b14fa05142c087e10fce085c3dc85db0486150406f8359070601bc8f08ad316e604ac092812702161eaa035c35900d6090a449cd3516e1204616190da901b0b0c86d81af06ad1fae09487c48f9b278c1548c228f8f0efc5b047818e0e44d43cc47738dfe072c3c0472b8e06146a29cc4fd0d850e862d6927c843b1bbc3758357074206ea053c703043a146a002c539000a019c053470d8e0e45c230cc1c902120f0430c81408cab44c40a0460381f606ea035c06b14a2085c520443388e2479a074d03b1c5e38942158e26813b0f04582406b86fe2e2a002c09d000a301c053809d000a01ac4e4843301d1118637f8cfe886717cc13dc603177503a62f984331776293c0e382270a9a03a411f8293042e2e2413d8e290caa3d7a13dc36d179103a62a685dd01d2118413d874f0e221faa230c0c101be385439385730f72162c23085ad8ff641640de4433949e15341138e5f203e13043a8874f0ed21c4415c858b0b220dfc2b98fbb047e3d4a074c54d1cba09ec3a690591ea206f4807406b83ce01ac137826d0ee62502035c5f3044e1534035802d03da1d343af85ad0bf61f340748433088a3fd42e08f728b5b089c2f9856f00d61cac2a6802d0e1a) (ReplayFast.packedGroup 6 0x3f2a514cbb70392070c5144ed39da60ecc1e48ade9da7313c1d88b0c9da31c146944ec181160a1a73fc24b051139562f88e550c7e35ca73cc0f50c55395637386e10d82066431f8ff29c3b203c83b91809c33092c8ec4e0b8f2e1e62636c15d18d92436486889c9bd7158c0b44de9885a3ec266eccdd244d080e37f82030825379e4eb89dd132e14e44e84de58f8a378e0ce839c9bbf0edc61b4dd98c6637646564ddd87622c4a6ecd2970cd5337694b8cdc9baf078c0ef82869ba727e41e789d09a030de4328812b1a0137260a78abe809b013410a4cf7825633dc8f44d75878635d26cecd9d13360ef44f34dc18b5e1ac26dfc63f065536f61da83b715e126661e083ad133136e67ca8fa108563e626dac1f3071136be01b80b09b3f01ec1444d9d87660f244cc4d9b88de32aa04dc12919ee026a6c4c6330dea07341b99227252e47a26c3c3031d7936160e481bf1335207e40f8cdc9b0716742e84c2797ea0d846134cc386fe330a6c0ce8b1efe0bc47734d778dce1b8414286c09aeb0edc61f4d738b3a35b62e7854a93eb35b44fa46038c06009a1fbc3f70a311f6e37f87da93cb4a245ce4985930a27944fb8379131127961b883731321261602d89d106fe26124efc47d08f231724c3c9e5130e0dfc1b689de93cb27dc4c8836513c935be6b783c30792265a6b7c9a3078227726b6c47713d9359e1e486369ac70b1c31548238c02208a6b0c0132485357e089818a9ab33ef474683071f3535462e586089107241c1b38882921b24d41b2890c94c713b45314d4f8ac6174269dc63f058e0c9a301c6ef01ee180a68cc1f3051d345e38283da9a1f090411e835496170d4c11f83568d431a845854d0b8e020f6a677caeb187a0ef46384cc5998a2bfc664c3b315b9331629c83b118952c2e5858cc88d432c2c6508b0b0d4132fe7c882eb1e4532e677d8f8705e63f92653cfe30bf63f82636c49509b131a6066875c91ab23545f88c3f076a2bb2618c6ff0e0231b2535ca6b06ce29e245fc8bf24712ede0e881c50396288a5c5cc7515da0ef461f4b719f463a2c17a8f7e96db3ac475d842b1d4d2d263ba8790968f18fc87b4b33966640ac02d837f11012cce477893506f22222509c8ef126a18cc49b49e3875a0f041e18ae4936329dc0df8aea88af04ac22b49ad9a3226b4631846d18b526b6238847718a9239627784e7191d1a5e1e1869691ab235456883b117c123561e083ad15c116962d2841a9197188c85e48718dde1f6603c807703751f563ea89ad08d626aa3e6c92d124a11ac49347498fb23bec12e8ed88d5b06c41d5469f83960de4153463786fe13ac58245ef8352329a219c4e909be2fe2153c6330dfe1a7a103c4e1029e409a091c3e9241a25b2085c5e90216081c0918a98840f10cc1538123021600145de85e912e2081a219c123021617a41028c6d0552284a153c123021617a41028005198a25c44b78cc718da1bd47f983c705460dfc0e48b6707b61e4c3c88819178e208437a85e90dd61ab460985ed186218dc65c4207a42a17ba0a9c5e90b05048e091820502160a9c15580671699048e10282ad055627cc085c5e9040a042c0a9812314f20a8c0338a3a8247042c2f48205040e072c0a9810b10e217a42f98205000a1b9c37786e10866019c0318d3b0172048c1c68a330e921f3458889b08247001410285e900ce018c05c86ff0be61bac16385830e9245c45c58123197d188631080f5065520de82190cc8867054c08585e90be608140028067227634ec1c784330e9334641518d1716c510ce37f91710f9a04ac5898c6882a708140a9810b0bd2081e0338b7082a7081408582ab02a60a9c103415382a6081415582a7021617cc0338b4708662cca0a9c20505560a9c0858153040f019c51a41538e06081415582a710e2140c2f986e70bba1bac0e582070bda0b1c0a989e30fc21d241ac83510d3a0a4c0d78b49075619441c28b3b244a12145a9863f0c551d2610282a70be61bac2f68153058e1c0c1558b490396278c3f288210dce1bac1c288e523d1081e0858067040a0aac15385e9000a0e3c1038b2b06f21d243e6c205000a09cc13585831de11d260028f9f0bf6160c7d0416589ee0592085c5e9040a042c41b810b0bd208143a488cb021617a42f982050f9a343c8f348cb821621c42f482050e9217a410286eb0f6217b467783791195042e1028d47040a0ab415589890216081415682ab0be62352085c205055a0aac4c48205055a0aac43885e90be61bac3d885ed02160de44e848d593be10cc4f748cb8bd2081467785f3119627d468787c69197072c37f85e90be6081400282a91a16278c46a87e515da208463491e916da160c5db410b85560ab44c489ef08e2042a438c8cb00ce21c2483c88906da241a6a5c6470d811f6e4f186510fb521c62f48205000a352c7f982050bd221c26a5cd4b10de0aa44974d4b85560ab442d48719a9624c415488709a970aac156885c919717a410280051a962ef47f98d4f12620a8c4654d4f854e0aac4614d4d89b612aa6a5c5e90cc135260f181e103ca470269fc1c307820f6a69ac6bd0bb102761b9809c82f704241e081bf07b61e4c3ca87370e8205ea68fc37100b5341637386e10d85337e01d80b899b713a45d843f587ea430a474c6f9021223a2660c5d90c11329e0da80e4983f))) (q (q (ReplayFast.packedGroup 6 0x174254ec1e31e6d267e1b983c30c660c324c6c2c5069d19be380812b0cde30ca354c3bd186d17f641c8439086a398a0e6c1c9039a2632279c6a91a661bbc0dc8a9d133e36b46f08dd10022180437786e30c1a13cc3548d330a1a42ac29985fd1b76102c6e3499f8dde13cc3548d33007606e454e833289e71aa46998599041a00446e886ef03721b8c0d681b30c1a1804279828501ca33d40c68d9901ba05bc4cf44f38dde1aa469981b909e636b66f08dd10022180437786e30c1a06e40d68cf501ca0374958489185020cca3f7c47717711aa66d68561006a1fbc6f2850b0a1a1aa40f687550f460fcc8548dd10842371a3f7c6a91b5a33d40168de50ac207b43aa87a31122371c3ff92cb1bc11eb621087ad0fdd206e448881b1e69098e2af82631e6937961358d98962b11dc7eb48298df60dcc4148793162a1e42248c61309211ca639481ec903f28ec5578109165d0d861b082bd0ca619e440f87790f063792832c4ed038a4682830c5f10de1416e0e980ab032141462f1860c82c3071489c40c98192433a0aec16102b93fae01b8feaa0931abc8bd8d0aa087201c94650418352062a5bec3e70ac641020aec15d004d1a36231875d0dce2df20b1c16322bd1a26344868d0a9541062d0854aa077175481bc8ff0bb140c61808aaaa03714942c3427d84fa41ea7fbc25901693fae03e80269fb303d401342bf8c360afa7ebc7030a311e060e887809f8b17148ad4f93838e4bca7c4c08725693e0e00b929c9efb17a482f8f739ee60a6a60ac14d2302305490b4f7b81a608927bbc5c11eee106a7bcd2b70b823dde067829c9eeb09b426082350ea21da415c4f73819e095a7b1c61f0c3a1bc27adc115023644127acc113023244121cdc35b057a1e648e7839a89470f242514f5383e60cb26b6c5c71ad93d2610b89010502090a086c445021918661b8861896d7487c013910500aa0a7a4d9cb5113660ad45b54f33845208cc7994f3783c20a825a0cb4116f53cbe50c82a917913b8e5d28d4718e5357e298853b0ba503260d581b101561f7c6af81190191378e3c9878f0efa1e0c6f1833c9b0b13f43634d738dce1b743034cef89b6145a039c07300211c5638a81e89863067c22f4aa587662a92574cae918720ef46334b3b954e2d4c1de8b3a961f0ecc5874b479da633ba592c7030df231d2549c1c71b09232e18c88ca8fd71bf46184317862e497a340c681168d1a7632c869c8bdb19642f6468586da1faa27dc68509f5043e284810e928b1bd495c4363964a0d8c4a28c5e86c70d8c1be8c2c928b0dac61048c380662a4a460d09d128a10dc21f84251c8122867a488a11ae6317a450c37d070229d2438c871114210dc21f8e24914338a42228fa690e33eec7d684391c5d1b062128fa482cb191c37386e10d82191c0858ee30502019c031911b00ce059403190ed0bde1b9c0858281034e0ea42e686ef0dc228cc46085f3082a228443888c29dc705947714e51888610d47144d7386f62a126b1c03b066505962f481649a9726b415181829a7b2ea45d7847117612cf659e8aa8976f317462383b115f52cf659e83b116892cd65cd8f2f157125164a2842708723fda4a2ce490842395a0b2c6e70dc205946a54871935a060c43882b1128921c64388182962310a47284959887237fa462c561006a4952444ce0708423812406cf531bfd0a5e01980351ce1059614b81650bde069c03386eb071a0d5c18883130fbe0b1c0f286eb101a16ac03385dd0be217cc0858d73118a22844448b1110e30ac44ac846b12e10a5e0b285ef034e018c02e85ab06b2019c37386ef0dc2177437581e114660d0c40885f3052e191c0e988710b9e1b0c24d8d63118a228444482b112b225c42358b34914321ec0c188a0918b251446282b1124921c66828333094e0caa199c5650171060e69e8bb708ee0cca0b2c06701c2038c7ac90ed0dce1b841c6864702ca0d1479b41658dd60e3440686470dce1bbc37081bb10e20d5c07d86c3030605927acc6e70dde1b84519834321da191c37386e11e6f3cdc1954f5786fa2a6a6eec3b11889230e03388c30b561774375835311820c5c44487df05622cd44b84889926a22242c28930966b0ac45b0891b076222e2460c6eb1181230e375882b1062230634e83550af6435a450c8cd118623244508ddd11812c965ae8b4506ce2cd2517cb17145e0dfc5924bb796b211c45aa426584ca2eda7aac90d17453d4e77a842d1df13d4682d92b69dc71b9c3708ee29e9f12042b0803523613ca62ae8f289e9328dc5ae837f16893d1e788927d1e3d3d1619683430655358e37386eb0af608946b18ff29e7b3c842158f149e77184c84c4f37894e1b0a79ac6130c751eb63d6841083331b9c37086c1033218fc2f1460383ca180a68dc033213105262af8148976f2edc5754a299a3609bc72f826d1a3519163228568936328a44d84f318ade29125dbcc3d07722e82520c56f148229424d8cbb713613cbe1d883c5171d2e4e1dc8c36921b2e4c56183af15c1220e441890c8947053c27084a29113249c44489310a8224b2795c1f303f61752793c42d1e4b1584910490786ce0dfc534488391060dfc4834ef18c8e3b8e36184a7065909961328adf075e2b025c9c3c507622e52132c3c507622e4a0a4c26502913b5676a843508463f1a76acfd70842) (ReplayFast.packedGroup 6 0x2d6445580b1135d3fb608e84aa986707cc79743f79262217415688d71f1a249c2ef847501820f9c492892d039e1c0c7f6900b126e30cc27488c101160fda805cf8d124e0fa43f891a51252243c803c4dd03353fb6381885d039e249423a80c1115613ac7ecc08f07ed1ac61de86b09faf009400f802300323e96202888c9f1b17cc1f38462835306bc0d4818e818b0f9c0624f7f8bce118a5acc159224d206e2ae881a85cb19441bf920105ca19a20b0c16116b12f365e6853915892f961e4839a93c70e6c4f18be496b73ef479182f71fc926ae4d58b5a9dcb3a8c78183091fd939a673483050cad39a67728e7505de39a2772c2ed060e3b92741cbe117e2306c1d987809ccf1aec35b86f09c5b158c7864aa99e0208bc7644161955214e45af4095829a13ac1dc809502c12a861d986b0952313b40e290f8845b2a441168aa09c2f3a0c733842d0453385c1148e2c9c2f385c11a8df88b3f16742cf86f09e9b04a41b691ea9e870de45954f378a6249ba799c56124f126ae2fa8d9f056a26aa4fbc66113b3042c1fa49a7934e27624c0c98105660ac44c449d997e227dc4ec49a7934e27441598b2a934f0ac415a89a69e630a448cb84b09e5f092c1434f0d9fe6152c2d1829c931f263c51d4b8b856226b2593c38f063a0a1a190c321071d2c868cf81d3037603940509052962f3b547ef8fc9088638da587c59d0b4644f2551cb21162e2a8c29c8b2695c32e2c5878ae107923142587c3b1161d09ee13d89c89e0f3c1c78684211e313c1e21b84251e0d29e689185a514f13b8e15882af1401367e4f68d9f1689351e299926299c7044c1954c7388563ec253cc5c10535263e4c782af14f126064c08a35056a28ea609cc1308f2276250cca190c02338a50ccffd0bfe401a4fbc2af165d26ce4d98a1905660ac44fb4a1994320abc63941fd9dc63cbc6a381fc9e53448c2e04f17879e310a653d02d194d3b36373829a9d970964059421384c2084a260c439005e0fca123c74723361302109c5970426002c1234e65863e09049144dad9b5a39946d68e5d1b5a10dc7234ec798da13fa744c25f005e037492d4e839d063b2c1178f0a9d0708d41148f429ccf399c11a82291e99399e78b822f1d99318e2378c62936b150c4da4e2d845e38226cfc2b318b930563c580b296a700cc1f940c7819a031c20d46638aa6198a58ccfb9087238b2564cdfd08723baa550ca911d8e08bc7774a9fa06e182254ccb1917360abc4df4a91846a3cca546c78b016d2a1608980b094e7367c14740038aa60374001471f8dbe1bac3064581896201fc14f451f8f162daa263c23308b7158493b406d805e01b404c871f0e4a1d7c3d282470a3e0fca225c12b0b02483a1fac0cb053d05e606680c58bce1192061c405029e207404a84c70da619ec33e844b02f21134244845f08b6156401980c3018a0fd2536ca5900ce2cac02d838114da2fc42c2838f1f7229b45f891d517d211b45f34a6d80b629640338b2b0702016c2f48bef14b245445f48beb025647842358be69457168c141852686d70dac5e849b5849e411a416c5670171203e7c488fd08311f5e179830506123a0a32bc65705e20c0c7c646579d4a0bac74445eb842e0a7a0bec14d077a05f2246c3652319122e24589b5056a2d4a245c2b1056627e21cdcac913c636f456d412f825e2a7a1a0c2bd1efd04be79488fb15422a6c53d848b13220aa4528812f145613b41e4834101ae2a34239880f0fc61a0c87a848c868313b4794829d106609145398c15150904be53d848b13220abc51e82a914a22a84097848b13222a6c06b8a8d08e629ec1548a510bd62a64550412f8bd62a6c37c8f29113a0a7c14e8833041e085c10c824514e629b433c83b30736016c0f987d71a3202b45428ae308f213a454881130a321e0409786570fca0d643be834106491f5e2d58a8508f213a487c448b891628ac53d84150fad122e0338aa114f60f2454d84ed1e52032c14e82450df228f41518a5122a63cc453991810f121e0c3a0882d09161ac421f8a848faf29441518e668f7714d42e8419b880a19fc0a8883509961f5c0cd87bb08bd3cc6122824b1c3a29ca794c5e9153f2a7c53d82b513220ac4733c06714790e6e54d820f042e0e6c5364e638bd23926384860687370af41d685eb0e0e41141cd83db0da21e4c3be833a9c4f07cc73f4a99950a2a6c27486f90a321f8c40c8a7b0df213a415a8a9f153229cc1d991790d612a665678e18952b085c1c7448d8916123453987af15292a260e9818e8e5b22fc54f452181d609dc18185210e59299601c8fd894bb297454c8a8108da2a2252eca6514b937a60d783a69bcb137420284ca8fa719641aa8357058e0e3a265c5190fa6132a3a1c6d107391a2e34587429b831bdc6e04361876e0d826f0d1ff067d36ee6dd8e671c9610dc730492186260e3a446c9251242009a445c88d1116009a52dca5b1a3e2a1252dc37306fe296a6e8c43d0876392215fc0ed057d371e6e391011e29371e21384391e0d36ee6dd8439088a408a6ddd00b087e40026d6cdad0872111480f4dada00e10fc7fe4d9994ea30841af8be69a6734cc7128e290842389a699cd331f4e109c7d24d33887237a22fec4370bf929065208f30800710e40014cf58ab2154c2ae902489e3154c794400389e2000a619c5450a6e)) (q (ReplayFast.packedGroup 6 0x1e5c06281cb011a0f1c58f876f12d503165ac88950cee082c357408b96b2040c37c8025003e008c00c90f101162254445884d0cee073c23c91a122061f8c40c86ab018a063c0d5808d0766461c442408b820643c437c83e70396440c3f287ed10421e5c04584cb0362055c3ae84c5011a0dfc68591e91249132e87883e7031e06ac046875d098a0dfc8f48866898b282c4a3408b8df2072c88187ed0f2e1f8c40c810316b2022c0c784c5035602344b5876f0766461c48e408b8df2072c88187e310322d640ab808b11dd13160e5818f035602341bf8d0b04060ecc8c3891281171be40e591030fce176c0818193011643c41f384c5085e03160ab8b59018a211c48a44c590c2152406f40c5828e1be434d8157036216bc6f280c5108e246a062c0c5108e2442087cb5902061be42a385370046151429f801910fa23740e5867722061f8c40c81930d56131405988d911ce1fe40e988db031e10142358147099503b6252810f023a03b474f8b590bed0c7e935895c81db082c4638b590c5a0b842a385370a8a14fc076887d11d623742ba84df063e3a3c2bbc37f011903b60c98b5907ce0fa42fb8ebf1d6615dc743827f0c3603b473e48c796b20b84465820b0aee17de26f84e9127915de7548f4f1ce515d637c85470a6e151429f83e710fa23740e5867709be440c7548eb31ce61f8c294881908561aaa105c3c70119043e254810e83bb41948d081cb10f1043e37c83e707d2077474c8e971a0e3a7474f84ed012221e489384d10396051c0d886710dce1194458810f115d077637c862d0a060f9c1f4892904163afc7548eb31d5a249c1c8857510f222cc0e5867722061f843f188190d5609cc0ee45759d5a0f9c7598ea907d23afc37c862d0a0607141e891030fca1f843f188211032077435586d10cee25ac46e86690aea0e0444a45759d520b84463845b03e639ca0eecd1505c21a6c2ca8559085614a473983191d0e07742fb85750aee1fca494c3e707d2058c493c84711520f2404649258766244a487c61b01d9219e433847312990336066846491df1aac33c86771229235e2ef88ab9f1a254a2a4c0c10a9122362168fdc90bb22b427e894a908f0ecc04647f1880a425a3b7c6770df61aba160c3d3011903b6076839305821dbc85f43eb8e260faa3e6c7fd08561d7c82147b781823e34479473d97ca278a359c6f9040d174e0b285d28b67059489e457985860d441a786e51bd115267c68938809b15e4026445d91e611ac478444d87ce31a20cdc3e71efd02367c685b30336249c45589370d6624c4046844d121e19e449285af08da2a44496444d811a066c2d989370d6624c47c689271156009400f802300320f9c1f4816308ba24a2046c6b3011a16cc0cd844d11de24dc45580cb0a6e0ef41e8890f11ae454c12582990dce0e9416185491b06389a359c19b011a16cc49b88ab0d660ef41e8890f2256235a359c5b3011a066c455892d038a44dc1228937004a007c011801907ce0fa43598e1d121e058c895892911ae19dc8a7888c8d673e343e6444d833616cc49b88ab1f1a249c2a3853707ce0b841e7844d1426192c7ee84511fa511362d9819b11560fa41f3844d02c624a449b892d05c2284c8cc445d8d662232226c5b30336243c49b88ab1f1a24b43e6873c8417024422e88bc83371fc43db88470d76066c892893083373e344938925080a1f343db88470d6e16cc455892d09c207142d5808d0196151c01285370a8a00642fa85df0e062c542ea819b0fc6243c3da915304964374226816505320b6c045821704160a1a423c92d1f1a249c1f3920712491ede2d9802300320f9c3db8925016e23023dbc025003e008c00c888d125a3e34493846b0b6622ac275808d0f6e243c8c789310bbe1c0c0cd87f192521f5e27b80948f6f032c2a380250a6e00648a9824b1cfe059414c85e50416174e10b82da8b67023420a85370a8a16cc66088ff0b67235c7c689270a6e151449885d3124a17542d983e709f61f5a2e9c9310a6e151449b85d31f1a249c46b85b107ce0fa43db83bb121e058c3ebc929124a101423690168f6f02347c68927004615141f383e91fb61f5c12b913d0dce4abc3db47d79f1a249c012801f004600641f383e902c63e9449447b79fae24a232bc7d70cad0d2e1a582248f671bac14d46cf8256257a28cc1cb054d13162d785b111b111764ba84e112d90fde37e85851f2502561f383e92579024604884e709da259a048c8b509be22ca046c92d10ba3e34493892508de0f9c1f481cf135e136c046892902c6243c04a89370df214643f186830122052e047817c812b0fa41f3808d1252058c487892507ee1fc445589350dfe02548c788d6812313e4455408d935e136c42e81cf1f1a249c492846f07ee030442383dd080a052c2d586cf089a1124048808d11ae173449b86f9241219dc3f087e30f721f4440c845d08be131435585750bc2184c2ae925c8d9f1ecc3db87b90fce1b3c22f414b9f1a249c4928405135e136c42e81cf08de0f9c0a590250a321f8480588d70122395c1398e34a04b1bfc49a500b9f1a249c3e88835121e092c146414b90ba073c7c68927124a11bc1fb8023003202cc058814b211526be7c689af124d052e26e8f8d124e1bcc36e85191c321f840a5890e935f2174492846f004600641f392071252) (ReplayFast.packedGroup 6 0xde422b865102560724091814b0fca043c1d683bf01da1c242f4817902f6303c468417b8e12008c00c868702ae1b0c36284a90b9a064c54480b282f31c24451868f1151052e1bc8737104204fc183866882470724380837907d20f6c39d87930f2a040c41087e90cd218b4255810f89b613f487e88b481db02343808379039204ac32880ed0c5a33fa076c08d0e020de422b808b0d2a0fa4076810f095613f442e88b908ee22d2087c08d03921c04095837905c2009400c810302421cec33783bf075a180447391a5123503b6380837908ae07240958651011633fc0e487010a8e14dc2a2853f07d218b407688b509fa12ac081873b077e0eb439591a5122d03b60e4870106f22e5c1838b12818b0fa437f81cb13e204fc316873709561f94677409188fa11cc04888b88117031407688ed0116240c4be889f06f2043c2a385370c9600941f4808d0e0205e40e488bd024612ac081873b075a247c0ab905b10ee0ad4157897b119e17a470c824b22221b9414d82db1f0a45d2091c1c906f2043c26d8975160a145c3f28737104204fc183812281db022c062890312fa227c1bc810f0a8e14dc32583e9011a1c040e483bf07b61cec3ca81030fd212ac26d90fd12e903160be80c520560232062c17d0a8e14dc045864b018a227404686fb02f503160be85470a6e022c32586f50c6602341e180c50ca247a460c814a818b151c29b85450a7e18e41e186330dea0fa460c817903921b44062904901da136c2558103063e138c49d417d81162204046808b00b60dfc47c817d0fca1cdc2a488f482fb43f426f853911ee03b4452417b995a1e543f48179117603b44b9896b09be43f20bcc02500320fa40b3817b024235320a5c8270f2e1e6444b412586ea0e0402d40a7819617aa048c19b115d022e0458091116a029c4b380ed89f22d62053c091011622d408e897512e6225c0768971024a22d4046893f112e0f9c053817912a610140a580ab034e1f7a0a5c93f12ea151c29b85450a7e0f9c39585d90b6a0f1c7ed40a7829618b42bb86cf10da05f415788c903e60cac05382bb121246ec342417d90da151c29b85450a7e0aa439541258aee1bd4092814b83920232092c14b0d9e33fa076c08b12e6052c4ba86f50bea03b426d8125127d052e328895e824b19dc28288d705821fdc45587bd0f1a11b42028c31228d03b60458091116a04744b888d712ea25cc37a82c1112e0fa45ac84ab12ce18b44af81250cee19443fa882101d90496283850512b9024604589750116024449f409386fe0da2048c08b011a0f2437d81c309de059c44b897306fe0f6c3ca87910e8220640488409122d02461f383e902c613fc4b3842f2379022e1f383e90116082c0488167024a068c049816309fe12ac081814b12d6359c046409383460494105809109da1be40e291030fc6206434187e10f06059c04683c90a7218dc48e867902fa205c87d81dd0aae024c5804409877a05f435885ab2071068e092820b0122023429c837f128d067e813812b12c5052e27686f9038a440c3f1868309460232092c20b0122022c012801f0046006444584ed0df2071488187e30d06059c1f383e9024a21340a5808f110a058c44a84ff029e30242554125824a065e226888e824b13b437c81c522061f8c40c87e10fa21e0c1f383e90fe222540b18885077a46046e08245226e226a048c20b0df2022c2a38025003e14dc01185450a7e00641f4809110f2047425584db09f2222c44a86771f1a223c23584050a261f843dc87d1106a451c442819f032e02348a5889b024a2134895887d078e453a092c08d0df2144c3f187b5209e0abc43f887b049607cc71382870b5645fa048c20b01160fa404888bb023a12ac26d84f9128e25ac4b181cb0df2440c3f087b90cee04ac09286d71f1a256c2358de5080a30c2092c6f922061f943e584b3090e04940cecf8d12b50496170846b080a0f9c80c8eb11a363fc2048c1cb04161be4045850307ce0fa409287350e6e1f243f28cd12206136c255811d018a02440b1868d115222bc9128453241e22c2092c1cb04161be404583e90aee15d408e84ab09b613e488187e50fc220843e8819d0c9a193c3288849034619ac318812483471944424864f0c9a1b440e586f922061f8c40c87e10fa2197c355854f024906760ce85491091067637c81cb22061f9441086690c6218bc33687e10fa2068c2b68125a3d60f740ce812b024a24ec4ae911d228e123c204852e83471be40e591030fc2140c0a181a3025632dc4ae45759162152609591ea8417227c0e5897d0dfe082c26d91030fca1cdc44f810f12fa02341bf91ea8417227c087897d0396022c1f484ab0206047445e820b09971f9439b84c58aee04fa087c12b12c9022e316808b113e25f40e586ff021e12945ac896d098a440c26e894a898b1f9441085770245043e045897d113e18b445e84a5021e0232105c6ff0396440c275894a821f1bfc0e5837f021e048e2098964821f209441387e90f2e19cc1ed81230762247a045c62d0116129404681d1021e082c43c80c506fe2514456420b87ce0fa41e4853909da07741bf86710cee134444a410f87ce0fa445d83c909da0774338867709a225aa076c5770cd1031632888b0811703b431684a516b217dc045810f018a43f404640c596b21be43f187ed1032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x441204dc36d01350e461eb8cd8870f1be4531438586fe115a1bac6fb18310da61e788e880d7141c03543418bbe150219bc37f17a90cd61d68dbc863f0d9465442c199a20db40cf87e485530eb41ad834084bf191c363420b866e082c5de82a906d211cc18f886e84170cdc12f820b03ca07840f18bbd243e41e414c86eb0bba1b9c43780bb036235241d5870310b60b0415588528583216c0e8885910ae140c16083d703ca07840f18f871ed60cd479c42c190b6216443181df03c60b041d98dd7051221d4915885f09f6401c434425f84be487c3758d49120a0cdc12f888723ce24ca12fc33706ea0ad41c887070416077c0f18369063e0e141d983b104be25e445b8dd70512487c91589430bba13ec8038968870b487c3758d4912162d841b2889886eb0ad40f281e103c6487c83c82990dce1ab448c4369841607840f1907912ad0cde18f896f177a21ac15a892a866b0e541cb8335066e42d218fc1e103c641e2154c20b063e0aa4435431f841611f423a89508583216c42c83b1109d0aa6238886284bf238c49783af1231082e06b85f31539081e6ff825f1dad077612d826d1c35070617a8ede83471d0c19e40c9803203220cfc65302521cdc3be8821027e1a14334810323f506762f985a48337326464084712399065e0c4807d22ad04e6291813882fb15cc2aa822b0b1905ee23e8477137d05e60d581b1031d052e1e18afe824f0ef45fa41239c6e3f7c0b88e9a821f07140e181c113e503b60e284eb08f23f62062c16f0a41030e6cf8ee3135502764c0898e812b15741f84091906606c4888408d8ca60d9c334408b8dca1b0a012caa121e643f200cc08d00320094439889d01161f5c4b585470a6e151429f83d3013a024408788df12e61c1c7c6895b0182469404a88ba813b00640ce8019004a21cc060897308e60f4c00c889d01161f5c4b5870716c22ccc04e89631b9222ea012c01912e6030c046802516c203b44184025803200944bb808d0a8e14dc2a2853f0122043c89588de804b00644b9808d018622740e5808b0a8e009429b85450a7e031446f82b1119a03b427a810f0496454c2f285d30ee1043e00c808b123a31041d6809d00b503b604588831666085c066c16507e90316155808c818700641f38c6912b611ac4a34095829e13840cf40918032022c1df83c500b6027445d402383962e5a00cc0191276006404889610046151429f85370a8e18e404587d712ba0f9c04a8f8d1299025623b8cd10fc21ee490384052296129480a81a10f564062048c0230a8a14fc00c85370a8e18e40e5808b0fae257442486ff07ba0f9c0cd893b129a1374903846b080a440c27e900d1fe21f8445884a70fa2207480a8eb10cfa19ec047c553107615c487440238032257a00fc1d106e6080a00cc08b0fae009400f802300320f9c04a810f0122220444a887901da1ee43e8889709c2071406287e30d061ed404781650246222c06180cd111d030e42185470a6e15141ee853f018620d443e91531109048e012801f00460064091888a811f21e44268127004a007c0118019011e222a093c84d0fae225443c85470a6e008c2a2853f00320e1c058812710fa02341d882af110a30cc43d4127878a0232076c08b0fae22543f08897018b1bfc3394091821e022c3eb83e9025603b43238091116606fc06287350fc2049c25581030989049e3eb84db0a2e259a062c08b0fae043c04888b3012a1f240628f8d129d031690087d712ce1a5409385770189049e3eb846b1279031637f81bf02562e5c10187db020a12442a887c310263cd2048c091012a022c2bb808d0256194428386950e0207240a18cff0896418c39a87370aa21f2490084871e6a204c2b883d307ba3e34425874b0cfa1fd42f08952812304ac0878091089a0314033883123d503160e586ff0256141c39a87370f921f94900920f0a2e334433984bd058222bc22a871c812303b408780950116072c37f812b018a040c0488577172d0246093809110a1049e0e586ff0256132c33940c583961bfc323812b0a0e0fa425584db0a2e1f943e5920f0296031409383e7017611543ae893908f221920a5c7e50efa1f8442882c102961c640608f8d115d052e0a381511152436c40882bb0d0a229a062c1cb0c8e0fa425584db0a2e1f943e592010912121c37f812b018a049e1608206818b072c32383e90956136c28b87e50f96483c34a814b108215dc02381cb025619441ee80c504061f6c0838551024e289c31d414b8396145c3f287cb241e011c34a80c10aee080c3ed81278aa21ea43b140ed8256043c04a808b0fae0b0445280ed11ee215447c86ff0f6e081a076c095021e00640128121114a194409581bf024e23e41c286ff108a0b04045869507ba11344798b33018a03b410187db020e041427b86130aa223dc31d8a27040d043e04a808b013a2204599810f024f23e4093885508f223c2093c8f907ce31a422e410f8116027427e88f901db04ac1f486ff0396080c5cb862d024d027627e83e90c8e3fb204ac08b05c22ccc07688970dfe027404a88950a8e009400f85370046151429f80191116137409185130fca023441087c7082621f4316810f0d8d048e23c846b032e2132087c08b0b9a226c04682b505622134033887a813b03b404584db09fa21e444b809d011903b6045808d0e02) (ReplayFast.packedGroup 6 0x6360478011041a0e5c54782eb05c2090484892cf04b237b42fd818c83730f4c047c20d060e0bb467581b91aaa076c04741b985d60b8437781b904fe42ec11d829e811f083418382f30a16166412492d1041a0c1c6cb861307ca00446c8808f1b250bb628582eb0b320924968820d060e365c30983e50022154409b82e105da35540ed82f30e961e6c12092cf1b221ffc6d042f38a1614342cb859b09c23682176c20d060e3644175820d060e2a3c6ca80110aa20b8454b842d0f3e20241209091259e09646d085fb210109261248d69060e340a175c2f3072e363c6bf8305060e0834692424984920bb417582ef072e34742cc8d388493092417a83d3872e368a124c2bb04910f3600f84a709e509261e68249041a349a1e6c4a91a110bce179820d06020e5c17c8da285e70e5c179439f8072130a1cbc01f094a13ca179c2f31a720bec69342f385fe0bdc6d142e385ea442a090c039024109261248da305d635ea155c033022242dc1f6424985e60c146b441b38c2618540d98d3083a3142c6bc92d11bb506de18984c283674ba469141ad9b6637346b285fb04c21f320c8c55316a506366d98ded1186373209fc1c90b2104b60e886510ae9007e00f850b03220b8c0c68396803f136c1718191027e1ba437186c30c5a007c36285cd0a1616c40d681b3036e12a40c785e5049218bc2fb864d025906de285850d190a31ec5fc8c9108e20f320c6c4db035a06cc0c786e90dc64b6409fc1910b62007c17184db035a06cc285850d0bd64b7431b905b031e040c0c681cb025606dc09f87370f261f940b88cad22fa320c2398a04836f142c1718191031a16c41558636832312e41718c5b0b622fec1cf8c45075a06dc2858c8f09b606b40d9850d0322365c85483d28973139c1718c5b0b622fec1cf8c45075a06dc2858c8f09b61ba4371850d1b2e1b1425c84e1a59236521e9c4b91b290e7e00f86e90366386412590d509cd06de1718c5b05c64ba42708c450b622fec64383d3036e0eb464c86510e020e7c3c783db03922a021cfc50b191e054433f850d18fa06e428087830fe60e7c2ef82452252325a0dbc2e3193206dc376835906ce0d4c61445b189b606b40d991091b16139a270c6e903660e9a1e6c62d0c9a324a1cbd2e714490aae1b8817083df296c62f8a7506f22f9a00fd2d5003d05c662c84df18c1007e17181ef003e0b8c28584e10b61007e00f810305c6142c0b882ab218a186c3018397031a0f3408e8636879b0b8c96e812b0a1614341e68c8318c211c450743cd8396137c1e6873b18b1186e2eb8baf18b62f1c64d83c71b4116c6648864f17590aae00f84a909b64b820f7c65f192d008e0958022831b07bc53f417185c62ae457d82e305562b9a00fc2e309b61ba437181ad0366142c2d8818d0bca139c30d85f702e21b0c171824909ce18b4323862f15fa007c573464d83960de410141718b6205c4206461b89b606cc0d685b1031a10341718af902e305cc0b88cea89cf0b8c28585eb1936323c2738af88bd718e457f84df15ed16c62f5850b05c6136c2d8861b218a193432fcbaf0556316a326c50b05c6136c2f585b10c36431428582e30c06142c171863909b6193426f864f85563162326c1ad0366063c57f463989c213b464a463785c6142c318c4331801186e37486e3093a1afa2d8c5eb0a16143485484db0dd21b8c30d8dcb0d8a142c28690a905c62f1c86286030b62320c2388dc28c3717ac30d82e309b606b40d9850b0a1a12e46488c8f18f611c43188c9509da063c57b46318a160b8c6478c8509b61ba437186bf0c5a191c5fc8c93003e316230dc4db0dd21b8c6ed86c50c3518be171850b25c5186e171850b0a1a2f1c86286030b62320c2388dce8c072eb426f8bb48bd7136c37486e30bae17ac36145f788e22bec2708c908bdb150c29a85d48bd71bbc0dc85630baa168c039820f05411796171850b0a1a31ec63e84e115e50b8e17185e5084610a46d442e3a5960b8a2f2cda7086a370a2f1c0132515111e30986151b564ba46b542e38a16143485482e31b62111c67642e38882110c67c424985c609222f0c3791bb1177609483368a5f35442974145828a085c2f681f903f60f7424485488bb7005484f45d381d6123a219c43317f6138c60545a588fa080a2c8c12b0e75107627c841c8383070478240d581aa009a0b6c07b02d9163e13784371e49163656b8a2315d6479c5774163a146058a2bbc2f703d5075e0eb87148a3b164428e858e8aeb0dcc66e401980323c322b6c0191641155e00c8e2c8a9700646b64549803244b22a3c0191ca9151600c89b48a830064532453f80323faa29bc0190d11057600c815c8a5f0064828452180322daa28fc0191eb5144e00c919e8a0f00647ac45058032458a27ac0191f8913c600c8602833300640cc44ef803246aa230c01908c1132e00c9214898b006457144bd80322b52259c01923f1128e00c9092891300647f9448780322ab222ec01920fd02a600c80a888af00642f144558032411a02bc01900ad082600c820888a70064829444d8032412a013c019004d10be00c854a83471e4c3c7877d0f06068a209c01900c6147c072440982561c32012c6fb00490e1e0e2838687d310e474443858e020e121f3c56109e107360e881cc87bb04c44c643978e0e2c921cac0190416)) (q (ReplayFast.packedGroup 6 0x161e03d8a2b0526032c105803701c6104c0ad826908a603dc69790db1abd13de200826d04d638ec03382351c6e47540c1440184b2100427081dc880309ac13681dd04b238dc7188e3b0c0208d420091231c1e139c2e08e348803198410b8401084210d42eb8e351c7213dc7c444019c76180411a88c5047e350c71141dd84d6077447e922b04b610047b2825b04d61d242fa8f6d046a3da401a84210a1615c47b3440184b210045878575984644f2200c26b04b63db43a4860104b219840ee8401047e085c22c8f5c8adb1f4c1c6452d84b23c0c13084e11dad1476298853b153d143677c84511ded142e2a98ca4840f081c12e82711bf514062288e0489e73c041388e0889cf108433143f98aa60fe42604401806e096c13582590e923db479689a90ae63da43a387fb0e1e10047b344e1806e339a25cc3011e0912be21088c489472b3c1d444a1826e02ca004c5530842114400483f28923057426a448f8a6e134223fc6e70c561222007c02b0e621c8c007413581ee04d222ec2fd06023c8a22cc8bf14d61cb2223c3091d351066834914525a11046188828e881f056c013440d8cca2aac11c88150e221472203c36506fe30b21ffc1fb03e617621f7c1310201070632b81c11cd9057e129815f230a0a72150c39505410f7e2a89054857f3c0c15f82f11f160d0c1ef42bf80660fc43cd876d07be0cbc1a182bf1f150fb6772845a87d300ec41643e188da1fba1efc23f07190f4e2ae911885c700e417143cd86b61e621cbc6410aad0c8e06b90b082ff070c1b8817e85eb0c247a742f3883610642d384d485db007c28982e285d70d74594400d801a2cc2171c00d0c1d09a60068f3083a300342cf41bb801a399a0dcc00d0ad906ce006906082fb00343a24137801a1f6207ec00d1ec503ae006908681330034312408f801a477203ac00d094501ce00680fc80e3003422e406f801a417202bc00d21bd013e0068a328097003402b4047801a40a2022c00d0de1007e00681ba80232c242f5400d801a007c17184f2801714ac292841100160ffa006c26900ea00cc00882eb17c61e7c404800d08062a3c9658071008e08c4115804500ea154c0dc804f00de012c6f68d8d1cca34da037cce119d2399467d404f87de354c7328d20808f003403892cb080606e403a803300220bac5f1879f1012154c03980471bda33ec1f7804b8bf241f2023c04500ea00cc00882eb17c61e8440586652062184c0254045801a01c49658a8f00ea00cc00882eb17c61e7c4048269008a011c025c00d259606e403a803300220bac5f1879d0e22154c09b808f0b0e346c2fc861503a1011e03a8553003e13cc2c2849b19e6357483e8dda808b00342018075006600441758be30f42202c3d287330f361f0c2a9808f009500360dc8075006600441758be30f3a1c443d0880b0f4a1ccc3cd87c30aa604dc047801f09e600340228dcb0bf2161c02380731b9a199424d8dc5009703ac309906b09223cd488985d3037e45240959142808f00441178268808b00441348045008e013c1158d2a808f003402280470dde1b8c0dc860505d614342034047837201d4019801105d62f8c3ce87110f361c3c09b8269011e17e42c28d3702fa013c03984511bda0ffc68d800b0a561eb2022c1b900ea00cc00882eb17c61e743e082690c0208bc027804508a2120c06c8c24801b06e403a803300220bac5f187a50e4a09a411382f3001a43b46b1852d04b201bc06e8098801b0bb40088269045e333c0dc8075006600441758be30f3a1f043d0880b0f361e9c3878553026e09a4047804f00e6114469c83ff0366002c006804b008e346c31d840f05561614359847e85e701d4019801105d62f8c3d2872504d2089c17982ed1a590bce0dc8075007643b4448852d07d2356a176c011037201d401982eb17c61e7438881370e8d0bae03a80110aa604dc1348227006606e421b843908420fc43ce871105da372c67890ed0e8e0baa176c075037210e421b92cb00e233e2134c075006609a4008855307e10bae0dc8075084210dc285850d1a6e4b2469642698f3a1c440dc8075002204dc2a9927e837301d400885531b6e335c047801f09e614042538d11006606e4252849b07e237546e7879b0f4a1e8430980eb0e1e1f0c399880b091e124408890311e6a12bc0a781bf02861cd43e887192292011c22c8762835b282c6408a0308e6326203ad2d51b4a36a40d68da708a2143403a82f3195501d66d48da5035a369c22892d504d20bb467682eb0a1a11e423b8a0900ce2d8c876807500210bae28682ea85e7180400842ed8a1a109c175cc7f18fa429c033801116aa16140cd42698dde1b8c3058da91b6217fc6d4850d1b4a06b46d3840b1b6106b66d481ad072e36cc2238a8f259601c46ab8db119da09a42cb8011026e0c8c40385ba85c7129c20641b9811e007c27991131b9e12849748dd5037235c2124c74f0e2249f2106c68b085d076e13f90ba8373157417141ad87be0f846d2410d8e360132047c397011e043469c8da306060f3468e410d821a023c6938309079a3422086c08f060a0c1c086418d805e0fc2086c3cd19f9023e0c681b9011e08340d6802b02de0bac17082411cca42449678d651b6609640868dec835b00440c6808f05d60b8428682411cca44ec9678cfb0a9a14cc6f690a30359) (ReplayFast.packedGroup 6 0x10ba1b4c117004d0d2e2108e5285e348fc25540b7826e02da16acbe714ea146462f406f84e2011200dc01b00dd0afe703845b1c850ab68d9920082030404013406f802601ba152c47318a90a8e0e5898884eb00445824273880e0db461042718cb61964217426f8a6e057426b4261a14e11e4686425d8b020a6a12ac5a3085d089650e8a1506d2268205cc8230ee502be57683b9187d01fe017850a801312d4714400580120964057909104b2002411280af000a1ec483c905f0bd206c403f803b1ac6148405c908b0a661b748f78f7c800b032c14f800519bd02be1398261015e09c4112800904160964137803b106e095482b8533000a0972139c22504b20024033803f1a250986130800903f202bc11282590216082c13981130a91098600481f9044a09641308d1284df1594137829f20be160a139c20b053e15240d591e4815f0894004820b04b202bc130803b0482415c2998565000a3fdc41b825504bb295414f8549036a01fc33a825683f7170446040af83f618240fd822504e2019c12c80af04aa082c0a2825c84e30904004426184b2042c11283f483f708941309079044a098400482590b4607e410585e90a923df416481f9041641e482f85490b0206c40fd90db24e1098600481f9044a082c12c810b053e15240d8829b04c2160416490da815f2ffc05741d18cba0742137c20b036206ac0c58507233909862b284c8844b098411287b10c12002412c82611ac509b62be834a8333082c38481990c0d098611e800884ab095413982711c5d07ee0ad81fa84bb11641568986840f00fc10342559c4609d47d0423989fe14dc4e542299daa10a47e442258012096411482250012096401d823d066647543048d4b178508a6033803f0196082c1144225844a18241388273001208e472f823d23aa352a11cc0cb0012082c12c803f047a08a687780e319be14cc002878b0a4244f4229852702b6007a106c10b227907ee12a820b03f60832112c00904b215941144163844a144c229801e80df007429040598252073c8dd91f4801700f410340098012096401b800b00b241e487f8ce680b3096c89b80e30c1217a43c580370a4228ac134815b01ee475c1d3400b801200dc105825900162ffc037800900162ffc11c400b801609cc004803700b2082c12c805504c2032c071806723aa097403d8587004e3c84789807302c63c642288cb516c60a8c632425d84c2002c139825d00b2096476d913d161e001481d426b88ba39c2130c009006e0964103c10b1829002e1038609001201641038f0304c23b5c03d803704160964005826b00df032c071805d12820a7c013815b0dce01ba135c0590012081c2964239806e3b2a005c0591e02002401b820b00b2081c78182611dae01ec02a802705223bec2ff82590a9e08e406c80e300e63bf48ea8ef707ca15c40b18ef90a1a1654212895509061efc38787a700161d2a0b1c07b0b52434c0b1841e847301641038f031df617fc3d88217047e1164773420780b2002412c8f01006e082c11c82070bd21e2c30685210dba096c89b80e300ce0b54134853108a634ba12dc5e90f162c0a11ccefb0c02448c5548ec924563be42738ef484532c3c81d4207840e2c3c03385870ae9081e77d8661047e3b9c10b860108b1002602c84f30012032c07281d300ce08a42f488ff0c1a43fc36e825b1bfe081c60683c5078e2aca103c0590012380c7038dff23aa032c07281d3034e081c12c82a3047237f41c68343074e434c2808ae884b708a42f4860d0dba002487f85f500ce016427981a701b2081c12c82711df63bd477b85710aa610e41fc84c104721e7477387c1071a120c1a1850d074e434a114c00900ce475402e806300b213cc06580e503a6069c10382291bfe381c70186011976096c1e282a3155d096e6ff820b18ca2bb422883b90796381461f8bf1010e436c16480268453016427982711dea01641388ef70ae23bec300843919a60fe2004c05904b609c47018e091c0e38042a980091bf208a40de87592501002602c82070526096c1388e091c064754703855304d61ec447f860d0dba002413882a3054a08e44fc8dfd07760f441c7838d13ce2c744cd426b8aa6089c004d2810ff6200c38787a300121704702425b80b23bd402c8f01040e37fc77d85530c02037421c84c10f3a1f04241844f0b821432037c4f1074d016612c805913b201ba047c10b053d01be047826b04de096c7b7826d1c7a0964270405980b209bc135825b011e3dbc136806f1c7905ae54a838880df0a4c1488fe90aaa08d403d803700aa1484071807500e63a8c7f38fcf08b60afc17e8fa080b309bc135808f04b209b471e825b1ede3f3c1488fe9046a02d47c180591d460fb422d82e102d5016603d806f030a016403a416b85fa0bc47d0816b1f1507762b18d34811f077427b840104b2023c87f84e0811f10042f4860d03ba13dc51582590522023a2c8cfa306123a2a214ced50851023e03d820b006e015467380b701c606e48198135011d0b5603d8a2b0b46082c01b8055004e056c1d382d501ee10bc134821b01c601a227bc26b04da38dc71d8555046a07748ea8e3325021fec401870f0f46170471a80091c61100620080cb03ba168c12c84f718460a7a27bc40100ce077427b840104b2161a223c4471fc910a67ef84291fa9))) (q (q (ReplayFast.packedGroup 6 0x1c5c92044f38bb600e4034843d124233520a2c38302890066105801889df082c2ab44ed89d618e2046c70101190b9638082e4800700bc00144d7a43e152225fc20b0a8d12f629985448967082c25e44558416115215bc005056d0ae600282b882bf033c0af448388ea44ca234c06500be101a22ec20b085d000e0028002818b00c406243e387c612fa0f2c1e509dd0eae58d84b2823300a402785db160600a4085811909ae0e341c7871f0c1200a41fc82c304b9046627684d7071a2b3c30480291ac6013c2d590eb0bd20d0c30687090ec249c423484f3225206c40d583ab0232120a152c9ed054a316a08cc359000a04640c5844d08ba08a47698ba089e70e341c7820b0522155c7a244ed809e00a42ed8609256e135c2f3860d0e1249c4105876116fa448c02791db00d200e41c6838f0c1200a46b18f4489af1824014804f0bb60c8c95b837d0907001454c44259e823cfc2138e1086fb34cc002837c8053013c3048029006e0a0c034805122510e5e2e5820b09ea115c2bf438798022f745fd8387159900a602780290e3e1094143838d071e013c38f8609041617a400d806900720e5a212c38d0bb6082c01d8c2507720eea1cbc39707f215fc16384f4872f3d141488223072d00a6304804f00520dbe01d8281184a446a1aecb191f5500a6143804f0bd2006c0348039005218242e283231eee173412c824b06de22841ae816103261294196842486bb22847cf8ee7046a0d72212c161084a059c7778eeb1dd2000c6fe4425884a10ee18183051d2510962418b2c86df096402785f51a660ddc1b782330faa3ccc7218ffd1f920f647ba437d86fa28ba1b1c363086e31ca1b1cfb308423eea13ac36304e9100696292d084d709ac90d408399aa1092027c04f010613cc30443c798c213b4573436f878e1462027c083009e141c30443218442404c72d842d1ff508861b78220809f135c033804f01062ef489b90ff0bd2088c126860900c6069c2f7871f159e100427a8521071e1884315832107dd0d8e1b1843508763eb226bc609010613cc26b42479f363b9c7cf82471c45135e26b80830b96013c0f285c504e217bc1aa85e900aa018c26280cb04460b4c00c43c7878e0dec1c08c6e8a332d345b4837f147114166438c5b180e2a02270cac91dd113667758f331f4d135e027834321fd0b5658282d4887b2c6c28243639f763e9c2208fb685d7107c1b1843d1c49013e033804f231e020a16ccfa11f3610dc7ca42759f823ea421b8fb682c313645a3404f809e44ac041404f8c12020c279804f05d6182402792cf0106138428c82870b962b3c0d387f90b8205842268d33045a135c870853d05b2192c76e8a6d17f61cf413a4519882a020a027c6090106013c283c281226d136666284d88a03141c280404f8a32020c2e282e109c2001402e806310562b3c4d887f902c208b42f4804f098a3ddc3798c6d1d8e045c699832d0c5a14740088a2d0d4233dc643451d89063bb20b0c1611a6617041434363883e3ea20b0c36302c11466041820b01911436286851917de0ed461e45198b7e0f045ef450d95d616fc56f450796760f241d88b428a032acc5528aa689ef056c05442f185e20caa279c283226d049e0938bda89cf404c78e8ffb1cb610b44624335866a3c5a270c0670719136661b8ae7077a3182226c9cb09fd0d2e27484eb15e108862268bd7069508163b28ce48107020c0028204810743fc04180050442290410b8a2e844343fc0658bbd01060014304927109c2085c11084d91545138687f806721c10816384820489b3018c0dc445d88ba2e9c55b8b8d077a0e1a22ecbcd08ba2ed45638bbf17320ec4661445d8a722ae455d8ab50766330a22cc3c3105102de07281b9016d04665228a4d02321172214cee11e363c5476c890f1df5020e47f85e90c1a2b3c30484e100c643fc89b8b0f010610a45158227226e18242708acf00c62c3c0418429000a082c02e80cb03721bcc1be903b21a6182429a85630bde1c7c30484b1004211641c78c1c88b326c43048d630b562b3c0028f450206127c25384d909ce2d1c00891030fca1cdc0a084591489139e58b8b8f175e2ed41c38ab889c3089c87f851d21c1120e11a8f4f1f550816102860c88bb11742418780896b0ef45c641d987620762241ca4708d6292222eca5309d2291a08cca530766290a089c1130232009a22cca530792287a1bec37d174a0dec528437d86fa20fa228c5b903e111367fd8bd71c8910a61d38253090d0f160d7808908a50ebe1d783c515b910962298027003e03ec1ab4423871a0b7c19243779b8e1094700436f887a108c21a8e40824b0494214836f06ee29ea214c42900b50b5616a8c6088530e041be8a58884b371c444441f9ca23edc21c8e2a87d70f9c1f5435d96be2d145ae8a3716ae1bd4603433782560cda0b0c16116890bae1ae82ea87770d541ab8311071d0ee6229838c81fb03f41dc8adb07762bc2203c20b004d0f1e7ab8a7686d728c451a837314790bae175805b06fa0daa041c08304ae056c2f4852087730ebc1e38ae481fb0f141e883b91885026607e80990655100638f835287cb4924139890714e909ce139924485d3038c1f2426b84d6117417f8ebc85cf0b9c17483011d090b9e75e82e71f210fe68df905e87db09c41ab43e581c2011c22643cb892e) (ReplayFast.packedGroup 6 0x82c05480c706560a2401b80a30772007c287815b049e026404186eb07e9026611180990c7e191421740998e160a4c04c8693048d027604e913d04da11fa0e9c46b1775066e00d800d009e02dc87680e301c2017410580a9018e0cac2b182830a6902de006805d003603840718037071a013c05b89f68307031c0134119841602a4051803707560b14375832504fe44f2057c90d015e3d5207dcc9d18ba2a0c19b8c88816f07841a480b681930ca41f48324801b032400d803700d2358401b8181030a0032029c01b006e01a402a8053041a0d52064c01b006e01a4028805500a614b4064811902820d5414c827f04960cb419286230845032600d803700d2014402a8053071a04640a080fb07760c54064856905060a620a0d05f0cc1046600d8037041903ee00d80370a4103de0f0834905d903962ba8770818f03ec07b801e80ff15c403f406d800a046200dc01b024a039400d92cf00da0e3c438406d8afa036400d8005018e0c448ea85c1071e38a47d3806d1ebd04661198f2481cb006c09280c700360e3c0028fb91f4e3bac11a8f32818f4754063811906f5031e0cd8183058e0c4400d811905d621c426d92cf0b42138406380e503a60d74300823514762d3c5b3881f0e0e05020cdc18323aa112a0c1d1d50afa0c4400d8119033644ec299818283370c4408c84bf062216842be801b0232060e0c180c7068629744d685190336433c158870105dd12fe2e0828b0a31112e18885c1003604642ed841b256e14cc6d6913b000a180414589c908de2eea1b5c36b0b0d10c6169835686fb351c6a7436f9c8610c47f8436ba14e28042398c7e86872fdc5fe847117f50c4600d812506860c4400d8005071e35047d38e291f62314c7dd43118686006c08c88c106210d0e00d92cf058e34cc1a180051f4e3ee477582351e490d0e08c8311818614642dd8c69082a066c4d681830fd60ac45fe82ef8c322bea163c01b071d0a3617783051dc105060a081cb1805099608581ba834f10b48064125824a0dac0d3837f1a3d069e7a18b5081d32ff44e9847d17f50326034805500a6082c1c687d30b4d02762b6856a80c700d42dc401b80c6006c13280c9013a069a031c2651182032200dc26500c600ec0ef801b019204642ed8c250cc212f453c82010aae20ac07442658232018c2b28d63050214d41b741fb9fbe396c0b78eb680c7032408c8063118209940fd81a78216069c89e42658cc2069c14541fb8b7e0a2a0d3d1d503f5018e0d3826500c616fc14340638192006c69981190416069c132805d00c620ac14385a306860b1c196426580360324085837d22a23de20d3c5850bb6006c06491d5256e34cc14385a30232082c4158265034e0cb2132c03909e60836375859e813b47542e0828c8037006c01d838d06221484064809d118247542e0828d0419027608c803b0a4216646b1401b80360a3c105801b013a01740318265164e0b1e08b824d004d099608c820b003602741c682870b460d0c1958f45068e09342ca409d803603248ea809d03f60a3204ec119071a09944d9809d0bb6006c1ac80c9050e168c8ea92b7058e191c2a342c786ee001419782e11e8a0b1c70b854d03061b6c0f5874d0e1e4164205804d089612fa205c40b084912fe84682110ae6403a205ce15085a3d2a1a1c5630a8e1ae435a827102ca0112132c039062614820d3c5630a8e1ae435a84bf00dd006e08c820b000a0e341ac80c9021619844fb801b019644f4031826d0686088c8a881a7037217040fd85ed0bae13bc0dd881106560c84110822904ca3d5408184eb0e062b4c50f43cb9eaa16a2123c26d05260112064c8a10b7a0f2c1238d410afa17bc08c820b0a3216ec62e8c9d019208048ea85410ba6092c64b8bb716263e5c7cc840b1f4116f612381190b79174e10591d50b8215021bdca5d135a0dec0c145bfa3aa17022dec28f0a3116ee5418a75056228da2dcc02d006237ca2c3c9ff18fa11d464b4411976205ec5d743cb848e082c2c38411051a0a3c100831d071a00ec08c80c300ba069c2f7824f049a09c401383bb07de088c1e545b18d4a16f2007c16f001d16a65d18bc9149e0cdc5e045218a5a176c03485210dd633522d3c4890b3f176c29685208b33159414085348b0b0464330456b89120a7a2a0c771227a15d434e8488848f091c2b2803b112215f408c8535961e44f40b285d0848f161c2a0857d02321614415820b050e14d40b283f5049643842b58247019247542938b3d176e2e2c7dc45358a82161c2c28119050e168c2a385d1064e0cb429a824b24d916162c385410afa082c14385a30b32173c69d82710a96088c2c245998afa15042c382870b3204642a38327065a0b1401c859ba38e13122ccc6eb052616162f783548a83161c14385a304160e342be80cb049a16140b285cf07ea471c138834304460064104863f1b7e150431545858b0e0a1c126820b071a15f42c283f50dd6165602e80630bde009c16283568b0b16141c64587823214622c2c063050e0a4c02a81190a8e3d1408b84c48afb0464061457580aa032c59c455784e210f22a4cafb193e0f2462e45478bae15166a785a3050d14de2a187ba8a5b005c87342c7841609c47a2832b058e10bc2f8857e8a4f43645db85851679147637583568a33001434c8bb089e743ac27945078ffa)) (q (ReplayFast.packedGroup 6 0x82c2448bff072a108c25780b0831b003402f8065047e0904272820b0dce1b842e385f1099612640ea86c3099617c437585cf09360a1c1048295049a13c2037c24d08d101a6006823f0916082c2e385cf00d21ae402381b9071101a600684f309ca082c12082870b82032402f8065047e089c2e385cf04b201bc014808b0afe09bc0c680e1032601a41c18220831b022c006823f04160634817829e831b173c24f81b7041101be10586b70d7601bc1c482e1094e135c1d280d5057e039c015816f02221cbc3a987a12432063478444f3847e448a277c20b251214fa275c0291f120a1a272c0670019138628491ec899311548aa8394897f326c2728cbc88a7129425380e085a30b44229417382e605d46fa44af871218fc1668ce28933112c13684fd0a3e341414f448b85060a6a240c98b14ea0ad4541447f8a12292a1cac395053108961128990879f086401342f185e245141e742c183960b02236cbcf14ae1dcc5ef43c7841e02e2110c24b049a0884178436b8b82420a129c11b04a50a465fe89d3056a2f9a0c1c1e305220864126818286970d2c1e3426195c2140424582b31b3903261b58261019108262a582090c55114e95183ae81d3143446a847701d1112e27e8192888f0c5c86380ef06ad0fb66f58d4707da0e22218c019031706c40d5818a885b08ec211c7b3084510a614d845505321bac373839501e639e2213c3950539020604092b68847115414c81b508620e5220fd0c123850e6e4ac8ef4866b4b1424c4127824e0e6c39e8334870f07441d241278e7a049c1cd40d59d4e3ccc73840c98192281c2368d0c80bb01743198cb081a3034406a436f86de0e1a209cbe715ce0ed461b40e981d2143446a847d133227b2207cffb08033ccc78e4069a5c601a21f4cdff1e6638c2189c49f062618aa1e7d2db0655022e36f808a87973d44964405780ae152a1b4c3cb06d20bd440643cb911a38fa0e8c1d119710c0e1bb83cb1e660c0c1828eaa86bb0e942148f3306b90f2e1bb8f3300a1069e26081a6878b102c21c84af1c250ef67fa84271c8d0eee2b9872887733f247998efa875f114c1ab43ab87ce157c2aa9008874b3bec7a78fc8871b3c147928fd087173bfc7998fca82970eb462640e5829603941e183ad189d052e0a58bee86f710cc60b436f98022b341de8bdc86d337c42168e98831b0f9c0c643638ac6171c265804686bb3dc47c78ff1121e3fe20dcc64703710d2619584ab08020bc2146c02f1c0d07461468cbe81c7074407440e181c603820e8c1d11825038e0718f23060e39c21a1cc5b1bba2be2190c185094101fe715807f1f510c4602d8b7916de479c51f42ef984e31da176c3af17262b9a12bc2571f390bae539915682fb03cc0be42e38312455a163cd6f1ba6266a152c1b507890a4e15282c7052629da163c37906e231ba03fcfbf00fe3eba154cbaf175211cc4df42a580b62fbc1bf8a5e85270dcc54d413987e604e428541c5839e07144bf426d8c7a190c2174269815a029421e413783aa04dc05842579f2a11047d040b7816e0a92129c1150989091e2f484d684670d8c7d686c11f4d08b67998f94845709c41a842238aa615647e14221823e0da2106c3051f3508062c88ee683c3031c16e41db85d6107c7d341d188f611dc4eb41c188c2118a0dccd4f1e6e19040e8419b874a0e9c129840e82c7377c630414b97be0ecc60b4141875a0f0c625411984062e7a07dcc4b18c20ec457f40e5987a0edc63840e3860a361a070c4471df5028e41c85fd0145032623d8d9a816f02dc23c846b13dd02de63189f281473744802843f1c8900a6110832100520dba04ec22b03d501ce4f6847518a901a67fd85291e390176039805d142e11d4657405d88e211f4506405380a62f9c56683c91801015673481c080a7014c63083cf15cd014e1e0814a80a33f1c7e484271c61011e35c86b500dd00a62218b10803f06bc820401b86061202006c02900ba006c006801f0716049410580470152014402981db01c9014e116801b01560384071804f05c6031c07282831a822cbc5a78aaf07823602028c00d003e0e2c01481250036011c02780ab0aea0a0c12580b6808f00a40278005001a049400d80e101c6007c1c590bb13ee042c2ba90e108261e2c298853b0a7a031c12b815b21b613243258d411dba2dea014c00d003e0e2c092801b006e01a402a8051028214b401489a70532092c0ed828305ae08b46a08b37169e0aa459f401f801a011c029805d0036082c05480e101c6028c01b8453003e056c055804f071e049404e8283016f350446a82d901f5027600d80a301c2038c01b838f041602a422980c706a601d6375829c80a700341c7805280e7286c66384731965011e00680470036014c07080e300ba013c0858005006e04944fb820b227a104c3c5822302c604c400f826902b635041e54047871e0036039801b001a0384071805d008e01d410580a880eb006c039800d01c2038c02e80750133042c14e4073801a017403980990036038407180370416039403d8027018e032413f8324813301cc006805d00360464006805d003600dc070820b0372042c546407380e60e32041c033222d01ce006801b016e028c07080e300ba00dc10583b9015201cc06380831cca080413f809c8107003405b805d0336006c07180e1009e) (ReplayFast.packedGroup 6 0x159495d85ed01fe08ec22a40ff8082023c2b285d70baa168482b80172576160c2f6816d21aa0b7410b834f036a03fa0b6c041011e15942ea85a10b0606c407fc4650192356407bc0050409038e712845b1bf9023e020811f0032010402a80f51f0a0e2407a8055068e0d142f685d703aa023c07181bb09563ca420c40e3852a08740f0408f80aa17b404784ab20d203fc19a408f81ea01541a382650bad0066020811f0032023c01e80410bda175c0b690b92312199c76e8185007a3e0c0598077031234142f1838901ee0a82047c0410cc20064020808f2172015408f408f9f0617b42eb82dd231201940b64087810e05ec23c89c8810f271c23d8bc4803301043308041010e023c00c811f0bae022c81e919d1dba2c2c1c44087811e40bc02085d7003217b43339189008217b45a580f30cce175c682919d0072021c071811f800a2d02043c087090e29e2071c4650192047c95584d6811f010427e85d6803301042f6818b011e15942ea853b0031023e0478389011e03d40718041000a0c42047c1b7071e01040c58217011d06de02088d30cc101060288040818f381c78d802f1e75012e33283de80830104063811d0095067605281b881e3086c12140c59ffa3ccc78f406f9e46398480c8f272001012e02080c7065a0a1422580411ea60cb40ff85650652082c078404180a20314063804b0502159414280410a6e3cdc218404b8096087c06280e300de06747de8f9b0d4e3eda037c0c709f2012c07180c7043e06dc06289a7033a10cc7db8189050e0454037404b836e031429b80c71dba199c0798b4b04960a1c8ec804b0dca09a20dbc21f01ea096407181e4830730045f383b317b903d607a8183036e12e473641b785f60be473a40f5840210ec77983071cd5031602880c505020a1406385cf089601060208c25085103160db80c7234a173c1058209134e3d248d1820d0506062401e84290096086c07a80c4841b031c104821f050e0a440ed85931a6508260db80c7234a47447a4800c831b02b40c641b7843e082407181b70506083210fc1251e922952106c44b018d0826063826311fa0a0c22541738526261423c81ee823f047c5ad82fb05fe3bea078c53702e60b1407840c7818e003208fcb5b041a3baa078c4890b35031e0288f49018d035e1168ee6818f047c02880c703ee0a1414081f514aa23f40648e2901ae40d418b8d5881af29547cd805b01ae3a340b7858d132e0ad456840d79ebe3e6c26190c708523e04078820f07260e8c23640c783aa047c02882091dba087c13188fd01ae092c0634263819209aa10fc9e51e5e4742104c11f14aa089c028825901c613620dbc259050e23f49158fb11d1a3bac7af83fd1f79060e17e82f705fe3a9208fc0511e9207cc028811f1ea606dc193411f83e60144105811f1a7608242a5411f80a23d4c0f9832701e6441c778811f0dc2075410f8183050d087e6b08135026d06de29b80f303e60b7c10f81b7050d087e29b80f3043e455a0c1c18309ad094e143824d079d087e0af82de81df03bc5014209843e090a0f5cacb06fe28820f2ce8d1f7a3bac17a8fa6818f031c16b41c191ca12fa0aac9a313f2264c1c28a1c80e701cc62e408982aa02220cec19d13b9069e5028c61056a327a0cecc1b056a2fd20c6c78b053a05e405841738ba23cdc29b84bd1ef60062068c0d108c21192015c173005600c470341739ce200b46fa41619d7a39c41318eb4824705cc091413d856a2b9a07cc219098903be15a8c9c818b022c1044069841614dc91e81c10191018e1d583e71e1e1544785405180d20144031800d047e019412885f3033a360c2b2859d1a9e1bac04b84ab01fe03e458582f10711025e08b80ef022a0632031c051001a08fc03191230339018e03480511b0615942a6859d1a9e018c141800d047e089c2728259224609445ff80e725120b8c0b3849b0192038406a80970189018e006823f00d2014425382271b0615942a6859d1a9e1b9c27282592246094406480e71d8e059c0708062818b3c447918f151e3e3c6c76c85710c260f8a031c0d500c60aac04b8f0880c70ddc03181eb0e9a1d5482c87a3018a058421283bd0ae604f20b0c0c508420f1426081bd1c99031620581bd1c9e069c7f7409181a2119a02ec05d07d20e6c21c8e9506123f4202ec05d0122400c7558e4b018a3c3a048cf330872383202ec307060a37bc21c8e6e80a3003411f829b02c20e240348537001a024412991c300ca017c11f8241044e139412c828303ca3ca48349123053e062c0938051071a0a44255805d08a5094e032805f048241341cf80f30cce11a40f280a5050d0246034853702c2470c006824104a608fc272805504b2448c14d829f01221704141818b024e0a44028c36900a1094e034853702c2470c006823f2246024402f824109ca096412980c9024e0e1a0b0c00d0482089c03485371e6e1394105825905c205842b18d4f16fa0c540e085a3093a03241ae4161801a08fc120806906b209bc19582e100ca089c272820b04b2448c14d829f09ae12f42e08283036e062c07385d10a9a032415f83b901aa058413b837684df0034032823f022e135a128c06508d208861268394833b0dac0ce41b980ca2a1423441b784a20b24234418d8712130c585406980d20034032823f048213942e7818d0506)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c1e18bb480570384181805d096e13fc964818b2161007e0088359000a2dd45bc89b7147e2ddc5b98323003e1022007c0110ec20034120838300ca08fc007802b022e091a015c3490b7e0bc2007c00d044e09041c1806500be08fc0088359094e126c1958135001e02d40c384a0801f0044002832b0576136c170800f23aa01040d680b7039a00aa020c0d1148d00ae5c281430e6a1cdc3bc87e50d0a145c5c3400f80c617d406a80c50056010400787dd0b1616fc2d084cd1006128c39882df01ce0442071c217224502160b884e90109035e0e782a281a70a7c06980d6807b02d401e832081bf0bcc26940dd8ac61d8432540d783360972068ca4d08f2260a063c5c90b86004454f40ad8cb606ca044c0110bad01fe30b8a2280f306c42824057849207b2012c07906f5007e237847918090046105801f0022009400685c70ac609b402b863d01e20a0422a40258022007c105864706c60e22008c025003e00441be406f856a262a034c1c701bd009600f80110ac6127425484a5001a089c0f98025050609641058f371b0648f4034848f0112103a012c1f30a89004603785c50bea007c2b182590416127425484a5015a470c0b4861f001a089c02f8065004a031c03f8283002206a40528513020100460f08011071501fe0c984eb002207bc03f40c7a38618742b1816905020a1411e841f03260d44093801103c902b600f806f0416190427a800d03e603c2044c18d002101be00f84a900de007c2b191c3001a2b3c10584a5011208fc1f681af0352124c00840898ac605a41138259041608fc1f681af03520e9c0938e65071502160b884dd18d501e6318843309ba3042037c00d003e158c105864109ea115c38f80d0802307040088af9161a138c583401f803e173400b401f803e082c037800d00be019403c8327065a090c0798253033a04dc1a6813480f3007c037800d002e1c7c11f83970e3e2b3c006823f00ca0c4c19582cd048d003e1dc806301aa00ac15f80c50fba162c4018805001e1d5c0f48dc680df005c00f85c507fe0032012c4d50922134404291db0835007e00680170e3e019402f82270b9609642d5820b003e00940378079048208fc1c4839705a214f409383b901ba0fa40e5813703f208a41a2805506dd01e600f8017159e01942d58089050a0a0c6d781cb024601e422683a9024e08a41b740898b56005c00f806f004a019402f85c50b96022425580ad03b6014c01440ad8e3e05cc04585e9015a03d4173811b0c5102b60f5805a81132b3c11382590416136c27f849b02ba1134201808901c60a049628127005102264d8871f044e17d412c85ab03de0a4c0b985150fc61ed42248f3301120a0411e92c5072e049c3088e9b1fc23f94180840c8113048c063406f930a0552012cacf0e3e082c24f839f0c5613d410d8396803f005c38f805f0416007c11f8389072e009403780a5015a0b4c234406f8316417a012c23f022a094200fc20b00ca017c28980170112007c0c9818f050606ac894401f8112009400b8acf044e096427c801f050a0a0c84d80f523b2087c26c80d701ca17a4239847908c62fda00fc71f044e171412c801f031642c420b806f01c60a048d340e389b203d406e80e280df089c52a81731a1e031403780e124c9022600b8acf00ca017c2e2820b094e127c0488491014a40bc8588417049a0222012c20b00ca017c2898017159e089c12c898503f607fc0128193031e0a1414181ab09b2035c07a91d92162039423589d4804b082c02f8985002e07ec0ff8acf044e09642d584db09f20804142828301ae03d48ec802501c908060c58d3321624b220ffc4a7012202940ed41fb93a627b45018697140905564d882c71bce08940aa845913e60d2c153415582aa28420fcc4ff02ba08e2056c0ad014a144c013849707dd079652a8f9c83c7475406440578c7a1ad435c805683c3107c093402593a2277401289ce83ab08bc109404b8462012a0e5cd6109dd070627681c0813b155404e41c5841615aa0a2c20b028906ee10584bc836f078c12a41b183de0b520cfc62d07d505be1b6819e82c30b2c0cd409f974e027c5e5412381ea130c76e411b984a15fa074c27b1126271c23a8bb8811f023c28d40c79e123c7c7918665018d034611f857e8123046c08a80268117048c0fd404180560afc0208efb08b63f22020c16f01aa0f440b040299f36037471140178082005c330401985da2cd200bc0e9002e01040488f2b0b42159495d831d03f2474c17085d70d2a17b4105811d016a127c253808b00520064064811701a100a61528352803300a41f2801882eb0014520409181d200e411380170082175c0db8d050362127c05a82e10bae082c08b809101920f2c15f84e70052001455c8175074906e65cd8721176106de25380e88363005c08e80e9808219840748017008208fc1208065065605ec08585810592135a0bdc10b0535021e043841082db277c4fa4121938e2f1415a8ba081ff271c15a8bc481d3010400b832d0aca4aec2f68c2508a900667da8fbd1f623e9c40d8e28802f01043308041023e01042eb80170032129c04580e90072025c09040e9a33a0e7c76e40178082005c330408f8396071200bc041023e010404785650baa415c00b92bb003217b407f8a5507120b6c5b8903f01d240d207fc041011e) (ReplayFast.packedGroup 6 0x43e008860881eb043c195406d9d2a3a840368ea31d3603d473682350b1d03d607a819989ca309207ace771d423a5c0368ea30bf608bc02a406d81ea3a540178e8b00da39b4092c56509ca00446b1812507f501562d6805481eb05bc74d80f51d32108474a40f58332168474a802f086a3a2c74f81dd01ea131c736803f21da42e44d4804f1e5503d617090b901e906666f88e9b08723a520c3c109030d063e125829d05320864373802709ee0ea20adc24b0991009e105824b02be0ea4143815b03ea009c0c6c2190729062e6d7828e830f0dc4745410f81560ca203fc10f152601fa0c1c011051505ee03e8a7882e7001408040638066018a04acde12301018e031809482e311c46684127824e07cc28040fb901620f202ec05d009e03ea0b4c3d902d101562a9927c8057015401540478ac6011a0b4ca59148a07cc51a40418082060a0b2c0050371058606584b282bb057478f85531e1105762aa85611ff904de09b87050df6327a09bcc5d0dee318200dcebd1d863aac00d8e75006a1584002813703da1d3c38892811d5d04de00d8e75046a3b0a02bc0350aaa001411a80568037003400d810b047a0a6c761823d1cf615cc1208e93044e006c002813702ba3b142a785fb16fe293c3fd880520b21dac10883650571057611e80b2826f0904749823d021600140ef86090aca46d409b85a314820b0c11540b3816646d200dc4e5001a006c113823d1cf6057476185730a9e17ec2c587fb0ebe41640ea8e8104fe37dc21f8ebc82bb0044762401b9d560014761855302c23b142fd8165003609fc7528e8102ba4a320b2cec302c23b142fd8553000a0fcc839879d0a461c440b1c0cd0b1505867618553000a0a041428e811bee006c1f987a50e4a496c06c801082bb201c3af826682ab00dc4d441538b8617242e68a9e8283022c080413f80b62f641b38bf481f70aa407d89c708d6270207dc46f08f22ee2061ca8b01e902a60b0801902c60ec453a401982c202a41d88018815302a40ae80c3070605540a98bb6803300640a0815d027e03ec1058c3713d20ad45db87090d0214ba0a0c06701872cf4061816107620abc4f4804f05622eda061c13f01f6057406181650152055429390d906b205840df834318ae1f6c8a889ac818705545db90d9167a27b41fb8c56815300640548169028102a60ae813f01f6191c86c815d027e03ec00c86c711c2136c061804f01522284293816918ae19445378c5a82d305a40b040a9841607cc7a98327051e03cc054821907e9030e0ae801901863d4c0f982eb1a31030e0b080c302d30ec40b140c382aa030a0b1c171027e03ec61b815d02d227a40cc816282d330dc0278bb700ce05a20b8c01902df1394008416195fa2b9c0b7899d009e2edc512816115f105be5738163027e03ec00c85cd033205720b1c2b5176d05860ae813f01f60ad44ce816502c605820b4c2b11679058e15a899d08e24544579416186fe102457a415d8826057456e83ad159905761d883c117b9055609f80fb003217345738c37076a06645f3415395b2054c86c86fd0bea194c1f28ae7037e30dc1da8be7027e03ec00c834304be136c53785170a4e1f940f9816e82a700640a0c01100ce04fc07d80190b9a149c53a8ae7186e0ed45f38165176e16ac1a1834122a2315209fc13f19922b9a09fc3c90d5104de140858080f70a1403d4125847a02ca091c04f002102ae120800c805f1394007401b806600bc6fb40038006049409184fd04e9000e09281230036000c0558fbb0c12078a001c123003604940b38e2f1f863eb40018fba8037049400d8fab1f2a04dc0918e630bf62ff462e83ad02734694623401b819a04dc092813f0246088c00d8e630c5a096434a8f250bf646945fe8c9718ba311c09c83ad00660c3c5a48798803705040928123044604fc34a8f9f09523a44019825916a6387c3d285970eae3d8400d827f1ddd050627e813f0952064a09fc1231b09049609b8a55026e048c27e90a1024a085c134903d06a904de27e812304bd04d64708e488247105400840cd844e003205bc3c1077e0402059c5650166054c12e40b38076159426485a3016617a42ea40b38aca13242d1833309ae056c05b90db07fd01ee2b2820b21da42e401f8135024628ac2d1807b0d0e04dc06680b2826f086410d8161085d04d601f8565026a1e2c2eb804f016504d62f48b22824700fc85c85650b663e0c0a9842682370cfc08bc20f2245045620284828203040450f4111841e0fd2080cab7020204445608409157904461bf8ac482032b0455c847708f22b0c027899481e30d941b88bd281bb08fc00640d7805a07b206ac5cd00a1034e37f82c081a31c1409f40c78dfe1c0c5e440c59d7240841848f1e816f008416484b0812f12d45d340818ae6085203ccf3d1e11019643880811a65018e2ae871280bb34f41f081d3178901560e680d68057073401581c713e501060a081628057073406b8a76803f1af400b400f801e007c0068563002208fc95d817a803f005c007c0c70022175c008800f01ba082c0068acf00ca158c11f8011062a190422b80d2801f0034032823f0022003c7c18246801f003c00f800d0e3e0904032823f044e00441ac800502161834379802b012e091a015c055005612ac20c906925a216fc26784a28057136c24d802b00f2)) (q (ReplayFast.packedGroup 6 0x12040e48359044e001403580430062001c82c874d013a014c32a803880d7003401380bf082a03bc24081c906b201ac1c1811d00de04a40a187350e721de4412804880d7003401380bf082a083c2b9806901de12040e4822707120a441978053042200e43ad87930f461ddc03583590416040c048830b156204cc15d851c80d7009c20a912300da06440648fc880d300540d440498d0a023415d862d01e9010e2b9800d004e02fc20a848106b2089c105800503ce01ac25d804300921d3482c8211065e0e24034824d0226194c0a18cff0e6a18b43bc80f505761a12035c5550775014e0138415075a0f0c0d391a500a5018612580610511014e09c82b513d100e61bf8d0a804f139401c810f01e21a540138291001a07cc0b7828f14e636ba01cc10f00a600e41c480188073014c0878137034e03c400681f3090201ac4f08a0313da024c1e4831f0f1e083c8918039015101ae087848100fe014c07880bd012a31742a4806a812b003400c848102520f5c09b81a706b20ad462f86530112389c61b814d0cf211fc62a88fd224609141078094815327844f48a03140227ec32984e080a7043c0788019001a0e0c02884810522014c08480a9042e06ec1c1820b03ee09c4223806c8153085c05482990516033c6d740a9849a062a030c23b03ee07d40ad4027801a02a4061806123261a1c0af80270bd202c400c81f500a239fa030c0c30152018461b89e9056a463c62340c380c200340618c37189229c4380861881530b84030800d00a6312c650824b0196069c3b880a9042e30ba065c24b18c2003483c820f042e30bc18f8a86815331841ad81c3009e327c5438d1702521e4c39b817e80df02f44f04061815201bc0658061185a308438086191841018617081ef001a038c8c7806102120ed406b8c9d01a2322a06bc1bf076a0e146858c8918f21e543f48171190d01860068217021206fc17081ef044e082c0028c5f01b227b415b877107ea1d9c122824d0dd61d3c03083b5029a0e643c387890eee1d04186830b02ee18d406b40d9801a038c62a850902120ed439f812b18ad032e53a80cb05c207bc1da814d001a082c534812f042e342c3c78783231e12043b883f5048a0934375839900c30aec03083ae80df0b8419780db019601bc1ad8d988197070c53a406f81b6032c15e83b5029a0014082806f14ea280c32987c51a1648746f181a10f2a1e3c10786d30cfe1ef43c19123073227ec122850708be41e406440cb809e032a037c14d076a036c08282bd000a036408387950f1e068c3de878303420e640ca839d048a141c36886d311fa0cec107907902360ad4037411b98fe032422f4107876a036c53a83cd1a163262082c2bd0ef61de43c2878f073a1b2c1ed8a7481b70af41da814d05c2003411381bf021204a441781a3020a1dec06d87850e7e1b541ce41058f8a0cf462f86cd1a7d036e15e83b5029a1dfc3bd87410eea1e140bb85b7061605241cc40cb857a0ed40a68a751506070c1ad8d170f261e3c3be878307320e7412286d10ee2083c19d40a9994231845438385191900a6014816501ba2762014c00d003202fc05480290187032c105818e817f006400684150216029e0538029800a042c5d88a4717062ebc5d983c707e90066006816500520a440f98019049e01a200cc00d02ca00a4148801903e6082c1218219043601a412681131ea60c943118649085d01a6008828880330594006802905220674240801900d227b44fe8337140501a6014829102ca0034034821707ba094205ecc21056a30aa034c48104e601a4615848118ba0594006802905220044713801900d7177464e4069856a308415a848102520f5c49180f1038e05940068029052207cc113806b0276040c08381050072006461b814d00d209141268daf017a02fc3c387890efa030c0d240bf829a0e6415d8324817b001406d80bd017e075c6fe40c38a121b6408d8c5480d305340e38165001a07cc47e807318aa142406087190e4e3b0403440398496057c01c406b890204a41eb80f1038e059439a87370ef21e0c06181310496057c035829a826304a41eb8019186e0534098871d0176450414f86d122b904c628486d503363152061c6e70be6315428480c10e3a051c0a691c9186d01be2418c5480d70594006823d007336bc0c1402985c212040b2813d00d603c40848039018601bc0148053232602a2014c06d13ca00a2061c00d042e24044ed829f049606d400c834f02fa01b201cc16505c20034375814f042e24041a889a5035e092c09881f50072030a0a7c5f30dce120403580f10212059409e81c705c201bc0c38c551842142406083d7025247140a6814f186e1ebc62c418785c201bc240806b01e2042409e8165001a0ad41e08c2b030e35f409489e50e7e009c623406b890206b41b88165000604f415a806b026e00346a28c2b01c603247cd41af842e2404126843c835b04f41708165000604dc2408c5b13be07bc6668c5680d7059400181a7026e0b8400683c3008231741258e1911fa240433886e718aa01bc610829b0bbe083c0358c56827b05944f6813d07860f045028003133904f6240813d13da0dc47688a00827b04ac4fe40f195f604f44ce406f94c23664078806e83530084110413987820eb409c8afa833b004471340f981f2135a0cdd07111f9) (ReplayFast.packedGroup 6 0x24a04ac00d044e3c247f7808f02de3ffc2ad80951f4e03747a08ffd14320e8204acf09011e05bc7ff855b001a089c0028fc907b215dc3a8876914320ae2049c16f1ffd0246272800e811f023c04880051ffe00bc7d3800d042e2902048c00d011e3ffc01780b30485023e2d58ffd0c1201da046c483236e1b22005c00b1739022e2ad84508113064c0a040858bbe1c0c53e407f994611dc14940778bf601c60028022808f2404126804680472f145e48ba314ce008c0388c1f020101c60148cdb1795008e582800d00fe01c45bd802300ee2e2410b857880ef293c03b8bc880e32c140388bf280ff02bc5ca802907662f2a03bd0fd0fca1cdc7a64071960a00a405b40159aea01da005c185031245dc1058181002a002c0528070802b082c050801480ef2fc41d98be080bb04fc177835b06e630d202cc04f040d00d6272808a8027004c0c64011a3b2055c31383a2801f004400784a7001601740ed8006805b13940e540198ae60062015c02b006a00b4721402b851a3c22013c0a3000d008e27281fd09ca009c08f802b004601fa013c00509ca02241ac800d070602ac0458077004e1394002805901a6083c89180e880ef001404289b8805713941ac8089000a18cc015812d00ee270a015c9bd039e00aa045c0051722293a011c8ff02d6448c014835909ca001408f80e90112031c080808f0fda1e5c69f8b9f148a04240114089800a0482042cb81056a2e2203fc005013d01d60c9808b02e5007e00f8088803308d42aa801880e737d475384451d7500f601e85d680df10dc003406b8872001a034c06914f10186018805d82ea03dc0a2800c8083319c50682b51965009602080e5004a021426e84e90295011e0dd8556808b110421b8f1c807b00a405a402b973e2e845d289bd0b4a2e8a014c00d00ba005c01586bd00524b5c03d8192805300a400b802b0d7a01742728045036a00f40bc4045805201840224029802e00ac35e902f0052011603a801700561ad435c805d02160112014c01700561af481e81930ac6139410585a30052188c18d81b7008e09c42bd800f06a900a601580170d6a1ae402e820b239600a426580448053168c2b186eb0c3a00a40db4061802e00ac2b186b50d7228ac8e58623036e086c0568243062a0e22015c4e500c20174002806f010e139402e806b002e07f43238005040a00ac316820300e601de15a8bc080e7017427289c280df005c02e8647000a081403084e503fa00ac3168ba1137a2e8c23e811880d7001407f406180c23922033c07701310186085805d800613f406e80d50672082c14f851f02f101264608006802f3614272801702a604d2013c983137a012439b8026809326f402489cd0fca45f408588fb00b90126329836d0a720dd408089b7023a01844e284df21fa1f943be8821009101861b685390202056427c806709aa018424289c3055a43f2033c36d02521bfc34889bb076634a2030c539020213e40ac84d5090a270c17292010d4e382c3e7405d939203a408b80b880a739742fd8e5e80a3153c0669250808717ec02b4039800a0172014c21b1ee60712010c0fd0041009e0e4848c804304040ec809680334acc2c4401585d20032003c007000a2ecc00a80191706042c523802917360594088831e802b013c00a800f0c110066003810b001a085c14f81b500320d5c15d829b048a06ac00a89d902ca00145238b9b03920e0c5ba8bb306b200845da83c3244e1e4c3c787770f06267c5b2810302122e3c08082cf221e00dc123402185361c240758581211500660038015001a085c4ec8165000a26fc5d98b9b07062dd436f8bab1b122ed40a9908a802b001c085800d002a029c00c4015800e00140068015170605148ba88d3236a484200ac007000a2ecc5238baf23ce475402e4007800e317c0138015017e013c0088015004e182405f40158042003400a85330a8606ec0b0823b049e0a242e28088802b001c0108c61004e00340218015082a01444f680391842018461b805318b500e6003802118c200340a28a7517ce340462b40158086003401c8015000e00846308027024648446b98c5b1c3230dc0298c2101c6085c0a283f9083629d45f3804120d21a7c957808480a70d845f381f301a629d2021c027082a043c0038027082a003427980728073001c01385e90be602fc0288c5f082a01cc0038c5b001a009c2f480bf082a001c62e86e71c320084653804103e60e0c24080d3184100860038027001a316c8c780bf00a20d6403389ed02da073c01088e10c5a317c1018c56804300348c7800718b6019c0b68c5d0072308400a804318bd005600a802101f1010e0038c5b001a019c4f681cf0086083c3b98a748087001c0138c5b0e06469461b8503224629e414f8c5509f602ec2ef8c5902a219fc1c88a74807300348c78007004e316c033816d13da317438191a5186e0f54071821718aa01a453c8481018213ec62c8151157e315a003c0070063013c0874007804e003405f8359082a12040e480ef000e00c41c1806f23ea04a48dd4031800e003401380bf082a0e2414880e3042e014c0648f38800f003401380bf082a00c41c1806f000e03bc38084810392026a018c007004e02fc20a80ef090207241ac829100a600e43c988210cd6178431681a700a23612003c00d004e02fc20a80ef0e02))) (q (q (ReplayFast.packedGroup 5 0x314201dc0091aea0f0c27483b70b5e30e401d901d011a13e42028c3a8023008400681f704fe055c0084021807e015c0af80090106089c0104011802202548ca821b08b9010e03e80568073010c0278acb007200245f880c117ce2fbc38180ec809f016c0428039089e002427c804e810b010c0048bf1007211d452c8bef19a21f943e580850806113c0278159010e134a01cc00917e2010c01c847b17cd00e65f78be900b600245f8804314b20acc01c8b2a810f12149008bea809f010c5f68bf117ce2fa408a87b90fc212b45f7403d80fa203a01cc0e323ce2f4200ec0390079004e00e80128043049c010401f800a04940278029001a089c0b7803900a6007c0038087000201442218400809f05bc027400b83a20384079800a80f33c1c03c40478416011a045c4e5160500f6272803c803f139400f404189ca0102044c4e502a9021e272808681071394130408189ca032203dc4e519cd01d6272819680df082c29f406b8416144a030c4e52511016610584ca80af1394058405389ca02d2026c4e5139d012e27289dc808713944e8403b89ca279a018c4e513d500ae27289f8804f3f847e6802b004e3fa2015cfe100de3f32013c07b00d638ea00cc16701060b846a3841c801f422404587530a5603ea000c001001e381a004c0390c11000600682411c5200ec11380050002006452880090ace415c71b82e102d1006600682411c5207cc018816f00a6328a000c001094e00040488026800300640008e431bea00ac0218e2907020db40cc8e151cba04347274043805e009a015c00d094a006400082410011003e0028e5d1c861394727804300ae397c2fa800f02de007c0444019800201647148e431c0e0de42634001800200ac73280188057000472e8e431c5200ac0cc8e150ae608c486587fb20b2393c026833106be388418c805a805700147148e071c86397411b8553005607b43a78711245e393a000c00101560066006802b1c0e00bc72e823f145238540298018800339747218e610aba38a403a8e0703323854118804b0ff6200c40090590f46202c1e98df5093e01841f8835f0002020203ace431cc20bfc11b89491c9d018673085111cb1016672e802f011e397a027c5d7007305bc8ea803902de00bc027856500b2001c54f85a100c234ca027c04f001e025c0158075001a057411380510bea00bc25283f104d61e7422d87111e8d025e0b7804f04b501d60b7804f04b605bc027800f00e902561258ecd1c31011e0fa81f7042e011a045c2790d4a022a049c22700a20964799408f8c120a3c03b4051801a3fbc04a8ffd0ae2023c113823d1e8206f482c87fb00a2) (ReplayFast.packedGroup 4 0xcc013855307e21e843ce880b0e22004c015d023002e02ac7dd401786022aac332901a8027111421580010022008c055808900a616d41199019002e1994009402980220222013c01f1d7200cc810855d07a61e943ab80271e3e031400281f0804f00ac0008029004d00ae0088024804f408475c83d30f3e202480f827d004d00a60008cf51b5a01cc6dd844507a640443ce8711019a49f200ec16f003900260048076804b002403840238012008a010c009006900560048080802700246654011802200a4030801104fe00fc21380591aed0046004800d03e60a1400380110026090403f82d8802700340fb827f007e004c2168046802702ac00480130022001c00681f3050a005401285af14c20082012ca551f41005600480130022001c00681f3007e0a140128a610b5e3f8a009c011000e00340f9803f050a0054009805d004b36e412b84f900850056006802504760052012c011000e00340f9828500ba008601e8db8802b004400681f3050a004c003817b00ba36e2009cdb5001900460048021014a001c00681f304fe00fc142801111fa004c203806b01ca020402780250056005401d803907660ad4026402b80120104018802b07b20eb474182b5009500ae0048c75005631ac202808c809f13e424a80de806300246218031056a)) (q (ReplayFast.packedGroup 3 0x2c000801f1969003e03c80750089002e005849f1e35002e00f8f230c2601442538f1d1e42011435180511e46067c170800a800301447918f1f0aa239c41e987a10f3a202c3888017000200bc77540019ce23c8c1e9879d0e223c7c2a88f2100021a9418380630a4a058a000c001001e009412c82f51df5003e00280270aa600040098b530f3a1c443d0880b0056004c0008033004e4b0429180cd0a15000675d801b001e00a40028023002200043ff879f101209f40364029801e006c75d82971ce201b484482790b61003e00d8ebb00260a5c73880e1001e01b2009c03100262db40148072806300140b780228027) (q (ReplayFast.packedGroup 2 0xa742b78002801300140248007021616fc8ea829b053a0814001c23f00c900060068003001200440498000801300dc045807b00cd000e8ea801480030034003800b0002017c78f815d00a2007479080790012003c022807d005a01bc0018e7101ce0062005c051044e3c7c788802f01ba32d402a8ece8003) (ReplayFast.packedGroup 1 0x1a0004001816f00920a3c11e80688007000400f800500120124003810b004216fc8ea81450536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28666 : (runProg 6 (evenMask 217) (s28666,get4 s28666 0) p28666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h68 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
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
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s28666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R (R Z7753 u98 98) u104 104),(R u1 Z3 1)⟩,⟨Z908,(R Z4873 u102 102),Z908,Z908⟩,⟨(R Z1789 u36 36),(R Z5558 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u24 Z2878 24),(R Z6907 u98 98),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4068 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1109,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1109,Z1109⟩,⟨(R Z2052 u36 36),(R (R Z5794 u102 102) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4416 u124 124),Z455,Z455⟩,⟨Z1304,(R Z5166 u107 107),Z1304,Z1304⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z4734 u76 76),Z702,Z702⟩,⟨Z1414,(R Z5341 u96 96),Z1414,Z1414⟩,⟨Z2652,(R Z6456 u98 98),Z2652,Z2652⟩,⟨Z3579,(R Z7571 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7831 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R u87 Z960 87),(R Z4907 u76 76),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1925,(R (R Z5599 u96 96) u102 102),Z1925,Z1925⟩,⟨(R u113 Z2946 113),(R Z6964 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z4124,Z275,Z275⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5056 u76 76) u124 124),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u106 Z2168 106),(R (R Z5816 u102 102) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3191,(R (R Z7125 u94 94) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4518 u96 96) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1330,(R Z5204 u112 112),Z1330,Z1330⟩,⟨(R u49 Z2511 49),Z6176,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7276 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),(R Z4766 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1490,(R (R Z5369 u96 96) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2732 113),(R Z6528 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z7641 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3894,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u68 Z1010 68),(R Z4939 u76 76),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1941,(R (R Z5661 u96 96) u124 124),Z1941,Z1941⟩,⟨(R u106 Z3001 106),(R Z6993 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4208,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,(R Z5084 u112 112),Z1260,Z1260⟩,⟨Z2304,Z5867,Z2304,Z2304⟩,⟨(R Z3225 u94 94),(R Z7170 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4609 u102 102),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1367,(R Z5256 u124 124),Z1367,Z1367⟩,⟨(R u113 Z2533 113),(R Z6252 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z7355 u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z4791,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1512,(R Z5405 u107 107),Z1512,Z1512⟩,⟨Z2779,(R Z6600 u99 99),Z2779,Z2779⟩,⟨Z3690,Z7683,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4016 u102 102),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u24 Z1080 24),(R Z4976 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2002,(R (R Z5724 u96 96) u102 102),Z2002,Z2002⟩,⟨Z3075,(R Z7021 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u68 Z380 68),(R Z4300 u112 112),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1288,Z5135,Z1288,Z1288⟩,⟨Z2352,Z6036,Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7220 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4684 u107 107),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1398,(R Z5288 u112 112),Z1398,Z1398⟩,⟨(R u49 Z2551 49),(R Z6340 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,(R Z7431 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4829 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5529,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2820 63),Z6696,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3758,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R (R Z7767 u98 98) u116 116),(R u1 Z7 1)⟩,⟨Z913,Z4880,Z913,Z913⟩,⟨Z1879,(R Z5574 u107 107),Z1879,Z1879⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6914 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z244,(R (R Z4080 u76 76) u96 96),Z244,Z244⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5032 u76 76) u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2096,(R (R Z5804 u102 102) u107 107),Z2096,Z2096⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,(R Z4456 u112 112),Z471,Z471⟩,⟨Z1308,Z5186,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7250 u98 98) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,(R (R Z4740 u76 76) u96 96),Z715,Z715⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5349,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2669,Z6480,Z2669,Z2669⟩,⟨Z3595,(R (R Z7585 u94 94) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u24 Z971 24),(R (R Z4917 u76 76) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1929,(R (R Z5621 u102 102) u112 112),Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R Z6975 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z285,Z4144,Z285,Z285⟩,⟨(R u24 Z1196 24),(R Z5064 u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5830 u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3197,(R Z7133 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4536 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1337 u94 94),Z5222,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2517 49),(R Z6196 u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3394,(R Z7291 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z743 79),(R Z4773 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5382 u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2745 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R Z7648 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3950 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1048,(R Z4944 u76 76),Z1048,Z1048⟩,⟨Z1945,(R (R Z5678 u102 102) u124 124),Z1945,Z1945⟩,⟨(R u106 Z3011 106),(R Z6999 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4240 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1267,Z5103,Z1267,Z1267⟩,⟨Z2318,(R (R Z5871 u112 112) u124 124),Z2318,Z2318⟩,⟨(R Z3229 u94 94),(R Z7177 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4617 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1375,(R (R Z5262 u96 96) u107 107),Z1375,Z1375⟩,⟨(R u113 Z2539 113),Z6272,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3465,(R (R Z7363 u99 99) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),Z4796,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1516,(R Z5415 u124 124),Z1516,Z1516⟩,⟨Z2790,(R Z6620 u116 116),Z2790,Z2790⟩,⟨Z3716,(R (R (R Z7690 u94 94) u98 98) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4030,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1086,(R (R Z4982 u76 76) u102 102),Z1086,Z1086⟩,⟨(R Z2029 u99 99),(R (R Z5740 u96 96) u107 107),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3094 u44 44),Z7040,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,(R Z5140 u96 96),Z1292,Z1292⟩,⟨Z2362,Z6056,Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R Z7228 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z678,Z4698,Z678,Z678⟩,⟨Z1402,(R (R Z5308 u112 112) u124 124),Z1402,Z1402⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6408 u94 94),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3547,(R Z7436 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z885,(R Z4840 u102 102),Z885,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5534 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6704 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3762,(R (R Z7730 u94 94) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R (R Z7780 u99 99) u104 104),(R u1 Z18 1)⟩,⟨(R Z939 u23 23),(R Z4893 u107 107),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1894,Z5580,Z1894,Z1894⟩,⟨Z2912,(R Z6922 u98 98),Z2912,Z2912⟩⟩,⟨⟨Z263,(R (R Z4098 u76 76) u107 107),Z263,Z263⟩,⟨(R u87 Z1167 87),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2108 u42 42),(R Z5808 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7115 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4484,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1316,Z5194,Z1316,Z1316⟩,⟨Z2469,(R Z6144 u104 104),Z2469,Z2469⟩,⟨Z3320,(R (R Z7258 u99 99) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4749 u76 76) u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨(R Z2673 u36 36),(R (R Z6496 u94 94) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3615,(R Z7617 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R Z4923 u76 76),Z979,Z979⟩,⟨Z1933,(R Z5647 u112 112),Z1933,Z1933⟩,⟨Z2976,(R (R Z6982 u94 94) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z295 u102 102),(R Z4168 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1200 24),(R Z5071 u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2210 u44 44),(R Z5835 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3201,(R Z7145 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4544 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1343,(R Z5233 u124 124),Z1343,Z1343⟩,⟨(R u113 Z2525 113),Z6212,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7332 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z4781,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1503,(R Z5387 u102 102),Z1503,Z1503⟩,⟨Z2768,(R Z6564 u98 98),Z2768,Z2768⟩,⟨Z3668,(R Z7660 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3980,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1057,(R (R Z4950 u76 76) u124 124),Z1057,Z1057⟩,⟨Z1978,Z5706,Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z7009 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4268,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7185 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4634 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1389 u95 95),(R (R Z5266 u96 96) u124 124),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R (R Z7380 u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),(R Z4815 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1520,(R Z5510 u96 96),Z1520,Z1520⟩,⟨(R Z2800 u102 102),(R Z6640 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3733,(R (R Z7696 u94 94) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1090 24),(R (R Z4993 u76 76) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2038,(R (R Z5749 u96 96) u112 112),Z2038,Z2038⟩,⟨Z3124,(R Z7046 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4388 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R Z5147 u96 96),Z1296,Z1296⟩,⟨(R Z2369 u42 42),Z6072,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7236,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z689,(R Z4712 u112 112),Z689,Z689⟩,⟨Z1406,Z5328,Z1406,Z1406⟩,⟨(R u49 Z2597 49),(R Z6424 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R (R Z7446 u98 98) u104 104),Z3560,Z3560⟩⟩,⟨⟨Z889,(R (R Z4853 u96 96) u107 107),Z889,Z889⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5539 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6890 u94 94),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3767,(R (R Z7741 u98 98) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R Z7802 u104 104),(R u65 Z23 65)⟩,⟨(R u87 Z949 87),(R Z4901 u124 124),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1919 u102 102),(R Z5584 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),Z6930,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z270,(R Z4110 u76 76),Z270,Z270⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5051 u76 76) u112 112),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2135 u107 107),(R (R (R Z5812 u102 102) u112 112) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3184,(R Z7120 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z502,Z4502,Z502,Z502⟩,⟨Z1323,(R Z5199 u102 102),Z1323,Z1323⟩,⟨Z2478,(R Z6160 u116 116),Z2478,Z2478⟩,⟨Z3327,Z7270,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4756,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1468,Z5362,Z1468,Z1468⟩,⟨(R u49 Z2712 49),(R Z6520 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3620,(R Z7635 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z988 24),(R (R Z4933 u76 76) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1937,(R Z5655 u96 96),Z1937,Z1937⟩,⟨(R Z2989 u42 42),(R Z6988 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z299 u102 102),Z4180,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 (R Z1204 u23 23) 24),(R Z5079 u102 102),(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2300,(R (R Z5857 u107 107) u112 112),Z2300,Z2300⟩,⟨Z3214,(R (R Z7155 u104 104) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z577,(R Z4592 u102 102),Z577,Z577⟩,⟨Z1362,(R Z5245 u124 124),Z1362,Z1362⟩,⟨(R u113 Z2529 113),Z6232,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R (R Z7346 u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),Z4786,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1508,(R Z5393 u112 112),Z1508,Z1508⟩,⟨Z2775,(R Z6580 u99 99),Z2775,Z2775⟩,⟨Z3680,(R (R Z7670 u104 104) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z4968 u76 76) u96 96),Z1076,Z1076⟩,⟨Z1990,(R (R Z5720 u96 96) u102 102),Z1990,Z1990⟩,⟨(R u127 Z3057 127),(R Z7016 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4280 u102 102),Z353,Z353⟩,⟨Z1283,(R Z5118 u102 102),Z1283,Z1283⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z7195 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4640,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1394,(R (R Z5281 u102 102) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z6316 u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7397,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4823,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u24 Z1617 24),Z5520,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2804 u102 102),(R Z6664 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3739,(R (R Z7709 u94 94) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4052 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R (R Z5009 u76 76) u96 96),Z1094,Z1094⟩,⟨Z2045,(R (R Z5790 u102 102) u107 107),Z2045,Z2045⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4408 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1300,(R (R Z5161 u102 102) u112 112),Z1300,Z1300⟩,⟨(R u106 Z2381 106),Z6096,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3267 63),(R Z7240 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z4726,Z693,Z693⟩,⟨Z1410,(R Z5336 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2610 49),Z6444,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7472 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z904,(R Z4858 u96 96),Z904,Z904⟩,⟨Z1784,(R Z5554 u102 102),Z1784,Z1784⟩,⟨Z2871,Z6901,Z2871,Z2871⟩,⟨Z3774,(R (R Z7748 u98 98) u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R Z7758 u98 98),(R u1 Z4 1)⟩,⟨Z910,(R (R Z4874 u102 102) u124 124),Z910,Z910⟩,⟨Z1871,Z5561,Z1871,Z1871⟩,⟨Z2880,(R Z6908 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),(R Z4072 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R (R Z5026 u76 76) u102 102),Z1112,Z1112⟩,⟨(R Z2053 u36 36),(R Z5795 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3152 127),(R Z7096 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,Z4420,Z459,Z459⟩,⟨Z1305,(R Z5178 u107 107),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7246 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,(R Z4735 u76 76),Z706,Z706⟩,⟨Z1422,(R Z5343 u102 102),Z1422,Z1422⟩,⟨Z2656,(R Z6460 u99 99),Z2656,Z2656⟩,⟨Z3589,(R Z7575 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7832 u104 104),(R u65 Z30 65)⟩,⟨(R u87 Z961 87),(R (R Z4910 u76 76) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1926,(R Z5605 u96 96),Z1926,Z1926⟩,⟨(R u113 Z2947 113),(R Z6971 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z276,Z4128,Z276,Z276⟩,⟨(R u24 Z1193 24),Z5057,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2172 106),(R (R Z5824 u107 107) u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3194,(R Z7126 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z4519 u96 96) u102 102),Z512,Z512⟩,⟨Z1334,Z5205,Z1334,Z1334⟩,⟨(R u49 Z2514 49),Z6184,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7277 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z736 15),Z4767,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5370 u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2733 113),(R Z6532 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7642 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z3898 u76 76),Z88,Z88⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4940 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1942,(R Z5662 u96 96),Z1942,Z1942⟩,⟨(R u106 Z3008 106),(R (R Z6994 u98 98) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4212 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1262,Z5085,Z1262,Z1262⟩,⟨Z2313,(R Z5868 u124 124),Z2313,Z2313⟩,⟨(R Z3226 u94 94),(R Z7171 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4610 u102 102),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1369,Z5257,Z1369,Z1369⟩,⟨(R u113 Z2534 113),(R Z6256 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R Z7359 u98 98) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z4793 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1513,Z5409,Z1513,Z1513⟩,⟨Z2781,(R Z6604 u104 104),Z2781,Z2781⟩,⟨Z3697,(R Z7685 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4018,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1081,(R (R Z4977 u76 76) u124 124),Z1081,Z1081⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5728 u96 96) u112 112),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3082,Z7032,Z3082,Z3082⟩⟩,⟨⟨(R u68 Z390 68),Z4302,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1289,(R Z5136 u124 124),Z1289,Z1289⟩,⟨Z2356,Z6040,Z2356,Z2356⟩,⟨(R u127 Z3251 127),Z7225,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4688 u107 107) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1399,Z5289,Z1399,Z1399⟩,⟨(R u113 Z2572 113),Z6344,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,Z7432,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4835,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5530 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R (R Z7716 u94 94) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z7768 u98 98),(R u1 Z8 1)⟩,⟨Z914,(R Z4881 u124 124),Z914,Z914⟩,⟨Z1885,(R Z5577 u112 112),Z1885,Z1885⟩,⟨(R (R Z2909 u88 88) u104 104),Z6915,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z247,(R (R Z4086 u76 76) u102 102),Z247,Z247⟩,⟨(R Z1125 u88 88),(R Z5033 u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2104 u42 42),(R (R (R Z5805 u102 102) u107 107) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7107 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z473,Z4458,Z473,Z473⟩,⟨Z1309,(R (R Z5188 u112 112) u124 124),Z1309,Z1309⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7254 u98 98) u116 116),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4742 u76 76) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5350 u124 124),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R Z2670 u36 36),(R Z6484 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3596,(R Z7586 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R (R Z4919 u76 76) u124 124),Z974,Z974⟩,⟨Z1930,(R Z5622 u102 102),Z1930,Z1930⟩,⟨Z2961,Z6978,Z2961,Z2961⟩⟩,⟨⟨Z287,(R Z4148 u96 96),Z287,Z287⟩,⟨(R u24 Z1197 24),Z5065,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5832 u112 112),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3198,(R Z7136 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4538 u96 96) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1339 u94 94),(R Z5224 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6200 u99 99),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7292,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4775 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1499 u95 95),(R (R Z5384 u102 102) u107 107),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2753,(R Z6548 u98 98),Z2753,Z2753⟩,⟨Z3651,(R (R Z7649 u98 98) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3958 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 Z1051 87),(R Z4947 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1946,(R Z5679 u102 102),Z1946,Z1946⟩,⟨(R Z3013 u124 124),(R Z7000 u98 98),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4244,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1268,(R Z5104 u96 96),Z1268,Z1268⟩,⟨Z2319,(R Z5872 u124 124),Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z7178 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4620 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1376,(R Z5263 u96 96),Z1376,Z1376⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7370 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R Z4797 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1517,Z5416,Z1517,Z1517⟩,⟨Z2792,Z6624,Z2792,Z2792⟩,⟨Z3719,(R (R Z7693 u94 94) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R Z4034 u112 112),Z194,Z194⟩,⟨(R u24 Z1087 24),(R Z4988 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2032,(R Z5746 u96 96),Z2032,Z2032⟩,⟨(R Z3095 u44 44),Z7041,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1293,(R (R Z5144 u96 96) u112 112),Z1293,Z1293⟩,⟨Z2363,(R Z6060 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3257 127),(R Z7231 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R Z4704 u124 124),Z682,Z682⟩,⟨Z1403,(R Z5310 u124 124),Z1403,Z1403⟩,⟨Z2594,(R Z6412 u98 98),Z2594,Z2594⟩,⟨Z3551,(R (R Z7437 u94 94) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z886,Z4848,Z886,Z886⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5536 u96 96) u107 107),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),(R Z6708 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R (R Z7731 u94 94) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R Z7799 u104 104),(R u65 Z19 65)⟩,⟨(R Z940 u23 23),(R Z4898 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1896,(R Z5581 u112 112),Z1896,Z1896⟩,⟨(R u49 Z2920 49),Z6924,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z265,(R (R Z4100 u76 76) u107 107),Z265,Z265⟩,⟨(R u87 Z1168 87),(R (R Z5047 u76 76) u112 112),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u106 Z2115 106),(R (R Z5809 u102 102) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3175,Z7117,Z3175,Z3175⟩⟩,⟨⟨Z491,(R Z4492 u107 107),Z491,Z491⟩,⟨Z1317,Z5195,Z1317,Z1317⟩,⟨(R Z2475 u44 44),Z6148,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z7263 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u94 94),(R Z4750 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1452,(R Z5359 u112 112),Z1452,Z1452⟩,⟨Z2700,(R (R Z6500 u94 94) u99 99),Z2700,Z2700⟩,⟨Z3616,(R Z7630 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z981 24),(R Z4924 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1934,(R Z5650 u124 124),Z1934,Z1934⟩,⟨Z2978,(R (R Z6983 u94 94) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R Z296 u102 102),Z4172,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1201 24),Z5072,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2212 u44 44),Z5836,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3203,Z7148,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4546 u96 96) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1344,(R Z5236 u96 96),Z1344,Z1344⟩,⟨(R u113 Z2526 113),Z6220,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7340 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),(R Z4782 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1504,(R (R Z5388 u102 102) u124 124),Z1504,Z1504⟩,⟨Z2769,(R Z6568 u98 98),Z2769,Z2769⟩,⟨Z3671,Z7665,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3986,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1063 87),(R Z4951 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1983,(R Z5707 u124 124),Z1983,Z1983⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4269 u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1277,(R Z5113 u124 124),Z1277,Z1277⟩,⟨Z2343,(R Z5918 u99 99),Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z7186,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4636 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1390 u95 95),(R Z5267 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2544 49),Z6304,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7381 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z786 79),(R Z4817 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5512 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2801,(R (R Z6644 u104 104) u116 116),Z2801,Z2801⟩,⟨Z3735,(R (R Z7704 u94 94) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4044 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1091 24),(R (R Z5000 u76 76) u124 124),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2039,(R (R Z5750 u96 96) u124 124),Z2039,Z2039⟩,⟨(R u63 Z3125 63),Z7049,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4392,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1297,(R Z5157 u102 102),Z1297,Z1297⟩,⟨(R Z2370 u42 42),Z6080,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3264,Z7237,Z3264,Z3264⟩⟩,⟨⟨Z690,(R (R Z4716 u112 112) u124 124),Z690,Z690⟩,⟨Z1407,(R Z5329 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2598 49),Z6428,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R (R Z7450 u98 98) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z901,(R (R Z4855 u96 96) u112 112),Z901,Z901⟩,⟨(R Z1737 u42 42),(R (R Z5540 u96 96) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6891 u98 98),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3769,(R Z7744 u98 98),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7815 u116 116),(R u65 Z24 65)⟩,⟨(R u87 Z950 87),Z4902,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1920 u102 102),Z5585,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6935 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z271,(R Z4112 u76 76),Z271,Z271⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5813 u102 102) u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3186,(R (R Z7121 u94 94) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u106 Z503 106),Z4504,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1324,Z5200,Z1324,Z1324⟩,⟨(R Z2479 u44 44),Z6164,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,(R Z7272 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),(R Z4757 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1469,(R (R Z5364 u96 96) u102 102),Z1469,Z1469⟩,⟨(R u49 Z2719 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R Z7636 u94 94) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z998,(R Z4934 u76 76),Z998,Z998⟩,⟨Z1938,(R Z5658 u96 96),Z1938,Z1938⟩,⟨(R Z2990 u42 42),(R (R Z6989 u94 94) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z300,(R Z4184 u124 124),Z300,Z300⟩,⟨Z1235,Z5080,Z1235,Z1235⟩,⟨Z2301,(R Z5863 u112 112),Z2301,Z2301⟩,⟨Z3217,(R Z7156 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4600 u102 102) u107 107),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1363,(R Z5247 u96 96),Z1363,Z1363⟩,⟨(R u113 Z2530 113),Z6236,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R (R Z7350 u94 94) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4787,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1509,Z5394,Z1509,Z1509⟩,⟨Z2776,(R Z6588 u99 99),Z2776,Z2776⟩,⟨Z3684,(R Z7671 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4006 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z1077 24),(R (R Z4970 u76 76) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1998,(R (R (R Z5721 u96 96) u102 102) u112 112),Z1998,Z1998⟩,⟨(R u127 Z3062 127),(R Z7018 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4284,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1285,(R Z5127 u96 96),Z1285,Z1285⟩,⟨Z2348,Z5938,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7200,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4644 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1395,(R Z5282 u102 102),Z1395,Z1395⟩,⟨(R u49 Z2548 49),Z6320,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,Z7421,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4824 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5521 u96 96),Z1629,Z1629⟩,⟨(R Z2805 u102 102),Z6668,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3741,(R Z7710 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4056 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1095,Z1095⟩,⟨Z2046,(R Z5791 u102 102),Z2046,Z2046⟩,⟨(R u63 Z3136 63),Z7067,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4413 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1301,(R Z5162 u102 102),Z1301,Z1301⟩,⟨Z2384,Z6100,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R Z7241 u94 94) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨Z1411,Z5337,Z1411,Z1411⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,(R Z7486 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z905,(R Z4868 u102 102),Z905,Z905⟩,⟨Z1785,(R (R Z5555 u102 102) u112 112),Z1785,Z1785⟩,⟨(R u24 Z2872 24),Z6902,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3793,(R (R Z7750 u98 98) u104 104),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R Z7764 u98 98),(R u1 Z5 1)⟩,⟨Z911,(R Z4875 u102 102),Z911,Z911⟩,⟨Z1873,(R Z5562 u112 112),Z1873,Z1873⟩,⟨(R (R Z2906 u104 104) u116 116),Z6909,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4076 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1121,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1121,Z1121⟩,⟨Z2083,(R (R Z5802 u102 102) u107 107),Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z7100 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R Z4426 u96 96),Z460,Z460⟩,⟨Z1306,(R (R Z5179 u107 107) u112 112),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6124,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7247 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,(R Z4737 u76 76),Z708,Z708⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z5346 u107 107),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2665,Z6464,Z2665,Z2665⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R Z7852 u116 116),(R u65 Z32 65)⟩,⟨Z967,(R (R Z4912 u76 76) u102 102),Z967,Z967⟩,⟨Z1927,(R (R Z5606 u96 96) u124 124),Z1927,Z1927⟩,⟨(R u113 Z2953 113),(R Z6972 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z281,Z4136,Z281,Z281⟩,⟨(R u24 Z1194 24),Z5061,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5828 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3195,(R Z7127 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4520 u96 96) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1335 u94 94),(R Z5206 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2515 49),Z6188,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7288,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),Z4768,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5371 u96 96) u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2738 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7644 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R (R Z4941 u76 76) u96 96),Z1023,Z1023⟩,⟨Z1943,(R (R Z5676 u102 102) u112 112),Z1943,Z1943⟩,⟨Z3009,(R Z6997 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z318 15),(R Z4220 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1264,(R Z5086 u124 124),Z1264,Z1264⟩,⟨Z2316,(R (R Z5869 u112 112) u124 124),Z2316,Z2316⟩,⟨(R Z3227 u94 94),Z7172,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4612 u102 102),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1370,(R (R Z5259 u96 96) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2535 113),(R Z6260 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7360 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),Z4794,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1514,(R Z5412 u112 112),Z1514,Z1514⟩,⟨Z2783,Z6608,Z2783,Z2783⟩,⟨Z3701,(R Z7686 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4020,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1082,(R Z4978 u76 76),Z1082,Z1082⟩,⟨(R Z2027 u104 104),(R Z5729 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3086,(R Z7034 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4303,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1290,Z5137,Z1290,Z1290⟩,⟨Z2357,Z6044,Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z7226,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4692 u107 107),Z669,Z669⟩,⟨Z1400,(R Z5300 u107 107),Z1400,Z1400⟩,⟨(R u113 Z2574 113),Z6348,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3525,(R (R Z7434 u94 94) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4836 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6701 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7717 u94 94) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R (R Z7769 u99 99) u104 104),(R u1 Z9 1)⟩,⟨Z915,Z4882,Z915,Z915⟩,⟨Z1892,Z5578,Z1892,Z1892⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6916,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z260,(R (R Z4088 u76 76) u102 102),Z260,Z260⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5034 u76 76) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2105 u42 42),(R (R Z5806 u102 102) u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7111 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4464 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1311,(R Z5189 u112 112),Z1311,Z1311⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6136 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7255 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z719,(R (R Z4747 u76 76) u112 112),Z719,Z719⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5352 u96 96),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R Z2671 u36 36),Z6488,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3613,(R Z7587 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z975 24),(R Z4920 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1931,(R (R Z5623 u102 102) u124 124),Z1931,Z1931⟩,⟨Z2965,(R Z6979 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z290,(R Z4156 u102 102),Z290,Z290⟩,⟨(R u24 Z1198 24),(R Z5069 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2203,(R (R Z5833 u112 112) u124 124),Z2203,Z2203⟩,⟨Z3199,(R Z7141 u99 99),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4540 u96 96) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1340 u94 94),(R Z5226 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2520 49),Z6204,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3412,(R Z7296 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),Z4776,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1501,(R Z5385 u102 102),Z1501,Z1501⟩,⟨Z2756,(R Z6556 u98 98),Z2756,Z2756⟩,⟨Z3661,(R Z7650 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1052 87),(R (R Z4948 u76 76) u112 112),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨(R u63 Z3019 63),(R Z7001 u99 99),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4248 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1271,(R Z5106 u102 102),Z1271,Z1271⟩,⟨Z2330,Z5882,Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7180,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4628 u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1381,(R (R Z5264 u96 96) u112 112),Z1381,Z1381⟩,⟨Z2541,(R Z6284 u116 116),Z2541,Z2541⟩,⟨Z3488,(R Z7374 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z4798,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1518,(R Z5417 u124 124),Z1518,Z1518⟩,⟨Z2794,Z6628,Z2794,Z2794⟩,⟨Z3722,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4036 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1088 24),(R (R Z4989 u76 76) u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2033,(R (R Z5747 u96 96) u112 112),Z2033,Z2033⟩,⟨(R Z3096 u44 44),(R Z7042 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4312,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,(R Z5145 u96 96),Z1294,Z1294⟩,⟨Z2364,(R Z6064 u98 98),Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7234,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z684,Z4708,Z684,Z684⟩,⟨Z1404,Z5311,Z1404,Z1404⟩,⟨(R u49 Z2595 49),(R Z6416 u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,(R (R Z7441 u94 94) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z887,(R (R Z4850 u96 96) u102 102),Z887,Z887⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5537 u96 96),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6712,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3764,(R Z7732 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R (R Z7800 u104 104) u116 116),(R u65 Z20 65)⟩,⟨Z941,(R (R Z4899 u112 112) u124 124),Z941,Z941⟩,⟨Z1897,(R (R Z5582 u112 112) u124 124),Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6925 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z267,(R Z4104 u76 76),Z267,Z267⟩,⟨(R u87 Z1171 87),(R (R Z5049 u76 76) u124 124),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u106 Z2116 106),(R Z5810 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3177,(R (R Z7118 u94 94) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z492 106),Z4496,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,Z5196,Z1318,Z1318⟩,⟨(R Z2476 u44 44),Z6153,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R Z7265 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u94 94),Z4752,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1464,Z5360,Z1464,Z1464⟩,⟨(R u49 Z2706 49),(R Z6504 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R Z7633 u94 94) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z983 24),(R (R Z4926 u76 76) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1935,(R Z5652 u124 124),Z1935,Z1935⟩,⟨Z2980,(R Z6984 u94 94),Z2980,Z2980⟩⟩,⟨⟨(R Z297 u102 102),(R Z4176 u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1202 24),Z5076,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2214 u44 44),(R Z5837 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3208,(R Z7152 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4548 u96 96) u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1355,(R Z5238 u102 102),Z1355,Z1355⟩,⟨(R u113 Z2527 113),(R Z6224 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7341,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),Z4783,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1506,(R Z5389 u102 102),Z1506,Z1506⟩,⟨Z2773,(R Z6572 u99 99),Z2773,Z2773⟩,⟨Z3672,(R Z7667 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3996,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1064 87),(R Z4966 u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1984,(R (R Z5717 u96 96) u102 102),Z1984,Z1984⟩,⟨(R u63 Z3031 63),(R Z7013 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4271 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5114,Z1280,Z1280⟩,⟨Z2344,Z5922,Z2344,Z2344⟩,⟨(R u63 Z3239 63),Z7187,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4637,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1392 u95 95),(R Z5277 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2545 49),(R Z6308 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7382 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4818,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5518,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2802 u102 102),(R Z6652 u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3737,(R (R Z7705 u94 94) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1092 24),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2040,(R Z5751 u96 96),Z2040,Z2040⟩,⟨(R u63 Z3126 63),Z7052,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4400 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,(R (R Z5159 u102 102) u107 107),Z1298,Z1298⟩,⟨(R Z2373 u42 42),Z6088,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3265 63),(R (R Z7238 u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R Z4720 u112 112),Z691,Z691⟩,⟨Z1408,(R Z5331 u102 102),Z1408,Z1408⟩,⟨(R u49 Z2606 49),Z6436,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3564,(R Z7451 u98 98),Z3564,Z3564⟩⟩,⟨⟨Z902,(R Z4856 u96 96),Z902,Z902⟩,⟨Z1782,(R Z5541 u96 96),Z1782,Z1782⟩,⟨Z2859,(R Z6894 u104 104),Z2859,Z2859⟩,⟨Z3771,(R (R Z7745 u98 98) u116 116),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7828 u104 104),(R u65 Z25 65)⟩,⟨Z951,(R Z4903 u124 124),Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z5586 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6943 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z272,(R (R Z4116 u76 76) u124 124),Z272,Z272⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5053 u76 76) u112 112),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5814 u102 102) u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3187,(R Z7122 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u106 Z504 106),(R Z4508 u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1328,(R Z5202 u107 107),Z1328,Z1328⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3345,(R Z7274 u104 104),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z731 15),(R Z4759 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1470,(R Z5365 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2727 113),(R Z6525 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R Z7639 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u68 Z999 68),(R (R Z4935 u76 76) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R (R Z5659 u96 96) u112 112),Z1939,Z1939⟩,⟨(R u106 Z2997 106),(R Z6990 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4188,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1236,(R Z5082 u107 107),Z1236,Z1236⟩,⟨Z2302,(R Z5865 u112 112),Z2302,Z2302⟩,⟨Z3220,(R Z7157 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4604 u102 102),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1364,(R Z5249 u102 102),Z1364,Z1364⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7351 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4788 u96 96),Z758,Z758⟩,⟨Z1510,(R Z5395 u124 124),Z1510,Z1510⟩,⟨Z2777,(R (R Z6592 u99 99) u116 116),Z2777,Z2777⟩,⟨Z3686,(R Z7672 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),(R Z4008 u96 96),(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R u24 Z1078 24),(R Z4974 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1999,(R (R Z5722 u96 96) u102 102),Z1999,Z1999⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7019 u104 104) u116 116),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4296,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1286,(R Z5129 u102 102),Z1286,Z1286⟩,⟨Z2350,(R Z5942 u116 116),Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z7215,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4676 u107 107),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1396,(R (R Z5283 u102 102) u124 124),Z1396,Z1396⟩,⟨(R u49 Z2549 49),Z6328,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R Z7423 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4825,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,(R Z5523 u102 102),Z1659,Z1659⟩,⟨Z2806,Z6672,Z2806,Z2806⟩,⟨Z3746,(R Z7711 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4058 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z5021 u76 76) u102 102),Z1096,Z1096⟩,⟨Z2050,(R (R Z5792 u102 102) u112 112),Z2050,Z2050⟩,⟨(R u63 Z3138 63),Z7078,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4414 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1302,(R (R Z5163 u102 102) u124 124),Z1302,Z1302⟩,⟨(R u106 Z2393 106),Z6104,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3269 63),(R Z7242 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,(R Z4732 u124 124),Z695,Z695⟩,⟨Z1412,(R Z5338 u124 124),Z1412,Z1412⟩,⟨(R u113 Z2635 113),(R Z6451 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7488,Z3575,Z3575⟩⟩,⟨⟨Z906,(R (R Z4870 u102 102) u107 107),Z906,Z906⟩,⟨(R Z1786 u36 36),(R Z5556 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2873,Z6905,Z2873,Z2873⟩,⟨Z3794,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R (R Z7766 u98 98) u116 116),(R u1 Z6 1)⟩,⟨Z912,(R Z4879 u112 112),Z912,Z912⟩,⟨Z1874,Z5563,Z1874,Z1874⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6910 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4078 u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5028 u76 76) u102 102),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2095,(R (R (R Z5803 u102 102) u107 107) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3154 127),Z7103,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,(R Z4428 u96 96),Z470,Z470⟩,⟨Z1307,(R Z5183 u112 112),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6125 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7249 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,(R Z4738 u76 76),Z712,Z712⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5348 u112 112),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2668 u36 36),Z6472,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3593,(R (R Z7581 u94 94) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4916 u76 76),Z970,Z970⟩,⟨Z1928,(R Z5607 u96 96),Z1928,Z1928⟩,⟨(R u113 Z2956 113),Z6974,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,Z4140,Z284,Z284⟩,⟨(R u24 Z1195 24),(R Z5062 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5829,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3196,(R (R Z7130 u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),(R Z4524 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1336 u94 94),Z5207,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2516 49),(R Z6192 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3392,(R Z7290 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4770,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5372 u96 96),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2743 113),(R Z6540 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R Z7645 u98 98) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3930 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1046 u23 23),(R (R Z4943 u76 76) u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1944,(R Z5677 u102 102),Z1944,Z1944⟩,⟨(R u106 Z3010 106),(R (R Z6998 u98 98) u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4236,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1265,Z5087,Z1265,Z1265⟩,⟨Z2317,(R Z5870 u112 112),Z2317,Z2317⟩,⟨(R Z3228 u94 94),Z7176,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z618,(R (R Z4616 u102 102) u124 124),Z618,Z618⟩,⟨Z1371,(R Z5260 u96 96),Z1371,Z1371⟩,⟨(R u113 Z2537 113),Z6264,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7361 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z763 15),(R Z4795 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1515,(R Z5414 u112 112),Z1515,Z1515⟩,⟨Z2788,Z6616,Z2788,Z2788⟩,⟨Z3703,(R (R Z7689 u94 94) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R Z4028 u107 107),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1085,(R (R Z4980 u76 76) u96 96),Z1085,Z1085⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5731 u96 96),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R Z3092 u44 44),Z7036,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,Z4304,Z406,Z406⟩,⟨Z1291,(R (R Z5139 u96 96) u102 102),Z1291,Z1291⟩,⟨Z2358,Z6052,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7227 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R Z4696 u112 112),Z671,Z671⟩,⟨Z1401,(R Z5307 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2576 113),Z6404,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3546,(R (R Z7435 u94 94) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z864,(R Z4838 u96 96),Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5533 u96 96) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6703 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7721 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R (R (R Z7779 u99 99) u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z917,(R Z4891 u107 107),Z917,Z917⟩,⟨Z1893,(R Z5579 u124 124),Z1893,Z1893⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6921 u94 94),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z262,(R Z4092 u76 76),Z262,Z262⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5035 u76 76),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2107 u42 42),(R (R Z5807 u102 102) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3165 127),Z7114,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4472 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1314,Z5191,Z1314,Z1314⟩,⟨Z2468,Z6140,Z2468,Z2468⟩,⟨Z3318,(R Z7256 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u94 94),(R Z4748 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5354 u102 102),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R Z2672 u36 36),Z6492,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3614,(R (R Z7590 u98 98) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z977 24),(R Z4921 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1932,(R Z5624 u102 102),Z1932,Z1932⟩,⟨Z2966,Z6980,Z2966,Z2966⟩⟩,⟨⟨Z294,Z4160,Z294,Z294⟩,⟨(R u24 Z1199 24),Z5070,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2204,(R Z5834 u112 112),Z2204,Z2204⟩,⟨Z3200,(R Z7144 u99 99),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4542 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z6208 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7305,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R Z4780 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1502,(R (R Z5386 u102 102) u112 112),Z1502,Z1502⟩,⟨Z2767,(R (R Z6560 u98 98) u116 116),Z2767,Z2767⟩,⟨Z3665,(R Z7656 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3978,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u87 Z1053 87),(R Z4949 u76 76),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1977,(R Z5704 u112 112),Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R (R Z7002 u99 99) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4252,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1273,(R Z5111 u112 112),Z1273,Z1273⟩,⟨Z2339,Z5886,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z7181 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1388 u95 95),(R Z5265 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2542 49),Z6288,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7375,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),Z4814,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1519,Z5509,Z1519,Z1519⟩,⟨Z2797,(R Z6632 u104 104),Z2797,Z2797⟩,⟨Z3724,(R (R Z7695 u94 94) u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4038,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1089 24),(R (R Z4991 u76 76) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2034,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2034,Z2034⟩,⟨(R Z3097 u44 44),(R Z7043 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4380 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,(R (R Z5146 u96 96) u124 124),Z1295,Z1295⟩,⟨Z2368,(R Z6068 u99 99),Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R Z7235 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4710 u112 112),Z688,Z688⟩,⟨Z1405,Z5327,Z1405,Z1405⟩,⟨(R u49 Z2596 49),Z6420,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3557,(R Z7442 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z888,(R Z4851 u96 96),Z888,Z888⟩,⟨(R Z1735 u36 36),(R (R Z5538 u96 96) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2849 127),Z6884,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R (R (R Z7734 u98 98) u99 99) u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R Z7801 u104 104),(R u65 Z21 65)⟩,⟨(R u87 Z948 87),(R Z4900 u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1918 u102 102),(R Z5583 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),(R Z6929 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z269,(R (R Z4108 u76 76) u112 112),Z269,Z269⟩,⟨(R u87 Z1174 87),(R Z5050 u76 76),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u106 Z2119 106),(R (R Z5811 u102 102) u112 112),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3182,(R (R Z7119 u94 94) u99 99),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z495 106),(R Z4500 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,(R Z5197 u96 96),Z1322,Z1322⟩,⟨(R Z2477 u44 44),Z6156,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z7269 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4754,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1465,(R Z5361 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2707 49),(R Z6512 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R (R Z7634 u94 94) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z985,(R (R Z4928 u76 76) u102 102),Z985,Z985⟩,⟨Z1936,(R (R Z5654 u96 96) u102 102),Z1936,Z1936⟩,⟨(R Z2986 u42 42),(R (R Z6985 u94 94) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z298 u102 102),Z4178,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R Z5077 u96 96),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2295,(R (R Z5853 u107 107) u112 112),Z2295,Z2295⟩,⟨Z3211,(R Z7154 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z568,(R Z4552 u96 96),Z568,Z568⟩,⟨Z1356,Z5244,Z1356,Z1356⟩,⟨(R u113 Z2528 113),Z6228,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7342,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4785,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1507,(R Z5391 u107 107),Z1507,Z1507⟩,⟨Z2774,(R (R Z6576 u99 99) u104 104),Z2774,Z2774⟩,⟨Z3675,(R Z7669 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1074,(R Z4967 u76 76),Z1074,Z1074⟩,⟨Z1989,(R (R (R Z5719 u96 96) u102 102) u107 107),Z1989,Z1989⟩,⟨(R u63 Z3037 63),Z7014,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4272 u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1282,(R Z5116 u96 96),Z1282,Z1282⟩,⟨Z2345,(R Z5926 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z7191 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4638,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1393 u95 95),(R (R Z5279 u102 102) u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2546 49),(R Z6312 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7395 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4822 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5519 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2803 u102 102),Z6660,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3738,(R Z7708 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1093,Z1093⟩,⟨Z2044,(R (R Z5752 u96 96) u124 124),Z2044,Z2044⟩,⟨(R u63 Z3127 63),(R Z7057 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,(R Z5160 u102 102),Z1299,Z1299⟩,⟨(R u106 Z2380 106),(R Z6092 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3266 63),(R (R Z7239 u94 94) u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,(R Z4724 u124 124),Z692,Z692⟩,⟨Z1409,(R Z5334 u107 107),Z1409,Z1409⟩,⟨(R u49 Z2608 49),(R Z6440 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3566,Z7466,Z3566,Z3566⟩⟩,⟨⟨Z903,(R (R Z4857 u96 96) u124 124),Z903,Z903⟩,⟨Z1783,(R Z5551 u102 102),Z1783,Z1783⟩,⟨Z2862,Z6900,Z2862,Z2862⟩,⟨Z3773,(R Z7746 u98 98),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7830 u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z952,(R Z4905 u76 76),Z952,Z952⟩,⟨Z1923,(R Z5589 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6944,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z273,(R Z4120 u76 76),Z273,Z273⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5054 u76 76) u124 124),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5815 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3190,(R Z7124 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u106 Z505 106),Z4512,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1329,Z5203,Z1329,Z1329⟩,⟨(R u49 Z2510 49),Z6172,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R (R Z7275 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),Z4765,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1471,(R (R Z5367 u96 96) u107 107),Z1471,Z1471⟩,⟨(R u113 Z2731 113),(R Z6527 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R (R Z7640 u94 94) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u68 Z1004 68),(R Z4938 u76 76),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1940,(R Z5660 u96 96),Z1940,Z1940⟩,⟨Z2998,(R Z6991 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z305 15),Z4191,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,Z5083,Z1259,Z1259⟩,⟨Z2303,(R Z5866 u124 124),Z2303,Z2303⟩,⟨Z3224,Z7159,Z3224,Z3224⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4608 u102 102) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1366,Z5255,Z1366,Z1366⟩,⟨(R u113 Z2532 113),Z6248,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R Z7354 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),(R Z4790 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1511,Z5396,Z1511,Z1511⟩,⟨Z2778,(R Z6596 u99 99),Z2778,Z2778⟩,⟨Z3689,(R Z7682 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),(R Z4014 u102 102),(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u24 Z1079 24),(R (R Z4975 u76 76) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2001,(R (R (R Z5723 u96 96) u102 102) u124 124),Z2001,Z2001⟩,⟨Z3073,(R Z7020 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z375 u4 4),(R Z4298 u112 112),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1287,(R Z5134 u112 112),Z1287,Z1287⟩,⟨Z2351,Z6032,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7216 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4680 u107 107) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1397,(R Z5284 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2550 49),Z6336,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7427 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4827 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5528 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6692 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R (R Z7714 u94 94) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z5024 u76 76) u102 102),Z1108,Z1108⟩,⟨(R Z2051 u36 36),(R Z5793 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4415 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1303,(R Z5164 u102 102),Z1303,Z1303⟩,⟨(R (R Z2398 u102 102) u112 112),Z6108,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R Z7244 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z697,(R Z4733 u76 76),Z697,Z697⟩,⟨Z1413,Z5339,Z1413,Z1413⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6452 u94 94),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3578,(R Z7567 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z907,(R (R Z4872 u102 102) u112 112),Z907,Z907⟩,⟨(R Z1788 u36 36),(R (R Z5557 u102 102) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u24 Z2875 24),(R Z6906 u94 94),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3795,(R (R Z7752 u98 98) u104 104),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28666 ok28666)
