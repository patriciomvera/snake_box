import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 117660227125306) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 936853738202202168) (lf 6241787973) (lf 6241787973)) (node (lf 16175194343) (lf 8707691946493453205524) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 105562780467216) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 860277697908342792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 981902380739747986) (lf 1044957722653294666) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443547861) (lf 8707800041680603316260) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 76972190040076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 738665111853760520) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 1044932977064902706) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361547) (lf 123158187999296) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1062954526426628132) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 6936714439023520940044) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 9003056058540317540434) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 9150539929242110165056) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912858300615) (lf 1004411581171810364) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 9002947938064399990804) (lf 7584161873) (lf 7584161873))) (node (node (lf 702640716170477700) (lf 131951059927056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 1004411577682149384) (lf 12550856883) (lf 12550856883)) (node (lf 16443416787) (lf 1062972121699680338) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 7674692302657953431590) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 119857237147676) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184567) (lf 860280997248581652) (lf 136902151184567) (lf 136902151184567)) (node (lf 105181121531399715726983196) (lf 9002776794681489833992) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105583) (lf 8707908139066776682552) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 131955220676686) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 1004411579695415334) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046750217) (lf 136353804124246) (lf 7046750217) (lf 7046750217)) (node (lf 6510223439) (lf 1004413780731969604) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 8707610890496253411364) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 138548666662936) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 1098953083654496264) (lf 16443138197) (lf 16443138197)) (node (lf 14430036119) (lf 1099008066416705644) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 9003056034351061729318) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429659287) (lf 113261375242286) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 122605479362580) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101206689) (lf 8707709954294892953608) (lf 15101206689) (lf 15101206689)) (node (lf 8658067553) (lf 1098981670956793916) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413179532) (lf 138553095848026) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1468229559387742214) (lf 1098969576328912934) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227)) (lf 3244349))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 9298276025712291807322) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670224) (lf 936857580520210502) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434676557187077582389332) (lf 7453331372673524531236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114909770817677) (lf 123155503644696) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098981675520786580) (lf 860290892316508172) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 136354475983000) (lf 6567707497755597504520) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 9002839868166017318962) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462601) (lf 136351656640566) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311901) (lf 1004410480049553444) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 1098986069003305028) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564823) (lf 7822284278442500816950) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 1004410480989077554) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613)) (lf 3211591)))) (node (node (node (node (lf 1161938600137375748) (lf 3424599) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12953329809) (lf 9298122885732774887482) (lf 12953329809) (lf 12953329809)) (node (lf 6241787917) (lf 101161445851192) (lf 6241787917) (lf 6241787917)) (node (lf 16040943791) (lf 7674692292762348781588) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 747672311309844488) (lf 925743) (lf 925743)) (node (lf 1744981) (lf 1099000918181838922) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1098968476817260580) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 136349911810076) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 1062954524816015372) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 6567788562548890320904) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975676) (lf 9003056040948131495986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 1687630) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 1098968476817285156) (lf 1581247) (lf 1581247)) (node (lf 9003074085041038983332) (lf 738667310877016076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 9003074085033454960744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504774) (lf 9298276011418640646208) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912858267791) (lf 103360469106748) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 1044916484390486036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85771571798148) (lf 9297861658262689251352) (lf 85771571798148) (lf 85771571798148)) (node (lf 16308986035) (lf 936823495659749384) (lf 16308986035) (lf 16308986035)) (node (lf 16443416773) (lf 127558314950748) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077753) (lf 8707745999584586399782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 8265096193911231774748) (lf 10537312389) (lf 10537312389)) (node (lf 16711622809) (lf 828743701672427540) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 8560090965708674318344) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 7453367414664683094076) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 119860995244116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182341) (lf 936839988334166054) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 8560117989505461846028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 3825508361) (lf 136354072559706) (lf 3825508361) (lf 3825508361)) (node (lf 53331750412305) (lf 1004418178778546244) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 801730899799851044) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 8043600154838469885976) (lf 13892968591) (lf 13892968591)) (node (lf 12416491669) (lf 860277698176778252) (lf 12416491669) (lf 12416491669)) (node (lf 14430150809) (lf 6272523563778688778248) (lf 14430150809) (lf 14430150809)) (node (lf 9445854497302812360888) (lf 7231970447087142141994) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 123156980039726) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1099000914557960212) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 882780299929878536) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8707755023276515573828) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 136355548954736) (lf 778263) (lf 778263)) (node (lf 127008023044231) (lf 882810541734133802) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266859) (lf 8560199054298754662412) (lf 8255266859) (lf 8255266859)) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344099466) (lf 105012756471820) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470512453668972429395) (lf 122608834805830) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724936101522781798484) (lf 7453367401470543560740) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233932) (lf 8043744270026546003992) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 882782499154460684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 7453151213295266594824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 9002857882564526833714) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094446217) (lf 113262180548666) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 909832139095752740) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 1098953083654471688) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1044943972181180486) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 119858981978166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491845258) (lf 122607492628530) (lf 128657491845258) (lf 128657491845258)) (node (lf 139104396091621) (lf 6936741465019331723284) (lf 139104396091621) (lf 139104396091621)) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 1138823) (lf 1138823)) (node (lf 160535408844804) (lf 9150666026733141884986) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315431437) (lf 1062954527768805432) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 7453367392674450538516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 136349106503696) (lf 13624369291) (lf 13624369291)) (node (lf 532497) (lf 860288693024784392) (lf 532497) (lf 532497)) (node (lf 64327135158341) (lf 1044949469739343952) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 8707628905994274553894) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 7822239228152575868956) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362543129) (lf 1098955282677751820) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 8560036922513145774088) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 7453367412465659838520) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 1835104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 860288695038050342) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 7674593209172499939340) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 3825524773) (lf 123159127523406) (lf 3825524773) (lf 3825524773)) (node (lf 131405532717199) (lf 1062954528037240892) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 9003074038853966594068) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301723147) (lf 105563317338136) (lf 5301723147) (lf 5301723147)) (node (lf 12416606373) (lf 105012488011784) (lf 12416606373) (lf 12416606373)) (node (lf 1098995421161226388) (lf 134155384815708) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130805) (lf 8707773021182350671910) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 9298140883638609985564) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 891794096455729172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 7674674271766769500168) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 8707746011679214305340) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 138552693194836) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554259588) (lf 91265841201190) (lf 125358554259588) (lf 125358554259588)) (node (lf 136905372803303) (lf 846753701934104588) (lf 136905372803303) (lf 136905372803303)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 860217) (lf 138553498501216) (lf 860217) (lf 860217)) (node (lf 12396716473473078771728) (lf 1044942872669577284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 6936804524210208047140) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957193) (lf 8043618169236979400728) (lf 1140957193) (lf 1140957193)) (node (lf 16443220133) (lf 747674510333100044) (lf 16443220133) (lf 16443220133)) (node (lf 16711950549) (lf 7231754255613330292744) (lf 16711950549) (lf 16711950549)) (node (lf 16980599027) (lf 882798991627550762) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 102266795671606) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 860285396368900132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 7453376393276635529224) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 8707773037675025088580) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 7084387489496965791790) (lf 1319055) (lf 1319055)) (node (lf 126458200121478) (lf 945849386612178986) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 79174032212100) (lf 83572547584016) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049777679) (lf 105015709261880) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512453668972421138) (lf 1098987168514957382) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980549875) (lf 8707745998485074772004) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 9298167903037351002136) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 909804096918732812) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 8707529810309797806088) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 9002893911361545863218) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805780617) (lf 131953878499386) (lf 10805780617) (lf 10805780617)) (node (lf 16980091067) (lf 945860936114782244) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 6936642381429482881036) (lf 7852564517) (lf 7852564517)) (node (lf 3457287) (lf 1044946171204436042) (lf 3457287) (lf 3457287))) (node (node (lf 4362346525) (lf 7896161326730020814902) (lf 4362346525) (lf 4362346525)) (node (lf 7315529803) (lf 882810542673657912) (lf 7315529803) (lf 7315529803)) (node (lf 138554573168874) (lf 7231925398996240449556) (lf 138554573168874) (lf 138554573168874)) (lf 3391821)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 119859653066816) (lf 3691372583) (lf 3691372583)) (node (lf 44535523139655) (lf 1098979471933562936) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 9002893894868871446548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946296333) (lf 116557896908816) (lf 1946296333) (lf 1946296333)) (node (lf 1369155863667130384) (lf 882780300131205128) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 51132995510293) (lf 115455097012306) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 8707691956389057855526) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046451145187332) (lf 7822284264148849655836) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 1004392886789505044) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 7453250292487068925960) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 909828285973217336) (lf 974943) (lf 974943))) (node (node (lf 18143888187405) (lf 116562057658446) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197728441) (lf 882796792805621798) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 6936777489418304241676) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 319497) (lf 131955623329876) (lf 319497) (lf 319497)) (node (lf 8781650092566125297806) (lf 1099000917242314812) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 7453232293481722200100) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9731956875) (lf 117657945423896) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 1044909887320743944) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 1062977070374420584) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 9002947947960004640806) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838921751) (lf 100067235512366) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 936830092729516052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 7231970428395444469768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 936852082760745020) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720662262378037388) (lf 138552827412566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883271) (lf 1062954526560845862) (lf 56630687883271) (lf 56630687883271)) (node (lf 131957033582820) (lf 7453367388276404027404) (lf 131957033582820) (lf 131957033582820)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370923) (lf 9150566962934502342742) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 132506252353681) (lf 1062972120760156228) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 9150449835259330035736) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675520901284) (lf 1004400582834143244) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136354475983060) (lf 8707493781512778776584) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315739) (lf 8560226092389193351210) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 116560447045686) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 860290893927120932) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 909801897694150664) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 8560235113882099269700) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269903) (lf 117659421818926) (lf 1269903) (lf 1269903)) (node (lf 6107521035) (lf 1062942977796333610) (lf 6107521035) (lf 6107521035)) (node (lf 16846250187) (lf 8707908114877520871436) (lf 16846250187) (lf 16846250187)) (lf 3260741))) (node (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 630578720997998600) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 945866978798223434) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114405) (lf 8560199067492894195748) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 945860934504169484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 6936714436824497684488) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672121417788) (lf 936846585202606130) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 90166329573412) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 8559955859918876213260) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 8707908152260916215888) (lf 3293461) (lf 3293461))) (node (node (lf 6510092321) (lf 7822284280641524072506) (lf 6510092321) (lf 6510092321)) (node (lf 5033730061) (lf 891813887665029176) (lf 5033730061) (lf 5033730061)) (node (lf 7449927727) (lf 801722103706828820) (lf 7449927727) (lf 7449927727)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 119859250413626) (lf 10805780625) (lf 10805780625)) (node (lf 7315529797) (lf 936849883938816056) (lf 7315529797) (lf 7315529797)) (node (lf 16175194319) (lf 9002839851673342902292) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 1179664) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 738665112055087112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771796639890) (lf 1062960569982378058) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513108) (lf 9002947946860493013028) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 122604942491660) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 8560027915313891016712) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 1062947375842820146) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550643867) (lf 131954281152576) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1062939679261450276) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 7231862344203410636812) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1062977062656868444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 9298113881832055013440) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967755) (lf 1004413780195098684) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 945837291782946836) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 79174300680324) (lf 85772107743256) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388627) (lf 909832137216704520) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1099000918718709842) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 8707709970787567370278) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (node (lf 136901614297241) (lf 860285395295158292) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 6936777487219280986120) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 9003056044246666379320) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 136353267253326) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 909832139229970470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 7453313345080875483148) (lf 16577781959) (lf 16577781959)) (lf 3162419))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 466981) (lf 138552827412566) (lf 466981) (lf 466981)) (node (lf 7583965263) (lf 936856481008582724) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 9002758795676143108132) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 7084333434206809341976) (lf 13892706443) (lf 13892706443)) (node (lf 12685090981) (lf 860268902083624972) (lf 12685090981) (lf 12685090981)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 9003074048749571244070) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 116559910174766) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 1044916484390510612) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564843680) (lf 9002857859474782650376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067521) (lf 8707908141265799938108) (lf 8658067521) (lf 8658067521))) (node (node (lf 778273) (lf 131956428636256) (lf 778273) (lf 778273)) (node (lf 12027736550504854511622) (lf 1099000915765919782) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449976939) (lf 9002893890470824935436) (lf 7449976939) (lf 7449976939)) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266259726474) (lf 9298240000213807661152) (lf 102266259726474) (lf 102266259726474)) (node (lf 131956429430928) (lf 945864779774967878) (lf 131956429430928) (lf 131956429430928)) (node (lf 13724936103172250681444) (lf 7674692301558441803812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 114909770817673) (lf 131951596797976) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 846753702135431180) (lf 1499191) (lf 1499191)) (node (lf 136354475966616) (lf 6789068426640514777096) (lf 136354475966616) (lf 136354475966616)) (node (lf 9298289549712696230074) (lf 7231970451485188653106) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893321) (lf 138550679928886) (lf 10268893321) (lf 10268893321)) (node (lf 1423205656265465914) (lf 891817740586237988) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852597349) (lf 945830694713180168) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 8707908145663846449220) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826967) (lf 8043645207327418089526) (lf 1826967) (lf 1826967)) (node (lf 128657491869899) (lf 1004411580500721714) (lf 128657491869899) (lf 128657491869899)) (node (lf 8389533805) (lf 8707610881700160389140) (lf 8389533805) (lf 8389533805)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 8855419042361449857082) (lf 15100813457) (lf 15100813457)) (node (lf 7315529741) (lf 122607895281720) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 846758099980615700) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 4362461201) (lf 1004393985495842824) (lf 4362461201) (lf 4362461201)) (node (lf 51132995625029) (lf 945870277333106768) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 8707908128071660404772) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 1062926485121916940) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 6789149491433807593480) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606910140) (lf 9003074055346641010738) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550627467) (lf 1736788) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 860280998456541222) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375686) (lf 116562057658446) (lf 126456052375686) (lf 126456052375686)) (node (lf 131405666967695) (lf 122608163717180) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 1098959680724238356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 95667712540696) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 945830694914506760) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295802005) (lf 129749620613212) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 9002893904764476096550) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295474325) (lf 9298113862040845713436) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184537) (lf 860290892853379092) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 8707664918298619166728) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 7674728343549600366652) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (node (lf 15302557893) (lf 945860936248999974) (lf 15302557893) (lf 15302557893)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841)) (lf 3326259))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 7046897701) (lf 138553095848026) (lf 7046897701) (lf 7046897701)) (node (lf 7584096337) (lf 107758515617860) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 8560090981101837107236) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 8264961083723387158552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187365) (lf 738667311078342668) (lf 16443187365) (lf 16443187365)) (node (lf 16711950551) (lf 6567671468958578475016) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 7453331375972059414570) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 131953073193006) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 860278799299035172) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 8560172030501967134728) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 7674755369545411149892) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 138554572243056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 126458200178887) (lf 882798991828877354) (lf 126458200178887) (lf 126458200178887)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (lf 3440961))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944579064422538) (lf 105013293342740) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470404365078758055954) (lf 1044943972181205062) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13724936103172250566740) (lf 7674728330355460833316) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936836693155233928) (lf 9150566928849641881624) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 1004410478438940684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 7674512142180183867400) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 882803389674061874) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876937) (lf 116560715481146) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187741) (lf 909817291058266148) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 8707908112678497615880) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 936859779342139466) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212746) (lf 1062972119552196658) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135039063399416036) (lf 7231889370199221420052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 9298276008120105762874) (lf 15369281669) (lf 15369281669)) (node (lf 7315628045) (lf 1062950674377728056) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 7748515297854340235284) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 925761) (lf 828737104602660872) (lf 925761) (lf 925761)) (node (lf 46734814781461) (lf 1062963868517261392) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8707664934791293583398) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187346) (lf 8855256896282189807644) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8120705081) (lf 1099000914021089292) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 8707610875103090622472) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 882806688208945208) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (node (lf 4362575929) (lf 1004403883113906214) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 2617548809) (lf 117661971955796) (lf 2617548809) (lf 2617548809)) (node (lf 131405532684431) (lf 1062952873400983612) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837160) (lf 6789149506826970382372) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154239495) (lf 1245208) (lf 3154239495) (lf 3154239495)) (node (lf 12416606357) (lf 74773166784520) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 1062977062656868415) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 936839988132839462) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691192343) (lf 9298167905236374257692) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 1004411578487455764) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 828737104401334280) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 9002893916859104002108) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 123159664394326) (lf 103914654638221) (lf 103914654638221)) (node (lf 125358554259588) (lf 122606687322150) (lf 125358554259588) (lf 125358554259588)) (node (lf 136905372803301) (lf 8560136003903971360780) (lf 136905372803301) (lf 136905372803301)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 860169) (lf 138555109113976) (lf 860169) (lf 860169)) (node (lf 132506252353743) (lf 1044957722250641476) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 7231952429390097743908) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957261) (lf 105563317338136) (lf 5435957261) (lf 5435957261)) (node (lf 16443220117) (lf 1004393985764278284) (lf 16443220117) (lf 16443220117)) (node (lf 15101239449) (lf 7453115184498247565320) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 8560172049193664806954) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619751945) (lf 105565330604086) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 860288694903832612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 891787499184635912) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 8560226106682844512324) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 7822284274044454305838) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442438) (lf 122606955757610) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726059) (lf 1044912086343974924) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 83572078723204) (lf 83572547584016) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218744414351) (lf 107764958093380) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 1099000917913403462) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 8560181053094384680996) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 9298275989428408090648) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1004413776973873164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331868874) (lf 9002677715489687502856) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 891810588928819250) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416458905) (lf 136351925076026) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021021) (lf 945846088077295652) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 7231790286609372577804) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 1062960569982353482) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 9150539923744552026166) (lf 6509830173) (lf 6509830173)) (node (lf 5436432397) (lf 882806688410271800) (lf 5436432397) (lf 5436432397)) (node (lf 138554371817700) (lf 7305712375291212873748) (lf 138554371817700) (lf 138554371817700)) (lf 3359055)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 56628003266567) (lf 123158187999296) (lf 56628003266567) (lf 56628003266567)) (node (lf 100949364644900102929465414) (lf 882810542942093372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194665) (lf 909808494763917332) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 1004410478170505224) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 122609640112210) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7231970444888118886438) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876947) (lf 8265006121918684200988) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 860278798225293332) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 765686709618032648) (lf 6241820701) (lf 6241820701)) (node (lf 115457138689183988937637950) (lf 8707773031077955321912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537319477269) (lf 117661569302606) (lf 33537319477269) (lf 33537319477269)) (node (lf 869299194305118368) (lf 1004410480183771174) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 7231925394598193938444) (lf 15638257863) (lf 15638257863)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 860199) (lf 119861129461846) (lf 860199) (lf 860199)) (node (lf 8781650092566125265038) (lf 891820484734795844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011597586640) (lf 7674593222366639472676) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731956871) (lf 123155503644696) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 1062954524547579912) (lf 16443220147) (lf 16443220147)) (node (lf 16577650899) (lf 1099005860212703327) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 1044926379995136038) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893331) (lf 102266258800686) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1004417076045676564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 7453331357280361742344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 9002947960054632546364) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 123159932829786) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1468229559387799623) (lf 1062940778773078054) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136355080093924) (lf 7674728317161321299980) (lf 136355080093924) (lf 136355080093924)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 9298140915524447191126) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131956429430990) (lf 1098986074036666436) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727597867123) (lf 8707691955289546227748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697059465) (lf 9298023787849274884120) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675520901268) (lf 860288693293219852) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123159665344664) (lf 6051198663690790535176) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846315707) (lf 8707908131370195288106) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345582600) (lf 117659958689846) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026781) (lf 1004406082002976804) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 8560199052099731406856) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 9002956971651933814852) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 8855274924974350483510) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 1098983323848310826) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155)) (lf 3293509))) (node (node (node (lf 2885787659) (lf 95667175669776) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 666607515869544456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 111057050501194) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 8707773020082839044132) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 945832893937762316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 7231862342004387381256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 8560226096787239862322) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 116561118134336) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 122606553104420) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 9002677717688710758412) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 9003056057440805912656) (lf 3326229) (lf 3326229))) (node (node (lf 10805813401) (lf 8265006138411358617658) (lf 10805813401) (lf 10805813401)) (node (lf 7315628107) (lf 1004411580903374904) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 8560090972305744085012) (lf 7449731119) (lf 7449731119)) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 138550948364346) (lf 12953329817) (lf 12953329817)) (node (lf 5436383245) (lf 945860937456959544) (lf 5436383245) (lf 5436383245)) (node (lf 16175194287) (lf 7231970434992514236436) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (node (lf 532527) (lf 1004392885984198664) (lf 532527) (lf 532527)) (node (lf 1089990970819895442) (lf 1062972121162809418) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8121147495) (lf 1044925280483508260) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 1044912086343999500) (lf 4362543159) (lf 4362543159)) (node (lf 6241869909) (lf 8707601867903835865096) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975724) (lf 1098976173398655026) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698127515) (lf 136352327729216) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1062972118612672548) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 7453223273088327909388) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 1099005860212703324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438150) (lf 8043744292016778559552) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912858300559) (lf 945860937725395004) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107241) (lf 8560235087493820203028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771571798154) (lf 7084252369413516525592) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308953267) (lf 909801897895477256) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 127556167467100) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 7674728331454972461094) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 131951865233436) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 801722103908155412) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 7231925392399170682888) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 9003074058645175894072) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 138552290541646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 909818390569893926) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927)) (lf 3227955))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 303113) (lf 123159932829786) (lf 303113) (lf 303113)) (node (lf 5436465169) (lf 1004417079266902084) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 8560054952304818077732) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 7084369463003828371480) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 666609717040283660) (lf 12685090965) (lf 12685090965)) (node (lf 15101255893) (lf 6051162634893771505672) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 801734198334734378) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 117659421818926) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 1062930883168428052) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 7453367386077380771848) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 9003074060844199149628) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 136354475212896) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 860288695306485802) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 7674755338759085572108) (lf 7315742795) (lf 7315742795)) (lf 3326269))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 9298276029010826690656) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 1004418178912763974) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 8560136017098110894116) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720655664502898824) (lf 8265096191712208519192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1004406080392364044) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 6936642379230459625480) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 846774592655032370) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 105565599039546) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064114716) (lf 891802892548751396) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258181) (lf 9002956938666584981512) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 9150449851752004452406) (lf 1564815) (lf 1564815)) (node (lf 119860593516682) (lf 1004418177570586674) (lf 119860593516682) (lf 119860593516682)) (node (lf 13429788193594314408036) (lf 9002758786880050085908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 9298140900131284402234) (lf 15101075617) (lf 15101075617)) (node (lf 7315628101) (lf 1044940129259290680) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 8560136008302017871892) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 7583834159) (lf 860280996443275272) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045651) (lf 114355585384528) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 9003056033251550101540) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 7084333436405832597532) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1062972117002059788) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 7231871349203642138632) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 8560136028093227171896) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698111115) (lf 1753174) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 860285396503117862) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 8707601870102859120652) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 117661569302606) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532717255) (lf 1044938474623066172) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057856721) (lf 8707908119275567382548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301739535) (lf 100065759117336) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 1004418174752014344) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443416725) (lf 129757338239068) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 7674755353052736733222) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295408773) (lf 8043744272225569259548) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780440) (lf 846758100181942292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 9002812823478508863496) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 882808887232200764) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186389) (lf 131955623329876) (lf 103914386186389) (lf 103914386186389)) (node (lf 14228693124) (lf 1004418176765280294) (lf 14228693124) (lf 14228693124)) (node (lf 8121032807) (lf 7231970430594467725324) (lf 8121032807) (lf 8121032807)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 7046733833) (lf 131956428636256) (lf 7046733833) (lf 7046733833)) (node (lf 6510223377) (lf 122608700588100) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 8707664933691781955620) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 9150404799263056248856) (lf 1187857) (lf 1187857)) (node (lf 16443187349) (lf 1004392886252634124) (lf 16443187349) (lf 16443187349)) (node (lf 15101255833) (lf 6789032397843495747592) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 7674692304856976687146) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 136351119769646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 1004393987374891044) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 8707745983091911983112) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 909834883042984004) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 138555109113976) (lf 1319067) (lf 1319067)) (node (lf 117661570228358) (lf 1004410480452206634) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040960235) (lf 936825694481678348) (lf 16040960235) (lf 16040960235)) (lf 3506497))) (node (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 105014501302310) (lf 1433647) (lf 1433647)) (node (lf 12470512451469814947858) (lf 1062958370959122502) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 139104933028083) (lf 882795693092667428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 9298140881439586730008) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 891789698409218060) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 666607517815701512) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 8560172053591711318066) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12416393365) (lf 117660227125306) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 936853736860024868) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 9003056017858387312648) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8707800062571324244042) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (node (lf 5436432453) (lf 860290895269298232) (lf 5436432453) (lf 5436432453)) (node (lf 1135039063399416036) (lf 765693306687799316) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3293533) (lf 1204363) (lf 1204363)) (node (lf 15302172804) (lf 116561118134336) (lf 15302172804) (lf 15302172804)) (node (lf 12249124504285802479628) (lf 1062972119954849848) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129856946281) (lf 882786896999645204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 925713) (lf 1004406080123928584) (lf 925713) (lf 925713)) (node (lf 64327135158293) (lf 1062972121565462608) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 9002812839971183280166) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 8264979100320919928860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 860277698713649172) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 9002758780282980319240) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 8560172056890246201400) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 2031736) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 860290894061338662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 8707610877302113878028) (lf 6912794663) (lf 6912794663)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 7046750245) (lf 119860995244116) (lf 7046750245) (lf 7046750245)) (node (lf 8781650092566125297862) (lf 1062972120223285308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919587536) (lf 6936723459416915230756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5301723143) (lf 113259898847256) (lf 5301723143) (lf 5301723143)) (node (lf 16443187379) (lf 122604674056200) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248672278) (lf 1062977068226936936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 8560226090190170095654) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 9150666010240467468316) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 909808494965243924) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 7674755365147364638780) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 131955757547606) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1044940128051331110) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 8707709956493916209164) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 7046897673) (lf 8265096221399022469198) (lf 7046897673) (lf 7046897673)) (node (lf 123709085573265) (lf 1062957277017636932) (lf 123709085573265) (lf 123709085573265)) (node (lf 16309182643) (lf 7453313358275015016484) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957257) (lf 8043645190834743672856) (lf 5435957257) (lf 5435957257)) (node (lf 16443023509) (lf 860280996711710732) (lf 16443023509) (lf 16443023509)) (node (lf 16711852185) (lf 630578720796672008) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 8707746001783609655338) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 1490998) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 828752497765449764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 8707754990291166740488) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 8707800059272789360708) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 9298023799943902789678) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1044928579018416170) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062926485121892364) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 83572548509830) (lf 8264825971336519286800) (lf 83572548509830) (lf 83572548509830)) (node (lf 131403384971431) (lf 115461539487826) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 936859779543466058) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 7674755351953225105444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570256915) (lf 95667980976156) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 936825694683004940) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 6125057697579801018376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 909824987438334002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416393353) (lf 138550948364346) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 1004418176631062564) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 7674512144379207122956) (lf 15906709733) (lf 15906709733)) (node (lf 3227925) (lf 8707908148962381332554) (lf 3227925) (lf 3227925))) (node (node (lf 4362346521) (lf 8043744286519220420662) (lf 4362346521) (lf 4362346521)) (node (lf 6241738821) (lf 1004410481391730744) (lf 6241738821) (lf 6241738821)) (node (lf 138554573168868) (lf 7674647256766074994708) (lf 138554573168868) (lf 138554573168868)) (lf 3457359)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 131954281152576) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 882808887433527356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657969261) (lf 8560199058696801173524) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321394720901) (lf 119856431841296) (lf 86321394720901) (lf 86321394720901)) (node (lf 1378164161762451474) (lf 891817738707189768) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 64327135043605) (lf 1044950569250971730) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7305757421183091310630) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 113260167282716) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 747678908379611156) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 8560054936911655288840) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 8560226100085774745656) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 119860592590926) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 891817740720455718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 8707664920497642422284) (lf 15638257831) (lf 15638257831)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 3825524745) (lf 123159664394326) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 1004411581708681284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 747687704271306788) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 131951596797976) (lf 11745239183) (lf 11745239183)) (node (lf 12013838485) (lf 1062924286098661384) (lf 12013838485) (lf 12013838485)) (node (lf 14430134423) (lf 1099008064269221996) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 1098969576328888358) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893319) (lf 105564793733166) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 945837291984273428) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 7674692286165279014920) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 1044938474623041596) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413228684) (lf 131956025983066) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468220762757849094) (lf 1062972118746890278) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136355549880550) (lf 882782498953134092) (lf 136355549880550) (lf 136355549880550)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 9150593986731289870426) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 123159329751184) (lf 1098986069003329604) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867109) (lf 9002839860469435924516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88520417976457) (lf 117657945423896) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476094877844) (lf 828739303625916428) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1117015867253227672) (lf 6124985639985762959368) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250203) (lf 8560118010396182773810) (lf 16846250203) (lf 16846250203))) (node (node (lf 84122774184073) (lf 123157516910646) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 882810541331480612) (lf 68723839311931) (lf 68723839311931)) (node (lf 133056612319460) (lf 8707773004689676255240) (lf 133056612319460) (lf 133056612319460)) (node (lf 17248952545) (lf 1044942872669552708) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826971) (lf 9150422830154240180278) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694858) (lf 1004406082942500914) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 100065222246416) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 860268901815189512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 122609103241290) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 936838888621211684) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1004418175020449804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 7453223270889304653832) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180221) (lf 945853784457363506) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 117660629778496) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 1044940127917113380) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 1044950569250947154) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 9150449853951027707962) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 909832140437930040) (lf 6241738765) (lf 6241738765)) (node (lf 110620845065368920025317422) (lf 9002812830075578630164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195219))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 8043744288718243676218) (lf 15100813465) (lf 15100813465)) (node (lf 7315628113) (lf 1004418177973239864) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 7453331363877431509012) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 385041) (lf 860278797419986952) (lf 385041) (lf 385041)) (node (lf 1089990970954113170) (lf 1098989367538212938) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147479) (lf 1062939679261425700) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 1044957718492545036) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 9002749773083725561864) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 8707908135768241799218) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 138551351017536) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1098983323445657636) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 7674584201973245181964) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 1099008059235991644) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 126456052433063) (lf 9298167925027583557696) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405666967751) (lf 1004418178241675324) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107217) (lf 9002956945263654748180) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85771370446980) (lf 8264843990133075312664) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550824083) (lf 1004413776705437704) (lf 12550824083) (lf 12550824083)) (node (lf 134704470319253) (lf 127550328922204) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 8560172046994641551398) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295441557) (lf 8043735265026314502172) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 860288693830090772) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 801715506637062152) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 7305793462074738245692) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 117661971955796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221260487139332) (lf 936853736994242598) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15503777959) (lf 828739303424589836) (lf 15503777959) (lf 15503777959)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 860197) (lf 131956025983066) (lf 860197) (lf 860197)) (node (lf 62128917192783) (lf 945863680263340100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 8707628904894762926116) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 100065759117336) (lf 13892706439) (lf 13892706439)) (node (lf 16443220153) (lf 1004384090159480844) (lf 16443220153) (lf 16443220153)) (node (lf 16711868629) (lf 6124949611188743929864) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 8707691958588081111082) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 119858445107246) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1062972117538930708) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 7748515291257270468616) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 891820484533469252) (lf 8658034785) (lf 8658034785))) (node (node (lf 778267) (lf 138553498501216) (lf 778267) (lf 778267)) (node (lf 118211393151111) (lf 860290894329774122) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 909804096717406220) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 1677860873) (lf 3408255) (lf 1677860873) (lf 1677860873)) (node (lf 128654538793098) (lf 9298276037806919712880) (lf 128654538793098) (lf 128654538793098)) (node (lf 50033618214931) (lf 108858027245638) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 8707709969688055742500) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936828446616682632) (lf 9298113859841822457880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 882810539720867852) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 7305577260705321746440) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 8707709977384637136946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88520954912905) (lf 1523770) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465884) (lf 1004411579561197604) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258149) (lf 1062924286098636808) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 9003074065242245660740) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 9298023804341949300790) (lf 1826959) (lf 1826959)) (node (lf 128656686538890) (lf 97862910967858) (lf 128656686538890) (lf 128656686538890)) (node (lf 139104396091627) (lf 6567806583544469602324) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 9298167921729048674362) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6241689613) (lf 1044936275599810616) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 8707709960891962720276) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (node (lf 7583686673) (lf 860285394489851912) (lf 7583686673) (lf 7583686673)) (node (lf 51132995624981) (lf 122609505894480) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 9003074047650059616292) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 6863008536317934354460) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 1098983321835044876) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 7674593206973476683784) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609204256956) (lf 8707709980683172020280) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14698373275) (lf 1785946) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 1004400584578973734) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 6936723446222775697420) (lf 7986815079) (lf 7986815079)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 319525) (lf 119860592590926) (lf 319525) (lf 319525)) (node (lf 113813078204559) (lf 1062952873400721468) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347153) (lf 9003056024455457079316) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3154239499) (lf 102264782405656) (lf 3154239499) (lf 3154239499)) (node (lf 12685090995) (lf 74772965220360) (lf 12685090995) (lf 12685090995)) (node (lf 134704470204565) (lf 134148203995228) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710125199416) (lf 8560199068592405823526) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7822122132367603810436) (lf 9298122869240100470812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 882786897200971796) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 7231952413996934955016) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8560172059089269456956) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 136353669906516) (lf 103914386186381) (lf 103914386186381)) (node (lf 15302434948) (lf 105014501277734) (lf 15302434948) (lf 15302434948)) (node (lf 8121098345) (lf 7674692288364302270476) (lf 8121098345) (lf 8121098345)) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 3506553) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 466953) (lf 136354475212896) (lf 466953) (lf 466953)) (node (lf 7583965201) (lf 1044942878508122180) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 9297978751853001097240) (lf 1140973577) (lf 1140973577)) (node (lf 12684927125) (lf 860278797688422412) (lf 12684927125) (lf 12684927125)) (node (lf 16711868569) (lf 6936606350433440595976) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 846770194608521258) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 138550143057966) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 860280998322323492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1594336947366314084) (lf 9002893888271801679880) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249050873) (lf 8560199085085080240196) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 7084369475098456277038) (lf 1319063) (lf 1319063)) (node (lf 126457663250566) (lf 945860936517435434) (lf 126457663250566) (lf 126457663250566)) (node (lf 16846266603) (lf 8560226075896518934540) (lf 16846266603) (lf 16846266603)) (lf 3522881))) (node (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 105015306608690) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668838203410) (lf 1062972120894373958) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712114419) (lf 8560172045895129923620) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 9150593950447406153752) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 1004411577950584844) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 8559955857719852957704) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 8707746006181656166450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715631349897) (lf 123157785346106) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107357) (lf 936838888822538276) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 9003074032256896827400) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8560235117180634153034) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (node (lf 6241787979) (lf 1004406083345154104) (lf 6241787979) (lf 6241787979)) (node (lf 131957302051044) (lf 6936777493816350752788) (lf 131957302051044) (lf 131957302051044)) (lf 3342667)))) (node (node (node (node (lf 80273610948740) (lf 3342685) (lf 80273610948740) (lf 80273610948740)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1098983324787834936) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 8560172037099036901396) (lf 7584211053) (lf 7584211053))) (node (node (lf 1946263563) (lf 113259361976336) (lf 1946263563) (lf 1946263563)) (node (lf 7583834129) (lf 882810539452432392) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045637) (lf 1098992666073096272) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 8560118003799113007142) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 9297996768450533867548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639513) (lf 738671709124853780) (lf 8120639513) (lf 8120639513)) (node (lf 6510321693) (lf 7231889363602151653384) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 8707746009480191049784) (lf 974959) (lf 974959))) (node (node (lf 33537051025429) (lf 2064508) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557171361) (lf 882810541465698342) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 9002758782482003574796) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 466983) (lf 123159530176596) (lf 466983) (lf 466983)) (node (lf 8191291231262545068174) (lf 1098983325056270396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837136) (lf 7231871364596804927524) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301985295) (lf 116558433779736) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 1044940126038065160) (lf 12685041829) (lf 12685041829)) (node (lf 12618104422856248573974) (lf 1062977062656868447) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 8707800042780114944038) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838659591) (lf 9298275991627431346204) (lf 5838659591) (lf 5838659591)) (node (lf 94902964506261946789871642) (lf 1004413777510744084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695248) (lf 8707691939896383438856) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 9002920938456868274236) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 1044926379995160614) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 9002857861673805905932) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 8265105228598277226574) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 1062957271447494724) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 7674674287159932289060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 8265006119719660945432) (lf 79724190736521) (lf 79724190736521)) (node (lf 846777896962130068) (lf 801717705861644300) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16711950489) (lf 8559919828922833928200) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 8707755008982864412714) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598996) (lf 113261912113206) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 1004403882979688484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 9002902895471056437256) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 945863680062013508) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 116559910174766) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 1062954526829281322) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 1098955282677727244) (lf 16040943787) (lf 16040943787)) (lf 3227973))) (node (node (node (lf 83572548509828) (lf 85771570872336) (lf 83572548509828) (lf 83572548509828)) (node (lf 131403384971407) (lf 12818571356) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 1004417079669555274) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980582645) (lf 909817290856939556) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 100066027552796) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 1004417075508805644) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 6789140484234552836104) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658288700) (lf 9002920932959310135346) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6789122479188201341064) (lf 1572928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123837) (lf 105014367060004) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 666609716838957068) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 9003056054142271029322) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 9298167919530025418806) (lf 6509830169) (lf 6509830169)) (node (lf 7315480645) (lf 891817741928415288) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 7748434233061047418900) (lf 1957999) (lf 1957999)) (lf 3490127)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 136352327729216) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1004410481660166204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 936830092528189460) (lf 7584194641) (lf 7584194641))) (node (node (lf 702640716170477700) (lf 123154966773776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1378164162030886930) (lf 891787499385962504) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14295916741) (lf 1062964968028889170) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 7453331373773036159014) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 117658213859356) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 1004393986301149204) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 8707628889501600137224) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 1062950674377703480) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 123159127523406) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933595545760) (lf 891803992060379174) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 9002812825677532119052) (lf 16040911047) (lf 16040911047)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 7046897703) (lf 131955757547606) (lf 7046897703) (lf 7046897703)) (node (lf 1712209) (lf 909834883244310596) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 8560036937906308562980) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 136349643374616) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 1098983321566609416) (lf 16443138213) (lf 16443138213)) (node (lf 16577650887) (lf 1099008059235991647) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 8707908129171172032550) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282175639) (lf 1425454) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 81370236551188) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821457) (lf 846751502910849032) (lf 17248821457) (lf 17248821457)) (node (lf 8658067569) (lf 1062952873400959036) (lf 8658067569) (lf 8658067569))) (node (node (lf 846763051944411276) (lf 136354072559706) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229558850871302) (lf 1098983323579875366) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136355549880548) (lf 8560172032700990390284) (lf 136355549880548) (lf 136355549880548)) (lf 3178813))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9298239996915272777818) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 1099000917779185732) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 7231970443788607258660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 119856968712216) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675118133396) (lf 1004403881369075724) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 136353804877976) (lf 6272559592575707807752) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250171) (lf 8707691962986127622194) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893333) (lf 131953610063926) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 882795693293994020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 9002920909869565952008) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 1062957271447470148) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237135) (lf 105565330604086) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 882803389875388466) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 738671708923527188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439))) (node (node (node (lf 2885804043) (lf 102264245534736) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 666607518017028104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970954121427) (lf 1044946171204460618) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16980549845) (lf 8560226089090658467876) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 105012756447244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 7674584199774221926408) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719085) (lf 8560235103986494619698) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 119859653066816) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1044925280483532836) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 6789140486433576091660) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 1098993765584699474) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 9298023806540972556346) (lf 12953329821) (lf 12953329821)) (node (lf 7315480589) (lf 1004413779926663224) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 8560117993903508357140) (lf 16175194347) (lf 16175194347)) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p29191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eba7d6c03d1f5943763028638a1b703c414e9033022d1e0e0758059045102ae2928539103a216c3c1838302f63f840d480ab012a039286cc15721af207c3bfc84d0efd09fe112822b0b4209fa86ac029074d425684a81169017209440547af909a1eba869c05903d143463028632a19f080c07550cd8cce432e1d390c98fb62112863c0f1212d43160ff83a0a18708141d050c18ef2211285fc059216a08a285ec5a50b3a1b221d9c57f076542ee2f385e90ab942e60c6807684f31ce413c81e887a701842d383d2a16f1b5c36882aca16b03140608016a1670e3434a813f05f9234e292874d0a71231e4698311118d42c636a870891a7234c18589dea15f0e3c05e8fcea15b00c48418551042942ae2ce9025001608aa7abc4951ead42a624e84951eb1429e0c680b903d142962ba85ba8f0f1f443c350a3840605da850c6d706a114f6292853ca13f00cc1d8509d8a6214b426c509b8b3a16ea84cc6010bfe1572829c81f1097213442545138a4a07cc2898538918b0c5c1868313118933568298cd50342068c6614cd599da067466a45b78b3a16da829cce5199e067c69f4f7f8b0e414a7b0ce2b1ec2124c7bf50978052045484ad055074d23364f288cca127424c4844b499692328c2498c5ea12726141ad897286a70e2c1a95091839a075c0bb406d80620154036479f8b8e01ec2a7825b105e1f1c3cf49e586220c2c4f2508f83aa078c0bb48d9807e0eca466c8cd060a2362846d07d03f6075c0dd508b81fe1212844d07f2105421e298852d09b94216156801704be062c1aa508380aa08aa840c52f0a6211fa83fc5a50b421ce283ec1fb02ed41ee07f8482a0f31b5c1a950098ea2402283bc755073d231e463830511a541d6017816b00e541ce17f813f028e01ca838c59b079d41be2ce8226a0db0e241028377073d0d561c58354a0d70e2c36b8354a0d3060c0de50678bba024c1344281871e0a02832c38903fe0e6a831c27d20bf1834304855c9bab01ec12e43a38ec20e8a6e3cdc720be36f41fb8dd4a0bf371c82f83f51b8141862b283a6a0bf0fec6e3cdcb1b8e10346dc505d81a603546664d139a2608ec6b5505b87fa0fe47af5059810209723edc8190fb53f6e0798027092a3f8c7ed81148ef320643bc5057862e199a82ac7dd0ef71f1c3bd5053807e08526b1cd631ad212446a45051a0a2126c2478d64a0a3358c24a8d68a09f155c2ac86e2a09b154c2aa86e29f47169c7d1504b8e5a1ca4393821f0602077c14144398a5a115405f8438a0930e243b0820d073d411e3aa870aa08b1d8410683a0a08702f4074504186f240fe3aa83a0a07b1d0c1ca503b84120e8281cc569003a084281bc56d0b8e01ec7f9825b206b1e6c3c850338f461dca818cf550e9e1ce2817c5330a620f4a816c20b01511b0e35a86c30e7140ae040825a8f47214c3d140ed8bc6271a073c0ed03a2039a814c55d0cda17aa813c109090d0ba61c282e8a04b15ec10a502385da3e8a810c57b203f00dc10a501d81120f9280dc531028a005c0bf81e8a03320747b6c85b0f053d5636986d10ab93d2e10480a9817a03aa052c0a5001a02a26e8c08907cd37161c4875b06420e8a6ddcdc51eaa36ec7a54dc59b8a0fe41fb8dd09b8b3db42088dc4a02f17641f186d90ab940561c483a2a0271b543854dbb87fe0fdc6dd4fc18a6603247e0501181120fa2807c7cd10472094411500d806a03e400b500b87161b7c804c5ff0e71401e297838b0dc21ce2802c03d075d070605e820901c906fe0df81cd0381400e24e900181e2045a7ffc187002d3ff630286369ff71b5c39c4ff98ece1f4a7fbc551079d3fd6377849b0cd13fce01182109fe3027c0d581b103d13fbe1a081e88faf1f5c419c84710653fb637886688edb1db442186689fd71a7c0a582fc9fd300341d741678022003404180df00de05760b3815d03d13f9e31586250e713f9624a80f3022d3f8e2b882109fc307cc0e585390f12219440d4fdf8c7e03cc2374fdd822e3f6e3ca877790761dda7ecc1350d0e3f5e0ac86ad1fab1e04412884e9fa7180c31b4fd18ba615727e7c60505013f361c281330d120bac35687ad10ca212203bc6d509ed01d603b800b00e93f2e2da86c18d661b0439c4fc98b3a3f1e178863b80ba08aa31ac6350e4218ea7e2c5dd01260f9a07dc6df06a103e607d80f903d13f0e2bc857f1d153f0630784389f7f0e3c13f470f8a66183c21e470d8e1a1c743874fbd8c820a727ddc13f063605da3f4c53308711f7e42987e88ecf1d9c3ef479b90a61e6a7dcc7690fd53ede0a081e890031db440047e18b220efa3d3c76d0f4d1da63b487e09f6b12ac1d64fb38b0e0eba7d8c57b0b0e16047b14fad8b063eb27d7c579075d3eb625783b084f70e3c13d4fab89560ec23cec7a50beb211c3ce4145828a052400b45f18bea154c2f84fa9828e050c00b413b827a04ec00b43a187120e827d3c6d5030a13da7d2c6370aea18e27d1c06104550dae1b581ff0741215e3da886510ad3e8613982629f3f073c0eb81bc9f3b3e7478983f91e313e761fe840f1e213e6e0c0818507d13e667cc8f1b08223c427ccc3ff07f23c5a7cbc1d103b206f279fc40f1e7d3e56392871d03060d4a7c9cf931143293422688a09f27112c2218a309f231c943918f8f80b201740f44f8d80720eca7c5c1f90729) (ReplayFast.packedGroup 6 0x46a48da906706d20e6c19284e2a36b410c0e080bd23661c8414080550ec21d7c3ad8723041246a41c484d908b6138c0a0843d064a01ac0f48fa31fd6023c1518016a367082405e81c123520e8480a8369064a0c648d9828100aa420c2ab8269001a01ca8d9c0bd04ea18248d8c00d235f004403951ad90b23dca8d5c747225707dc8954a0b8d9a1b2c50551a99f7e09ec390860d202a0c64841519d8ebe455c1b482690aae154c2e9919ca34f0ddc81f51a58632468e13f91a180160044053519f864a05da8cec5bb21a1466e1c5818303d146660c1835491e71c7436d86df1f4a1572475c8f30a0223aa8cbc60f019210ea8bfc13922fd45ce04385d304cd41ae1b9906a889b110422688968b7f45cc0d445bd8b7a15442df519587a210f28c9c0c5043a0a028c8c02d013d460e3079182a31f032422f518d8bb609a28c5c1f3089644ea8c4c7810f611fd63fa8820a0c714440fb86f7a1d2418c37b48398f6620e28c3c487096141ce3a09072a30b42d4140518381920a028c0c183037545fe34682e8a2fb3f0483390f0a2f706240f451798ec2150a8bbc71d0e4213e48bac1d90fd145ce3c287ba90c305ec366886103511e1e3c386f6a2e30e0c3da876f067204c414d82fca2df076427c50f1819243c28b6c72d0e1544ce1009132a2d700e41d95149871645228b4d06321d1459e0ec80eaa2cb00cc1d6415b83e6043c0ad8512a2c706140de51618202005a8afc809103d45763a99110855708741558016a2b7015400b51598af616ea8abc75f2075406e04d809d203544d60bd9134a2ab05fc0c08016a26b0d7c89a51538266056281fc209207d45460f482f5050541ae0c1906aa29f14f40add0d702b5453638f87270e15452e34b87388bf70f5c2fd841ca2931b6c1a9864f8c9e1ce28a3c1ff228b1d7c1d051438e420a028a0c791042144fe0bd835b035144f61af9122a27714643a0853aa2731ca41aa513782f644d6366833aa2671d742a151318ba60992897c1f90e9a14f27dbc5311f6d44b63af8638a25714f486b8158a25300e41d6460984f60a043048268a24f077c0bb50f5872a43d40ac51259f520bfa891c17b0a3207cc40e8f6d013206a2890c20301c9447e09f82fca23b00d405048618df21e1e3c38860a237082c05f80ea8d9f1b3c19d5119827e0bfa88bc055045141ce839853aa22b167411451138afe0eaa888c2010a85443e30180bf0c723e94876843aa21b061427c510b8b4e0f42884c1fb024606e2883c18f0dc213e2882c10f034d440e3e688230a79440605e8fbea1ff02f487950fd8aee16ea87dc089014d43e60d490190a7543de36a84f8a1eb1e043e650f38c0a3efa878c60f1f7d43be05e8070a1db166c2dd50eb8af20eaa853c8010fb139ae1fc8e6aa0e71be4831c843103941861c483a2a0b7003c241503d83fe4052815c05100a607a2814c0090f1540261029014a007072c4164ff58c0610ea7f8c56f21993f8e2ba85b69fc31d047e6c51921d13e2e302827c919b0cec3dec7bd104d02ae0f980aa84f30e3c13c48c5806a3fc2437c57d205121b62928fe090d70e348394869871e418a0b3c08502cd14e63a3853890cf15a47fa48658ae23fb2431c30f1f99216e29790a690b30ffc82d4855803e4182429c6d32011213646288cc908f0e0481e483f8b9640aa412c75f0c6d20660138fe2901f00a4801453b8a4a14ea175c38505d50b9e1c282e68fa30e047c5439587020e52274c52709d11076295841c8f131f443c447cf8fa21f3a3dec7d10f791ece3e887b2839720940e54785904a1e123fbc8250fed1f1e412880e8f0320943c047c58f8e1f123ccc7c70f311eae3e387aa80132064004481590322052401c8191005013e41f804e907b20fc41e47f5907e1fd2404c84d1011210e42d88588fe3216c3f847b790b61eda414c86510511dbe432876e900f219440347f390ca1fca3dac8650f691eb643287ac907720ec42147c390761f0a409c84710251fe642387f88fdb211c3f647c1908e1f023d0c8470f4117f642a85fc8f1f214c3c7476590a61d923fdc8530ff51c6e435871a907321bc38d482f90ce1c6a416c86d0e3520ae434871a9053218c38d45fd907217f22a7c82b0a9d1e3e414854e8f1b20bc2a7478b905a153a0e5c78d03951e263c781ca8ee31e2c0e5476f8f12072a027c771009d00263b780088ed71dac00447658eca002219bc383066d0ce61c1833886770e0c19d44b58a5212d225bc529096d106e295841a883f14ac20f50e98a4a14e229bc5250a6d42e629790b891a707e446950a18716428203bc52f00ed41de1c49076874708341d15079871641e2836c32520d9408e2d39022a0b3172c82c50438412410a813c655204d439e2b68ff2a1cb015c7fb4fcf871e3f3a871c039075d3eae2bc8faa81f70e2c07d4fc38b0e3f0a7dac03d1f6909f61c7827c85070e3c141443d8a6610f2279c52f09e510de2998436886b14cc21a443b8a6610ea17dc38d05f50bfe1c682fe86030e34180435787160d5a1a8c38b06a10d3e1c5834e9f43022c7d044c38a62130a17cc38d05f10bf61c682fc86d70e2c1b5439d87120e721cfc389073d0e6e1c4839a89f714bc27d44f78a5e13da27ac52f09e913e629784f88a8714b42a150b3864642ca870c581203d41060ff90409fd70e347f550df8072)) (q (ReplayFast.packedGroup 6 0x2302430c179064a082419b8827015622f21eac179064a082419b80ab104e22f41ea8193041202f40be8087238e05e418c8fa3064a0cdc0558827234e23342f888610b5e22fa466c59d14a521860c9808710c2037c0d280a70426407a430cf79232e111c45a47f1810e09a445f85570aa616bc841901f0b6e06921eac17906320c9410483370156209c05e817d010e471c8d383d507420dd445143d587322304104838911461c8c38e8087017a02742f88131125e060c13488bf0aa6407c2db91bd034a16bc45e41a59ad60914745417982fa021c10480bd238e405438f839b06d209a42ab84151e9610fc19b88270aa616dc80f837506b21c8c39d80ab04ea095c04a91a70e2e23341ea800b23263e448d98179021a1fc40f981a5203214f23f8c909061a23da357c8430e2d16fe2b983a687ab0e2480683d50455105601680552392420a1eac13f233d0cde193875b20290b9e1af8860815724d448988270b7e0cdc055874103ee082405e817d010e471c13a8217012a272448485190d5e0da41d0839b0e3a0c647d18961026614648c5844b103e20743d787f1082a0f5421e82e713460a6c1eb8353031e26fa357c90f0d5d24d648988270156082405e817d010e471c8d38389013a0dd483285f107420c6438e8723026224bc0c182690aa616dc28a8f8304a6359a489c827066e02ac2f189c8921f25cc1af89088b7f0cdc05581f7041202f40be8087238e095c04a8303202a0e6c3ad875f06b20dd41b482690aa6174c80f85b71086178c49a8a110a3244dc0bd85be908709441218e8a8d5f25cc4308908866f082405e817d010e471c13a86a3066e209c357901507361c7c1b482690aae154c80f85b714a6464c8e4802d0f030c5c38bc71704a6091472c47179a6a091c67b46af8d46209c19b80ab0e8207dc10480bd02fa021c8e3821704ae0c0c18c87810e2e0da4357482782fa021c8ce478183ee04cc47087b110461e0429e8159087e01947a54717904e1c5c489835f13b51c5e2d787410a2a112c2f190e9103e2084425883d0e2e1ab2413c8270b5e210c48785150896178c366907290871d0428c90e9103e207442588430d5a1c4c2f186f8904f1d0448989db0a3244dc3de90e88d5f08248a280bd02fa021c8e38319060602ac3a081f7042e209c005802d04563d2c2ce843f0a7a207c3d788e112be07dc3a0853d104220f440f884b0b5e1aba413c17d010e0cdc05346af8d5e1ab441387178e2e188a413c6f10dde3cf219bc0ab0e8207dc10480bd02fa021c8e38217071202741ba90650742451418183190e3a1c8c4978f4b087e14f440f87af109623844af813102fe060c0d582690aa6156c80f82ad05be19642d786ae82631c8c38e8f9103d208ac8b089c08157082405e817d010e471c10b91a7071204c4055809d06ea41941d08319064e1c74391892f066d1ece29e88e10f66209a497c0552106005c2ab817f04d245840f4433793de3d2a098c17d010e469c104873b0e961d1c80a8327233a299a055c1f7041202f40be8087238e09d410b8257012a469c1c491c51b8a0c648c9901507361c7c38e872306b20da483382690aa6407c80691c9005a3d2c21f833705fa3fac16e813103ae196429e881f109624dc504892f015613e4498492fa39624ba504ca0923970c5c7b94937926e284c28b80aa866f0d640fb829b05ea07a40bc853d103620743da8f6d066e245c28b81a8a3933ea400b82a305f9471e140872107420da430451c582fa021c05e8209238a0e8438e87210502471c7a5802d00aa420c00b855704d2061c1538352a38f08248e283a10eb6469c4f7c43f13dd47160be8087017a0da430491c384d247062ab8a538456002c05349ef94a607dc29e881f0f5e23844f7500d810e40328dfc087014d27de43189f681db03b44e151b38276467a8d4c30f1415233645788a3118205ec0f9913b0d9a2332470c30f02661a24175417d841202f40e091a92086469c1c491b30e3e1c84391875b0ebe1d84140817d11c20e6c1b489c520ce16f402a91c104d2155c11591c303ae0bf4151801700d646fa8e1c1e90296465422d51c180aa003404781e900e6116c09f8fa3087946fe2f888bb13860c5c07685af1e4123860be91b30eb61d7c05e872105021d8439d88e0a2c3097c8b0835291c30c64192821711c2293c52691bb93d616bc43151b58312005a8d6c14b098542160fb81589ee71a1c3554f4d826604d44ad4a0b826646aa4e0c55704d125d66e388591e9a10447b94103820e040c0f4417d838202f48d98721050201543b0875f0eb61c7439d82092352410c8d391b5210a0dd41b4839920ce05f422d843d0b4e13241e8417da0ce0d642de80bd0502015412b843f0d9e05f427988a988e613820bec8a902fa24c628a851709fe24c20bec1f70be214ec40d87b502fa46b46e346cf806601ca0beca0b138225d4485817d0d9d282e2f18a0b12e2241c0bd833a915317c445491bb118246f62f188bca3773e0c1288f1ea10b46d40e080bd23661c843b0875f0e461c7410491a920860e241cd8325063202f414090830ab2155c7d18055210a46ea454c5150a2e22a2842c0bd04be46f40f4835302020acc15a9085029a00cc25e84b0a37b063c1f491b8a377419c8dcc43d08b546de0de9069030209a28dac1c123661d6c3b08209017a) (ReplayFast.packedGroup 6 0x19243414a09891215dc35d86830c922eac2498a08a38b23645a58705004e08443cb87792386045c28f8baea36723645a58705004e08443ca883b0f2e1de48e1838d0712276c5d7849b0cd246cc4a949db8c82276c5c651c381e603c45d5909f171946f6244849d21d62e5a8d9c8d91696009c2d58667022a1cf4431509f87160e347fac1090caa0ab27d5c5d10bd527762bc89ee93b70e2c1c6863d0c7e0ab40848baa8e0b2c6c4ed8bb91fea2c6c4ed89dd05a61cb41c58725071206d4382837c93b7470c4ee82b9171a0b4c5df864111b22d2c2b882110f2a20ec4ed86670cc61b944ee82d3177e0e2c1c4837d02523eac8d98bae93b7470c4ee82d3177e0b145c8838d0712427c2448953061e22c45d789db2367125c5cb509f85a62efc1628b9111b22d2c2b882110f2a20ec15c8b8d0c820e2c1c486690dca427c095837ca13f0e341c4830d13c1277646c8b4b172a27745c682c1177e15c484f91c304221e5441d91bd2365470e46c8b4b003200ac8498b96a37b1bcc5d751b387160e3407e82ad0caa2eac31e88d916960b045df85710cd212445cb9137807a3eaa84fc9dd171a0e2c1c680fd055a19545d5863d11b22d2c1608bbf0ae20acc5c88b950e5a1c941c48bb90e0e1bc44f391370f2a20ec3318669061e1224248909f11b544de5dc88d916962efc81c9137150d27765ca89dd23662ee47facff5159d46ce4fb8b94a2f323645a582110ae2090c5df82cd1721424e2ba83ae93ef0e2c1c48965237627da7fac413175d27f622b80ea93bb0e2c1c4896513ca27da46cc8d9006e409446c89e5171646cc5c8838b0e4a0e343998389176a3fd458d82d5057a0b3c5df86c9171a2e5435490930662277409089fd060e22fa7fad1b317223fd48bc82d107262e528bccff5176a46cc5c887250e662efc36485630d522efc46c91b317221cb43928f7f21c22e5c5dc8029093a45e45c682b7172a1c1c37889cc9feb0e244bb49e587160e3c7fa48d9959e27941678b1b00420b445df82b7171a46cc5c891bd238623645da856322f2122424e8b971f5f00fc2c383b091b327948de91c3159e0b3c58d802105a22efc15b8b8d23662e442bd8faf11b245e28e1d1b317220e341c4898523830c344a951bd959e27941678b1b00420adc5c682d1177e46cc5c887250e661b248de90571f5f0b445df856f172e00fc7d751bd85a246cc39287330d9215ec5df82cf16362366244849d11b22e5a4f2cacf23662e441c581d303b60e341c48b9513ca0b5458d81b7033a23dc47c88fb06120d748498677121527965678b9523662e440e981db0712279458d81b7033a0e4c47d49e5977e46cc5c887250e6600ec8128bb50d921aa41c583892126279409088be93cb0e341c489e4a3670b0c16582b105922e545df8b8d163646cc56791bd1efe2e5a8dec19d0c8203c440787730f460a7c208833117722e2c8ddc38b071e44c28d2cbb5177e2e5439687370e4a46928d9c03705962efc1618b950e5a1cdc392902521c22ed48d2c63317721c1c8cfc61b233b1bc44e551798c8203c48b0829d0f521e8c3bc8841022a0c54333516186120c1c8b050578c8203c48bc829d0f521e8c3bc884120ae04528bcc30b061a458608a90c10ccd44de5ca8b91177e1cb4392838d07122ee438386f113ce0c2c0b588daa13f276c5cb4ff5810e098a5cec4b309722e747c8c59100920f027c1c583213d276e2bc81e103a6276a7b5c59b07a1294e2c184a9213d2846244849d14130eac5cb49f786622e2a4f7c033075d276e1d889db007a05da4edc579213d2706324908a937f0e341c7893780aa089249ac4571fe91f261c186cd10511eb63d687c88c9f194c327492f8d9a1be2489c58321c5243e3ae820b08b2150a466c5d30bd5218638f872f0c65209e102839a8fe3063c37084f68def1d0437b4781817202ec00b473b830205fc357c06b00d2005a2dbc20d22f1105634e8300874713fc1eb84411ed506a6346813905d505f614086090e420daa0bcc35f12e102ae1048389017a05f40558fbf04f61c841d0901506ea4692098c519035103b609a8687096902ae09880ab04120cdc41391a702f203b2098c13102f3082405e817d010e471c1c481788263082419b8827015604c44e141a59cce09146a0413184120cdc41380bd02fa021c8e38131064a40541cd871f06d209a42ab85530ba6105480f85b70d5d04c610480bd02fa021c8e3813107460c640d2873b208906960558209066e27140be8209010e02f48e38131034a1cfc1d183190156085c8dd473b86ea0da48e143a38156082419b8827017a05f404391c7071240541d1839b0e3e0da44e282690aae154c20a901f0b6e1e021eac51f05cd069605591a7071206941d189c6834b04c40558209066e02f40be8087238e085c8d38319034a09a41b490450742299439d85af13ed06960558209066e209c05e817d010e471c8d385570aa6174c1159083203e16dc00580a706ea411453285af034905e682283a306ea0da418c91c2826302ac1c4813106320e8c45d413184120cdc41380bd02fa021c8e38179026209a42e987f0826302ac10480bd02fa021c8e3838906d241141d088a7013a060c09841798156082405e817d010e471c0c9817904d20da482288ba82f3021c8e040ab841205e419283370156469c1ea88610bc6))) (q (q (ReplayFast.packedGroup 6 0xafc5ac8b7d15922e0455f8b4f234a1dcc3fd846d08de12cc272837f16d202043b2804d1ed62d8a8d2c11703422dda62dcb5d057e316a606c231181945e600a800f0145431e00880a28f8700b43e15093801e00540504fed8326029265ac1d303b606ea652c015014d28462ba8a10989f125431f8fec972f02bc1c78389172b09bc1c9893c972308bc05748c3815e0e3c1c4839304de230c09389d2971b0e2c1c78b8c97171aa43334acf82d601d255fc38b071e174c5c64ab780aa276a135c649090502be057838d071e41bc1354ab18dea0d9a54bc0f101e62d4484f8b70951f174453ec5750c5a17ba508c62d0b6909ae0578a1104d5025e04b876494230e341c78acf071a0e3c11283c180160852135ca1104d60f042b3856516b90f06627857316f909ae50880af078209ac4df8245156d1f861c9897684d702bc50883c10fc209ac53e4a8d8aae17aa53ec24b049a26fc548426b815e284413589bf049a1afc55f426b937e09ac5ca47e1815e28441e08a7d152e09ae015838b071a0e3c1268225044e26fc5c88b8b0022155c547826b0c822a3410887910ece1e3c2e587e0952f28445cb80ae94fb02bc50883c1071a0e24125824d137e2e445488abf152e2a3c166832d14fa053c0788ab10932425a5dfc57d0d06156c2f54bb58aa22ebe2ab85ee974f0e2c1c680fd81fa0ab254ec0df13b700bc0b5806e889b3f540ab43c1953a2d745be83c113b61d9c3e98ba70899277e187831513bd113658a89bf089a2a0412a816d16a5276e54e8b5d0782276c58a8b7709320e341c78227089a15640a78bb493b72a745ae83c116fa2ddc5d789db177e2e1c24b83a70fb220ec6528b5305660b145a88b590c821bcc3344ca5871a0e243548a2113e70c144f94bbf859a2d4c4df825515012ee62e88dd093b7276c5b1838d071e0004012801f15922a0402a822d15760fd45b44ba780522e9a5dac38b071a425c07780f1055a2d425d7c489172211345a8814f024e431c58a444d871a0e24426832d16a50f064ed8b6316fa0e341c786a3175e26fc5408225044e2e4400f80110026155c2ac8b510782122433d83a7170e1f64320883b0ccd0f061c5838f04d62d3c0248591176a1f4c3b383bf0782105c25983e709062da45b885cb08992ed642a8bb50d7e2e1a5dac49716ed2ebe5be8725071a1ccc1c78b530d9215f433b8255150201541168bab8aae17ca5d3c3a709322dda5d1c49d218d2e7632480ff094e120a5cbc9bf172b093454b4b9187160e341c7822500260ab42ac822695471f6c1d34a9d953a2a8c6274b8d810e09aa5a5c00b01452aee2ab858b1ba2105c1df4aa3996a10346524a9d96962a744df8a96953b2a744df8aba953b26fc2068ab08fc3276c1c6838f044a089c4df80430022155c54e8aa307ce105c3f04b8b93b60e341c7858b0b2208b402a8a9c969709345ae8b81081a2dda58dc5dd012609aa508c0af14220e3c1c68acf8aa2089a543c5c70f1d29b600783b09453155c1f34a11815e28441d74a2390021f92508c38d071e002c1124a098f221e5c3b28779012e045a4ffc46f10061e5a226c6430f1d11162268a31088a227a4edc38d071e23662d3806104590dfe2e89010815f02bc5cb837f1f6a2c6a3e1c06f0e0b004405040af975e0dfc58d80af11b22d2c396838b03b60e3c015840d081e0fd45dc8acf1746174401a8089202209ac27b8b8b213e2e348bc87950f861c140508193036a2e541c9833117220d9416686f3177d1c1646c8b4b175e103c5678401174e037c1228a86877716441dd437f86fe12244ed8bbf093a12545cb8bab0e0a1e443b391bd176a27fc2aa83ad22ca003c5438b9d090527fe1bf89db14222efa4fcc4b913ef015c1e849db86fe12245d78499172e24662c183aa86ff0dfc5d7470591b22d2c01382110abe15cc5cb89ef0e090dfe46c8b4b06fe2efc40c837f177e276c46c8b4b0ae2470c01387970f2a1de441d89f686ff0dfc382ca8711b209145a5437f91b22d2c0138a53172e15cc1bf879704210dfe46c8b4b2386009c3bc8117034210345ca8bb90e0627fa057c8d916960dfc5da85671232009c8e182110f2e1de45d789f9177e1c1408b851f015d1c1648c89f9177e1c145d7848909323e0c5cb49f9975e23645a5837f176a159c48c802704221e5441d87970ef2470c4ed849b13ef045c33486e513fd279e2c8878e92330dfc58d8919058a0b341598b95171a27dc8d249cf82da0cb2461c38d071e0e244e7830f118524665c888d916960dfc1258bb48e0b0dfc5da88d916960934543437f8e0a23645a5810d06fe15cc2b8856d172e2efc5dc89f913ce24640e981db037200e48494919871212a448c49e786fe1c144f38baf13ff064c1c5838903420df45ca49e791b22d2c2b68bb90ae22efc38189e693f3122446c8b4b06fe15cc5cb855f07550dfe46c8b4b0e0a009c1c482110f2e1e543e191b3177e47140578a0906fe0d9c5ca837b11f5279e5ca81a1175d0dfe28d8bae815f1de48e188d91696009c536838b06fe0e341c78389022a045c0f689e7144627e44e989e10cee05ec0998a21015e23824f3c77911b22d2c01391c3022e04540f68a6d07160dfc1c6838f071219ec33f8a2913fe279c4ea88e102f604cc057c7b1039602cc0578008a38b1b948e28a098e0a46cc5048bbea38f) (ReplayFast.packedGroup 6 0x19a407a86f319d903d6244863f0ae2006401e803301e608443ca883b0cd21b9433383a901ea338c3548cef19da1bbc67885eb0c5a102467540f5807a00cc07980f719c20abc672404f96da2da4019803d009e03d40798ce907fa33b207acb6916da013c31f8489006600fc01e8019001603d466d8ce90ae201f48a085570b821fec3c7876508da12cc1dc8b7081eb2db45b4813701ea15c42e0863f09120064402878d08da086c1dc8a091031086e005855709660f4402780331aa20ff46a9413795aa03d601f8033009e33f4059c3fd1a01013e019803f0ba2013c682803f00662e1a027c0b30536006401e8033091217742e885c10c7e15c4027821101e603d43c8879514fe29ec6788cdf0f361e3c41d8865206e375433486670bf21b3439e8685105e1edc19c40b3806600f45c6804f01ee03cc670404f891215c40058019006618fc2e885dd04221e5441d86670cd21cf42e087910f1e1fec2ab846f08da149c25986cb07a22e542098d1b0d1601ec81b8765070e17e409b80b304360ee4027871a972b347c6aa807b07721d925c6c03f006617446828b87882634025b6c033003200f467980f3007e341c5b4848916da35bc5c68b8096db00cc5ca8d5f007e341c01e8cf301e62da424483a90032003423285d107d213945cb87fb08de18f42ae8b6d1a4201ec3b28b87048e35b25cbcb69006600f467980f300321dcc2448b8d022d2e5601983fd1ad12e360cf8d68970f16742cd8d15009a355a5c0cfdd21cd2dde3fd877296e30f446734a23944611a25b6c5d30fe209a25b4c3a907552d8e36a84f296bb174c2f94b598ba60dc41344b518ba617ba5a7c69b0ab92cae0ce8fdd04212c9e2e883e69643155c1144aff8bba0fa21d4c033007e00f42328583075215e44c58aff20a22bfc24784951d122bfc2478495049a3e1257fcaff1c5e12347144b1589c62be43ab873895ff2bfc679848d19d92c3e0b9816503d12bfe57f824d1bc12bfe126848d1bbd2be6271869309b50efe2c88049077d2b9e176822a95c31b5c3834adb900a2b563cc8818959320143bd8114958719f43834abf8122024c1aa4a978d3e46b2508c5530aa210841e789d580220f9a00ec023003a33424e9c83b13a30a7c407835f0cd124361ca850d0d5520a641488490d59153e381854e8ae715cc015821081df2e440774007800e0a7a2a7c57d0ba217ca286c7cf10a103be0778ac90a1a153a461c83b1069153e2a78b508f170a7c3d5878c8bbf1e8c3df454f96b202bc1c5838d071e27945a7833112a2086449d450d81de2d7412d8b5316a214341c58389058a0b1c58a8b8701e200a432085df108a1de408b81930a9e0df22efc56f00520e2c1c486690dca0df40c990948a9f2e1c320856f00521b9486586688a1b0b141638b15093a2e1a12dc237015d03be84f8b9115862d745648b7101de2e1c16082b505762c545a98b59092627945a78cb5015e0e2c1c7838904de0e4c4e889d3121a0d7c33f89d481df2e445618ac901de27945a740ef9722427c5618b710c7e2afc5648b5d0922096c5d38b1507160e34156800f01de0054014850d0a9e2e041bf84e508de20143bd878a8a9f2e4484f8ac316e218fc55f8ac916ba096c5d38b1507160e34156800f01de0054461886716ed14365b884910c7e230c33386a30cd2095c057872d0e6e2da42e5850d0a9e2a5c2c585930bbe0fb45be8a1116d9143601487771002045c237850d16ed2a5e057854f0b16164c1fb855d16fa15d45c048c38052124442287790f17045c330c193014d096e84f8b71092218fc2ad8b8d169e19845c0878b118619a442087fb08de13948088b690102172c12d48c38ab6155437285f290071d943b9478b8cc22e0484f8007152e2c5415982b916a62d642ad8b8d169e2dc4248863f0f16230c333478b90822e345a7872d03b6096c2e58b6909ee0dfa12dc79b171a2d3c12d80ae8cc3156c5c68b4f213e2dc4248863f015e171c3308007152e2c5415c8b590de219a4420879b04b709bc12d46618ab62e345a785c70aaa156484f8b71092218fc3c58b1505722d6437888030cc11e2e2ad909f16e2124431f8ad5108a1e2c3344ad58c7e2b523c5c6ef16ed19860578837108a1e2c2f286610b26184c35185b516f92b562498803900611bc27283f720222da2561cad5057a2afc84f80af056e0ac45878ac317e22c9c6028adb17da127431f80f313ca313c5e288410b8e1fec3c7846d0b1616542598bf708060fdc1e58c0108422ff2561cb0f056e2b5415f82bd157e427c5618ae7183627945cb8bc895872b845618b2b13ca2e5c5904ae18e4a1784396870715f22d8c0148ae1189e21143bc8fe503422bfa5b1c38913ca2d8c5e386f10726261a5b1c0f30c7e127401480af071e0e241378b6322c224f25b1c38d071e24e257ccaf9184a27945cb8bce961f0ac415b82bf161e30dc60b89e5172e2f6a584c155212d2b5656a8b090562304415b8c3113ca2e5c5eb4ad5a1c22b541588ada95ab0adc57091bb172e2b5255fcb91015e0e3c1c48abf0ade15a45ae8c55056e0ac48dd8c1b17e22e545e44abf9722427c1c5838d18b615ac5b1864b055a0afc16080ef16e22afc58a4b63815e0e3c1c48b87197a0adc15891bb186e305c5ca8bda957f124c01485650ad6151c057838b071a192c15680130576)) (q (ReplayFast.packedGroup 6 0x31945338b1f15161a2c0798593137a15142d5814f022a1ddc3bc87d9108a2a845eb88f1074e2fc2478c4a911e12a862a2854b171523c639187311f0623c2545c5910b261224249849517e23e0c5eb468b8d16009c4734a6782d6284a345c5930b2216ac1d9802100521a2c5f88a658b0e438a531c5930b22162c0f1873105fa298c58f8a671742299400d9083154129962c9859114ce2e840f1873105fa162c8418a6314ca2c7c2c88593137a299c5f180f10a5a14c452f8a8789b605542c885930a8a152c2448b09022a2fc43bc84a9108a2e2c5eb4a678b162982532c1e30e620bf42c885930b16423c57790831741298e2c98591137a16ac08683b30496239a530c5310a660f2a52fc5310a662a841e98a8a942714b42988a13095a136a509c5ab0e4614b42988731170d26f6298853317f60f4c5c9468b8a6214cc34548ef850245ca476c55b0aaa17ca473c5310a662d3246dc08704cd1aa635f86a88f1b091c43246a982da12b484344e790ca0ecc1238b18895f158454343b38e561c8c1d984af11ce12bc1d984e705aa1aa46608cb10dea2fda354c6a90dde1bcc1678c348d5332b437882cf1855139e25783b30e6a1c8c31988650e620b5416486c909ce186c6608c150d522732273c4e70a5a14bc52f84ff14c5139e6568cb11816186c3548a66895f0ecc0128ac716822d1c299852f203a0fec59b43b3804a0ecc8708ac687670ecc8708b0287670b54167872b0e461c2425783f510ca1cc429782c90d920ecc5758ae516262b7c47786f30d522bf42738a60876716042f985d3076645ac493812b014912be33382cf10ca1cac391852d0e6214bc63e8c2305aa0b243848c890d922ffc37986a914ca13fc53043b789421f1a1d9c2cf03ba1cac1aa88650e461cc45e68c4d183e0b5415e82c918be1b243848be117ea1bcc19886a9142500961d98667004a0edc2098b40876f00941d988db095d00961d98865168e00942b288db18b1009643283b3168e0edc5c288ed194226f4297853307c6170446d8c59004a1e343e983a709222f1a46dc4ab11b526f629885330b2616445de478d8f1e190c31f8beb058233021dbc3b30cce0ecc39a87230a5a14cc31983b7168e102c22d8b3a876f1cd4391863310ca0edc46d84af195a103c62c44af8822104c62643b797561e4401185310a5e14cc47683e507c601e400885c10aae40bc257861b136a26f44d0841319360edc63444af8f32159c6568ca118de103c2c88c590f1a12bc31f8cc09803116c6224bfd88b631da5fbc2cf18712f1e16a8cc0978b190c172829c977b31bc1e98bbc96cf174c1344b4d8b2616445a683d316cd2cce296853102ea13821d9c3b317892c7e29885330b26164458f83d316650ece5e383b3179312ac5b643b397920eca233c77d02b10ede23383b70ec92fc629885330b2616445cd83d318792fb602a807297af14c42998bc307a631ca5c6c79719350ece63e83b309562f5a1d9cc7d171a2f5c01e83b2971b0ffc6564b6d8e461cc45b68b8c97b714c429985930b222ecc1e98c68978f2f147d68bc717922f5e1fc8c4c979f010c298853307992f261fe8bc798fa103c6204b2b9f062cac5c64bc596820ff459b4bab8ace3fca5d3c52f0a6640725cbc63f0a0e3f925cac0df08b924ae39a87230a5a14cc22e892b08b52e36296853109b52e1e36484e096e307dc3a390e920a61ab23cbc4a30f2d2db60b688f18d924272432c865190223c41fd8ca89657423c583c6bf21392bbe29885330a212b5631c85ea8edb1db43ec4ad38aa22eaa557c57f21c523c66548cb910ca3204478857f155d23c64788b0710ca32048718aaf87ea314a478cca910ca0ff464048ef894a1e5a476c5310a5e14cc1f283e3002a23ae2ad848691cf0b3c38548e58a5e14cc04985dd07d5236e297853307ca0f8c0068553076102d605880b50ec9234642586ac919f14c4297902691970454283d0c10cd113f629784fd11aa23441ae88ec89fb14b429784fd11e2235c46585070612239433d88ee89fb140427e88db119e239c184867b11d529ee1bd87089413438417049d3a04e12c2495c633124f079c0ea857f13de438c07248658a5e14cc1f183e510ca154c00683af18a521962978533203a199c5838411197121761e683cb001615441d747978a6214bc3cb47c78c9242023cbc0ff09011be632080f1074e1f4c3ee87d90f461dec4e9468b95de0f4c56946678a5e14cc2fcc5d107c5144602b83cc89d324ac280892687531b840c783548673081419590148437018488541998a4a144432f853920a61aaa0cac37120f103d63a88ffa816740cc14f404f96d22db402780f5007e00cc01e8cdb01e618fc2448019001a02cc67e83e909ca11bc402877b032902ce01f8033016506567f2819f1a0103d60278b6d16d203d410d81950c7e12240198019001a439c5c08791033e1fec23784e507d20ffc6ac4195803203d45b6857116d2122410d8b2b0c7e00cc40c8fdb0f221e5c3ca87fb0ef220ec237846d1fca19a43338527026a06640ca819f0e7a1b2c34386f910ba217c40487c7096e13a403e800900962abc0e5421b81ea2db42b8804f0c7e2da42448033007a006400682110f221fec23784e507d233a42738cec826f1b1c2dd40f5809e2db45b4803d006603cc2b8863f0912006410887951076) (ReplayFast.packedGroup 6 0x94c7208b8f172619d43834ba18c8203c414f4b9b8aa60ac45b04b878592383c39487350e4208ec1298b871d452e5e3908b3b056a2d82213c42721c92db62a9855116d92e4e2a985511a0a015488b8ae704ea2d847268e47066225c42d78972971f154c2a887211a0a015488b8ae704ea2d847268e4716762d5c198829312c92e2e0fe80e4970f350402a8b1915ce0b8c7738b8581e23ef204fc5ab0e52161401b82b106a20d4c0438183013e037c11d82531a26467c68a4b818522260a5bacb1901be0c6c0364b3b939625c459d835d218a260a531c729157e0d441a98267031e183c5314b6d84ea08a4008826696c31ca41a8835304ea023c1334b5b85da2c625abc3a1218a2cec14a8209169b21dc43f835f11252d260e68352968f0a244c94b3b920e05e44e54b378aaa15441768ae700260ab2011c02317012cce0fb914e91e71ca44794b2b8ac62e2a2c7c48f0b1d066639e8198826307cc0984b1f8e82418a58cc9bf21112c4e2b290d481eb0e2c07a45fb816e17ea29cc5250a712c1e3a388628e631a7c398492ba1be24aa00ec02b00392bf6100916295cb07cc89d47d18e9a1f424e0c0312049129e25389c0926b02fc49a4adf8eaa41b256cc52f1f4d2b3676c826f1d692b1e0e681d901d12ab601c90fa83c712540f14aa18e2e090c1288d02953718241314a958aee1aec84d47f58b2e166439c42e98d120ba229dc08701063efa20fc53b0fea107a545c473150f061427b4a858e5e1ca432b909894db017c1e64a6783ae073c0dc4a638baa0faa530c59f079d297e02d81e89427093c38b49bd83fa02ec0f44929892e1274714491185660abc0dd48e7815e08d4606483fa0fe08ac09e90d2901714cc05f81e88fbb169c7aa4731894246b2303c6070ab91aa62a181cd03a213e439487e889fb021c13444e98406216c357852f22f50ce63ad833889cf082c22c80e889bb07fc1cf44b7827605da14ec1f1227d078e0138b96804b0a742d58025076612dc0f187d9076f094c54d41e385aa16ac1d9872b03c61c8c296853103aa07743988a5309520b2c15f82d1073e423c17e835309ba19dc0dd83b704aa2a5455a84fd03420c2c48843b78a5a14bc5f78c0b034213a44944025853a0edc012810d0fba091c5b040258b56009427386a910162b7a3eec4a916550ede125825516c2294c542429d8b56159441f83b7137a284c125829d16b62b340128021033a12dc0799094853b15942d583b3096e00a407983a70fa61f743d1877b053a0afc5ee88e715b1284e16889bd04960edc41f85650b562b340128021096e03cc1d387dd0ef6297c08b429d81e6190c84b830b053926f64de82c71425297e566819f16f5284e1db85ab137a1aa427380f3096e20fc0148565074e1f743bd824705962b344738b5a937b0edc41f85650b562b7c0128021096e03cc1d387dd0ef6091c5ab82d117de239e0ce8116876f20fc2b283b70b562bf40128021096e0e9c3ee879911ce301c5d582cb16e9201e403884891cf16ac01280210aca12dc1d387dd0ef6092c5ba82d1057e309c5f2819d200120fe128883f076e301c35f825316662ab241fc83f059616ac41f86a909ce03cc16385ab0d52139c0148565096e0e9c3ee877b022e091c5bd81a116b520fe128880b848e2d5c3cbc585203d1dde40c868ba06a20fa25bc2470f2e16ac40584b70912043429685310a5e1ddc473849d16921a2c5e148e7891214b4298852f17363124345c4812102004c2ac868a8eef122408681e30a621cc429788e717361ddc62448e7891204340f185310e6214bc24e8b4917861dde81390810eee0bf42ac9082896f202c24487c716ea161416584b7180e0954556480b8f2e124c2478c4c8fb3161425b47978f2e12242aa90810b061f623cbc7970912043459587d98fb232c424a8c9a8fb3126c2478ca28f2f1224298852f14da12023bbc7230a5a14c4398908f0d92137233dc5831f19164e296853308b912de018821487a716442c9858b0b5619ec1e98bf114c22e842a28a5f096e139c3548bc88a8b05d40198bec896f006c25b824d11cd12de2c88593096e2f5c2c583d317e229845d0867b0f2e1ddc24a85448f2f14b4298852f093e1204009868b84560c6c18e84dc8a8b164c2c8867b0b1629843ec84b717ae15145ed858f83421bcc5cb44b787a62fc433d84a9160d0f4e2c885930f2e0f4c244849d09262f5c3e3877687a71e5c2c885930cf60c0c2c785450a9614c4299868b17ae1afc40583d315de297c25b82b5171d202e3cb80290a8a19ec2c885930d162f5c35f83a70fa61e8c181858f0a96162c5d089bd2106297c25b82b517c512de01483a70fa61fec3d1852d0a6203c484b829d029e054417584dd0f6212844058777096e11b24dec2e305da2f8c078829c8d171e5c014868a91e300a41d387d30f4603c414e88e1212d1f661618c208d1715142a5868a8f2f16442c9867b0a8a152c2d583b309ce239c3cb86a900561ddc5eb84910d1716b4866467b8b2616444de852d0a62298c467867b14be1a2c086801b211e1ddc0798a868eef14c42998bad07a63192345c68b14c616ac16084e68d1716ac34584e71426049c5b6468b8e461cc42d586c90cf614b4298810d211e138233dc7230a5a14c439885ab0d162e1c345852d0a62138433d84da8d17298c467859115de)))) (q (q (q (ReplayFast.packedGroup 6 0x7d44e184d31179012e1fb85f70f9a100c3fb878501e2190424e8029083a106c02580b1016a00243b988410f52045c2088867053a0a7a109c06d013e2b0c1098721170e0ddc37446a5852a21c2109cac300da0d5404f8b370af6161439787210d92187430f858704260b3c15b8bd70d4a20fc18b8b6d223e0c343c5483f9e2a10446d446a5971e1cbc39086c917ae157c394873515462db4101911f0f161a9406f8b191e3a3ad41728efa8d4b1cdc39487350e4205dc848883f0d492db614988b095470c5c78e8aa301be34d2551cf231e2a37fc76e801f093a03c45b68fbd15461ea25b6c23910c51e2e14989528d4b077c09d808704f5172686c853c8b5b0a54448435586aa01b20bcc1f9173501b604f806d02f10cd618983171306402445e41798af60b0c2c28f891f62157c79082cf056e38b47838029093a415a036c09f02f22b0c390806d170e260c2bd85850e5e1b244e487490702161c2af85f7047609445f085ad059e0adc6098f171e4a2db47008edf1d8e190435280f10b920cd43c5406d97f61ca439a87210e5e2f8415b8b19223e01b25fdc25104a634da5f2cbe517ef077c0724bf59e962fc60758bef817e18425edc8d3201e1f425cdc74d22061f420bcc57b0b0a1c843978ac30d9205e45c38bda971f25dc146893e970f082480a41798af6161439787210d9205e25bac28f127d2b0e161809e8c47188c147828d1101188e49e829710f505e614a85af1121027e390809f0c4605e41ce872916ea2b0c4c18b87072639642bb8707233a39725c3ce650aee3944390839d1306093c1888cf9117a2cee0b582e095871c840bc839d0aa61ca459d8ac30aee15e438385e3130e0a341c9894f1ca6183c20883f71afe374472a4ac396761c840bc839d0e5239641c985e31586261a59dc7210e5239942bb870716752dd6390839d0e521cbc2c2857b0e0e1b245ba8983139627245c383930de23c8a5c3c57b06263c325bac7211677178c5c741798e521c845cd85770b0a39945f78b3b13060e8486281cd120e2e1c5ba8178967716142bb8e6516762e1e33e89ca96771ca439086e506c22cec5c3890697df2e6c5f785830b0a15dc73784111b152fbe5cd85770b0a187c73f85831cde154c5e483f71cf12fae14a887697cb154c2a8873714c6039440580bd0c212f8e068888297bb1a243564b9b8e521c843838b9a979b015c8384b9b9326178c4cb4b8f8d4e0a4c81d8986966f0a541498880907b060c1a9471b9d8208e46b646e98bc61a9e14a88928c47027c5e68b9b166e188c72d8e8f07261c841ce87290e0e2e3c4c346238af61c841ce87290e0e3c841c9872f0e421b247c48cb3196e17dc4c18987130a1bb437486a70cbe0c5c144871b12f622c449e883d09a6183c3118981088e25e25cdc5770b0a3a2a5abc0bd04f52cde04f8bcd166e2d247454821904220f43114b498d8e16f259bc7290e421c1c59b89cb16760ac41a981cd03060e84483836113052cde2bd8fb10e521c841498289052a2cdc75f82391ad60ac45cd83a116922d5a5cdc93d1102183c05e897904f62e6c6ec8fc507f23dd25cdc0df08863de259bc57b0e422db45cd8edb166e2d5c4b283311e0d2f367a1857b1ccd027e1aa809e8fc30a2c4a543558c36264a04fc721013e0e741aa8e670fc2396a1aac5ab0e5e1c842c286c90e521c1c1ce8bcd17ba0d545f0c23b04a23a621aac72916da0d540c5818704a2094c69b803122b52f7659d8bdb8b5e2f5e1498984979b09447874bc7817a2f0e0fe80ea977b2ef473483ff1b052ef620883f71b092e5e04380a2971f1bcc74348039006045a5b0c01100dd2d6e310899294c707340ec80e48a8b0d548cc818b014d027e04f8b8f0c3608ec12985530aa215145ad858314c6100c1f8840b1c6e33ec7348bc31b05298e2c185530cfa1c845cb8b3b1c6e38ec1fb8a631c712d6e39487350e421c1c4e58b3b0de2390c6838b5b16c115162a985511c6a33e488b860f0a8a160c72f841107ee36046e88e608a8b16ac2a28588971f027c73387290e422e3a5c3c18316eb0ad41a94abf81be00b40514a638e52108c55f83e6813f1ca439085870b0a1c1c04f862114c608ec129840316ea272c59d86f117363aaa5bac5530aa2100c20583f11a723a6c6d68bc31e51298e04f8621170e08ec39487210b0a1c1c2c3855316762e6c75483ed14c5027e39487210b0a1c1c2c38bbd0c362dd44e58b3b04761bc45cd8eab1d72104404f8d9696eb2ef439487210b0a1c1c30d85870aa6272c11d825316ea3a6c75083f708223a7c5e48d8e96eb0b245b68b9b166e25c41c186cd0b0a161c2af8551178e3cac7998ec91dc634e43208427222e2dd4793826d1b5a16443cf4bc78b0a154c2af85f707ee10445e38bcd0dd62f5c6b88ae30d4a36625ebcb75179234ea5bac7290e6a1c845ba4bcd9b6e3cdc5e4c4231ba12f1e2a985511a7a36bc79a8bc3a22e183c6e84bbd8e521c842c287070b0e154c5c3823b177a2cec5cd8eb71d52027c6ca83f914c70ac45318eb0977b16145c3823b0592161c2d78bbd1d86378c1588e931d5200a424e86411fe12ef639487210b0a1c1c1498b9b16ae25da5c3c5871e6215442c28f450592383c014855f093a0e9c3e987a3170d1a96320849d00523fc4352883911e12eb602b83ce97271b3441c4b8f8476) (ReplayFast.packedGroup 6 0x1e0e88b8782959b012c31385810aea18142a8806501d602ec1148b1e92d3250422089488b130c0c39e8c8106d20c641328589159a267c4a0895712d214940fb83870d121b3461e882a959b1cf42958441129224144b7895d070e02dc0f68c148b1316245668ce3848e08ec71d4b1f84a608e41228e3e8e2707dc0cc865f0e262c7a66fc93d062a02c41ac835d06c224ec47a818306a60a6c1508bef1271336e4c0828b1291113622686aa99a3180c22e4cc18e8e14f265ec09911f932e600a8013019532d665a8881050a21ea65ac291050e24f2659c2a11fd532a60a583009943012c6508882994708644314ca18c0a0a1c49f4c398b6630e2644c5750b02189c5f24c398cf230e2640c375228d31ce71782471bc131be4468c65850e252262fc871050e22aa62dc891050e253262ac87718a70a1c47a4c4f9ef6091c7414c3591260a1c4a7404b8e421a9c6248c35009622f2624c325201130f6099877f109605641298bdc98731c8439783270d9130c619086c897034064874404b8d4e012c61884270c1e2e0261bc3770be1012e618814f009616042ba842700ea183c2308f9317c930d620e8c3180961a9c8d385f098570a2449f4839a08217c20d4c3850d1a20e40d44c278a86073427b480b83fa202a612c9cb120e308e28c836117b530862258990983f0a840ca4c1b9cde09146a54be597ca094c1238cfe97df04cc1744beb85360ba20c4c4f909e606242414be59cfe09146b047b38e8e07dc3d947e186b21c22311c623111e1f844c14b8f971e264a5b0c8b111560a3445e435586aa07a2454c0f9029920861a381e8903b1a2418786ac8fef14544d847b5820a07a23d6c68902663f5a3a5cf991b5636841fb8da28e7f22a427146cf851a25222cac59507851b2e0c7818709091a967da849f1c5203cc7be46118e8e0cae0ac8fd50d5507160a582fe82fb004c037404b809607140be832b0d4d106e1938b868657264c117824704122f940328bef087e1c845c385510512106c30784550846252488b874b065616f475f8d9307fe3aba195c30306420cac3fb883e8837154c2a8841a8bc7371c42c8f7504f33d3c2068f7082fb07142a985510d4e09e40be841b815618420bec17d0e42106c5c3417d8e4208241d085530aa2026c0d7817d0b6e115430842798e421a9c0e28b87009608bc123827913860c941938319117a2724583895e84f31c8435381c504120e841ac80950512178c1bc836d04f223d44a4893b0e9607cc225851702f643e213cc2090c1e09e422d87ac8bc70a24353804b048e07142fb86a5015623d44a789490e7e178c8c5844b104109e6390820907421b3c5c3417d84121c845c380bd04f205f2353c2931325106e20d802d014e05d48d746a58e4208241ba83a0888f1b2c41541c580960714213860f166e1c8444789a1088e0e748309015138607fc224890706b2223c1b4837712e2272c8918ae4888f071444784270c1e2684056852b045e091c59b85f71836241c0f78325064e0c6445e89c912be2d84583904513850716213860f04da2cdc3908295110a306c5f581c5073a418480a888d03d6111c1ac836906ee21fc353817b0d9a14645729073103620743da8f6d226a40dc09841c5852a2214295822f048e17dc192832706321a942d6887d0e8a0e143448b0711c222343d7904510560da41bb887f0d9a1a9a0d3c1c5034d306e59b8721182f0dd48624c1582f61b345ab42798e521cd4390872f1f8e09e25c0c45f0b6d109e213888f050e252a59bcb371702223a608c3cf018a09ea606cbd700c2183c5304c0786d209a2602c251046e38fa5ffcbff1a6a08ec6854bff84a608e474b4bfb849e08dc67a4bef8aa615448218bef01d12fd60fa90f497e302240514be19ce236341fc8e7a8f17138c39884e08d9f00b405e83970f161b3a5ebc06104512e6e67a823b1a05027e3a481f5013d0d560ec835504f52dd602f84c107a1106e22a841a96db385c4948e2e80db0da41bb897100da272a5b0c36906ee0dd418c89711396241c4af838302f61b3439e8b578d1204cc8014ac39f9207a2382c00b0e09012e025899295471104058483f851222aa3fbc28912722524099912a8f5b154c2a88bf48d9f1cdc39a8b570f5a01cc0b081e9011e1b3a3d6c7370e6a0044367902a8f171ca439a87211632015418f80728d9f1b3c5ab46e9810a06bc05346cf86821822025c72100960a4c5c3841c8c3b00345b04589915625248d48938884f2dd4441441d852a220a109c995062a25da04fc8e10f5a0e52025c04b013e0b1c157829306d20c9c18c832504260a2414a88ab015621c2109c5bd0aa6157c39487350e42162420e8b190426187c30d8e7f1d1a392c71f84270d9e1904739801100ea0a242ca826901be39143cf8d8a8427084c7e1441d8b12107430d861d1a0608e44ca886312a910767e182531a09106e10585530aa240b45f843558682023c3044335868209a2149c29312ed084e11d8e408097027c2c2857b0426012c1ac87210e5e0b0c1b4837706ea1b248309015170e25c44e589071392270c0f5888f0e7a01b68918fcc8097084c1aa806d013e012c4c1429d872a23443e540b183ea2e6a025c57b0b0a161c1ac87210e5e0b0c16782b70d920a144e4894b0e920cd43078f231e2a37fc76e89a1093a26b402583950fa2)) (q (ReplayFast.packedGroup 6 0x426409c835d12a2110409981f71aaa33044b68387103d07ae0c18d80832f1d1c0fb8983130e07ac28a877082731ca484c8d51117d02de32b84e3026a30ac20e804b1092180c09c8963130e242c4a789a5070a04cc05b819682731d1c29285f711560e0461188f702661a2484c813905360aa41748b9311f104e684c86730bee11d4542890108f204e4223890291571d1c0fb88fb03d614643b8465789c604d4615841d0e5222ac6c788b919421ca46c781f700961a343948d8f083a012c3979099054a19cc32b8479117e0d74142893a917f2b345ed468d8e8e14942fb851512ca426487482a5103611d434648b99306272c4b8835d0a2a2f6a45ac2fd05f6051c11448ab89c604d4615841d109222ac65041978882065a455c04b101221ee61188fc90131d1c0fb87290e5e23ec84c8519054a19cc87484750cae207c4be8465101203b2424cc25130502c622080b08d1b36544be41a98316099a09ac06d234e04d445f88bb0e8e14940258c2b117a426420e88ab0e4201b410483a1170e0c0c2fb88c10d1a22b4344884919ce0abc23a88af035222e2424c8bf11761d1c29288b70332354c0f988491a42228a09ac06d026a21ec8d389cc90f704d4346896102662714292804b1856272484c841d129a1c84036820907422e1c18185f70e8221ec4d78ce7055e11d44b981a9136d21ee3a085131902242209ac06d18561074025813513861a348d3895d0c06267c295909912921c8410483a1170e0c0c2fb89c70e7a21ec67382af08ea25bc0d489b2910b077c075487b8e7a257434485f71356354c42487c906d225ba436cde1045e379209ac72100da08241d08b8718561a3443681350c06110209acc2b00da1c845c3820907421a34436874706b20c0c8d382af10f633d43a3804b213204d423a895a90f71d1c67a895890db1d1c0fb830312be469c1ba89cb120e146461e8771903e43a2346c7211aae01b2338c1df01d101b620e806d196911263388708870f1ebc5f58474832f1d1c0fb8525198205e42e4881b032e1dba0f5c7af12a642640998d1305d225f414d847480db107462d841d18de30ac02587210e8e1dc480a839d03d607fc1ac806d117a21c4451860319ce0ddc45a88af11821124891853c80db1dc4390839d06b240540ff81eb0e8e1494615841d00961cbc036888f10f621dc301838719ce0ddc442887f112602dc0bd86cd0a3243a4436881b026645c443e406d89c61dc4390839d06b240540ff81cf03d61d1c615804b00da180c62f830f0d1a23dc4ab8ce706ee11244a88da912c51a363a3868d00d936a68918cc08d1b1cbc3464c5f98561d1c390839d202a07ac0ff806d039e1074025872f18aa36a4346c68d213101b61ac806d120d1dc63908c1709c6107462f8c5503ee0c0c3a38525083a012c21386030632339c6d4887b10fa21fc4428dab070e04cc0bd80b70ee136a6025841d084e1ca43908da9213230d43398dd586ee1c22673c72106d2339c6dbc1cd074136ae61e887c9b531d1c0fb851921d2207c1438c3d1271339e39483530552426262fc41d18bd250e67389429b2f050426c4d958d0e1f226c0c72906de46646c081b692b325744ac871312c530ae20e8c2a8bdb17342f64d8f83060dbc6c6c2a106a536062eb88da834f069c0ab45978b2e16d26bfc289129135ae14688f49abf17342f74d5786322e1a303c60b0c0d35560fc874d061214f4689881e9aa71cf432f86aa9aa311e45434d4b83060652690c7210bee0dac82088af0f922302689c84b027219647b944758e521cbc23a86730cad341e01a812e8d1b0a9417e44b5805a01ca09cc68d02721ca439788090f5e12d2468c2a5223d04d6343813503ee14f4895881f04a6234267ac1f7198230f440f451383ee043c86c8512883b18144c982930156107225ac4b522fe119414d8656883b181420e899295430da41ce45ad8b5a2722509ca131541336e66d888c99c71c84397867906521b2220fccf5127d012e20f8ce3009533e60c281b899eb0a2c4414ced819607a220fc41f19d31c846244ce7850e221a672c08b04cd107e025841f19c718144b44ca1929e0a144c3441f9942469c20f899699bf002c00881fd014d30e68b4892e81630c540584c1589c23054271441f809618144b4804b083e30e44ca4ca391b6099c04580e4991325241428980989f091c1178d10959b142428a89ba8bf7127c261453786c22412220c9910882262220fc04b0c0a25a42fd8ca10096116420f83910a6d25a64bb893d850a24fa29bc04b0c06181429b841e8bf7328439083910412150c20f458999c62b320d4c2190d9a06a229bc5890bf614dc3f9c285129117ee14289688b130a14455453783f21ca4660881f0f5e0a1466f441f92ee107c650804b0c0a1c845c385370c6a16ac45983030e7a17ec28a81f721d2207c4258bdd0b1117ee4a483190bf514de3908ca1170e10fc4598537132117ee651895c8a6f0c0c39e851503ee14dc40f8c3d0b130c644aa441f8e7a012c30186050bee15f42ba85810c4e1624458898112f224f418b851503ee02dc2208537083e3224627881f10360ed4032865f187a1fcc8d5897b12a617ec09a897f12fa30562398a968b1316244594acd9cfe08bc75a45898aa2012c3028ca10c4e08243c18acd0c0615d42c091570e422e1c2a985f70b11) (ReplayFast.packedGroup 6 0x3f3a729d04520c2181418c83691ca209a4062c27d1f7e03141154e51802203041158fce9c873f1472183e68c9b194432687389c6b14b483086c70ebe0e2471a87f50b7538d6822860520c238d4363909b1f9e39360608e4b86864632663c22f198d391e2bf83ae9c8b2c9c7e28e4381823efa71fc0c104d138ee2ce822a9c6b09f47df80590b3a426c190822a9c471b1c8764e0f8c8e191439c4e0182ea01d26ffd113075615e48684ddf823a04a485a4dcb8eae3ff26e3c5750b691a3e348868f0ab936ee3ad8327207936e63ab90bb0d1e19b43644dab88c645f26d4c323223136963ae863897871d6c5c349f983fa115c05f80e91786115c05f89350c061fa43a886370c720dfc2cd89f915b12f0e22b80bf1785365e2b7880f0c82141a273c0bd09cd183e3fa85b48b3f086c140860f0b3d365624584971f01363e00b90b500aa0a026c3c22f04863a5a6c0c13f02ed35962ac85b4991332247b2405b8ab2016a546c5511519355602b80709aa700f41d64d518bb20f8a26ec375064a137248ac7290e3a18ca442c5b30b623d52012c02510c904663ab86388227046400181128ae3245444241e38ae2078a612c627184934d63a9854285d31b6c1744bef861e2fba0acc69902b1303636a910c838b1a7c0e24bd78b4e2f5a5e4c5d517912fde1c79150943f00b406f8d3493db2fdc4f645a18b4230324f6c9ed060a287a23ac02d08e934d68ae80a699d336ec674840308160fc46dc4d218416150a689c0df0c69343e007801300e533a667483f3080a3d42674cdc107da372a673c05714c133060188c6e994b15fc4f74b0780aa2c1a651cd8707da3612644cf81092638ba639c56f00521274865866a98df160410a418983122c9c00a84832171317e158830088872474221892498b716841134c219842264a62ac2b5060130d610180e5017a328a499c933130125ae61a8d0086b725ec47f835b12d5313e85c8b269873125c2458d64986b33ec2078cc4985708241bb9076984b15fc6af4b9b8276428a58fcb1f189e2e6a5c9cb9306592fde18991c097d70b845c9c2ed05bd08d611a824b0462344211ac2351a692e0612682331d2d2c1e2d08228846b08d4685486d894621b2572c00f19492b3631f8668853b07c4343831305392a8e33f89de944f0c6c09f90a293f72a5c27049df8cee138a32ac029093a3fc2084c6550211229e4ef897683f3229c0fc49df91fa0d6c4b349b79b2e05da416c4e30bf717ec27041f983f220b24c1c7370e6a25d608184808427084c45949739c46124470a496f8aea17ba499c933120925b633b86c892670d6c4b741a9a14206a483c48af86b622ba453c1f903ea07c4453491592660d741b089149267283c1ad893288ef138c23b84e092cb0ab416f47bd95ca1ef489a47d18f9e1f4242ccdc712ea2164209840f1ea1256e6d280d11a61256609581be92af14748824447888e44d2084c1090909254e090907c8caf0a8432b835292a30d844a1c68906120a722cac04d0b29246e016806e920307342a1426f84de1dda05bc361016d23e63108b0691af0fd42078dc891a3042454b48bf8a3230e245cc57d0bd522ae10580bf08aa03a2452c14b09c118460fb8610872b1d241ca4885923627ec1af8a2690db03fc097429d8e920a7242bc0bb00c507e60fc81f303ee22922cbc5770b2d167e2cf83ca9093073c5fb48478176051c031483d839e2212416c8d703da246a415c5d507cd202605f845a8fc31cdc39a87cd810a020c0f4435582ea405213bc7370e6a09d413b8354883f1cdc39a841f19ca3fba02dc05b079d1e1605e8b8e8efb023c0f441978276065c00b4771824a0484053468d8356029a338c1cd22cd195e0eb82fc8bef00d405385df802a04ba286c73d0a2a43a205bc315016d11e61b4904488eb073c3384449862a04d2223c857125d04c628c8b810261107e2eb8264883b00440628608870f18146af42e9855220f2036c3870e4201b45c382e880db10744b4832700d90e1e20e836586ca24fa1c0cd0f048a38ea036c06d05d10d96143888285d310744b441a7864a41820cbc11b02ed056618d88d080db33a403688b2819f07c41b088470a1a354a036c99500da30ac20e80cf02b2264c4878cb482b30dd482240cf80da033c0ac890f12ee107420f41599856264a09cc99907ae26a209ac10f03ea0d8428e88470f961f343bf8785034d033e036904506ee04d4036906106064114615841d009617dc18c8369132617fc300813918aa30d40f6873d05d20e0c366817b098a065c7a685290d0e1f24416882b0efa072c6d580cf02b10ba643f82871275065e4448287128904e622c85f3027104d6036904506ee04d209cc5bb0c6904d603681350c024114830841d06320b1c16282c3044e243c62a8943186a043c32f886c826b107421391a7185601b48309045135a012c2cb8907021e272c32f82c7058a0b0c639406d9166265409a841d00da3222058c5df06c901b6036813500961ca439089770272180c0cb867f0fc202c20f5d01f042a00c407341978e521c840cb8359089242620cbc603062a2f6c2878aa3133104e620e8b8e816f145c5ed406d826a107464481351856012c39481f709c601b418a89df1306261c4048d8f0d1901b6271813500da195c05b8997185610740fe812b03d622e4301804b032e))) (q (q (ReplayFast.packedGroup 6 0x133421980bf009e196438c85270386072438888df113a27a406a832a886710dc219842f097610cc21b842f0e4e076427b442f83ca077c291843f0e7211341e2842f147a1b62226c4c309d610d2219c72f086e077c21984c3009e19242188a3d0c0d10de22687ab087e182c02785970d7613ec21b86a90875165e226843f0c161224027891909c6050427d843708763b6c3248e9f0c3113ee3d584fb087e12e425f8597085a3c322cbc6d50a4618f439c44fb889a1eac21f860b0912013c48c84fb07be165c35d86a90c3215f456a46a987be013c24489190a4a180c43787868b2f013c2448919089a149435486030b2e2efc3c3ceb114991aa63d58489009e148c21f843b097218642be86830c8e383c31ec1db09ed1136244804f0a4610fc88884cd099624645378873089a10ec25c863d0c3329c4535444d8912013c48c86030b2e2efc5388cab009e196438c81c303921c4430c892511c6043c18b844c89f710fc3f484fb147a180c2f686a88a3b14743c3895690e729bc02787ab099a10fc88886590e32070c0e487110b6e150c69081cd00ee12e472e8873089e24944718a73143921ce43c8873112a29ce0878e7a94e310042038c5694df132c4ca463d8afa1a0c7078a7514e6124c31e4a6b9d6a312a3d5c04f0a4e1eac21c84cd1492237c53589e9860627a418a8a19041a0aec1cf4a6b8a4e292402786590e32070c0e48711087e113408791111241182e30583c508751eae29385251df518f6324864b0c7a149c29480af14ea29bc53580f708e20b344028a710f562f124f4c303061e3fac4f44ec198ae294c55e4e9f8afa3a7a758c6191d62315a30cc4030c32314251ec04f0afa160c27d86a999060fb462b46978db21ce43f4869707be157227dc3f1080630fa228c1d9085e13ea027c6a90a4e14945228edd009e1aa478a8a3d08a23b043f54a3d8a52149421f8435097228f278acedd009e10fc7864f0f886a10dc394916e9e1b13cc27a872922e93b763548eb896c711cc5b14ec188fa181a534c43f120229a253bc529123d24063a9890094d314a452146a994d2149c2948a3b009e10fc53b91770d5129de74c8a69898a11441d58a689203240487b4a69809e29a420083ed18f529a60278c3f07de312a36cc6d90dba15723fcc6030fd1013e02787f9194e29a42008c5094d31fe402784511dba013c3fc8409194d1fe63fc845114ee1004203840914d2437c62b8089164e0dfc2e88a731e1929a62918ae9161629a41d785d1001a3b0253bc7f908a2148c53b8f0f21be0ebc580800d081632ac2e88ec1964e3b041f44f0f8ff211446258403080a32ac58085d106fe374453b8f0d8a463b023fcc5250a521fe451e4edda1c62c123fcce99009e14a421f85b70ff228cc50b84d109a6290446e83151dba019406a911b11351fe674c84510ff214a424483ab1e1a3c3c1f0c4890a4e14a421f8f1509be1d642a18d21040228ec44d891f07c2026428d8b01223a2cfa78ac4d714813c3e244843f0d46197c26f82070a861d4c5214f0d893a126c6254e938ade3a4a77dc4cb14893b7e04883e89dbb1c640e181c90e223f5a76dc72f085a130a2efc00d0bbd3b262cc8ec89db3149451b4ec98d2e157275cc52b0a4a28c221cc5270a4a26ea027c4390806013c75c43b1880e102c1d8803916013b1e01c808901413b0e2938529147510e602784389d3f17442ae404f88a2013c1d78033007e2acc747c24d16f1013e22883af007e00e4228804f049a102456549f988122c2a21cc4391d621144202840107da2c0463d85d10bde17cc4fc80371d3d27e687d80891ba227e405145cb8a56149c04085cb07b91fae2948525136510e662b85ab08a210fc7478ae91d8610e42f7875d00da18e221cc52b0a4e17042ab85cf0b9a17442e98c3f179602041ee87eb0ed20eec61d8439221a263a21cc0a5234210e41e74ec38a4a2642760c5ef0be6180c3a886d50e723a8e34b8b4e9d1f10246254b2b8c7e3a343fd88411655013e1d790e313de0eac53c804f1757127c5554a3f89562cfa228ce8f175611442bf8579087e18d431085290a4a28fc52684c5225104be009812e88a315fc2c384511706102c565445188a215fc585840716012eae74785790afe32dc2038ca688a314ac29286211756034c2284e8f9d1e3a8c628857518ae3ae62038c4a9d473a3c625840718ae16041238b5e9d1f3a8c7474eb5880632aa751cea308063ac62008caa9d4716042008e9f848e2de274cc52b0a5228b274bc52714693a4e2488e929d1f10042018e8e9d270e9c8538e8c9d1f32ac2ba8ca69d1b149c294863f08d12dde5bb8fe49d13022400b47f99d121fe462e4e899d1215fc65f8407195d3a268718b11081232ba1ddc52b0a520eea743d0a71d07149c29480f308d539ee18a844c877b01241de47f9880232ba228c4510ff21e4a739c755073939c637885690bc9399e018805500e1287e1c686950e71139e3ae90ff08b2139c7fe8fa5205a14ec50f8b5c95ff024c57f4e6588ae02f47e78e3580c238d2730c37b0e19397e2d985b10ab91a4e34986c89cbb1d74301854303a210ea72dc04b1f4939567c7822c9c6b169c1e740c58ebe181471a90d1208a418418c837706d22b4c7288b67018938fe3028fcf1c7e09f2729c5570aa616ea71ace350aa2154c7294ac39586) (ReplayFast.packedGroup 6 0xcda27cc75f170d125637e873888df316c837863884c7098c045877c88a30c640e2444d95a616ea202c109152d0fce1f98e6b1ce90fce1f984051cd1110e221840508223de2221cf6308163d4a21bc5d107d110d645481e888631c9c261442f8ad615942b78f88883315441e843f18aae154c2da43ed871e1d74302873882870e340a187b50d2a0bf21e9c72906a50ece2bc90ec83cf45540db41d5a13218ca0acc4532265013635d90fc804b01344328025087e1cd4391863916b501360268c4d004a10141f68b02810300ec812404d804a01345d386671606102c656404d98fa013465683f100490136557815918d2009420c81d503ce009421f80e9160614cc0698896804b323c218844d189a10bc5bd8437076600a443283d30aca0e9c3e9804d004a32c421a808118fa23943338bd3095e32b2040c42f16f60fe41fb8b0321c232b2026c44d189a1cd40f3852f0a66085c026807907ca31f41fc83f701022c0c65688ef17a510c62178b7b086e0ecc2268c4d0912110c249846f196101362268c4d085e2dec21b83b3005210c43b28bcf009a31a203dc07b0ec910de2268c4d08a231f45d38437160511be3e38c9a88a310bc5bd84510596302c237824f156911be21789c116f511462378b4108621134626842f16f632c42b7844308a20b0c4e08c0b16122ad2228c44d189a1cac391845088df10bc5bd844d189a1cac39182d5059e1146384846f0c5a17c2226c42f1efe2dea217c42f089a11446268ba718fa14b42998aaf195a0fc422d8c8e82b314c42998158885f11342288c4d007210bc2288c4d21be1132237c3f719591146228824515690fb6297853307da11ba228c44d0a5a14cc5ca8533089a14bc228846fa03a31f2228c3ed191d11365818451189a1e342378495089a16e42ba841119591136226878c892b2c0c0f381d5082232b431680e888df164c2968533088a323a228c245156a27743c6444d8b3a08bc5d94443893a12445c68b40886f10443338cac886303cc0788430886b190431f843197d2233c64d442f8e6a1c8c723863287c303cc24a863f08dd0f562bf8faa87631d7c31942d397ae032471a41c98a3207cc37b4189830a08040dd4077871e183439c404f8a56013c03b8527145d05662cd83ca809f056402784c5085d013e1ea815900ee013c21f8189040245748888185089a1c7427c86830aa6374457e82d30371062621f815900ee013c29184310ea61b544808543039a081c27b8649086a246430c857d0e06062459385d1097602242ae83b107c2072430084430a362cfc0ce8b00886b177c1698b270e1510c61ea843f02b2013c48c86190afa2efc341875d0c8e1924613442f80ee3a621eac15900ee132c74c43b180ee14ac515432b831a46d2174c02d1d1107266148c1d09322cb20e3c4b90fe1056603b8eb8819f1a042ae4077809e01dc0ac80cf0e421c7421f82e9095212840e384f70c320f7c0ec857d0392182c2ae41c983921faa174c04f00ee1ae4067843f05d21d44341857d0aee18d2174c04f00ee1ae40ac8077009e10fc8bb82e90c3215f437f8faa85d301dc067804f0b063e341d886830dfe10da0e4c159019e01dc027843f0eb21d743a9917707be22e430c84a90b061a0a0e1c209073505662938525148a149c2948a3b00ee1d742938a4700ee1d4c0ac86a3019e013c26286830afa15dc30f851c82b3056403b804f0a4e149435c8a5c82b301dc3ac85271491033e03b852702b20cac3ac8a490656013c32c80770c9605643ac87530ec207242668527019e0c0c7f581c3062a0c2446441c391aa0c3c4f140cf80ee0cac3a98759009e196432581590ec207242628e970a4e28642938a4b0e321c4432c86ab10a21f3c0e1839506b2149c067835d07aa0ba448143d58a4e280a0e4c71f0e32149c0e187110a52296c5128a5907aa24342948527144a0c0c0e48309223e27d21eac5270a520d641b0835d125a3e54503432b8a4a0cac0acc42f00ee1c740278649150e0f542ad86b91232186437f88b90ebe1c6429284e302b228dc4918a5113d6293c2cb8a1a885f01dc21f871d0e42013c32481c707aa15543ae87531f56246430c43d58ce6013a0e3c43508a21fa203bc525038e01dc195c5271489071e0e3843f06563c3425c8f0e8657071c19581d9086210bc39384bb09ed0cae1ef81c7009e10fc305832b0c8e013c2ae8e9f09f50cae291804f038e0cac21f860b07be0f5427d855c87ab148c02781c7065610fc3058e9e8657192427b81d703b63b6c70741c78fd601de0e3843f1a4201dc2628899087e150c0e880770c1613140e981c7009e149c2918a351232113c30c8a390afa180c34b40779d8610fc69080770a52226a03bc43f0a8607340e3820114ee14a45198099009e070c38885290952128430c80770fe2178452183d5140107262938529144a0c5447441c7838e10fc0e4832b0d4612242a1820709bd165e18480ce8a3b188465b44fb8b061862226c6470c922a1a21cc57d0be510de4fc8caa831f063c3708352838f071c195c1c90fd5071e0e4843f065644440e343e18daa1ce40e98542838f013c32c8715038e070c38885291482247c26b86bf11ba043c21b83e114d110de28e835906c2412450b44338b3627da195cec30393149c21981c90872132c52441c98a4a149c2198a45086e)) (q (ReplayFast.packedGroup 6 0x1d7c19b86312136157c169814b0ea21ab48be87e900ae167c43780730032238c0fe82430c2609b410887930f420a644c8887b132d1fa612180750ec6224c440888d184621da3b1c1fb23350cde35683371105071e06788dd121a0b4c71a892502820e3c5778fa311de0d0c39c86310fd21d5c8be8e530a22167c3b181c707d10d0e7d188ef11ba167c2ed8342924b0504067890d1c6a05bc04b8057066e18d40388e6709ca00cc5de8be0921b025c0a080cf230642bc5e6863521a21d7422e48f391061ab61488976868723742cf8511071e2bbc1a1459f9f160b4c7df434385a6169c7d1814b0ec609a44798349069a1ab204bc141019e237457780970aae168c2d38e3f01ea2b4a0b7d1831f4623bc87880c90a22015c25a802d0b3d025e0678aef11ba05045d691831f4623bc87885d30a2203243b1826902960e3c02b890d067a0d041a182fd03d2025c1f6816f00e600cc16384b909622c52486c141175a43c42e991831f4623bc28880c9019e1d8c134890d0ba632cc134490d975a460c811805702ea380425a8e65158e23cc1a9482783f633e2288c21b230614423b1c057001a46c42cfc86f1aa9033e02b8141104e01d405e89251f46167c18e902311de12d471a88ab21e216842d38073005e46c44868aef0ec6174c5b380cf068218345f540cf80ea02ac8d880cf09c51d8e02b8141104e01d405e89251f46167c18e88ef096a38d445590f10b4201cc01980ab23622164210840b20ce2b1c8038c1f0ec5167e0a0882700ea02f42cf8057124a3e8c71a90f100e600cc8d884b519662d9c8338858904f050402b882723060324878821b1f4623bc4378b3700ae050441391830192086c7d188ef21e221bc18d8cb320c236aa413c14100ae0f3c71a8a610aae249413e80c1017a2cdc1928c07104d21be1c7820300d63edc0ba808f10de447a486c0570062355405e890d124b460c5308280921b0e3c02b803100e6355405e859f04063edc71a8fa321e223bc18d808f2391240e39c84eb1201111e1af8446832b08246e240cf84c20e3c0ca87630e72392c36d80cf05bd05060a08075084e0d5665a875f06a924063268484912f18dc31c859b214912561508300866f115c31a414180ae05040398031006612d419b8bd710e6225424a8411112d12560a0806d092a25a2477c5a30d3e27da24ac057096a0e2424a85a3097e27da24ac20915de125448088ef0aa22eb405f80e908ae17c2480caef0b9a1d7c2f848ef8be612563aa8495207d1a5e37e8ad2828324fc1448993066e2bbc02b88dd11de036c22b90e50a220f3c2d189690ab20e243af90c30e72050437e81d48283050403582030e723edc274904f0d2e3ffa477c33717ae05d431a88e9998213ea472c4591b49238e05f845701d10cde19b85bd0b362f3446e85bb08ae3e943af89688f9f23d461189488f5702441f544fb8f5630143e7433789f6038c19b896890e7238c117887291c7364c1238d7c8d2f3edc39c818b209d13ee577805709f61d5c46e86391f4a18dc2cd8bcd13ee02fc3be84cf0ba212d48d880e903a61a5c1f448df89d612c227dc4fb171d23763018ce68b9b17342e78738919323245c748d582660c3c84248cf8f9a33b2437c105002d0e8643783a091932cdc3c4c06d0f111ed630287b491731c7c80a4821a0be15742e98fbe85eb0bd4410489d8b9a174c880482ba30620ac44e43999c960e6439c48a9830a1b8a44ecfc504f9226610580e888871d545704403888637642218dcf0886100c6df4897912e08ec1238e40912f3a2c1178ebe8f1b174c3c64895912a38dc11d8e6e912b091c1178ea690f321e4123822f1d5d21e673c823b1c7121ce11d8d8a90df074414047eb86ea41923e7c7ab1c6608ec72c47c78c6a01b42f987b58ea218e23d5c2471b0d097629d80a6800f0cc4003825c8f1b2d9c132808b05011e2605e82808f0f2da41d6477d817e180c22b87e88eb3174c27e472b827e18ea38cc06d0c651c56441806711651c4634f8ca88e07288c7c846f7997a220a356c1e905fa038c0b7807488170fa42058b2089cb108471a44af8b661a3a205caff21e20f920aec22b20de01647df40238822008c2098eea812f0154017911717da01c405e815c8047104c0118fb51bf1024e5088421075e002c0068a29079d008e20983ff081613940068023075e025c77c40238d5a104c01184a91e09008e20984e507fe3bd40498ec50d5a008c38185870af2392478088190b221e44257863f0ded008e20986ad091201247bf8e4900461bda272c6ad093e1c5427284131df9139638884e500923dfc3568489082612a478280231c9113962098ef309ca154c1d7800b08260ffc2ab83cf08423bd238ac40b08263be2388c4e50aa6104c381c9ef1a4d139620984e50d5a1bde24f8efc89cb1ab4244846501e612a47bf84e4812f3bd45088ef2804703cc01088190046025c3c844e587fe104c77a8e491e0a3bf41f4863f103213944ff46ad8d5a104c7d786f721d63c0237bc24d1c911ab620991651a4d1aa67a0849d1e591a0634a8da88ce7180c1e3843a8c970c1c8a94355840a0d52298c531229518f62ac85550b75188632782ac8c3315542f5460d8afa17ba19fc33f0559182e0fe81ba8c030e1409987888b2702bc11c8a808a4708f412086ac8a3b1d7c1ce44fb8412) (ReplayFast.packedGroup 6 0x1b5c1b687088287038c06d813f064642cc0f484e902860bd439d808f03211ad63a3881d1faa23521ccc6050ebe0e24104915709f202f4857839903d22b0c7e383b10aa2155c52586fd0be50e6687f84f922ae18143af83890682023c1cc8b6704d2434435a8e52965b0e2417982f10732023c0f446cd8d2a30c20e4c6cd06be0722590c3e707ca176427b4b0381c22bda554c389038e287c3278aa88c8f1a0c58186450c8e18a43188738960735943414025804a2c0a02fc02500bd0016012800482cf00940b34a01804a2802358c0250d61233e01288ce8b9b00942e64903804a240a480c02512011d8e0128762873300941cc42f5804a0bd221ac02508691b0601286c0961f00945874263804a098a310c0250c4101de0128076828700940a14975804a25d2307c0250c1d2b0e0128ac28f9b00943e6464d804a193258cc0251c1d2c560128e54943f009450f49bd804a26f23fac0250fe903d601280f48c9f00943274b09804a466a57bc0252019040e012810295e700945fb4aeb804a4522553c0252055214e01288529497009483f49f3804a2c62361c0250d8524ae0129030924f00947f348eb804a402a473c0251f9503e601280f88e73009439c41e9804a07a2432c30314251cd66ac8d45081e334a391c0552229199e2ac85550b7114ce2b78ba28a5f005413443b7801608a2012c3b7004914b647583ea88131b1c4e74313862627ca04bc12b012d0fbe2ad85550bdd0ede29783b70a5a14cc20483ef07ea3004333852f08120edc296853308b60ff41f78aaf15ed199e297840907ea0fec5848b1512563162297c52f0a66199c47383e288130edc2968533081231042008bfc88130edc296853308b62c5463b8aaf08122bca284c57f0bdd0ede39a8723149618cc52587350e4618e41db85330a5e14241f1852d10ca249c6204865876e14cc297850907c6292c432852d081e2bcc22e80df04a62a9a525c3b70a6614bc28483e31496437c5908c41190a10043168c7694972c24579862d081231da1dbc5330a5e14241f183ef07fa0fec1fa83b7149618b458490df18b1292e39a872314950ede1fa83fd07de1cd4391863310ca14b42998b2d15d6311422e80df076d2cb62968533155e249c57b4b0d86f606ea525cc4515ee437c31c4509961a155c2ad90bb0a1214bc28a84ff1495294600590c68a132c342ab855b217614b42978a450a122942493c92708b92c3639188e716122c345908c8507ea3162590c40d07f6310258acb15080e0fec63b4b15990a0fbc64a4b0d8aa6156c86f81d496132c2458683fd19092c2620983fb15e5239e2a9852f0a6640741f28fe911ce31642098aea91cf10342078b0c8caf121432486d10e110e7e1d683ab00163fda11fc8e7047d073618c81cd0cae0bf438e839e8cf31e0c66f82288cdf19e4337855c96070e243af864c95eb19042b486f10b8e19a4420879b0f46001a52fc49f21d5017e02f8a5e95df1d5433f8dd495c345540dc4ad586fe0fa42ec870a959b07ec84881b6818f031c00b4ab5a3420392511c1fb03ae06dc216c09b013a04ea1eac18514450f3e5eb8fc11c6900162e8857f0b360ebc005800d079e0f441f4842d1d921b647f387390b6a1d3c1ea40018002001408a468d806a02143464aa98bb6157245fc59d0b710cde1bd86d50ea60cdc0c4423f815e2df411f8b528baf1ca431c41dd83b6077220fc1f3117d04c60f98130860f1d1c2eb4235860e08d213bc277083d164e5c885928ce7031c339433f820a0cfa48cc4a912312a762298e5c94ef021c7254a75809e2ce2539c04f188529c60278aa894df013c6484a6b809e3232534c04f175129860278c0294bb013c5b74a5b809e2bd252cc04f1925293e0278c74949b013c6454a49809e325a523c04f18c1290e1c28b5694830c2c61e48bf8e8222fa2ebc30f19e9107e2eb841e860f09245c0409f860e027a51ec0231b3528ee229915c8a87081c2a14a2587f63522511c1fb024606ea1cfc1cf073d287638884de943312fc1e84353824e0b720e6c7270e3e0da40e68352940f02748aa4a038e8e2f724fec59d2105231625c821a8d7300a42b79056817f02fc4fe46b18d621ae439c4167953a037c0b3805300a22312500c6270c5e383a4ffca510a3e248a4fcc6910b5127d63ab86c70c711b7e36d86df1cbd27ae6d78f39033e38224f4c32d0586455a4f1c5750bd525b62b783a692af135c231492d8e9e25b2492c75b073a0adc0e3490d8e521c22477c69505fd1aae36b875306e6352c10081830e120b040dd43098d120c2435548dd9f3a369a45cc7270e1121ee7ae8dbf07fa3d3a437c06d0c6d17260fb85c8900f210456647e9a1ae14e2286c1f70a191e861898c228f3b0dbc8c047938eba116431b41dd83ba1ce217dc69505f50a7e198829f0f3a4162238c5290a4e11c2098c74102611c3e03691008d5b01b421e46878cfe1c32273c60509cd167e179822a863f081418f813f11720bf20e6c1cd073d157e1bb8e7286f307fc1bc90768a23074487943ed8eaa0db46db90788687075c0e781ba866f0b04384429981921c3a0e3c3210d2a0bf40e78dc482df15442ac85b103a905060bf811d0375033e343831501da201c355409783fe0dd40dd40198282144404b890d019e237471a816f038e0e3c5778fa311de0d0c39c875707da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ea3fbc50f0fed399e69c82411d3531f60708ae51ccd226e31585750c5a42bc2ce889a974700b425a8c7d002d063602a9117126e2fb42ac8a4b170206341958017030e1b8a1f5c22900220faa039c073174605c2786c32b09e910d68aa84349dbf1a3416f434b86960414156418d831a062c3714ca386563b7a1f9c3f31946360a1bec34506fa06148264f0596321a0a34dc55d0d3616a2651c3f319453bf63028b0698bf1a3c36f444d8aea11324f4cc5f13d13bce5f68ef290d72e8c1be47ab8e3e1c944358bed222e04fc5c084e90aae1eaa77dc08f02e246c277ccb7b0f053bd65e386789de746c47d48e129dd7015c25a4e9d8092011c74e4edd8bb61ce276dc31d0bfd19be359875713ca1b7c36085db09f917fe3ab816f10c218cc36485ff0cdd160e2c183ae9d8b0d243624c0780be301c0f44ec38d3e052c17f82b10e213afe1e583cd078315441e04eb987c60f942a9800d04293ade1c6814b0d3e07a41a6873896af0e340a58b571fd5254e4a98b4a8b331664350433d867a0b8416f834715850cf619a833d15860b7275ac2031cfa428a133c08f04d2099c0c386051b1d099672882648e0f1d443834b158ce2085c05781fd178e2c523bec0d701ba24d43be89f7203643ea758c65305b13abe2f385e91eaa39224ffc6fd0b9e17ca498c93113fd3a9e3278e5e9d331a6417e4e978d32447a492c5750be501de2cc859d124a01da012c389004a2c64258492594ee3e2a19ac08f066918263ad82c3204a40541b48925001a074485586089c7f09a471f859d1ca139361c7828104fa39343604d879632361a0e9c1d303c205da63ac08f04d126f60fe81af013a26f463a4e8b8b621b7c495837c979b15d472985bb179a17ca744c781219d3a060af8b4a962b167458a4e7d824a065a6acc5cd0bdd31a63468e5c91d70e2c39c88eb18d10d5e36d835698fb04ec63e4ced81ae0374016873b01363562131cced04c539ee85e86c90d2a08b2739c103090d362e7fa84b0989317343714b4b8f9a029a239c75f07120da462482c509c613842588473004a362a467c1af0f9a2d2c467471d8c9a120a0b9c17302da06e22ebc71d0bad1b363ad86cc9cdf017c1e84e6b96b60892733ce5d0f9a0642732c49f1f5d165e34485969cbb038406c81e89cb32e2c1b78fa09cab179c3a885e90dfa392634c87389c830c7433786c89c4f0e3c13e8fbf00b236aa5a7c05904552cb60088b4e872f0e5c5964e1385fe0abc1804cb3835e02746594e0f8d2a0c744964dd58e9e287a6e7c38f0e720a0434c85a5045536de34f84e09b5f1b141964dab949608aa6d4d15f01d9369e107832d05e207a26d2c49911a9366e46a849d1ec131a636d855c969f002c63445318a622d3a57ccaf9096212ec2704d938c0a0e3c2f48c409b1712ec3718738829b1504262814c9b0f1934258469389b61d3c3494d7d8206120a6b2c58116a11a6634e86990ab9356609d81e89aab09a42ad82ac9a7b176439c4d1b8aa613f261ec49d09363d7a12fc27304be30f2682c6fd0d8933e63c6827c829b07a426f8435029a040c2584cf58682023c5b34ced868207a247cc8f90f65339e37e87010e711b1635b86c50e710176070805c809700c410a804b230a0a0400990ee99bf1604669c89d0be532f63028c6f001a33048708581113a17cc8808a6320f22d9a659c38f02762dea658c62105b507960e981e501d532b655184e308ee047c2584ca98116032a5fbc5cd0be52a9e5538bf700dd326e39287370c65141e2838116992f1a3c3644c9587360e740e8914299271c2439385a91ea932466d780d301a234f2466c5811199323e3028217015e179c3da8751188a0b6c327855d0b4a087c07a86208b3f16942cf4c8d8ea21c62645cd191a360fd468b4c85842e02bc32782f70b9a157202ec037017a085c057901f0aa2154c025853b2202029c1348c7500ba2c22613c581184d31f60c381e898ef15045534c75845645547d481e898d3004c6c74c619ca609a262cc1d903a206ea575c7270e3a1b2244dc0bd1042181487f867115d61d62155c0bd071e02740c18d4b16120aac5ad81450276226a62acb190c9e0b7a626c7b50be531162be85f317c317a43a88a010df62f82621c57f0be53106347892a987b04ec3b14c318dfe2c62613c89d0bdd302e553806e8f8f15442ab87c6980f13041e64c058b4a03d2601cfc704522c248d04c01840603a25fec61d02e3058c0b881e891cf173c4734baf975e16d25fbc16317d31f340514be194961572421c237049e210c72087231a092f761c681fd013a026c06f80d91f52018c5e9d15503d10fae36c83ea979f1f3400b4bcd8dfa1fd25e2c1d303ca03a25dfcbc309f216f25d3c71f0e5e18da50bc19103d1226e080814c8deb2e9c11786f48d7b1af42dd832d0b323152145c89b0516285a5dec75f189113c627883eb8bb20faa5d9c4ef03b92ea61a682688deb3adc75086f51d652e9e7408e7d0dea398a36fc38b0dbe1ce25d1c18b1ffd2e564de91a09723115c7e94b8d83a2449a5c0c38d027e07a25bec3a902112dee10180bd03d12dbe18d8952839b0a841b481cc96d3097c0c591391f7d2d6e02e805903d12d5e1a381e8968315bc86a4b39893a203c82a896c92e706ac0f448d591aa25cc71384971c2525ce245848d1c3123564b98e2a8647) (ReplayFast.packedGroup 6 0x2dc38b82ed076e13842718a970e62128c16f441b932e25dc791841a876f0d6420d416f8a6e115c1508179032a239405b838d0c5e2b4c1db88650e2e0bcc2c48ad304120e640b782288b130e3431788650e2e0bcc2e68c4505da38d421f858905be138427185a989462a5a1dbccdf076e31ba2c4c2130a7b0d644c34537854205e40ca88e50c6a44b40738995132e26444bb87a111fa2b4c77a44c7932211265ed897686c30d8438987f708910a860bc819511ca02dc58f8ec309c106564728179016e065421f845705422fb471a8031005e131c1d8841b06b21384271873117d5131e8d8817901b6038c05b862f15a6445c87f889d04d23adc27042a1816e0a8434e8475803216a2150c19508ea343c8d8817901b6037c071845711ca02dc1c68bad09c2138c60a8711029625641508a1688eb05e447280b708ea21844528e1288eb05e447280b7198213ec27082af0e21065631a8ad3032911be5ed87f286c31c4c5ed8448832b18d42eb88e5016e46c40ca8361222e2fb487f889d005a09a45638d8c86c318d4660858908820c1600c8934832b44b44728359003224d4220841a82f301b405b8695071a065442981790b6216cc620419582f216c42d980b70d2a1d5c1828b9106c218a450f901711d6065487f85db09fa09a400683af10b1065605b817906c218a42378475032a1d5c1828b910b6216cc50f9017071a44540058147204a0ebc42c8e5d0d1a1aec5f541958eae16c434a85b311d6287c0ca838d1d16131c11490ff0bb613f472c44c783fa0e3400880bb028e26f4072447588de0d843ab80b702f20c145c885b30b6218a422c843f032a1a5447586c705fe07144248a6d17ba11ce5a988a7130d11be05b875702f20d843148a1f0b6216cc34a91b111d611bc391918d21fd11be85780b706c205e43ab8305172216c42d98629143e037c4ee89c1202e0c743a58243046e210c71b83f71c71106e5a9898686c31d5c05b8179060a16c47fe836101ce19e40bc80b706c220f436388ee86c302dc0bc83050eae18dc7fe869523622c1c36382ff08ea4492182c5b30d2a1d5c1c68bf682f302dc707817883f307f40f880d91f2d07c60728a0703d105e605b8edb016e1a543ab838d0b9a2b4c720416f8176004400588ed16b603940538185189105265698632816f02dc0a4816f00da05e43ae879312ee0e245e6915682f305bc0a48e5300da02dc4bb915706ee05e427084e303e2437c2bc83b310923b242fd41f1a2ae1d7c5c382c708e505e60a4899102de16ac03288b3132a1ad44aa416f816e01b44bb875f22ae2e1c1048399076244b41618377115a05bc58f8ca52362037c44a8b2710e60fe443c416f98b6089c56983b082931d5c20d80b712ed04d60a4901a816f0c1405b813502de10fc22c81f10c5a394c142893f21fe42bc71f909b0dae15dc383835902f222ea0f8c13507220cb405b8751060a0a14646893f21fe42bc0f8871718de00345ac8c6f001e17a48578cbd057a323a0f8d1b113e61b5c5b3416f872204d419680b70ea205bc1428e5b213642bc49f416f8ea21ed42378310826b02dc09a816f0c520a1449f8885071e1b020b7c16f026a02dc3a88285191a24fc2f485e7071e42bc6228c9682df1b1c05b867700da04d422c843f060a32342f485e7050a1a3c07a893f071e43fc05e8d931a0a1d645b38559001a00548d88c6f055a2e2c16f810d0bbe131c4c8874d02f222bc7a685c8826b2c24857893c816f0c141c8816f026a1d0c0f8843f08b207e429b853d02f2207c4608361148223dc05b896283e30e4409a832d02de1f1c273875d08de0c442d582851942253447a893903e225423e3c391026a0cb40b783050a6e2c5485787c71c7627f48d080e68f8f42bc3e38634962b0a141c88b148f8f337c38b87c721052c56650894d0f4223d229bc13502de14dc45d413582de0c1409a843f08b21f3e1c88f21130d04d60b7830507221f3c26881348f9f2c24857816f060a0e443e74b098eae11bc87f86051b96227486e8fa518be38fa3e7c2850f9e3282188cf5f0c6905be0b78391065a0c441ac81fd060a2c540368285127e43fc05e90af0c76426c05e8b091716407c38b4b0981be2cb483a81be8c7715442a98e510c762c241344b1583fa0a1449f80bd215e2f1c79b80e9162a344a7afc4fb0b0207aa0b7c75700da0a1449f90ff017a42bc79b816f21a2420c3378b8a9e6f2b4c775c1fd21fe02f48578e510c762c245b34b1593fa2c52456c8e3126a3bac05f43119e6e0c16188830511593cde4878f36917722ec4e2895d013e085c10c90af12913cde4c88f3717b50d86484836113993d4e44286bb0e0d3d3e36b87069e6f14544cb4f298e521c2a29bc537138d3c9608e8129002d1d0e3a48743139922be45788a29e470d744b348c191820d844514c4983b607740c18c489e43265c1b088fc886f15fc2f983af0daa003421b4b5392ee0c444594a81820612120c3c1870d5d08f60578b53047a08c45404f15970202443574073871601ca5a9c0af152208cc5a9482d89c21a7c4164db98d3216a2435d15510d524b639d81708d2336e4348892c9e1f085c11389ab815e292a4c3c97702f226424c2c71117ae2a5a09ac997116625dc47e813513150f462ab83d08893271c45d89c51356112448247139302261445889870e26)) (q (ReplayFast.packedGroup 6 0x5e450981a504be218409f8d81057a0bf212fc0b700ba080c12e90ff0c0a02f4890901f0a7600dc133425d844e0f04112417980ba0c6c181819500ba02dc0bc90ff09ce02f489090cf087e0e6412e8c8d04bd099e31d80a684bf25dc4c389970f9e0d7404e825f12cd097630290ff04ba2b4c602875882f3065410b80af00ba080c05b8e6b044a298c00586e902f10656857819509f225a20cac0b7163e42bc1618179a2ae25a205fc05d040605e413385b1017e18143148782817f02dc02e8267017e43fc05e866f224102fe13385b10b6605e410b80af0eae02dc02e872b032a1acc39c90a3226e080c05f91150f060fac5ad862d0d1a2162133c0b700ba065450985ff034b43840d2425d84563bac8d0418da0424094424818c83f308bc12282431a1506964248c6f031b00ec85140b780ba080c034806b031a1d4405b81f9137e3bf4391859d1c7643fc05e8eaf170218dc13381431ca50656194805c816f06343a8805d032a06944df8efd0c7218cc2f485e7188a02dc12e87390dfa2cea12ec7270d3227ca0caccc11919063602e806b00d2080c0fc826f031a1c8c7298e3b21fe02f41338b80831b02dc0fc89bf00ba01ac034825d027e063487f80bd16f6023c27480730e7606445b3810510c20bf20c6c05d04ba080c034806b03f226fc0ca8935016e445c2a8855705da037c06d89ef15a606343d5885885db09740fc80b7222e155c02e85511d2e04fc101806900d626fc1768b81180204145e742eda22e1a74142c0b9239109760fc805d02c60972137c1f91dfa26fc02e806b00d21d5c13785b10e4638ec39590ff16f6287c2ed826684df1d5c0fc89bf00ba18e43198ad32106445c0a190fe832b38d42d3819484bb26fc02e806b00d208ac112855721fe099c5bd41f9816e13e40b741a582f201740358069016e13e418884fb01be036c7bf8cc1042a326c4308553223227b43a58ca302e106563be88e282f3017419c816fa15e25a20a3c09107c902de0ba805d80da05bc22c817900ba02dc1c68195034a03840a3862d1ca6426c2ce857703e208a487f84fd1b6e03d20f8c00b16b61ba4386414782de069406c80e1032a051c02e8751016e0e3431985e921c2179c757869910ca1c5c525822301ea0bc436a81f118f906960b7845908ae05e40a3805d0ea202dc42481a50c5a0bb40fc421d96b608a20fcc38d1b6e1ce436a8d5110b106960a3884902de065422c843f00ba1d4405b838d0c6617a42f38eaf0d32292c11180f50dfa455c0fc8472832b05bc22c8179028e01743a880b7071a06540d2862d09c21a7c0a5873901ea1b5463e8aa31cc1069631990e1163d065605b8179028e05bc22b84591092065412e82ed0c5a21620cac14700ba1d440bc80b70c662c7c2f485e70d3227a417f416f80da05e402e8751221e051c41e80e7016e0e3431c86371f4a225c0b790211ca62abc8528bb92136211c8ab889b0d321fd420a82ff0d7a125446d86d5121e32b41598441054209bc0ca81a5074624ca0a3c90f00da051c06f802d00ba1d440bc80b7071a18e431b89c1112e179c49a8dd12362343c5f6816f0882363c0539157181a06540d283d71d5a08bc73a41a592fe0a144a3419592f20a144a0416f8ea218e45e68636828f01b40a38179016e01748d8875102de06543198e530e4643fc6db80f504d106565f6802f00621d441c68eaf0bce311452586fd17d505be0a3845702f202dc02e91b102de2774316819482df1d441c686330bd23abc2f3869908e9051e0bc805d23621d44887806d0c723e944ee89c11ca6426c22083e707e608bc7528d91081e3aca02ec06d00b9037632482de80bb017405b81a50c62355c02e8179034a394c31e863108b202dc1c680dd01b2408486f80e102de426c2bb814721fe087427e8b030679051e02e8179034a02dc22c86310c7a394c06e902121be05bc84d8577071a44540058147172a1a343748bea82df0e3427084e30d3e1c440e2814b0e72125415a82b31cba1b8c27784b081bb01740bc81a51ca618b422c845701ba02dc42482ed02de390c42c42ed876620b20b7c179034a10fc22c80dd109201743168457016e05bc6db84950835097672983e707c600448388c1482df394c88a801102dd069602e81791ca62494412805d02f2394c492879301ba039c86f9021016e06948578bc7213609742bb803505da0d645f542ed82f2084c1b084c709621cfc49841a582f2084c02e8e53124a1e4c5d380dd01ce437c41e80b7071a19c45ca9021222a384c180849505460a840d288a7089211bc4c042a18136027400b41a5834a15c428b8515121506960d28407081a3caa06ec05d13ba037439190ff0542115c31680df1f8a2162150c05d01ba1c8c87f805513ba0a8425a8ce9060a3f12150c57519a5037602e817913ba037422b862d01be46c40cace5302df0f9c42c40dd82de1e4c4128ba7215e01744e080b7032a00b406e8ef3115a110437a8ca084df3b3479a8ea11cc63cec1378e08832b05bc02e81791ca646c44ee8019126a0f9c674416f80ba05e4226405d82f202dc4728195054214dc21f84571c6a05bc48a83b104260edc29e878b05da407c01b855300ba236c2a2841a85db0e3438b82ed05e23b7c72e453d82f2084c21f853c876f38d40bc80b7076e3dfc60a8eb910b10ede0bc82131c6a) (ReplayFast.packedGroup 6 0x1df685a8fbe811b023459340c797ae089462d80590879030e06180c68b532f5c2d48bea8e9b1c84486474393a60b7a398c71f11711c8e62785f88e2f3bdc1fc8d9e8d9717e45938afd0bbd1b2650e832c8acf3d5438442119c5206746e9401d88de00742b982110ace21ea326c64d20f51aa66ca8f59091a3d92348cf851eba12447be46519872351c2468d4e8c6f42c432b4351875204241a8834f0ca21b2a314c6a91c150aa67ae8dd307f23dc2141c2a9069e417c141412f801604ba242c2b3047a2df47fa40dd8212037424246218bb237422ffc1b117d114be64490a91c4a124470b43498bb60d2429786208baf33e465a43e38b621d5c02e84570d661c5a109c3a91f8a441a0f8c5c70b8a3b2a0e2c72b1969049602f81e90116005a06acc9101a60354667411b838a07c408d81250e560f8c3a141f1838a2e341f1805d0765071610981f10bfe1a440f88213038a41843ae85ff0e9a175c3648695118d175e2be85f30bae231a2ffc6290e990f2e1e583cd0aae275217dc4cb0799084e0e2874d03e241842ff821283e3071431b82fb0eba189483081f10b621acc39187178aea1cc231bc1f10c5307148308212883f017489980a485f707143ae805d05f618dc38b841f0c52231c1c68a1f0f1632d2391c38d118d1c5e02e87150e451bf625d89028c6f107c0e282fb0c6d18ee42683108c6f18a4229805d1ca618dc42c8e43196918de7298dd104260c4220fc1c50eba21ba17dd061038b07145ff824f046e094468842ed86921c5a152c8fd06be259a0e2c77d05da23bc0ef838d0b62073c0eb81c51cde1d5c34a82fb0b6601741528e5f2132175c31d86fd0c6d0bb620f82ec88af0e3c1c48cb4883f0e3c1c4874285db1df402e841f0c520bb422b8e4d1969115e3be841f0c521b0435984570d761d5c3c4441f8efa107c31285b30b621d5c359873192561e4a20fc77d0eae21ba176c77d00ba147435d87a10c5a1eac0fc8081056e0bb438a8731046e3374684841f1a291eae81081f88f431df43ab86b30abe21bc3c9c5cd12491e2e17d88ef0c9e075c0e781df1cbe176c579478981fa4094040800f196103f675880fc8efb1d344598995061e13840e289548e9b2ffc0f8c74d0c5a07c4374874f80ba220a3a6cbff03e20bb239fc9e51dba13f2176c05d0e2a0bb466641f1a04207c2188c74d0e7e1034188474d9e2e3c7c1fa8f1a8e9707bc43a474380ba32d239fcf1307f63c4223fc64d08fd03f616c80fd05c11cc611b824f1a1915ae121824f19fd0cf62b5833d074d1cae3029184807700ec63747239a5e34dc2068d328e2f176c37142ff9c6a0bfa389c05d08b91bf621e845c8deb44f420d45d58baa07a20fcc1f103f22fea374d05d12b5168e3fa855c85ff07141e58a6d0b460bfa0aec59d02b91b7e45a906e850707641414191868e0642335c0f91a0d199633585470cc91b6e78e8d31049a395a35ece7309611ae60d08d788d3b42dc384432b8656051a149c07500ba0a4a34cc05d0f122e3a33cc1b3035e07a2185c31706162582082c02921290406080810487672cdc7e78cb4847b08f446a849b076519be39987250d9117267ce88dd0b920fd46d14653932a16bc4c945d5976607821f4c63b07d116fe2ea85d90d860fc224acb6d0b7e125231dc5d51a7918d60368619a2022e3a2fdc3f112dd175e1c686950b9917267ce8da085270a4c03a45bf96da24a424c8f84852713e44c980ab0525162651c89d7051a28522b8c42114522eb22a2c74f0e1114f61c68e488a773ce46e6819d1c3d14de0c78afe8a6343c483382988097012c5c7451795fe063c58d45158aea16e42ab896e89f32d1c49f44e78abe17c2263c607087512567b2849b1eb911de2be86ff1ab111d64df8055126e02f413f44738ab61862237c46f08e639b41fe8d8288e70fd41fc8d8888df3614734840f1ced116602e806d225a32d222bc7570dbd113602e8c26886f174421b4449813632ca220c02916710c263a48308883f127435c40cf8e92033a182c49d1b2d096e12d830485531b6c154441b83e63f82060c0c116d110561c78b7a87e704fc5b743238eaa0c8a1f5c7531a4100ae01585be8697194c1a543e7842e26aa17ac38d05e9032e06581e886270c4c4f0830d14410f8e3af9008867f0b7419f82e087af1d941e0c7d3074d0ede46185e48767123c6d28f5a876334c41228e5687471d5c3128ea6843f087c7e743999a7e094c79e436189c211dc54b433d8fae1792188c3f71e31041608281e8860b02bc11c8a9085db34bc2088d3685530aa41a8426f9b160b7a11ecf611b363d5c46a4063828a12e403141e1820624020d2d0cf017202ec73e8b8c831b078426140e381c6036c0f441798a621ce20b7cc0d137502fe1af841e816f23f44cb8991184625da02ec05d040602dc0bc80bf031a08f40b7859d034a360412f82678d1a298a12fc72b04062d6c5bd822883e307e467b82391c6502fe0bc80bf016e0174101816f042e16747e480af034a0bcc84d863d1ca642942bb825f0c6218a439c81f121fe02f45618c35010e2ea20f8c217015e1674101911501762d6c8908c03234207c4454425f842e02bc10186711df106960bc80bf016e01741018e3b20de002c00880bb21fe4484053863b213506563a8870a82df01745de816e82f302dc02e8203032a))) (q (q (ReplayFast.packedGroup 6 0x2de0bb812700d601a405b813f04060e343e68ae5002d049e0938a27016f05dc05b80d700d601a41018161010e0e2c09d827682c3058405b8285038611d434c428582ea02da13bc47b1535074e21781d31eca15a47b141d38ac2158c7b341978e4a45b2085c05d0d322e3c7d18842816f05dc0b08127016e468457281d3171a135426480a70406062c01b8797042a065c16d8555010e0ab41d486bc816f080c19286af064a017405b810b071e2e3a085c177006e05941018b4a816f05dc06c83250606049c26984c902c2025405380ef161e042c33f80b682c3049c101816102ee09dc035838902c62d2a0b0c16102ee025413b80d7050a42b434c4285814e03bc035806900ba13540b885bd050a420c27d42858ab20cfc33f886a84ef05840bb820300ba2e3485184d3027a09dc01b8197011201b410a855116ea1f1c867427782c213540c5c05d0b7a284a0b0c161017a01741928b8e82c305dc04a80a70406062c0b0806b058606460778b4a8317029c0bb80950406132416180ef00ba134c26a8165161e16f40758b1f0436062c13b834120ce1f1a0c5c05d09aa16f458f80a702ee025407791a282ef05dc14c818b017a070c02e8b8e82ef017426a91210b7a01ac0c5816b053205dc63782e10afa19fc5468473222e13ea0bbc05d2242058c0b5806b03160a641018285071a13a40e181910fb20b6c151817700da1df45c7419183160a64142912102d6029c16b819110b10a1602e912100d6062c034807302c60a640e1847b1191098e152899684770be417e85a50f05062e11d838902e601ac034818b0532029c02e84d502c605c42de841501c62e1c38f8285044a23a42de8653080508ee0b9818b00ba058c20a8b8e83af2dd421e418b89a62b1c264805d14c6062c035806908b608540ec85510aa627dc65186ac8317075c14c81db03b2098c02e8a6309aa16f41b48adf09d224c40c582bb063e08ea131ca6303ae076c0ec805d04062b1c274845b099201a413190f1171d062e09384c9014e0d4c0c584b0853305d40b9426f8a06263a12fc56f0ed908fe27684f2821712c43a184ed04dd041e083810a82e7134c101805d0d72039a085c09109da14b2053c203014e05cc11f810b085a097a11fc23f0b0e27ba11fc1730532026c04e8123014e080c86f84b7047e33b214cc203014e05cc12f806b00d2048c570425f8246299c08541739efe12ac0b9816304be035c0358069014e12a410182dd00e627bc5a58ae50aaa0e34156425f82e6277405389ef1efe154414c8ac7178a097c27d429982e6036c4f785511efe01744ee806b00d2029c26484d300e627dc22d8531045213ea0c8c2a3108d05de1c68b81020206420b9c1730406029c08584d3107a2ab402e90e30aa22dd403687c682e7080c0538849021712ac0bb40a782ea029c091820302e6042c21690e30aaa0a640ec891085331d8c15781bb02fe0c6c156410b814e05cc09184a902ca127c7bf829905be02740d7810b1d110a6605381731efe059409184a901b20b7c2c9867882e7029c531817284c7076c0ec8263066a2bfc1e882988323023c0c844f38fe2419c13486dd09e51d2e1c48a63038239aa2b3c5f1176a159a35cc80901c91abe02e80a9171d029e02e832502ea059426984c904061abc0538785219d029e556803900ba438c06c8551014e116c8d087e123291abe0ba855780ba0c943c291208317427c0c5423b847611ee49b908308ea10542ab8c74847708ec742822f1d7508ee123823b1c79062e813820308f6216c35741878316061a180c1ed0e95084635c821081973ea4065830087cb13b41f244f19e1e13c473547a18f42306a44dcd6f081a35a244bcd2b081a349a44acd4d144a3512442c40d07ee386a43cc9c3139222f4505895e90a717a42f38db910a517fe05280350bfd21d659084f490e743cc5a7827c82d305a41494869929e23d449d80bf1291121e24384b08d5315f4782456b8a4a14a42958a56876315ac1d8427384e632a2348c6a90d211b6e36d88691ac2092c67f486984aa092473f48618b662182429c38d10a521962f38be085d31c14174444386da110a278c09109e10536268814c87170e2c5d140638016018a155c09b05551a063ad8aa88287050c34048618eae317a429c7511d5d211e1018f14804b1d7c01246478aee191a3d5c08915a9022e0458efa8d73335412987ab0d7236ca410c28119f2076483c4473951a11cc410453ba2aa06f20d1c1a30a75121e0dd817f030a121a09cc139110e019c39a41a98ba606a489848438f26063c298482da2f2029483582ac8ca31d4c85843578ca2358a01ec00f007a2592177c38d05de1732063cfa30532031a0d1c1a313d509ee434827b03b20d5a412c4a313f505f6007817c8bab12f425d85d4824b023c09247f793f224aa174d09305d11fce0ba829280b72364878805b1c6a154460847d7898a461a3e7c239045e33fa0d1c1a1034635d23e3c0d92371183e37d86ff0c1d034e0698cc28f57067c0d18e0c873308ec1298d1484230e6466a8253042109be13791070e85113e12982471a01112e450844f0896227a21ac12908691e86129824719f51e4e8788aff05311e2e2398a8d0afa3a7c2f6843c8f130fd467e42f1848e094c4b540cb96b60bc4065405ba1e238d4434805b04f506de0ec81d1036d) (ReplayFast.packedGroup 6 0x77c8798c811969016e0ef845f0be22ed43a681d6802f005c2318017058a00768228b36802f0074313862f002e016c193845d011f43c465a405b82da0b2415982c509c6138408f812d09461df402d85a90e21016e16482c5065a451458f81cf00b610c47874017803a0b2415982c5002e0c7431385d302461174047884319c9005e00e816d0566138c270812b023e04b40928319104a1c441078016824b05b431382c905660b14196914503a2023c091cfa3163d023e047845c802f005c2608124811f10f44218516803b189c3178fb502da0acc162904508a6007438486510da242ec2fc808f025e048c26884cb0e2a19341ab8139116d04be8258cb482470b1482289ce811f18bc38486d121761b4c36b85410c4e3ed48db81a904d21e3463a8fa1043e08840a685de803b189c16290450a8218bc0b682c915a6048c2a9801d063a023c085c8731969023e26891b7025e08ac58f401d9f6a18bc31384530246154c56982c5208a15040b682c905660cb40478715003a137c08f812d027900764768ad3098a1a7c388814b0d961ce471a84c3211613bc10e826d003a322c3458734811f0b14822816d065a0acc8db810b09be047c09681c51f8e0bcc85f808f03d1042e262810b0e21048e16282c90be6173c2e686c502460bcc58f412395a623b47e885f30b9a411435084c502460474094813d8efa32d2085ce35025e137c13985d5152d02ee05d8ab48203260436789c281d710641d740e98bb213ac80840e3932209bc47e40db802a0a9c5b340d786e201b43ac910081730e7c262885c815334746818d5b19de1ddc6b640a78e5229dc880409d82ee23ea04dd04509c5025625e8d7c8117193c176873880d7006402e8b6080d3332c0118d2a80330064057821707121a6200cc019011633b4045816b0406025402e808b00d2006403581e706ea1e1407440958116036c49680188117006404a81210116080c19286af012b025405380b901b2006409083f301360b1c1948325056a288c3b1805d01de042c27e875908b6154c2ad85db0a7e1c2c341409b8172006404d809d1735025604a80b90032026c04e81211735025605380b92252036400c820302ca05b458787630cf20fcc192809505be035c242898a812b407c2a984fd01dd022e5c690ce80e71f3c1c0404b8552235c43d401980ba006419c86a6803302a40ba805d009641843c280a902ea01742de865300964184266801902d601ac03480a7113201cc04a808b0fb23dfc0f5852f0aaa2b9424140958096006444c80950152058c03582030322012c00c81731131022e4d7835b12f623fc14e89a68097017405485bd003205ac0b18175014e13640258653131613ec3ec8f7f0929012e0358203009602f43c082d3126e234411d404b937e01a4274804b04563e8c2ac85a5027a130a025c9bf014e080c7f580eb0202211c1e74019815205d407189c10fb2006419c866f0d322704035821519c6154485691170286440200cc0a901c627040ba805d0032418404589bf00950066054816302ea029c26c8187137e00620c3c0a900d6038c10a85551efe1f6406d816b02c6029c34c8389027a057e11e898a827b029c10184e91501038e054817500ba038c2de8bbf0d3226fc09e89fc81c702a406d816300d601a407183390d3226fc039847b027b050c077c05d0c69038e054817501de13ec4df808b80ba194c05380df22ca05d483088ab02c601ac03480e3030e0cac0368b8f2202022c5b385e281df02a40778389137e1a62077c0a9014e13640b1817509f6006607180db014e061c274847b003203ae2028fea8153080c05c80a901de03ac0f2883d0652062a077c0a909ae02e410180ef027a00dc3cb901f2042338c3378551034a057c4a941a580ba428c5cd8b7501121f1a09ec0ef01720364054833909ae133c101805d038604f40af91a108b606943b8413d8406428c6c0813d1c761a620e1c0ef142506967b580890fc210f2077c3290153080c05481a501de02a4053820304b6418414281c284b702e406c80ef203e15542a990210f2e43847bf80370152029c101805d0ca6096c13f84cd08aa35f46e889530d2204fc13b427f815202e4077825b006e029c1018e81136d062e5c68035169503be0c580a98172080c0b280ef03ca02a401b8b4a8153080c07786710152079402e85bd02da2c7c7dd8e6a847f01742de40ef817203bc80f831b064a15448d0822b0d3103be192805d017203640b28095014e080c89480ef0f9a397418d91a1047e14fc0368699171e3efc2cf8160847f017422d8699018e09fc11f840a850b0b3c4db427786260c420bbcd6b120d05ce05391288173080c07280bb017221242ab8eb482c307741a6873e8247262c4aa8977132a23f42cb899680c32b247ef401780c2005a047c08f17521ce206bc08f02020d1c6aa40b79d46130a053c0a7016e048c06b873b0c15035e02e80a702c6058406b80b70892049c33c4161816e0584563910882c3029c0b180db016e017439d8171082a049e1c48b8e814f02dc0b9809b013a080c09184c9014e049c5cd821505860b2c2aa8486824f02dc0b9809b013a048c5cd80b70246049c0b086710c15058619280b702e602740938165014e02540778e5d22aa134c02e845b07aa13542de8b1f00c21e4c5c7412780ba05cc05b844909f1)) (q (ReplayFast.packedGroup 6 0x457422f803d807645742a0837b0376076c0ec81bf08aa28ec04a803d0049025601d915d0a8217447cd8b0c807700ec8ae81870ba23e6c2a080951772063204ac18714760fbc01d915d084a28ec0c38753027202543968a7a812b00ec8ae81870ba23e6c095854103d2025456c8177031b0dec0de418b812a07a20c3c7531cc2061c253837b2025061e01d875315b2061c0da87aa830f2b6401d915d0a821d4c1bd81bd032e45340c083e882ef0dfc094c1b50e1900ee090837b025600ec094870d028319dc26f4129824204ac01d837b22ba04a426f86770a8a2bac3698a7c826b0dec3a9805d09be19dc2a28aeb1cc215d42b3412986f604ac094915d0a8205040908753059a0acc0c38e610e12352c3c0872d09be36ec18e843500222d9c077403b981a0dec8ae8541028205dc09487530076062c16681871cc21c24398856708aa1e043968135098607a487282668317132c606837b22ba15040a08177025204847da8379031611543c080fd03220694399818c834b04d40f4868d109a17220d1d15d0a8245340cb84c3026b04d47cf4191a2ba11541bc8e350d31062e1bc837b007605b4094915d0a82050422f80c3087a13041e3853b0bfe0e3c311416d8e5e1cdc3a68477023d00ee606837b22ba15040a0817700ba28ec0c380fd06f200ea07ec2ff152d00ee02e8187099604847da863b00ba061c1bd812922ba15040a0812100763ed43a986270bce17a475186ab031606f40ed81dd02da03f20c5c05d0d1a1cfc051877d0c3a046c22b8e6a830f457416680fb1cc100ee1bd803b05aa45742a081bd21c21c3201dc2d5035a00ec38641778ea6128c253863682e70a4c509416d895a1bec0bc86b109bd051e80e81470371058e3a885770df6179c3128c310b45035600c8956801b003444182950522264c28e8976801b43842c082c9056203ec0068cc102da058c7df81d9036e0d3c13180d5110505b68788cc121c205b47df81b711fa33540d18715088a1d4c2a1416d8b020e1a01fc581007e0e1c67c403f8b0231bc018803f02da0b0c15b83710236233413d416d98de00fc018816d0236325459b416d8b020ac4006828282c718142f6415f8e26116a0abc2172305053632080f10a0d050e47a8c530512050a053c0a70e95050e483805d10ed04f63a38741139904e62e8860c825f07dc3f48156825b0064149409d8bda239c4f1406b8b1201ac087809c8247166c263411f8e423ca2085c05d19a101c6149801900e1005e35d8646801b174c637800d16ce35942c082b1071e017400b8c4d0c0a218484d8821124903ee22b8017802e036e31685148173003c0098070802f380400b40a98d3a0b7a047d18917dd01068798cb4807b29442be845f0be22ed423b8d5f143210f200bc0170d7e00f42be8041154619fc37f86fb064a136459b86270bce05e2020c017007a118c500862f0afa0b2c56985f308ba3f442e690f100b62c7a01ec017058e0ad401e9045166e189c4328821196900f600b82c70a7e1afc2be82b5208a17c450086270d062b4c2f9815f1fa203ec2e682f30bad007614589d8802f0074052803d08ba005c16181b306f60dbc0d78ad30eb243c410e8b1e802f007400b804121c22fac58f4041803a029400b803d08c63204313862f08ba438416f8a51011e45cc1a48dab230500f600b801d155e029429f8541182e1e743ac802505860dec0d785f115a6189c2298bb902160c6c0a6821d04da1c5405487a1089e091c3c44025814a15043ce853f182e45e452881bb03b2455401b82df004a2fac1d94025855a0d2c38488ec803b02e400e86270c5e009400b845d007a036c1618041023e048c18d8319063a39541798c1506c223b42e687390dc6030c1a2836f1b4d048e22e80c7024a10943c990f10a6233d41b78369200e2c3c35b8da6823f23147d1831b063a12c427140db804a007405c845d0c4e18bc06d8581056231bc005859f0b9a1ce42f987dd1086097418c8cb481b7005c012801d01721174313862f042e10fc62a82df17d6408c0638425023e32d4878853101b60d1c587812c823f06fc1928327023d00f6313862f0afe391c7bf800b0b3e173439c8c4313fe1f7436b86d1024600f205cc025003a114c31385410c5e005c05c813d0586050c0978e5505e62b4c47685cd0e7215741be821d1c8a04e2097c541025e04e20afc4d109a60cb20a1c319018a049209ec017004a007405c84530c4e1504317813d0b0231bc005800f0b3e173439c85f30ca21b443eb865702bd04f65f5812f0096091c23740b98c4e1504317857f1c8e002c2cf873913fe451405c4025802e007409e8143163e16040b186270c5e0c9419384e309c22be401284b10b9a12e434d416388ba460c65a41439efe2c7a09ec13d0285053613e8cb48287050c00e862708a618bc00b80b9163e1604637800b029a05b40b184cd1d7e324c65a8ad311da3f447c5416d8d6e0bec2e687f70be5058e1968ec309bd0536637800f1b0e1f5c10985d68173114c2bf8f7f075602e426884d302460cb20a1c01d0a82451409ec2c3163d0076231801d186e2cda09cc2f1009504be72284f0825b0cb476282ac824b089c34b8f0e823f084408f412385be189c3178beb05de214c621411f9146241447b87b31211016e1798226802f005c01a8b97058a17fc0528bf100b6) (ReplayFast.packedGroup 6 0x127c01980df084a3b1c7cd8a8702e224540378c7708c503ae1e1854b10cd010e0e0856d02e60ffc1fb83fb0b8a3d746e9803922523ed4244849f09521a947148f7d1f0a009c40c81670c7e1e441ec878f0ff61d94236804309660ee40758f68838305cc1fb83fb1eba3dfc74241bd81e2190446541af81e2190414f417382e637242098f7082e709e40b98fb51c3905ce0b98f7f1cf105ce89489131eee127c7b88f6f0dde059c28581e282cf2b6c1f040638022018a07ec699076502be057816681cf07cc180409181220f92072cb970097017402540e3836202bc4b940d78dfa1c7205ec63901f618ca03bc60500ee21ca025c5f10096082c0e280bd037a00643a9829301ca1d6436b80d70e11012e09681c501ce070403685f1071e00642e9844d12de012c008919316ce1b5c6d78172809717c409681c5089a174c4b780e714c602f403682810a1200640b985d312de2ed40e2806d071e070c2cf8ae719ce41e483390f701c6113c02540e7838a02f4036828101ce17c409681c3037a038405d8bb5035d039e2f8812d038a0e3c00c867101ce3d2c03687590dae075436280fc83ab17c409680e70eb21b5c0e280bd00da0a04870838f003207540b941afa1c21d6436b80e1017a006413a822b1baa0bd41f684e116ae3adc38081ae83ab1b047f141c58be206f48988323171d070e0fe85f1038645cc898837320d1070e2f8837b017a17c40fe81bd0ba646dc3a6875905560a020dec57d16a106de36385fa82b3116421340b9a306169c8cb407580ea02e20a2c57b117d00f62f8845f08c600f405240d5a07e03ba03acf7f1bc2051403a8cf30af2035411988bf1bc9051606a815919e605146bd81b701be44a423184d30c3a2afa0dbce21028a35ec5578e31080e38aa0a2c15919e632940a2415984a638ba06ac0d5036e35ea0a2c1591c61035606a8de114ca02e60a28e310172386206ac1bd1c32437c06a41bd828a02e47184145828a33cc11c8253049e37947178e03030f16740c341b7828a33cc068874e82b3104c715414580e2378403a80d5848e38ba038c03100da0a4c0d48b2d00e1015602a807080eb277470c80751c42100471540b9881a38aa03ac0b90b7a04b406a8074817318b471889dd017206440a28d7a817304b46f280b9045e3784018872b025a0d5403a4149805a2fc20a2c4111c31049e2108bb8816f051405b40a3814a020401a80a30256048416482cf024e36ec82484e2824f02bc16a82c9057a06ac0d881210256049c0db86231f5e004408d81490aa208a20a4c0111f5e046c0de87cd0106138c012875d02b2137c60384bd152e2a140a4822c837b1d5c73d41b7835604840d880af006a302a093c1b1015e06ac6ef811d057a0b3c01a812715ee01b43be412796b610741e99184815f0e3c09387370e4a06dc31c863300ba02bc10b80fb1f6a05dc08d41b7815e085c1c6838902ee44dc204811a82fb02242b8416f804a05ba0b1c57d02c6183a0b5c16b02fa246c2718d0700a601441008972813b15d4546809c836700dc17041af80320cb41c68fc718d22e4a02dc01905e6167c02d832d234207020d6c5d10a11022e2ed8b7512561b640458e9880b71c9c38f83e700b506a600c8cb5177a109a0d2c62b0aea249c3fa84af0b75068e24e8b40832f067447e4023832e3a54011822f1c9d00be017816b10d9065e0118e4f032e091c7844197832e068c696419793ba3bc414989fd032e367c2088f0b0e2e15d43f985d11d2d065e0cb81a38046091472741979a5a064602a802d00e1063602e8714830f1b1c8524177825a2b3a011c1871e1605dc0118d9e82ef05dc7708037204a0944784418782ee3b84660824f1a5905de1618ee9059237f40bb90e11b3e06740c0c1bf11f905de0bb8d9f00463c2a0bfc57b1c4505de0bb90211e1105de3f982531a5905b61cc871a82c31d543a88b3682832d6c71d4135804a2a8a084c12b09c503f660f832c81bb3a64115811a8077353411c8ea8804b1d4c01280dd0076050435d86750cda075201dc0251cc2037448c813502c20a4c01d80fd19020cb207ec0dd004a1d4c08d8c5b20de18ca01dc67f01ba058426f8a3b00763fac07e8337021100ee33f915d01ba058426f85410076017400981350ea60dec15a81890cae26120b0c0dd00ba04d43a984dd196904d606e860522ba009401d85410ea60dec0df81bb229a07640b090f28027003c009917915c1037601d80dd06f606fa06ec02506f6047c06e803b22ba1d4c2a081bb229a0584878915d01ba115401d837b03121d4c012870b023e1eac2a081bb03b210f40a0867d1eaa0f1409a84dd0c4505060128e608273221470a83fb1c2103768ae80dd08bd04d633f814081bb00ec8ae854106f606ec0bf8753004a1c2c3868343037e037c15080dd027238d48ae803b003215040dd81d9004a047c0cb870d03121d4c33f813503c2068a09cc01910ae19dc09c40dd807606fc8ae8541037605fc15080df00321d4c012870b0e1a0d0c35f80dd10ae04e633f867d09be0f247aa40dd804a1c3435f803b22ba15040dd817f003207640c48e35059619fc06e81a309bd02562a0802d01be2a9a012c37b007645742a081bf0376076c0c08abf012a01742f38aaf004a311407d811a812b00ec0df915d012a20e42a081bb03061d640b68618812b)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee021800d0596011401f81a11f0d010e165818100861b1c7bf857b0472426c755840d1d79010e03d8883019a010c03691010fe60b2c80f80ef0aa20c64113816c8087060416182b103ae094c02140cd83020b2c7bf80cd0822094c7b240cd84a6376a03dc181059603447bf807b1b8610346eb407b806e409406680371efe00fc01180f1001a0b2c16481d303b63d941fb8f77011202840c9849502090116161800d059601147bf8f331e8a10347a0404583c60b0c01f8023030201147bf807b021e067c796410f893a04e203dcf7f008a00341618f3f1e61011600682c3008a36d401b8fb3058600340228c2f1866008c320803f0302006c0788f31031e12740878f4302e6215422085330caa1cf43e9815302a21e8c5d0851f00f5043e161800d008a40846da4045858600fc011864103823dfc0c08115035e043c0bf8193008a1b1c2bd8569003603c409b909b0b7a162c74e805d0385011657180451b59070e01b80b5014201e404481f1205104de0e0857b026d04560e08f7f035e064c0118641007e060400d80f105860b2c16481150d8e070c2cd915883871e8c5c282e31efe006c07881d5047e070a08ac77310820454433862883ab14cc6d641c3806e028438280791c763a743b241c19efe00fc16182cb0592079c011803f03020b0c0f08139881a30a4022c5690c82006c09c81a30caa1bac37387d3008a1f520d7c5690046190401f8181003603c416182cb059207042e381c303aa3dfc79781af022e07943b989e71e4d079e24d862883cb00fc0c0801b00461fcc16190db05c63e8c73341d5838607520f1c1c303aa3dfc0e181e185863cbc0edc253030107567bf8181058615ec363909b04723a6a0e1c023088200fa0e0c569007e060400d802301e207040a681170dde1dcc3d18ba1065e0b0c76780691b61070601f82c305960b240d7c48909363ebc3144181835e0b0c0c087f31efe34e4165803f056210441fb8ccf1a7600dc87d8193038106060d78f7f007e008c3f9800d059606040ea8f7f0ad21bc40e1849d060a2bd403f8193199200dc1fb90fb1a31070e68b8af5093635220c0c1af1efe00fc01187f3001a0b0c16582c903aa1bc40ed8305038606020edc193016a33520eac89b1a9d06be7bf80230fe6003401f82c3059635bc6a08d4d035e347c0ea83050de6359a0d7c2cb001a1fcc6b7803f1efe353424e80230586350419880b3174233643d480370ef2203c0c981af21f635720eac193033a02d466c41cb8052127409c41c380461fcc006803f05860ac46a4849b15ea345c0eb8894816b00dc8df407f804206740a640699a36407a011c7f30562008c006807f204201a2011c023016a01fc1588f7f204228f2011c2b10596008c01f801b016a070c37882b10596008c01f849d0272153463986a3016a01fc2de86130679070e15880b50586070c2088d988387408403f40b5856200347bf8eef016a00dc6ce840f1e0502d6812807f85620034161807f1dce3b947bf840d1dc501fe158803f001a1fcc165802300fe3dfc12988971a4901fe7808f071a5215a400d858f1dfe39942068eec808b110429981ed0f462e840bd8b850c8203c424e8029016a0cec2e3878f008a070c2c68a42808b011403f8764816b1a241c2813301e200a43dc87bb0f6e1ebc42581cb105e23c440e80b50b1a18542e182710bf901ee0bd892f05ce111c42f807b008a072a058c0b11741050e3d18ba081e712740a1406181e601820e2c64121b5070e30088511039063e2b4856f1e6102ce0ce802101e2190419880b3022d056657a81af1ea1050e2b780f10c822742006ccc1031e160416181eb001a109c16190e102b20b2466a8581031e07ac161800d0286320447941c19a8634e42208d22831f03ec16180d482b30b0c06a82c3001a063a09cc25f12d901ae02e806a81a7158c0ac403f82720b2406987f319e200fc1298e2c82b31bcc24b817281a70b0c06980d58096017406a85f081a703ec01f82c3001a056201fc139059200fc3f98cf10d8e15ec84d82391bc500fe16486c70fe615ec5d7805d0c5a426c870803f031e220c0698cea831f06a438a4139831e10441648139031e10346bb418f831e0b2409c8f7f1ae5063e7bf82c908263852003c79b0f4619040034139831e0b245328138831f0b2c16481c305620b0c0eb81c1031e3ebc03a86f10bc21c340e2823d06a2075470a8deb0662143c28d8505141e245c0c48a0c83ab125c6f683311409071657a8ded081a37aa0e1c1c11f5e0b241588df1081a37e20e0c18f05960b2403a82c30562075c0e082c905620b2c03a818f09120b0c0eb81c30de2379c6fd85c7038a39c441888350ece20ec33286a305920ac42bd817f0fe637cc2dd8ce100922aea0e2cb230c26187c2df8df52022437c5e488df0d8616f20e1c2b10586075c24482cb059201d40c786f10c3607046f385c71ce2076c41b863f0fb637dc3f9849f19c221546f841c189122bd46f6840d14ca37aa0c7c2cb059201d416182b11bde19040e081c31c0e071470681d51c0a161c7c68489031e186c0ed86ef1c15076e2b483b70cd1075e2ee853709f907562068e0a831f17042e390111bd2063c27e41c5a04207020e1c2c905863dfc1fb8e0483830b0c1648f7f1c0a0b0c16484111ae105ce33490c910a900ce6e8901122ca) (ReplayFast.packedGroup 6 0x32fc01f8c8700622b04524824d151e32ea047cc5d081e32ba01fc3fd195d00c65248055197e00fc0478cbb0062091c5c4408f8b3604b4316843308c6132c6e3403f807e2e24018c007183200c411b8bc0807f015465f8a49007e32ec2ba862d117e08bc5e0403f98e2015465f8ca518ba0eec3b387d30056015465f8ca518ba32bc0bb803e80ab023c04a403180620152047c08f01362c4462e90df026f094c65d41178a5614a41de409595820254588809b882632ba04ac095190e0fec65740959492037c0a4408f881a32ba03bd101044d004e0d781c30026114c00c8b36802700640e1845f0352181403b80130a7e048426684d709a607ec7df8fcf011e04fc5c08763012a33d43ac81be812b006403b81c308be06a430281fb09a6135c26681210a7e004c7df8fcf011e04fc3b18b8121a2394c63a408f88be37fc30280c5028e023c012809521a2050484d863d030641342cc810e812b117c012862d031608f4189879d017a1d642e44077824207ec00c81d903be31640dc81970242070c62c81fb03b206e40ef81170032117c29f84d7012a41f404d879d0c0a006405e8c6100ed023e09b81810856117c30281bc8027070c29f8121099a134c0fd8019030a209c0e2808f02ca04e408b8189002605fa0c4c4f5084a21d2047c1c30242209c0e2818909a6061429f84cd003202548bc8b8d02fe13dc27a862114ee114c0d7808e838b1ca45e4910c838744cc00c85b7166d070601285f0837b260c65c848080eb00b403a41af8ec213720d2c42900ae0332047c06d1f7e188a019c08f2109006e00d8032833b006c405419b80362ff20b5c01b02d5027600d809c82c7006c0b141978036233a0c7c01b0349025600d80948283006c0a040178036005a0c6c01b0cd5062e00d86a88197006c06540d78036035a0c0c01b08fd05fe00d871c82f3006c1f4417380360e8a0b8c01b19cd05b600d817882b3006c0b8415380362f320a8c01b1861053600d8b5a80bf006c02f4005803600120a2c01b0d61050e00d85cc8273006c5874137803625d208bc01b0f99045600d8b188223006c32741038036040a07cc01b01f1043e00d87388217006c0f441058036062a079c01b0ea21b543fa403f893200fa078c1f50c9503be00d86c081a72fbc184829b0cb2011a068c3150729033600d81fb17a502d63de865b01671a143cf40b18b7a01c204dc2071f75022e3028dc50d02144203fc6c7178501ee00d8bc9084201e40af8621180e12fc29f81dc80f310841e5407580362fa2038c075052605d427d807100eb2c7c03c825100e901e603c8b1f1a2208dc03a4079963e093c03ac00717fd01a602580a4808f0b7c00382da808b006c2bd817f0b3605142d0821b05a6426c7d18bd70c6212fc879808b0d81010e7a78c60807f125c03a403b8216118a00dc38f071225a2006c59d0dbd002625c826a800f3dfc0048007008e1fcc006801b028a00ea011d041166d006e0048007008e0604006805d20422f8c6e040098086011401f81810036008c24e856f0df1001e02380070c262d22003c043008a008c00485c7000e01ea004c03f004606040218569008a1bc4023801b1efe002424e81bd029e1b1c0c685bc801300fc0118181008615a402286f1003602cc02385ab0c8203c4181806902fe02d40ce807f016212241c183331e8e0124004814f02221dcc3ba87790ece1e8c3e08833108a2e141b385e50cc61d242a485c30d1220a4294852b0785002601f80430046011c36382c300121e8c5c282e301360cb2004c181009200fc02180450de2008c058832f008e1b1c2b4801b01e21efc41883670bca0e442e0832d05c63ef43d4800900f209a205ac047007e008c02280430302408400d80b31b7901a601f80230302006c022804301663b42023c18104a6011c03440b38de215a424d81a10299011e0228043008e1bc40118641039600fa034c0cd008a010c02380b3004600fc0348ba10f4a20cc3e085f50de215a40588193016a0d8c76985c70bca0a3412c4069819a02cc0228023065e0cc40348ed2819b29940594047816600dc7d980b3006e010c011800d007e0b2c0e980cd008e01e40688ba10f521de4330880e81a3008c0218641008a00fc0e5835f0881011e021803f093a01140c0801b004603c400680d101a6011c07787a3170a2e84171833101e60cbc03440f39dae3e8c74840ef8fa6068a069c0f10eca1dac3b988410f4e03ca068c04907ad0336066800d008630f401f40cd807e010c01180b301a22e843d1800d008a03340c040d1808a008c006832f066201a476a40cd806e006c0788773022e064c05a8ed521f60562059c02300861904022803f0302006c078800d05963dfc0e980cd01a206740698f6301de02cc08b8ed50ee61d9c0828f49009216441df88030f1e105c1ed8fc51ea1041601f8045033a060400d802300860714171800d1f46090475440ef801a033401f80431efe30f2069c0d1033a03c424e810481a3190400d80f11bb2370424e80d3020a0e9c0e5819b0fa61bb41738142819b011402186f1001a0b2c7bf81d3004600fc16481db019a125403f40cd8de219040e58dbe80f720c473840438086003416580cd007e011403d81971bb9033603d82c3059206fa03dc2cb0086003403d8f7f007e008c0788f672042074c08284991f0d)) (q (ReplayFast.packedGroup 6 0xc4293852515d2315c62586ef005e2044028402f80422ba4018803f18ae312c37780630a4e149401780519fda1482017c031007e315c0108ae90052018c40b88150f32211401780a3020500be01887fb1d1a311c3b380d7007e315c62583fb187e00a4597802f00f230ea017c52b0a520124075402980c6008401f802915d2315c6258a9907f6052461f402980c600c40cb8029092e124402a8ab31932276c017805300a2038a014c19700522acc01f8cab00c60fdc0a48c7a8053065c01f80af081a2af401f840d00c600a465b819117761fcc609823113822e0a014c02d006200a420680d7007e023c636805700de05d46098b2b00bf327c02f807a815f02bc0cb40d9881a2d12057c0d7007e10345a280af157901ee1fa8c8280c705fc0d68021007e00c403d8ae918ae312c59786ef006a018c07c80d9188d040e81c8b5e81f300c437785691d1a1fec40340d9803221b42518e611361018e0d6807b01ae00845748b2f01b2038407c803f18ae00c462586ef00ca00642948489091a063462381ab054239840a68063137101ee032801901ae008401f80310a5206bc03d8497092201545808c99006a038406c886d020606d40d582a11cc230a40a680630de226e203dc01f01ae00c40cb83f701c203642068c7b00f6319c08b8ff912d906be01f8b45007e035c0108b0b006232ac24b803501b2038400c85270a5206bc64f886d094606ac08289a908fa269a0d7c031003e3a4a0d6c17f049e05fc0d68bf304a63144363823e835b035c018819701c203640d181ad07ee103463d807b18cd06b606b803f195631b41fa807b1905068e08b8ff9034506a663d805f18cd05fe06b803f02fe065c06f8182832f008401f818b9616103458041839566103455e417f81ae008457480df153101f6044808700f905be00f802914fd04e6244912881af00fc52c8a6b01ae103453940d78062008452d8039027229d41d6852721c6161c52e816701ad04e6255878703062932010c021007e29642098a6a804300842088021032e3dfc0b78139093e05fa0c1c4a51aa505be0c5802102de104c63d416f832e060c01080310a4e024c7bf81a902de104c64c8b7902ce28fa0b7c52921d645943c38c9d02de2aaa0d4c7e510023a342098c98832f00842098c4a83170ffc01041898a5614a42ca4183830604e40108411189505fe2958b7902fe439a0c1c4891f5e04e401880210a563ed45bc8b3f103205fe1ff879118f61d9c04990eb22ca319c65383bf156505be7c88c628273104c010c03f006204e462b80211956126c7da8b44804300fc0b78cb70272315c0188cab1f6a3dfc5a28b830042067c0838c9f093e45941268abc82df00fc09c8c57226e2d140108cab033e00fc89b8b450062297c64f810796ee3a3202fc4b908420f342b581070a82017a09cc03f0203103c655407d9796172c61f403f80fa040401f813902de30fc0bbc40f18f505be01f810100fa04e41fc83fd189504e65748af101930fd4580407d820200fc0b7817f027200c401f816f020205dc0bf8c251efe01f45bf862d019229f203ec8190afe14ac29387910fbe060c3168c7f028201f42e083dc83071e5441d87910fbe444c244857f0a1217c45a886e50cca1a8c1f8818198fe172c5ea417f94b6036c58241778afe401453a80db168505be01f81011efe15fc4f7816f02ee09345b583fd16f105de55283fd156505be5658165849a29e209cca4f07fa29aa080c03f0ba2040452d813914e606b465284371efe29c452e818f028f09345374139881e29aa080c5d10282284429585270a4a04044ce89bb02721e4c22a8426820317440a08a1100da14a40a385f10daa040429f8651021e059422a816f111226d41478297128a25f41b6853082df115403686d50a7e043c25d87f10a62109a0b2c52b0a52266c25d87228203051c2f8806d0a4a118c0259101234e04020a3c525132214ac2298988828301b429585290a4a17bc2f9862f02721b540b6899b08a626ca09cc52b0a4e14944ce8453137504de24f8afa81af127c52640c98b9e03bc1f8409b94b629ac2078a72812b189c31780d680f312e403c408f92da01ae7fc83ba80d301a4541825516fd01a61258249157100fe01f803d0a4a023c2f88069177243c403583eb132101ae22a813880d3023c01e803f0be22abc00c8095013601b403480c9220217dc59791a700d5032629585290192149c294852513662d8c4dd409b811e0254018803d007e149404d813702be43c409ccd7f138504de2958529019311542628a2c813714ac04d8ed908aa28aa04dc5f10032149402a85f7208200943878100812b2abc5278a7307ea29aa047c03f007a17c40478bb921e202948208622811f0294034c5270a4a05ba02ac497093a2cfa01fc03f00ba00f4292805502be43c40528c8119b5015601f845317720174018852b0a4e14a4052899d1336303426284cb134a266432f89a2807f107c01e805d0a5614944cf888d21e2319201ec04b0a4a00f401f89c3111a0a5c03485f12082260201fc1c100d100f63ac91730ba601b429585270a5214944c4898d1322263c06484530eba1b847d286731b9d00c602a8cbf149200f40188ac10c5a04da01eca4900aa32fc01f8b11011e00f42f8806d2202469c4b4408f809600f201fc03f17123dfc047403f80aa) (ReplayFast.packedGroup 6 0xac01c801b00a6007c54182cd04962a4a029c03907761d9c3e98855049a014c58b849916f1014e126803900360b34024c25516a900e61dd87670fa6159400d82cb05aa00ac0b7801f074e00e412a8b288073095424c8c08803f29fc00f8499156500ae01085ab0091009e01583bb1f72009a015c01b0aee15f465b840d194d009e00d85850afa154c2508649000600841dd87670fa600e45c1802b00a6320c04490111ba2009c2768425093204145a280e103624472029c0210b962f64043824d157e2af201cc3bb0fce1e6400d858507ee1034013857316d5009e00d85850afa154c2508649000600845e490111ba22de427584ed084a05140828541004e09340c1402782b2138a001c029003629cc013857d0005009e0138a7100420004526802914e600e4024c19100e100e600d84a100421aec09691c702c629641fb8149149d009e00d8001149a12840148a73004e29bc35d91c702c6000e0018a58804f006c126825514ba0b2c5304003881a29aa000c021000200e42c1801a8003000c0008049165d000601380031d0620143fe877b0ed206245cc852b0a52015462880530b22053c00083c280a714ac62883bf05262a62013c00309120124013848f189501260018a730042014c01787fd0ed206245cc804900c22a62024c01b0a5614a40248f91078631442c5804c80a7006c1608bde804f008400d867b165d000e001848b0926014c01787fd0ed2009a029cb3f00360b045f3400380061f4c3b387fb1d06009a001c5270a52014c23584690006151c1d340538ffa1da4029802787760624010801b004e018c35d8a95025a2c74256816a80c700845a18a6f176e018606f8ab6804f062408b8a89004e015654a801a80a71ff43b48189022e006c00f805315722a545444053803e1ff43b481890036014c5348a9514dd014e00f87fd0ed20624010805303222eda029c189004206440188bbb081a0182018c0310035008601080550ba2006c2be814100a5018600d8189152a2ec2018c6bb0c5a058c04e4021806200841fc817680bf15f437f862f0bd50156018802108220402029c031074a026a028c5d1028100c60188029165e0154010801b0a56149c294852500a6312c0cf891d1246248422a845307fa104c61f8c5707be15f47d586ff0daa0142029c02900aa008429585251896014c030805f146101860148c4b00aa00c4010852b0a4e08040dc8185145e017e21083fd187d014e0148c4b00aa00c4010801b0a56149c02f8025040206e40ec8185145e114c3c5805280bf00c4533852b0a4e14945228a31030a06740dc889f03fe0a4450d40558036246453940538826315a018c01b0062014c54c816917e60b541218b5e80a700c400d824505aa2d7a028c46308be0094211816d123d00fe16a801a80633eb400d40278776045c55c40218036008456280271f5a2ba2013c027031500be32180f708e1009e00d8021158a12b452d8027002e2c1416a82471595009e013801b0afa008456284ad14b61bec37f8b0107ea122c5788afb0ba22e7407f816d012a357a013c01b0afa008456284ad14b614ac2928027173a192425d802f0df61bfc580810f07ea181c578808d14aa02442a08104805f0084562801b173a12b429291c7099628da013c01b0afa008456284ad14b614a40648af10ba2009c37d86ff0e46108c29e816d02a2043c4f882c11d3e16941668ad715a20b9456e40278ba210e400d402180422ba4580840d1616006c0138af10ba215f40a08a5a804f2c0401083f515d1008601084a90035008652d801b1602008458280170d76058c585840d004d0086580802115da00a45748499003d00a648c801a80432c0400d8021091e126457d8ae90c9212e482d858280432c0400d8021004f2464574402194b614ac51583f508422bc200fc06b1625006e010801f0036009c7d790eb22ca2b2c0b28b04804f008400d801f026e008400d8029158a00c4293802702ce2b2a013cf7f003d006e00f8139003e437c8948f7f093e006c013802f193a09345b9402f807e00bc7478ca6807f00fc5c1824d196d00be018863f003e035c293852900a20fec5bf8b6b0e06024c5b240278036007c06b9129093e00a486f803f0062149c2948b4516862cf459f863f07f61c0c59a80931661006e00f80d72252127c014803f0062149c292801b14fe2d1459e8b3f01be3a3437783fb0ffe009c59a401b803e035c8948f7f005e037c00d801f2252127c7bf803f0062149c2928b7317062de474686ef07f61ffc5b5802790263b1c0c985208037035c06f801f2252127c01f8031004e327c00d8c98804f009c293810700c2064c0a787c28037035c00f9129093e438c2a990df007e00c41fd8051003631e2028c52702cd00be00f80310a4e2eac0b38a8280533ed400fc021007e00c4031801f00522ba462b8c4b09362cbc02983fb187d00a600f802900c6035c010803f0062125c248805519562c0464c80a316f240e43c88767022e0fdc0d4401f80c600fc0178197003e0144206807b00a700d45f84051805e065c031801f006a00fc65583f717e231ea00fc02f005200c4028801f03461fec0298e8d01ae00fc037840d00bd01be06b803f195632641fb807918f5007e0178029003e00c42b783c080a700fc633840d18d9014601f80d9167d00be0318021007e))) (q (q (ReplayFast.packedGroup 6 0x316439f800e80270dec009801f826a0022000c0010f910076000876e801f010459b400980120dec0078013824206fa007c00f0256007400980250d26138a009c01d00120dec0108293003e06fc3a8837b004a04ac040913705b2046c2ce80130c4a044485d402182422b344e082e0803b006c820800f025604841598e6101f600740db8625030e27d4364401d9cc2006c07d9041166e1ed465a40139ea6138a007c37b037e002600d9041166e0074004800f06f600d402390b7006e0b8400d90410e0e179c0c78012803f006c011400986f60024023801f000e007400d8e61004203941f7882c80431d448bc80a88013007c00e801b208204a409080fb065a002459b401f803a0dec00d8025003e028c08e812b02420b6485b854509c5007e1bd82e121c2398200ec37b003a07640e8801f004206ec041837b1e4a1cc402c91248043007c00e808303a207641bd801b004204741598ddf0e62030c0654021803a07440ec8b0c803f00740e881d906f600d40dd401d86f6007c00e80350365007600e801f22aa0084013814b06f600941a1812b09b5009e1bd810b1cc206c45044021827e033200fc31d06360094084800706f641045f580fc803b294400dc37b0032009400d89df01aa1c3200dc0d50d0d005e03685e90ba205c434781530c7100563a3887103ee04cc1878015002e207c29c801b1126410447e85130a06221c44586d515dd006e29c86890332106c280888711fa222c0c28096802f1a2418781330e8e1dfc3d7884b002e421200ac689061e04cc3a38881002a1dfc3d7884b01e2005e29182ea802b220400b88930036222c36a82e30d4607dc3e5881f01a244bc0368359087e00540ca87510bce17a408787090c7205b432285988037220427f830f02662f6c469812f06b2207c086801a802f1a2418781f70332308c44388fd0256005c445850117b6234c1ac881f00371ebc42580d2802f0c3c61188fd03ee1a240cc8887030a006c27b8a8b002e11944448da911a5006e18781330e8e07dc370887f06ba2fd44a18241013d005e61188fd030a13dc54584651112033c07686f30fa2203200ac535111e188c7c9815711f1004e0368b3702c202f2004c00900da0462004c62507c5000e2bb81150ab9000600180010036166c02640018002319c0008003148e00c4636802121be103461d40038002000c6358017003e09345b240038012005c00f800300ca013c36d40098006005c032801f001201a460740098012093400b40098026002400b801f0042006c29585270a522dfc5b98b79005e122c58b8035095a28ac5198a35078e108478640138006005c00f801300922dfa009c01700ca000c46282348013005c00f80088007005c00f8003001300a4628824d16bd000e00b801f0006051c52e40038006329c010840d07ea32dc0938c7e8007006c16686bf002e0024009802f167e122c0014013803e091c5b940098042006c2958529094212e40048a2d09b2137c007801508aa004c0504017802e007401580010042009c52380df1c01009e010805702ea12d200ec0010042009c5498a61003a2fe2013c017004e00ae5388001153e2acc010818307ea049c5524027804e007c015824b14b900ae013801f000200ac1258b648057007401040278002014c0104017803e0004010801b004e294c5398c3b16be037c00b817517e6092c62840278042006c4898a98803f000400d82d1007200f40168c3b183a2fcc0158c4b034200fc54c801f0fde009c1c987c515623b0201fc01b05a200b460e802b189606845f9803f00ca05541c988fd20ca4234458403d80a2094c02880390042006c168800118d629bc6168c0f007e2d0c0aa8ca7093206842068113196e1dcc093803d0fbe0602029cc6b14de007455c4051804200040288053153e29c454484e5154a0fdc8708abc80a701440108027032200040108b9f14d22eec0be83f71749009e8708020803b037c013801c80a3085c03840398596006a017c4931d0e2152016c01b004200dc2c1402b80361614010803f21c62cba00ec0df002e00b400e401f94e6008406f8017005a01f400ec13b2322004c0d2815e802f015c48d4003803621543e987fb005e0ad45924001800600a40008021002e311c00e8c7907ee327c01e803117a232742e58fb90775007601080170002007c5b98029188e0914555800301be009c01683b5003614a41748c99081a327c2be854f0ba22ee401e80b700be43c4862801c803f000400b8029188e000c00f8c790056327c2068c988057006c2c28050803f000400b8029188e0fd464c40178052007c001802b1532045c3f187ed0072315c00b8c3f07f6312a00bc02101d2006c25080030052007c0158a99022e1f8c3f680210072094c628801700fa014c415896906ee411a029c01b000600845e481450052007c0158a9904a631442bb80530b3a18c42da40538036000c0108bc9028a00a400f802b1532192408783e709761a84179824f17e500e6014801b0c92008401e8bcb0472172c5cc8c3f06fe174474f84eb00be0f9a015c0030056008200fc0030042007c015c0df157e009e04180850335007e00d84a1004e007c01c91c7076a14ac2938525005601342de80f3148a2a74517402b803e006c55c802b181e0b2c1228b7e8073006c35f86bb181e00ae1278ab8803f) (ReplayFast.packedGroup 5 0x4cc30889c280130c0c00489cb000a272432c865f135a04ac1928319182e0dd445e895f0ec2011c033813313860a6c019401b8012272c00680051392006445e80ab0632305c4a5895f0ec2086447089c30f62208c2864017802223f43f5800c8023005c0c980a5001a00445de88b3002e004400f800d177a0a4c0c9871500361bdc010ccd704a2091c66680071989006e0068bbd0e2a0a4c00280210132138400d830304860c2c28e8feb056e331200dc00d000a394c0068bbd052601b46668319000e006c6638cc4804300340028e530c7a16ac5de871501ce0a4c3af806d1122223400a83170e8e21f40ad8fd9110e222418c869f08a23fac28e855f199a043c84d82b900420aec371857911be3e6200dc59d0036057200fc00d018a0d9200ec3191271004600b8971002222f400e81a7001900760068205111e270c00e901502c21bd44e5401d864a0032008c017111e07bc4b8817b001a00142d68427029e0c5c0338293003e45f437489a1015a25c41c18011003a119a00fc971084e0034036843f003e3efc140825720ce00948309045072e031c22f4025829e270c43c87bd1396008e18c855e803f463c213401780ba264a008c1330632257a007c0ab001b23cc02e86a6801702e4222400586720a4c005800500e2003400783271425003e7d1875b04ba0c9c5508530801b001419c82930d9a0c840e382bf14250016193800500fe008c10684630b6216cc01d800b06720a4c3ad800d002e009483782290d2a004400740178eb60e742d885b30016022c00f90f0801b16c42d98339052600340fc8fa301162f5a006cf7f008a046a002c023041a074403f800b06720a4c3ad86c7073a0014333844b076215ec09185b8800b180c2d98fd30ff210ec2e88017000a1acc0b98b5d023643c400640238eb61b1c80a400b80161d6c01187190046002c3ad86c720c2057c437402582363dfc0fc401f9ca2007a011c33905261d6c1938b8720c20e7401184270e2a3e4c1d88d3104a218246b0400b86720a4c012800b0be2139c00380271842083469a402797ca01cc2ba88be80170174012833905261d6c0368e5b13ea18e483090150d6616c422281cf02860ec40b990251efe002c06e40258eb6057c10690451b8a009431680c5024a01c2012c45f0096036c5da806d00ee01c2011cb8720c21182010c59d0aea321200fce4b01dd003e02c8223001e10f200dc26504d1004e00a887c801f043c36c81788013007c1bd8121001207ec009801b068601d484640098242004c004837b0036410415a8d4b00421d6462c800e8043006c0b08009056a352c090801306f6006c820811f229a)) (q (ReplayFast.packedGroup 4 0x1c001800d015620fc0048217051225244a688f90039002600186130161001e003800900060a54006906101560c9443840098006184c2138019107d001e0068761182e000c309800d000e41840a7829301621d84106806d0176016c0878319208a08340538224800f000c14a800d208a418418186130b5a1d142d78375063223f443e81ed029e1c543d640038012264c0068479001a2ef4459800d0ebe0174002806d000e22444e2828700ce07341b4894d0616258428e83a1001604cc05e859d02ba098485280032256110c09e4007801a2ef402e8007111a07340094007801a1d7c02e806d050e019c0038949039a0da449c851d0d6a16ac05e400780ce00343af836b11fa2ef4149805d000a002c00385ab014a0264010400b801a1d7c02e806d087e21bc31c800b2149001e0338317001a2ef4149875f000a01b40088e5b0c7234c4003909b00e50046006875f00ba0014036801106da0fb407a86d70a3a0e8406082f71c4e02f407d82b5008500460068011138e0c1c0e689628023019c18b800d0ebe017403683690a3a02f400681cd00da1d7c1b483a1042e1cf402e8bbd06d623f41498e3b0e0a218c4ae8b33021a3352004c00d002223f4640800d002223f400b801b111e0024181800513920c9418c8c17117a257c3b080670d12) (q (ReplayFast.packedGroup 2 0x213c3f588931046106c47e40018e8a0c6401181cd0fd6224c43f8b4d11fa05ec20d81c9017e04c440d865b0cba185c30f800b000100260038003001a00641048009073630ac007883f051225342d78317129e25241ac837506d223f449d886902f604c428c81c90c3e15a405a8b70801702cc3de40098032) (ReplayFast.packedGroup 1 0x1a001400186130012109c13685ad000e003414a888d0b5e0a54000887d061a0054501832515be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29191 : (runProg 6 (evenMask 217) (s29191,get4 s29191 0) p29191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h84 h86 h88 h90 h100 h102 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u20 := (R (R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s29191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R (R Z5666 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),Z6466,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2837 127),Z7116,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4788 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5962,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2131 u97 97),Z6620,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u90 Z3011 90),Z7276,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5082 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z6087 u110 110),Z1393,Z1393⟩,⟨Z2351,(R Z6760 u110 110),Z2351,Z2351⟩,⟨Z3218,(R Z7627 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5369 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6226,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6906,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,Z7841,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,Z5736,Z962,Z962⟩,⟨Z2004,Z6500,Z2004,Z2004⟩,⟨(R u24 Z2878 24),Z7157,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4865 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1262 90),Z5996,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2165 108),Z6668,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,Z7346,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5152 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1427,Z6110,Z1427,Z1427⟩,⟨Z2371,Z6792,Z2371,Z2371⟩,⟨(R u127 Z3250 127),Z7685,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z5394 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1656 u88 88),Z6260,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6972,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3842,Z87,Z87⟩,⟨(R u20 Z980 20),(R (R Z5777 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z2032 38),Z6540,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2921 49),Z7186,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4951 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z6027,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2224 108),Z6712,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),Z7396,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5319 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R Z6156 u110 110),Z1481,Z1481⟩,⟨(R u108 Z2498 108),Z6837,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3267 63),(R Z7729 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5411 u22 22) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6291,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z5868,Z1064,Z1064⟩,⟨(R Z2081 u100 100),Z6575,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2986,Z7240,Z2986,Z2986⟩⟩,⟨⟨Z394,(R (R Z5017 u36 36) u100 100),Z394,Z394⟩,⟨(R u90 Z1340 90),Z6058,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6735,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3166 127),Z7577,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z599,(R (R Z5350 u22 22) u86 86),Z599,Z599⟩,⟨Z1516,Z6196,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6866,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R Z7765 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5601,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z6412,Z1912,Z1912⟩,⟨Z2753,Z7052,Z2753,Z2753⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3719,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z792 79),Z5697,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1939 38),(R Z6479 u110 110),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2847 127),Z7121,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4793 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5967,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R Z7289 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5086 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z6094,Z1401,Z1401⟩,⟨(R u38 Z2356 38),Z6766,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3226 u110 110),Z7631,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6231,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2593,(R Z6913 u110 110),Z2593,Z2593⟩,⟨Z3460,Z7852,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5752,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2010,(R Z6519 u110 110),Z2010,Z2010⟩,⟨Z2891,(R Z7167 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4920,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z6003,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2176 108),(R Z6692 u110 110),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3086,Z7360,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z502 90),Z5174,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1436 90),Z6123,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6815,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7689,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R (R Z5398 u22 22) u86 86),Z695,Z695⟩,⟨Z1758,Z6267,Z1758,Z1758⟩,⟨Z2645,Z6979,Z2645,Z2645⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z984 20),(R (R Z5781 u36 36) u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2039,Z6548,Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R Z7223 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4986,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1328 90),Z6034,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2272 108),Z6716,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3119,Z7434,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5323 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z6168,Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R Z6844 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7739,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5415 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1811,Z6310,Z1811,Z1811⟩,⟨(R u49 Z2718 49),Z7013,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3614⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,⟨(R (R Z1074 u81 81) u86 86),Z5879,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2104 u33 33),(R Z6588 u110 110),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2990 u26 26),Z7249,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),Z5042,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z6063,Z1364,Z1364⟩,⟨Z2319,Z6740,Z2319,Z2319⟩,⟨Z3184,Z7587,Z3184,Z3184⟩⟩,⟨⟨Z605,(R (R Z5355 u22 22) u86 86),Z605,Z605⟩,⟨(R u90 Z1527 90),Z6202,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2546 49),(R Z6880 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7791 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5612 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6436 u110 110),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2790,Z7071,Z2790,Z2790⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z5705,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1943 38),Z6486,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,Z7129,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4797 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5982,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2144,Z6643,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z7305,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),Z5120,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u20 Z1411 20),Z6099,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2360,Z6776,Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z7644,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),Z669,Z669⟩,⟨Z1606,Z6246,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6925,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z972 20),(R (R Z5764 u36 36) u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2019,Z6526,Z2019,Z2019⟩,⟨Z2902,Z7172,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4941 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1316 90),(R Z6014 u110 110),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2187 u110 110),(R Z6700 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u108 Z3100 108),Z7375,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z512,Z5186,Z512,Z512⟩,⟨Z1452,Z6135,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6822,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7695,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R (R Z5402 u22 22) u86 86),Z708,Z708⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6279 u110 110),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2678,(R Z6988 u110 110),Z2678,Z2678⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z988 20) 24),(R (R Z5785 u36 36) u100 100),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R Z2055 u36 36),Z6559,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2955 113),Z7227,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4997,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1332 90),Z6039,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2280 108),Z6721,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3151 127),(R Z7449 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,(R (R Z5340 u22 22) u86 86),Z567,Z567⟩,⟨Z1495,Z6182,Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6848,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7746,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5443,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6327,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),Z7020,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4735 u22 22) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1148,Z5907,Z1148,Z1148⟩,⟨(R Z2109 u33 33),Z6599,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u90 Z2998 90),Z7255,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z5053,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z6071,Z1375,Z1375⟩,⟨Z2341,Z6746,Z2341,Z2341⟩,⟨Z3195,Z7596,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5360 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u90 Z1533 90),Z6210,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2550 49),Z6890,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3345,(R Z7812 u110 110),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z761 15),Z5632,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1927 38),Z6454,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7097,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u20 Z922 20),(R (R Z5712 u36 36) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1978,Z6491,Z1978,Z1978⟩,⟨Z2871,Z7136,Z2871,Z2871⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4861 u36 36) u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5991,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2154,(R Z6659 u110 110),Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7341,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u26 26),Z5141,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),Z6104,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2364,Z6785,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R Z7663 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z682,(R (R Z5390 u22 22) u86 86),Z682,Z682⟩,⟨Z1645,Z6255,Z1645,Z1645⟩,⟨(R u113 Z2622 113),Z6960,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z5771 u36 36) u100 100),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2027,Z6532,Z2027,Z2027⟩,⟨(R Z2910 u88 88),Z7180,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4946 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),Z6019,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2217 108),Z6704,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),Z7382,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5314 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6143,Z1470,Z1470⟩,⟨(R Z2477 u44 44),Z6829,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7714 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5407 u22 22) u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1785,Z6286,Z1785,Z1785⟩,⟨(R (R Z2696 u84 84) u100 100),Z6993,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5855,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2076,Z6564,Z2076,Z2076⟩,⟨Z2965,Z7235,Z2965,Z2965⟩⟩,⟨⟨Z383,Z5010,Z383,Z383⟩,⟨(R u90 Z1336 90),Z6052,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6729,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3162 127),Z7471,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5345 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1500,Z6190,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6859 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7756,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5467 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1880 38),Z6343,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2743 113),Z7034,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩⟩,⟨⟨⟨Z194,(R (R Z4758 u36 36) u100 100),Z194,Z194⟩,⟨Z1174,Z5955,Z1174,Z1174⟩,⟨Z2115,Z6607,Z2115,Z2115⟩,⟨(R u90 Z3006 90),Z7269,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5076 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6078,Z1388,Z1388⟩,⟨(R Z2345 u110 110),Z6753,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3201,(R Z7614 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z618,(R (R Z5365 u22 22) u86 86),Z618,Z618⟩,⟨Z1542,(R Z6219 u110 110),Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z6898,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z7830,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z768 15),Z5656,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),Z6459,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2824 63),(R Z7103 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R (R Z5667 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1936 38),Z6467,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2840 127),Z7117,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5963,Z1181,Z1181⟩,⟨(R Z2133 u97 97),Z6623,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3012,Z7277,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5083 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z6088 u110 110),Z1394,Z1394⟩,⟨Z2352,Z6761,Z2352,Z2352⟩,⟨Z3221,(R Z7628 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5370 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6227,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6907,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7849 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z963,Z5737,Z963,Z963⟩,⟨Z2006,Z6504,Z2006,Z2006⟩,⟨Z2880,(R Z7159 u110 110),Z2880,Z2880⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4905 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),Z5998,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2166 108),Z6672,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z7351,Z3071,Z3071⟩⟩,⟨⟨Z498,(R (R Z5153 u36 36) u100 100),Z498,Z498⟩,⟨Z1430,Z6118,Z1430,Z1430⟩,⟨Z2401,Z6807,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7686,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R (R Z5395 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1657 u88 88),Z6262,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6974,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R u24 (R u20 Z981 20) 24),(R (R Z5778 u36 36) u100 100),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R u38 Z2033 38),Z6543,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z7187,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4955,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1325 90),Z6030,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,⟨Z3115,Z7397,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5320 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z6159,Z1482,Z1482⟩,⟨(R Z2504 u110 110),Z6838,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3268 63),Z7730,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5412 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1791 u33 33),Z6292,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2701 49),Z7000,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3602⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R (R Z1070 u81 81) u86 86),Z5870,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6579,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2987 u26 26),Z7241,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z397,(R (R Z5018 u36 36) u100 100),Z397,Z397⟩,⟨Z1341,Z6059,Z1341,Z1341⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6736,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3175,Z7578,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5351 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6198,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6870 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,Z7766,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z753 79),Z5603,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6416,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u38 Z2767 38),Z7066,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z5699,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1940 38),(R Z6480 u110 110),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),(R Z7124 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4794 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1190 24),Z5968,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2141,Z6631,Z2141,Z2141⟩,⟨(R u63 Z3035 63),Z7290,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z455,(R (R Z5087 u22 22) u86 86),Z455,Z455⟩,⟨(R u20 Z1402 20),Z6095,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2357 38),Z6767,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3227 u110 110),Z7632,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6234,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6914,Z2594,Z2594⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5761 u36 36) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2013,(R Z6520 u110 110),Z2013,Z2013⟩,⟨Z2896,(R Z7169 u110 110),Z2896,Z2896⟩⟩,⟨⟨Z300,(R (R Z4937 u22 22) u86 86),Z300,Z300⟩,⟨Z1273,Z6007,Z1273,Z1273⟩,⟨(R u108 Z2177 108),(R Z6695 u110 110),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3094 u44 44),Z7361,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z5177,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1439,Z6126,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6816,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z7690,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R (R Z5399 u22 22) u86 86),Z702,Z702⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6270,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z985 20),(R (R Z5782 u36 36) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z2044 38),(R Z6555 u110 110),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2947 113),Z7224,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4987,Z349,Z349⟩,⟨(R u90 Z1329 90),Z6035,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2274 108),Z6718,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z7436,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5324 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z6170,Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6845,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7741,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5416 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6311,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),Z7014,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,⟨(R Z1075 u81 81),Z5883,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2105 u33 33),Z6591,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2991 u26 26),Z7250,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),Z5049,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,Z6064,Z1366,Z1366⟩,⟨Z2338,Z6741,Z2338,Z2338⟩,⟨Z3188,(R Z7593 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5356 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1529,Z6203,Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z6881,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7799 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z758,(R (R Z5613 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1923 u97 97),Z6444,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2800 u102 102),Z7072,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z910 90),Z5707,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1944 38),Z6487,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,Z7131,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4798 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5983,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2145,Z6647,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z7330,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u26 26),Z5124,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u20 Z1412 20),Z6100,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2361,Z6777,Z2361,Z2361⟩,⟨(R u63 Z3237 63),(R Z7648 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),Z671,Z671⟩,⟨(R u24 Z1617 24),Z6248,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2598 49),Z6929,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),(R (R Z5768 u36 36) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2022,Z6527,Z2022,Z2022⟩,⟨(R Z2907 u88 88),Z7176,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1317 90),(R Z6015 u110 110),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,Z6701,Z2189,Z2189⟩,⟨(R u108 Z3105 108),(R Z7379 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z518 15),Z5189,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,Z6136,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6825 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7696,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R (R Z5404 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6280 u110 110),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2684,Z6989,Z2684,Z2684⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z5788 u36 36) u100 100),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2064,Z6560,Z2064,Z2064⟩,⟨(R u113 Z2956 113),Z7228,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z5002 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1333 90),Z6040,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2281 108),Z6723,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3152 127),Z7450,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z576,(R (R Z5341 u22 22) u86 86),Z576,Z576⟩,⟨Z1496,Z6186,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R Z6852 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z7751,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5457,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1817 u97 97),(R Z6336 u110 110),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2733 113),(R Z7031 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4741 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1167,Z5915,Z1167,Z1167⟩,⟨Z2110,Z6600,Z2110,Z2110⟩,⟨(R u90 Z3001 90),Z7262,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),Z5056,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z6072,Z1376,Z1376⟩,⟨(R Z2342 u110 110),Z6747,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,(R Z7601 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5361 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1536,Z6211,Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z6891,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z7813 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),Z5636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1928 38),Z6455,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7098,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5713 u36 36) u100 100),Z936,Z936⟩,⟨Z1998,Z6494,Z1998,Z1998⟩,⟨(R u24 Z2872 24),(R Z7148 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z275,(R (R Z4862 u36 36) u100 100),Z275,Z275⟩,⟨Z1235,Z5992,Z1235,Z1235⟩,⟨Z2155,(R Z6660 u110 110),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z7343,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z488 90),Z5144,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1423 90),Z6106,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u38 Z2366 38),(R Z6789 u110 110),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3247 63),Z7665,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z683,(R (R Z5391 u22 22) u86 86),Z683,Z683⟩,⟨(R Z1653 u88 88),Z6256,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2623 113),Z6961,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5774 u36 36) u100 100),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z2028,Z6535,Z2028,Z2028⟩,⟨(R Z2911 u88 88),Z7181,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4948 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),Z6022,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2218 108),Z6707,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),(R Z7392 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5315 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,Z6144,Z1471,Z1471⟩,⟨Z2478,Z6831,Z2478,Z2478⟩,⟨Z3264,Z7717,Z3264,Z3264⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5408 u22 22) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6287,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6994,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5856,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6566,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2966,Z7236,Z2966,Z2966⟩⟩,⟨⟨Z386,Z5011,Z386,Z386⟩,⟨(R u90 Z1337 90),Z6054,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6731,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z7486,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5346 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1503,Z6192,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6860,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z7758,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5595,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,Z6346,Z1887,Z1887⟩,⟨(R u113 Z2744 113),Z7035,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4784 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),Z5957,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R Z6615 u110 110),Z2116,Z2116⟩,⟨(R u90 Z3007 90),Z7270,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5077 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6079,Z1389,Z1389⟩,⟨Z2347,Z6754,Z2347,Z2347⟩,⟨Z3208,Z7615,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5366 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),(R Z6220 u110 110),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2571 113),Z6900,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3420,Z7831,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z785 79),Z5659,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1932 38),Z6460,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),Z7104,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z790 79),(R (R Z5671 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1937 38),Z6470,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2841 127),Z7118,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4791 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5964,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R Z2134 u97 97),Z6624,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3023 63),(R Z7287 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5084 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1399 20),Z6091,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2353 38),Z6762,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3224 u110 110),(R Z7629 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5371 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6228,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6909,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R Z7850 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5738,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2007,Z6510,Z2007,Z2007⟩,⟨Z2886,Z7160,Z2886,Z2886⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4910,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),Z5999,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2171,(R Z6690 u110 110),Z2171,Z2171⟩,⟨Z3073,Z7355,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z5154 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1432 90),Z6119,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6808,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7687,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,(R (R Z5396 u22 22) u86 86),Z692,Z692⟩,⟨Z1712,Z6263,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6975,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5779 u36 36) u100 100),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u38 Z2034 38),Z6544,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),Z7199,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4980,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),Z6031,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2269 108),Z6714,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R Z7419 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5321 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,Z6163,Z1483,Z1483⟩,⟨(R u49 Z2509 49),Z6840,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7732,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5413 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z6302,Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z7009,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3604⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R Z1071 u81 81) u86 86),Z5871,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R Z2988 u26 26),Z7245,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z5038,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z6060,Z1343,Z1343⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨Z3177,(R Z7584 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5352 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6199,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6873,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7767,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),Z5606,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6428,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2775 u22 22),Z7067,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z5701,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1941 38),Z6482,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),Z7125,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4795 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1191 24),Z5970,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2142,(R Z6639 u110 110),Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z7291,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z5091,Z459,Z459⟩,⟨(R u20 Z1403 20),Z6096,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,Z6769,Z2358,Z2358⟩,⟨(R Z3228 u110 110),Z7640,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6242,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z6915,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),(R (R Z5762 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2015,Z6523,Z2015,Z2015⟩,⟨Z2897,Z7170,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4939 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),Z6008,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2178 108),(R Z6696 u110 110),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),Z7370,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z5178,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1445 u84 84),Z6127,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6817,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7693 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z703,(R (R Z5400 u22 22) u86 86),Z703,Z703⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6272,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u20 Z2656 20),Z6982,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z986 20),(R (R Z5783 u36 36) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z2045 38),(R Z6556 u110 110),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2952 113),Z7225,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z4989,Z353,Z353⟩,⟨(R u90 Z1330 90),Z6036,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2275 108),Z6719,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3128 63),Z7437,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,(R (R Z5325 u22 22) u86 86),Z562,Z562⟩,⟨Z1493,Z6172,Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z6846,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7744 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5417 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6312,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),(R Z7018 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3885,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,Z5891,Z1129,Z1129⟩,⟨(R Z2107 u33 33),Z6595,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2992,(R Z7253 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),Z5050,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,Z6067,Z1369,Z1369⟩,⟨Z2339,(R Z6744 u110 110),Z2339,Z2339⟩,⟨Z3190,Z7594,Z3190,Z3190⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5357 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1530,Z6206,Z1530,Z1530⟩,⟨(R u49 Z2548 49),Z6882,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7801,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5615 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1925 38),Z6450,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2801 u86 86),(R Z7078 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3747,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5710 u36 36) u100 100),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R u38 Z1948 38),Z6488,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2860,(R Z7133 u110 110),Z2860,Z2860⟩⟩,⟨⟨Z247,(R (R Z4849 u36 36) u100 100),Z247,Z247⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5988,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2146,Z6648,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z7331,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u26 26),Z5134,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨(R u38 Z2362 38),Z6778,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),Z7649,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),Z676,Z676⟩,⟨Z1629,Z6250,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6930,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),(R (R Z5769 u36 36) u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2024,Z6528,Z2024,Z2024⟩,⟨(R Z2908 u88 88),Z7177,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4944 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1318 90),(R Z6016 u110 110),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2212 u44 44),Z6702,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,Z7380,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),Z5190,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z6139,Z1465,Z1465⟩,⟨Z2454,Z6826,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z7705,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,(R (R Z5405 u22 22) u86 86),Z714,Z714⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R Z2694 u100 100),Z6990,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z990 20),Z5819,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2065,Z6562,Z2065,Z2065⟩,⟨(R u113 Z2958 113),Z7230,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z372 24),Z5007,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1334 90),Z6042,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2284 108),(R Z6727 u110 110),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3153 127),Z7451,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),Z579,Z579⟩,⟨Z1497,Z6187,Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6854,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7752,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5463,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z6339,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z7032 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4747,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1168,Z5931,Z1168,Z1168⟩,⟨Z2112,Z6603,Z2112,Z2112⟩,⟨Z3002,Z7265,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5073 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,Z6075,Z1381,Z1381⟩,⟨(R Z2343 u110 110),Z6748,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,(R Z7608 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5362 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u90 Z1538 90),Z6212,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),Z6894,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3415,Z7815,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z764 15),Z5638,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1929 38),Z6456,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7100,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R (R Z5714 u36 36) u100 100),Z960,Z960⟩,⟨Z2001,Z6495,Z2001,Z2001⟩,⟨(R u24 Z2874 24),Z7149,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z284,(R (R Z4863 u36 36) u100 100),Z284,Z284⟩,⟨(R (R Z1259 u17 17) u26 26),Z5994,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2156,Z6663,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7344,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5149 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),Z6107,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,Z6790,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7670,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z5392 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1654 u88 88),Z6258,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2624 113),Z6969,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z978 20),(R (R Z5775 u36 36) u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,Z6536,Z2029,Z2029⟩,⟨Z2912,(R Z7184 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4949 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1322 90),Z6023,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2219 108),Z6710,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3112,(R Z7394 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5316 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,Z6147,Z1478,Z1478⟩,⟨(R Z2479 u44 44),Z6832,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7727 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5409 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6288,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6997 u110 110),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5864,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6567,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2976,Z7237,Z2976,Z2976⟩⟩,⟨⟨Z390,(R (R Z5015 u36 36) u100 100),Z390,Z390⟩,⟨(R u90 Z1338 90),Z6055,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2291 108),Z6732,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3164 127),Z7575,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z593,(R (R Z5348 u22 22) u86 86),Z593,Z593⟩,⟨Z1504,Z6194,Z1504,Z1504⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6861,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3298 127),(R Z7763 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5596,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1897 u33 33),Z6408,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4786 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5958,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,(R Z6616 u110 110),Z2121,Z2121⟩,⟨(R u90 Z3009 90),(R Z7274 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6080,Z1390,Z1390⟩,⟨Z2349,Z6756,Z2349,Z2349⟩,⟨Z3212,(R Z7619 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5367 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),Z6222,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2572 113),Z6901,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R Z7837 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),Z5661,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),Z6462,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2829,Z7106,Z2829,Z2829⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),Z5693,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1938 38),Z6472,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),Z7120,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4792 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5966,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R Z2135 u97 97),Z6627,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3024 63),(R Z7288 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5085 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,Z6092,Z1400,Z1400⟩,⟨Z2354,Z6763,Z2354,Z2354⟩,⟨Z3225,Z7630,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5372 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6230,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6910,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,(R Z7851 u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5749,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2009,Z6512,Z2009,Z2009⟩,⟨Z2888,Z7162,Z2888,Z2888⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4917,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z6000,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2172,(R Z6691 u110 110),Z2172,Z2172⟩,⟨Z3075,Z7359,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z501 90),Z5173,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1433 90),Z6122,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6814 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z7688,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,(R (R Z5397 u22 22) u86 86),Z694,Z694⟩,⟨(R (R Z1736 u33 33) u36 36),Z6266,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),(R Z6978 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5780 u36 36) u100 100),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2038,Z6547,Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z7200,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4981 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1327 90),Z6032,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2271 108),Z6715,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),Z7432,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5322 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z6164,Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6842,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7737 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5414 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1809,Z6306,Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z7012 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3882,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5872,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2096,(R Z6587 u110 110),Z2096,Z2096⟩,⟨(R Z2989 u26 26),Z7246,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z402 u88 88),Z5041,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1362,Z6062,Z1362,Z1362⟩,⟨Z2300,Z6739,Z2300,Z2300⟩,⟨Z3182,Z7586,Z3182,Z3182⟩⟩,⟨⟨Z602,(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),Z602,Z602⟩,⟨(R (R Z1526 u22 22) u26 26),Z6200,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),(R Z6879 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),Z5607,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6435 u110 110),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2781,Z7069,Z2781,Z2781⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,Z5704,Z810,Z810⟩,⟨(R u38 Z1942 38),Z6483,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),Z7126,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4796 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1192 24),Z5978,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2143,(R Z6640 u110 110),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z7292,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z5115,Z472,Z472⟩,⟨Z1404,Z6098,Z1404,Z1404⟩,⟨(R u38 Z2359 38),Z6772,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3229 u110 110),Z7641,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6244,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6921,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R Z5763 u36 36) u100 100),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2016,Z6525,Z2016,Z2016⟩,⟨Z2899,Z7171,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4940 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1315 90),(R Z6013 u110 110),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2182,(R Z6699 u110 110),Z2182,Z2182⟩,⟨(R Z3097 u44 44),Z7374,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z507,Z5182,Z507,Z507⟩,⟨Z1447,Z6131,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6819,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7694,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,(R (R Z5401 u22 22) u86 86),Z705,Z705⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6278 u110 110),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u20 Z2665 20),Z6985,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3575⟩⟩,⟨⟨⟨Z113,Z3863,Z113,Z113⟩,⟨(R u24 (R u20 Z987 20) 24),(R (R Z5784 u36 36) u100 100),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u38 Z2046 38),Z6558,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2953 113),Z7226,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4990,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1331 90),Z6038,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2278 108),Z6720,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3140 63),(R Z7440 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,(R (R Z5326 u22 22) u86 86),Z565,Z565⟩,⟨Z1494,Z6174,Z1494,Z1494⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6847,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3291 127),Z7745,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5432,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6326,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),Z7019,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3886,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1130 24),Z5903,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2108 u33 33),Z6596,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u90 Z2995 90),Z7254,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,Z5052,Z406,Z406⟩,⟨Z1371,Z6068,Z1371,Z1371⟩,⟨Z2340,Z6745,Z2340,Z2340⟩,⟨Z3194,Z7595,Z3194,Z3194⟩⟩,⟨⟨Z608,(R (R Z5359 u22 22) u86 86),Z608,Z608⟩,⟨(R u90 Z1532 90),Z6207,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2549 49),Z6883,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7805,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5616 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1926 38),Z6452,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7096,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3749,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z917,(R (R Z5711 u36 36) u100 100),Z917,Z917⟩,⟨Z1977,Z6490,Z1977,Z1977⟩,⟨(R u24 Z2863 24),Z7134,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4860 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1202 24),Z5990,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2153,Z6651,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z7340,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5137,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u20 Z1414 20),Z6103,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u38 Z2363 38),Z6783,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3241 63),Z7650,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z677,(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),Z677,Z677⟩,⟨Z1644,Z6254,Z1644,Z1644⟩,⟨(R u113 Z2621 113),Z6931,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R (R Z5770 u36 36) u100 100),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2025,Z6530,Z2025,Z2025⟩,⟨(R Z2909 u88 88),Z7178,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4945 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1319 90),Z6018,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2214 u44 44),Z6703,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z7381,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z530 15),Z5192,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1468,Z6140,Z1468,Z1468⟩,⟨(R Z2475 u44 44),Z6827,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),Z7711,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R (R Z5406 u22 22) u86 86),Z718,Z718⟩,⟨Z1783,Z6283,Z1783,Z1783⟩,⟨(R Z2695 u84 84),Z6991,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5824,Z1023,Z1023⟩,⟨Z2066,Z6563,Z2066,Z2066⟩,⟨Z2961,Z7231,Z2961,Z2961⟩⟩,⟨⟨Z380,Z5008,Z380,Z380⟩,⟨(R u90 Z1335 90),Z6051,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2287 108),Z6728,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3154 127),Z7459,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5344 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,Z6188,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7755 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5466 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z6342,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),(R Z7033 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4752 u22 22) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1171,(R Z5939 u110 110),Z1171,Z1171⟩,⟨Z2113,Z6604,Z2113,Z2113⟩,⟨(R u90 Z3004 90),(R Z7268 u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5075 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z6076,Z1382,Z1382⟩,⟨(R Z2344 u110 110),Z6752,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3200,Z7611,Z3200,Z3200⟩⟩,⟨⟨Z612,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),Z612,Z612⟩,⟨(R u90 Z1539 90),(R Z6218 u110 110),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),(R Z6897 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z7816,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),Z5649,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),Z6458,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2806,Z7101,Z2806,Z2806⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R Z5715 u36 36) u100 100),Z961,Z961⟩,⟨Z2002,Z6496,Z2002,Z2002⟩,⟨(R u24 Z2875 24),(R Z7154 u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4864 u36 36) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5995,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2164 108),Z6667,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),Z7345,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5151 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1426,Z6108,Z1426,Z1426⟩,⟨(R u38 Z2368 38),Z6791,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),(R Z7683 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z5393 u22 22) u86 86),Z689,Z689⟩,⟨Z1655,Z6259,Z1655,Z1655⟩,⟨(R u113 Z2632 113),Z6970,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z979 20),(R (R Z5776 u36 36) u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2030,Z6539,Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z7185,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4950 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1323 90),Z6026,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2223 108),Z6711,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),Z7395,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,(R Z6155 u110 110),Z1479,Z1479⟩,⟨(R u108 Z2497 108),(R Z6835 u110 110),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3266 63),(R Z7728 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5410 u22 22) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6290,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6998,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5867,Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),Z6568,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2977,Z7238,Z2977,Z2977⟩⟩,⟨⟨Z392,(R (R Z5016 u36 36) u100 100),Z392,Z392⟩,⟨(R u90 Z1339 90),Z6056,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6733,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3165 127),Z7576,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5349 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1510,Z6195,Z1510,Z1510⟩,⟨Z2541,Z6862,Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z7764 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5598 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z6411,Z1911,Z1911⟩,⟨Z2750,(R Z7049 u110 110),Z2750,Z2750⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4787 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),Z5959,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2130 u97 97),Z6619,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u90 Z3010 90),Z7275,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5081 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z6086 u110 110),Z1392,Z1392⟩,⟨(R u38 Z2350 38),Z6757,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3214,Z7620,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5368 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z6223,Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6905,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7839 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),Z5662,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1934 38),Z6464,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),Z7115,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29191 ok29191)
