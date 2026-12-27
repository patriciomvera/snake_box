import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 7231925398996240449556) (lf 57349)) (node (lf 4362346521) (lf 878304194132918326) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 14362001448) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 1004396185324437524) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83572078723204) (lf 3473729) (lf 7748461263454904713252) (lf 83572078723204)) (node (lf 1053944579064422562) (lf 83565568262160) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076869) (lf 1135002771931168814) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194345) (lf 1098969576328912934) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 3178861) (lf 9002920932959310135346) (lf 29139004497941)) (node (lf 101717107859607) (lf 83566373699608) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1135009369000935482) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 1004413780866187334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822186296669536392) (lf 1116999920173121560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16913006748) (lf 1008892084880834588) (lf 16913006748) (lf 16913006748)) (node (lf 1876131) (lf 9298167931624653324364) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 6567779555349635563528) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3522845) (lf 9002839851673342902292) (lf 1597575)) (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 1008923970718318632) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 81370236551188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1663115) (lf 3162443) (lf 8560199067492894195748) (lf 1663115)) (node (lf 16040452239) (lf 119852807553040) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215052822) (lf 14630469684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 111830139851395719213236274) (lf 1004411580500721714) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 3252619) (lf 7969903268128231079992) (lf 1237015)) (node (lf 35737953558569) (lf 819738698689445912) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 1116998268757901376) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956283609) (lf 1004421477716131914) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698373275) (lf 107214597963816) (lf 14698373275) (lf 14698373275)) (node (lf 2105537) (lf 8265060165114212745244) (lf 2105537) (lf 2105537)) (node (lf 7047258149) (lf 1135026961187029076) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 9002758780282980319240) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 9002956945263654748180) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 16644595832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406412) (lf 12885426220) (lf 131956429406412) (lf 131956429406412)) (node (lf 9298240007368016167116) (lf 891802892548751396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154255887) (lf 3178841) (lf 8560054953404329705510) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 12214255632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882133) (lf 123151745450036) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187077582258228) (lf 1004411580903374904) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13745439023113) (lf 3359103) (lf 8560199085085080240196) (lf 13745439023113)) (node (lf 106115288719513) (lf 112160387203096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 138552290541646) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 1062972121699680338) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319069) (lf 1597484) (lf 1319069) (lf 1319069)) (node (lf 112163408068740) (lf 112155286667304) (lf 112163408068740) (lf 112163408068740)) (node (lf 15369543845) (lf 127558314950719) (lf 15369543845) (lf 15369543845)) (node (lf 8657838145) (lf 9002956938666584981512) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 31338833158153) (lf 138551552344148) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 113255335444524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 1004396186532397094) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3408225) (lf 6789203553321033809962) (lf 1204243)) (node (lf 31339638464533) (lf 117653516222480) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 136351656640566) (lf 136903762043033) (lf 136903762043033)) (node (lf 113038991888536552793096246) (lf 891820484734795844) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 101715094462601) (lf 119859854393360) (lf 1044946171204436042) (lf 101715094462601)) (node (lf 16845856947) (lf 8265105198911463276568) (lf 16845856947) (lf 16845856947)) (node (lf 15101272225) (lf 136354475212896) (lf 15101272225) (lf 15101272225)) (node (lf 68727329366109) (lf 134155384815708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 1135014320159031342) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 864791188308672552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1004413776705437704) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 801722103706828820) (lf 155655)) (node (lf 6510092321) (lf 927848737836482614) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 16643981352) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 828743701672427540) (lf 7315742795) (lf 7315742795))) (node (node (lf 10201669766) (lf 3178821) (lf 8707691955289546227748) (lf 10201669766)) (node (lf 59926403964965) (lf 83568521052176) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 1080966172666970164) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952557) (lf 1004411579963850794) (lf 17248952557) (lf 17248952557))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 1098976173398655026) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 963853888912687128) (lf 135801968418983) (lf 135801968418983)) (node (lf 999919527894007962) (lf 117660629778496) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 113643749955258445950943288) (lf 1004421477447696454) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 837755298235498524) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1008919572671791182) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 7969732104954111623176) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3473695) (lf 882786896999645204) (lf 1335443)) (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 1135030259721961512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930637) (lf 1062930883168428052) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3342667) (lf 9002956954059747770404) (lf 13624369291)) (node (lf 16174817455) (lf 117653515894800) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415303) (lf 16912449588) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 1004421476105519154) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3449251) (lf 945857082992246840) (lf 5838921751)) (node (lf 66524279136297) (lf 981868287690702872) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 113263388508236) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641107641) (lf 1044957722653294666) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129505521685) (lf 1597480) (lf 51129505521685) (lf 51129505521685)) (node (lf 680003) (lf 981870486714220572) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8265123247394833252438) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 6789203534629336137736) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1613957) (lf 3326251) (lf 1044916484390486036) (lf 1613957)) (node (lf 127005875364007) (lf 981896882039767116) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107962574) (lf 1008911876090232876) (lf 16107962574) (lf 16107962574)) (node (lf 1135037413930598604) (lf 945846088077295652) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301985295) (lf 3342681) (lf 7969822193439333613606) (lf 5301985295)) (node (lf 133603213631667) (lf 12885426192) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 1008926169741606964) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104933028083) (lf 1004418177973239864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 3506559) (lf 8707809066472044118084) (lf 48929945329673)) (node (lf 105565532897432) (lf 123155503644696) (lf 105565532897432) (lf 105565532897432)) (node (lf 778319) (lf 16107044948) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 122610042765400) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 123156241842220) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 131948911886376) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986815079) (lf 1004392885984198664) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 9002983960264349253640) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 7453250307880231714852) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 1117010368419266646) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1089990970752647314) (lf 136347495596076) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974385) (lf 1004410480183771174) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3514795) (lf 7305739408983605051434) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 138546787287056) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454570648) (lf 1135007169977679926) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 945863680263340100) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 107212584583192) (lf 1044950569250947154) (lf 101715631349909)) (node (lf 138001260109979) (lf 9150593950447406153752) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 138555109113976) (lf 942181) (lf 942181)) (node (lf 14020102025499227553884) (lf 1099005867393450088) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1564827) (lf 1335348) (lf 1564827) (lf 1564827)) (node (lf 58829979623499) (lf 1008906378532012072) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500754985) (lf 1004421473286946824) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457287) (lf 9002749779680795328532) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7231952420594004721684) (lf 1106053)) (node (lf 12953329817) (lf 1008913531129298998) (lf 12953329817) (lf 12953329817)) (node (lf 15906480331) (lf 1080976068271767592) (lf 15906480331) (lf 15906480331)) (node (lf 16846266603) (lf 891794096455729172) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033287691) (lf 3293509) (lf 7969876235535350530084) (lf 5033287691)) (node (lf 1433647) (lf 10469212176) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 105558753935412) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105585) (lf 1004421475568648234) (lf 2105585) (lf 2105585))) (node (node (lf 86321931657363) (lf 3457393) (lf 7748515317645549535288) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 819738698689380376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 136352327729216) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955257345633878072) (lf 1044957722384859206) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 117658213859356) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 8265123242996786741326) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 9002749773083725561864) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 14362894422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714439) (lf 426028) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630630988) (lf 747687704472633380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10470113412) (lf 3227987) (lf 9002983975657512042532) (lf 10470113412)) (node (lf 16107700398) (lf 102258474123280) (lf 16107700398) (lf 16107700398)) (node (lf 135804116164759) (lf 1135019264605519924) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315699) (lf 1062972119552196658) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429659287) (lf 3219847) (lf 8707836081472738623544) (lf 14429659287)) (node (lf 66524816023605) (lf 100065759117336) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556749) (lf 123158993305676) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445854497302812360920) (lf 1099000918181838922) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279072873855819802) (lf 123156241842216) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1728707) (lf 8043744272225569259548) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 9298167939321234718810) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 828737104401334280) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3408175) (lf 9003074038853966594068) (lf 1105927)) (node (lf 1035927981061849222) (lf 1008919577168183374) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63227757764691) (lf 14630469676) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584210991) (lf 90166329573412) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3490139) (lf 9002839861568947552294) (lf 13892706439)) (node (lf 1089971177395601554) (lf 688144) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769369) (lf 1135039055815114804) (lf 66526963769369) (lf 66526963769369)) (node (lf 138555110105330) (lf 101161445851192) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 84628054144109948558278664) (lf 10939105296) (lf 1044942872669552708) (lf 84628054144109948558278664)) (node (lf 1116998273120780440) (lf 9150503878454858579992) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 123159664394326) (lf 1827023) (lf 1827023)) (node (lf 16846315739) (lf 1062972122102333528) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 11678277678) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 100059182432296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1004400582565707784) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 6125057704176870785044) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 7305712384087305895972) (lf 13356032135)) (node (lf 32438747504683) (lf 1080987066810892384) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610195) (lf 1008926169741606956) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 1004418176765280294) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 3228003) (lf 8560118005998136262698) (lf 12013723795)) (node (lf 31339772796967) (lf 1008926169741606928) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 12482936890) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 107758515617860) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007061) (lf 878301993096364056) (lf 1099005860212703324) (lf 119309428007061)) (node (lf 16980123835) (lf 85767544438812) (lf 16980123835) (lf 16980123835)) (node (lf 843811) (lf 1080976068271833164) (lf 843811) (lf 843811)) (node (lf 16980599029) (lf 6567707497755597504520) (lf 16980599029) (lf 16980599029))) (node (node (lf 1826967) (lf 117660831105076) (lf 1826967) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 918839882200645672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757368004648) (lf 1044957718224109576) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326217) (lf 7748380189865518874644) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 7969822183543728963604) (lf 1597573)) (node (lf 303139) (lf 107214866645050) (lf 303139) (lf 303139)) (node (lf 15906480325) (lf 119852807913512) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787))) (node (node (lf 9814001136677396004875) (lf 3227975) (lf 9002893903664964468772) (lf 9814001136677396004875)) (node (lf 11745452175) (lf 3489988624) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 13690830900) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896947) (lf 1098971775352168490) (lf 7986896947) (lf 7986896947))) (node (node (lf 85772108734610) (lf 3539315) (lf 8707746009480191049784) (lf 85772108734610)) (node (lf 35737953558581) (lf 1008889885857513496) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294605) (lf 8265060184905422045248) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905775456473) (lf 1099000917913403462) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 136349911810076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 1117010363385823316) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 7969741112153366380552) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 7969939277134040809492) (lf 4630683653)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 15101190349) (lf 1008906378532012076) (lf 15101190349) (lf 15101190349)) (node (lf 139104127639757) (lf 828752497765449764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112160656146564) (lf 3359063) (lf 8707908128071660404772) (lf 112160656146564)) (node (lf 32439284441139) (lf 119852807651344) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 1080977167783411764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867061) (lf 1099000916571226162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 3441021) (lf 1098979471933538360) (lf 14429642887)) (node (lf 35737953443865) (lf 9150404799263056248856) (lf 35737953443865) (lf 35737953443865)) (node (lf 105181121531399715726983244) (lf 13825114190) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445854497302006923448) (lf 122609640112210) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361557) (lf 138551552344104) (lf 10537361557) (lf 10537361557)) (node (lf 11953940561512599404548) (lf 3490021416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 122606687084582) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 7748515291257270468616) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 7231871364596804927524) (lf 4764803079)) (node (lf 57727112241189) (lf 119859854393428) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 16912449580) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 1062939679261450276) (lf 16175194319) (lf 16175194319))) (node (node (lf 149534722342920) (lf 3277149) (lf 8560262118987189125158) (lf 149534722342920)) (node (lf 64325255864371) (lf 16107044880) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900403601495457816) (lf 112162400469046) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2023543) (lf 1062950674377728056) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 1335312) (lf 9003074065242245660740) (lf 84628054252200188107194376)) (node (lf 11585104751532957909018) (lf 1080947480969510936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106390194929471084095537184) (lf 123159932829786) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846119099) (lf 129749620613212) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 119852807651368) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1004410478170505224) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 7231862348601457147924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 8707664933691781955620) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1135030264486920288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995624981) (lf 1135030259721961516) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 122606687322150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3178857) (lf 8707691962986127622194) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 85772107743256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 927843783457488954) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440295513) (lf 1062957271447494724) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 119309428007049) (lf 107212584943640) (lf 119309428007049) (lf 119309428007049)) (node (lf 16913006778) (lf 918820090991247388) (lf 16913006778) (lf 16913006778)) (node (lf 1892581) (lf 9150548943038434689100) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 666607517815701512) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214830097) (lf 138546787024931) (lf 2214830097) (lf 2214830097)) (node (lf 120410416455883) (lf 1135012667535654952) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 738671709124853780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440913) (lf 7231889370199221420052) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 7305712375291212873748) (lf 90117)) (node (lf 6509830169) (lf 878307492667850806) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 14630469672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880550) (lf 801722103908155412) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 83572078723204) (lf 3506497) (lf 7969822192339821985828) (lf 83572078723204)) (node (lf 1053937981793255562) (lf 83566373568528) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672078421) (lf 12214255668) (lf 64327672078421) (lf 64327672078421)) (node (lf 1974511) (lf 1099000915765919782) (lf 1974511) (lf 1974511))) (node (node (lf 46731190542357) (lf 3244397) (lf 9002956961756329164850) (lf 46731190542357)) (node (lf 135802102669479) (lf 864774695634141208) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 112163071557696) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926621024345) (lf 945864779774967878) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7969822190145161576584) (lf 107212853051420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 532543) (lf 1080949679992504348) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 9298239989218691383372) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 6789140484234552836104) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3359007) (lf 7453367392674450538516) (lf 1204363)) (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 1117010363385823272) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 122605479362580) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3195211) (lf 8707773020082839044132) (lf 11476787339)) (node (lf 96218744414351) (lf 123151745089552) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 15033172020) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1004413779524010034) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3277175) (lf 909828285973217336) (lf 3691192343)) (node (lf 35737953558553) (lf 864774695634239512) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 1135012667535818816) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283577) (lf 111057050501194) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 107214866432040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 9298077833243826683932) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1117015860944044116) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 6789167505832317108232) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3522857) (lf 972858889547218964) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 16913031292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15034073292) (lf 918839882200645676) (lf 15034073292) (lf 15034073292)) (node (lf 1135039063399416036) (lf 1004411579561197604) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3211609) (lf 6789203551122010554406) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 100061195714576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106603545) (lf 131948912214068) (lf 48934106603545) (lf 48934106603545)) (node (lf 112434528969722038816768052) (lf 909828286174543928) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 48929945346057) (lf 3383707) (lf 7969939303522319876164) (lf 48929945346057)) (node (lf 136902151184567) (lf 113259898847256) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 14362001492) (lf 794719) (lf 794719)) (node (lf 8389615707) (lf 1098993765584724050) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286293) (lf 13086916652) (lf 1286293) (lf 1286293)) (node (lf 125357547602052) (lf 5637505064) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 666607518017028104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050873) (lf 972852292477452296) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 8707610890496253411364) (lf 10134560903)) (node (lf 57728185999397) (lf 981902379597906006) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970954113218) (lf 1008919572671741996) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911023) (lf 1004400584578973734) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3440993) (lf 801734198334734378) (lf 3422724115)) (node (lf 64325255864357) (lf 119852807913488) (lf 64325255864357) (lf 64325255864357)) (node (lf 136904298930329) (lf 138550679928886) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307280507017) (lf 123156241842192) (lf 1098989367538188362) (lf 119307280507017)) (node (lf 12550758555) (lf 9150548914451132366872) (lf 12550758555) (lf 12550758555)) (node (lf 1153045214564909216) (lf 138553498501216) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 114852675792889672658419804) (lf 1062977062656868447) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826977) (lf 100066497314868) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 12214255656) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 945830694914506760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 738671708923527188) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 8560090972305744085012) (lf 286727)) (node (lf 10805813401) (lf 107214598209590) (lf 10805813401) (lf 10805813401)) (node (lf 59929625469003) (lf 16912449576) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 1004403881905946644) (lf 7315742763) (lf 7315742763))) (node (node (lf 10201669764) (lf 3195205) (lf 9002839860469435924516) (lf 10201669764)) (node (lf 1351139264859291684) (lf 1008889885857349648) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 64327403610133) (lf 1135009369000722484) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974509) (lf 1004413778987139114) (lf 1974509) (lf 1974509))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 9003056040948131495986) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 1008889885857480728) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 119859653066816) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 113643749955258445950812216) (lf 108858027245638) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 105563585773596) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1135020364117213262) (lf 1990891) (lf 1990891)) (node (lf 974943) (lf 738665111853760520) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8560172037099036901396) (lf 1597587)) (node (lf 29140078370853) (lf 13826023502) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 1135039055815114792) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930605) (lf 1062972117538930708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3359055) (lf 972867685640241188) (lf 13624500363)) (node (lf 1573038) (lf 123151745122320) (lf 1573038) (lf 1573038)) (node (lf 119311441649815) (lf 112155823800372) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 97862910967858) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893331) (lf 3506553) (lf 9002956965054864048184) (lf 10268893331)) (node (lf 66524279136281) (lf 1008889885857579032) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 13690896460) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185305) (lf 1062960569982378058) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1279039888305635348) (lf 13086916648) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1614019) (lf 1008892084881096732) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8855419057754612645974) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 1062930883168403476) (lf 11074183301)) (node (lf 819750800901554310) (lf 113262784577614) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16107962572) (lf 13825065004) (lf 16107962572) (lf 16107962572)) (node (lf 1135039063399366860) (lf 1004418176631062564) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745222795) (lf 3359067) (lf 828753597075750950) (lf 11745222795)) (node (lf 133602945163411) (lf 105558753935376) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769429) (lf 1080983764853276724) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 972882535221231672) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48932092846101) (lf 3539327) (lf 9002956971651933814852) (lf 48932092846101)) (node (lf 136352328261814) (lf 131951596797976) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 16643981396) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 1044953867785855064) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 123151745310764) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 136347495268392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 747672311309844488) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 1044909887320719368) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 8560054952304818077732) (lf 13355835527)) (node (lf 10920940896786378440740) (lf 1135024766928781398) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8929206034056095482002) (lf 138546787287084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 1004411579695415334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3539297) (lf 7453313361573549899818) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 981902372551442448) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136354006220952) (lf 9298276005921082507318) (lf 136354006220952) (lf 136354006220952)) (node (lf 16577880279) (lf 1004418178778546244) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307817394325) (lf 89620398571544) (lf 1098993765584699474) (lf 119307817394325)) (node (lf 138001260044443) (lf 9298167903037351002136) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 963882476215369804) (lf 876647) (lf 876647)) (node (lf 14020088513050675347548) (lf 1099008059235991647) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1826971) (lf 1597492) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 12482723880) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 74773166784520) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 6567788569145960087572) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 7305739396888977145876) (lf 1138821)) (node (lf 15100813465) (lf 1080971125167358006) (lf 15100813465) (lf 15100813465)) (node (lf 1679563) (lf 1135019264605519912) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 1004411578487455764) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3342661) (lf 882795693092667428) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 85767544340496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 981890277923356724) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 122606955757610) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657349) (lf 3482023) (lf 7969876246530466807864) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 864774695634173976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 138551351017536) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554793) (lf 1062958370959122502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 119857237147676) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 9298167932724164952142) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 6272640657369000624136) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 909808494763917332) (lf 2483101701)) (node (lf 11074289796) (lf 14631329882) (lf 11074289796) (lf 11074289796)) (node (lf 13893165199) (lf 5637570604) (lf 13893165199) (lf 13893165199)) (node (lf 110016382146554406048989228) (lf 1004393987374891044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112160656146564) (lf 3277139) (lf 1044925280483508260) (lf 112160656146564)) (node (lf 16107700398) (lf 426000) (lf 16107700398) (lf 16107700398)) (node (lf 9076798002144061571270) (lf 113255335444532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 1098976173398417458) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 3375485) (lf 9002983986652628320312) (lf 12282159251)) (node (lf 31339638497305) (lf 819738700702728216) (lf 31339638497305) (lf 31339638497305)) (node (lf 51132995575837) (lf 131955086458956) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445854497302812360888) (lf 972892974609006674) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279072873654468628) (lf 123158389325864) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1613893) (lf 8265123215508996046876) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9298240000213807661152) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 8560117987306438590472) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 6272640672762163413028) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026200147) (lf 15033172012) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449731119) (lf 122606553104420) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3539291) (lf 7748515307749944885286) (lf 13892968591)) (node (lf 1089973376418857106) (lf 14362001424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691900407449987498068) (lf 837769591886659638) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136355885498596) (lf 122607895281720) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 84628054252200188107210772) (lf 13086654480) (lf 1098986069003305028) (lf 84628054252200188107210772)) (node (lf 136352328261784) (lf 927825091759816728) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 16846315707) (lf 1099000919121363032) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 13087653934) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 105557411659816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 828737104602660872) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 6272631656766815633428) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7969795170742057713700) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 1080987068958376032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 48933972369429) (lf 1135026961187029036) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 972868785353195558) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161207443) (lf 3260771) (lf 9002839863767970807850) (lf 14161207443)) (node (lf 65424633258007) (lf 1117015860944044048) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 123157785346106) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 122608700588100) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349897) (lf 837759151089598488) (lf 1099008059235991644) (lf 101715631349897)) (node (lf 16980074653) (lf 10469343260) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 1135019264605585484) (lf 942187) (lf 942187)) (node (lf 16980599021) (lf 6789068426640514777096) (lf 16980599021) (lf 16980599021))) (node (node (lf 1826959) (lf 119852807651363) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 105558753935400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044840) (lf 1062924286098661384) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457291) (lf 9002758786880050085908) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 828743701471100948) (lf 1138823)) (node (lf 319523) (lf 1008908582051905594) (lf 319523) (lf 319523)) (node (lf 1679557) (lf 123151745450024) (lf 1679557) (lf 1679557)) (node (lf 16846250187) (lf 1004418175557320724) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171595) (lf 3260743) (lf 9002902910864219226148) (lf 1171595)) (node (lf 16040452267) (lf 100059182333968) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 13825065012) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332435) (lf 882803389875388466) (lf 8255332435) (lf 8255332435))) (node (node (lf 83572884127876) (lf 3178869) (lf 9002893914660080746552) (lf 83572884127876)) (node (lf 31339772813353) (lf 1116976278525018136) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 927847081992372288) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775456441) (lf 945866978798223434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253865320480) (lf 138548935098396) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315726437) (lf 1135024762163740756) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 747672311108517896) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 945837291782946836) (lf 4630814725)) (node (lf 30239724216359) (lf 16107462768) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932173) (lf 12482723884) (lf 16174932173) (lf 16174932173)) (node (lf 139104396091621) (lf 1004403882979688484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13691486340) (lf 3408215) (lf 9003056033251550101540) (lf 13691486340)) (node (lf 63225610018867) (lf 123151745187856) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 1135020364117164084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 882806688410271800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 3473789) (lf 8707908139066776682552) (lf 14429905047)) (node (lf 66524816023593) (lf 102264782405656) (lf 66524816023593) (lf 66524816023593)) (node (lf 105180088500219139439820828) (lf 117661569302606) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445854496202495295672) (lf 1044950569250971730) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286299) (lf 10939170860) (lf 1286299) (lf 1286299)) (node (lf 11953940565910645915652) (lf 100059182366760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 122608700391487) (lf 15906676901) (lf 15906676901)) (node (lf 8658034753) (lf 882780299929878536) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 7453232293481722200100) (lf 2617368583)) (node (lf 31338833174537) (lf 123158389325908) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 112155823800364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 1062972118612672548) (lf 16175194287) (lf 16175194287))) (node (node (lf 149535729000462) (lf 3293533) (lf 9002983976757023670310) (lf 149535729000462)) (node (lf 29140480991253) (lf 16643981328) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498008) (lf 12214501430) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147479) (lf 1062972119954849848) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 1597456) (lf 9002956972751445442630) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 1116976278525345816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12987084341976450695200) (lf 131956025983066) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9298289549712696230074) (lf 129757338239068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 981891932828155950) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 123151745187880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 891787499385962504) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9002812838871671652388) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1117024662070427760) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 105564793733166) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 1044926379995160614) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 9002839868166017318962) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 702645110390882328) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 8265069188806141919290) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 1062972120760156228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6789122479188201341064) (lf 963859940656201752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551351525532) (lf 927827290380206108) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925349) (lf 8265123241897275113548) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 9002677715489687502856) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346525) (lf 138546787147828) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 13690830888) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621465828) (lf 1004392886789505044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 7748398204264028389396) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 7748434233061047418900) (lf 155653)) (node (lf 4362346513) (lf 13087719478) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 15033172008) (lf 1679437) (lf 1679437)) (node (lf 136355549880548) (lf 1004400583371014164) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9195012228) (lf 3522881) (lf 828752497564123172) (lf 9195012228)) (node (lf 1053944578863022218) (lf 864774695634010128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076821) (lf 100061195714612) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177961) (lf 882798991828877354) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801155093) (lf 3260781) (lf 9002983983354093436978) (lf 46732801155093)) (node (lf 135802102669463) (lf 10200875032) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 113262583201856) (lf 138003407790235) (lf 138003407790235)) (node (lf 66527500640313) (lf 1004418178912763974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822190145161560200) (lf 878297595318222876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516155) (lf 1134992876326256668) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 963883575726997582) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 7231862342004387381256) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3408159) (lf 7748515297854340235284) (lf 1335435)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 1008926169741606952) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722712109) (lf 1044916484390510612) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3244363) (lf 7969939285930133831716) (lf 13624270987)) (node (lf 131403384938639) (lf 360464) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 16107044916) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846332147) (lf 1004418177570586674) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3375481) (lf 8707773031077955321912) (lf 5838675991)) (node (lf 66524816023607) (lf 10200973336) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 8043744292016778559552) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238745) (lf 122609103241290) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 1335336) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 927827290783072284) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1135030259721961556) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 7969759126551875895304) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1220741) (lf 3162411) (lf 8707836061681529323540) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 112163272949836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16107815116) (lf 105558753935404) (lf 16107815116) (lf 16107815116)) (node (lf 1080994218402152652) (lf 909817291058266148) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301723147) (lf 3277145) (lf 9002812839971183280166) (lf 5301723147)) (node (lf 92487031319406406267060242) (lf 12482723856) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526963769431) (lf 138546787287092) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676543674628493180980) (lf 1004413779926663224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143619751945) (lf 3408255) (lf 945863680062013508) (lf 18143619751945)) (node (lf 136901614297241) (lf 10201235480) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 14630469716) (lf 778331) (lf 778331)) (node (lf 8389615675) (lf 1099000918718709842) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 117660831105068) (lf 270363) (lf 270363)) (node (lf 1026932878448541828) (lf 119852807585832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1004384089891045384) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 8560262102494514708488) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 9002758795676143108132) (lf 11208302727)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 57727112224777) (lf 57727112224777)) (node (lf 981902380672499858) (lf 119852807913516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 1004403883113906214) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3473761) (lf 9002812842170206535722) (lf 5570207763)) (node (lf 64325255864341) (lf 123151745450000) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354476007638) (lf 963870381587464246) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130791) (lf 909834883244310596) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007063) (lf 138551552344080) (lf 8707836095766389784658) (lf 119309428007063)) (node (lf 16845856939) (lf 8265123213309972791320) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 136355548954736) (lf 843877) (lf 843877)) (node (lf 14020102025499227619436) (lf 1062977070374420584) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269911) (lf 107214597963828) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 100061195714600) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 1004418174752014344) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 8560027921910960783380) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 8707664924895688933396) (lf 155659)) (node (lf 12953329821) (lf 981891933365026870) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468997) (lf 112155823800360) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3227973) (lf 7453367401470543560740) (lf 1138699)) (node (lf 164933992292394) (lf 85765396856848) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327672045637) (lf 12885426228) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 945849386612178986) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 9003074055346641010738) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 1116976278524985368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 123158187999296) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 113643491687329514818043960) (lf 122608834805830) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 13087506460) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 8265006121918684200988) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 8043744299713359953998) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 8560027915313891016712) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8707745989688981749780) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1335380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 100059182432300) (lf 16040714443) (lf 16040714443)) (node (lf 62129722466349) (lf 1098983322371915796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758603403) (lf 3162451) (lf 8560262117887677497380) (lf 13758603403)) (node (lf 16107700398) (lf 136347495268368) (lf 16107700398) (lf 16107700398)) (node (lf 135804250415255) (lf 1008918473160097844) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 122607492628530) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 3539321) (lf 972878680756518968) (lf 10268893319)) (node (lf 35737953542185) (lf 1080947480969248792) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555702301) (lf 117661435084876) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956054201) (lf 1062972121162809418) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478164982626875818004) (lf 117660831105064) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 1080949679992766492) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9298140915524447191126) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 7231952413996934955016) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 1098959680724238356) (lf 13221666949)) (node (lf 1035927981531652258) (lf 963883583041880142) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 688172) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 972867685841567780) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3391835) (lf 8560118003799113007142) (lf 13892706443)) (node (lf 837769598262853778) (lf 1008911876090232848) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332377) (lf 1135026961187029044) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135043461982863588) (lf 972878680957845560) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846089) (lf 107212584452112) (lf 8707836088069808390212) (lf 48932092846089)) (node (lf 1116998273120780440) (lf 136349643374616) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 16912449620) (lf 1827035) (lf 1827035)) (node (lf 16980599003) (lf 1044957723592818776) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 107214061076526) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 138546786959400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 1004393985495842824) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 1098953083654471688) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 6789203550022498926628) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 1008926176385433690) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51133264076883) (lf 981902372551442476) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084186217) (lf 909818390569893926) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3162467) (lf 7969822195638356869162) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 1008923970718318608) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867454570648) (lf 105565599039546) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577880247) (lf 972885278027612228) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 878297595049787416) (lf 9003056058540317540434) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 85765396955164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 981896874993287244) (lf 942183) (lf 942183)) (node (lf 14020102025498824900700) (lf 6051198663690790535176) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1237135) (lf 112163272884276) (lf 1237135) (lf 1237135)) (node (lf 58829174300683) (lf 102260219002920) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860044900) (lf 122604674056200) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 6789149498030877360148) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 7453313349478921994260) (lf 1204357)) (node (lf 15101075617) (lf 1135014320695902262) (lf 15101075617) (lf 15101075617)) (node (lf 13758980293) (lf 981897974504865832) (lf 13758980293) (lf 13758980293)) (node (lf 15906726059) (lf 909808494965243924) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033385995) (lf 3162439) (lf 8560172045895129923620) (lf 5033385995)) (node (lf 11142328850567594819598) (lf 1008892084880637968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 1008911876090232884) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679251) (lf 1044957720505810986) (lf 7852679251) (lf 7852679251))) (node (node (lf 702645114753925252) (lf 3506545) (lf 882806688208945208) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 10200907800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 918839882737614912) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554777) (lf 1062972120894373958) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 10537361547) (lf 10537361547)) (node (lf 1441187619047669792) (lf 123155772080156) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1597603) (lf 981902372551442516) (lf 1597603) (lf 1597603)) (node (lf 2105583) (lf 6567788562548890320904) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 8707773011286746021908) (lf 4630585349)) (node (lf 125355399856260) (lf 15033172003) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714383) (lf 12214255660) (lf 16040714383) (lf 16040714383)) (node (lf 110016824868412175078228012) (lf 1004396186398179364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13691338884) (lf 3293523) (lf 1062939679261425700) (lf 13691338884)) (node (lf 1966272) (lf 113254932578320) (lf 1966272) (lf 1966272)) (node (lf 8191327264458147414166) (lf 981897974504865844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 3391869) (lf 1044936275599786040) (lf 14429642899)) (node (lf 66524279119913) (lf 7896026202248525037592) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 136353133035596) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812229816) (lf 1004421478253002834) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1279072873855819796) (lf 131954482479144) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 11953940565911115702338) (lf 9298140883638609985564) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 8658067521) (lf 8707691939896383438856) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 6567788577942053109796) (lf 1543577607)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 16107044908) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 1044925280483532836) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837190347636870) (lf 3178845) (lf 9002893904764476096550) (lf 927837190347636870)) (node (lf 31339638579237) (lf 14630469648) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691792317210438565912) (lf 105565330604086) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 138554908754148) (lf 1044936275599810616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 84628054252196339615170568) (lf 107214597963792) (lf 8707908145663846449220) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 981868287690965016) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 136353804124246) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846250203) (lf 127550328922204) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 927848737299611694) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 426024) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1004403881100640264) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 6567779561946705330196) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541129293831) (lf 3506491) (lf 801730899799851044) (lf 22541129293831)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 1080987063388209196) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 1004421475300212774) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 3309923) (lf 7969822200036403380274) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 702645108243398680) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 131953878499386) (lf 67626206978123) (lf 67626206978123)) (node (lf 9150697582724241866934) (lf 1044942872669577284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119307817394313) (lf 878307490654584856) (lf 9003074085033454960744) (lf 119307817394313)) (node (lf 16980123805) (lf 837755296490618908) (lf 16980123805) (lf 16980123805)) (node (lf 942147) (lf 8043744298613848326220) (lf 942147) (lf 942147)) (node (lf 17249050869) (lf 7231790284410349322248) (lf 17249050869) (lf 17249050869))) (node (node (lf 8191210140627507527822) (lf 119859854393396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 981890277923356712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860028456) (lf 1062972116733624328) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375377) (lf 6567806583544469602324) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8560117993903508357140) (lf 1204359)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 1941709) (lf 136347495596072) (lf 1941709) (lf 1941709)) (node (lf 16846250155) (lf 972858889748545556) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269899) (lf 3293511) (lf 7969903257133114802212) (lf 1269899)) (node (lf 11745419407) (lf 327696) (lf 11745419407) (lf 11745419407)) (node (lf 103366625961301253300994070) (lf 688180) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771907383428) (lf 3277173) (lf 7969885253729721565240) (lf 85771907383428)) (node (lf 31339772813337) (lf 1134990677302935576) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 981890277923520576) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775325369) (lf 1004418179181199434) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627467) (lf 107214061027368) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 918820091528314908) (lf 1581241) (lf 1581241)) (node (lf 7852597349) (lf 1008926169741606996) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3309863) (lf 8560235087493820203028) (lf 1122437)) (node (lf 56628540153895) (lf 16107724912) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079631) (lf 102260219002924) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091597) (lf 882795693293994020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3424599) (lf 9003074047650059616292) (lf 1171471)) (node (lf 32439150206995) (lf 131948911951888) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777753) (lf 117653516222516) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 1004410481391730744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 9003056044246666379320) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 105563317338136) (lf 66524816023577) (lf 66524816023577)) (node (lf 105181121531399715726983196) (lf 123159127523406) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056315) (lf 1044957723190165586) (lf 2056315) (lf 2056315))) (node (node (lf 10805813397) (lf 100066497314860) (lf 10805813397) (lf 10805813397)) (node (lf 97926681115943859833552900) (lf 105557411594280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 122608834625599) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 9002893888271801679880) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 7969741127546529169444) (lf 4765048839)) (node (lf 57728185999399) (lf 131954482479188) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 1008918473160097836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 1098968476817285156) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3318163) (lf 1044926379995136038) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 16912449552) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 117659958689846) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 1098979471933562936) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 13086916624) (lf 1098987168514932806) (lf 101715094462613)) (node (lf 12550824107) (lf 1134990677303263256) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450662432) (lf 136354072559706) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2072701) (lf 134148203970623) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 131948911951912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 7453223277486374420500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 7231952429390097743908) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 1135043458626453624) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 11677630510) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 1062940778773078054) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 3309929) (lf 9002893911361545863218) (lf 1220629)) (node (lf 101717107957911) (lf 8855139800492854706200) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 981886979388637242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 1098986069003329604) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7969714099905612644488) (lf 963877532842246168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351525532) (lf 85767544537116) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990885) (lf 8855446073854818779212) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 6125057697579801018376) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 138551552344116) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 13825065000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 747678908379611156) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 9002776801278559600660) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 7969795161945964691476) (lf 90119)) (node (lf 6509830161) (lf 918841538581725238) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 16107044904) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 828743699524943892) (lf 1925227) (lf 1925227))) (node (node (lf 83572078723204) (lf 3547567) (lf 8560118002699601379364) (lf 83572078723204)) (node (lf 8633913991695749628042) (lf 10200743952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 102260219002932) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 1004410480452206634) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801187861) (lf 3309933) (lf 1062947375842820146) (lf 46732801187861)) (node (lf 100617327796375) (lf 83568521183256) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 12885590080) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 113643749955258445950943320) (lf 972886377539240006) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 107212853116956) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 819740899725983772) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 981897974504915022) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 7453223270889304653832) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3440927) (lf 7969876226739257507860) (lf 1597579)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1135026961187029032) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722662957) (lf 1044957719029415956) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476885643) (lf 3260747) (lf 945846087875969060) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 5637505040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 16643981364) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 972875382422962226) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3424633) (lf 7969939296925250109496) (lf 3691175955)) (node (lf 31339772715033) (lf 83568521281560) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 8265123235300205346880) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 1044946171204460618) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 548904) (lf 51129237069845) (lf 51129237069845)) (node (lf 614467) (lf 963856087936303132) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1135039055815114836) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 8560054936911655288840) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1351813) (lf 3309867) (lf 9002983966861419020308) (lf 1351813)) (node (lf 100617059360903) (lf 963882483530252364) (lf 100617059360903) (lf 100617059360903)) (node (lf 131956429406412) (lf 981890277923356716) (lf 131956429406412) (lf 131956429406412)) (node (lf 1135039063399416012) (lf 1004413778584485924) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5301723143) (lf 3293529) (lf 7231952430489609371686) (lf 5301723143)) (node (lf 102816619585683) (lf 102260219002896) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 981902372551442484) (lf 53332287348761) (lf 53332287348761)) (node (lf 112434676557187076642734132) (lf 945857083193573432) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 31337759285257) (lf 3441023) (lf 8560235113882099269700) (lf 31337759285257)) (node (lf 136902151184537) (lf 117657945423896) (lf 136902151184537) (lf 136902151184537)) (node (lf 778327) (lf 15033172052) (lf 778327) (lf 778327)) (node (lf 8255135803) (lf 118753631895640) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 119859854393388) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 123151745122344) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 738665112055087112) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 8707836055084459556872) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 6789167521225479897124) (lf 13355786375)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 123151745450028) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855513644349823500462) (lf 882796792805621798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3490145) (lf 7231952432688632627242) (lf 5570453523)) (node (lf 64324987297813) (lf 136347495596048) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687640) (lf 1116992771199762486) (lf 123159866687640) (lf 123159866687640)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 878287699444989976) (lf 9002984000946279481426) (lf 88520954912905)) (node (lf 16845856923) (lf 9298140881439586730008) (lf 16845856923) (lf 16845856923)) (node (lf 876645) (lf 138554572243056) (lf 876645) (lf 876645)) (node (lf 14020102025499227619420) (lf 1099005860212703327) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269903) (lf 102265520603188) (lf 1269903) (lf 1269903)) (node (lf 43435877294091) (lf 963870381587218472) (lf 43435877294091) (lf 43435877294091)) (node (lf 66528037642343) (lf 972852292678778888) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 9002812830075578630164) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1008906383028650038) (lf 15100813469) (lf 15100813469)) (node (lf 13758980293) (lf 1008918473160097832) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 1004410478975811604) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3260741) (lf 7748515306650433257508) (lf 2885804043)) (node (lf 164933992292388) (lf 864776894657298448) (lf 164933992292388) (lf 164933992292388)) (node (lf 51132995510293) (lf 918839882200645684) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974505) (lf 972870984376451114) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 7453367412465659838520) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 83566373732376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 131954281152576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445145505848) (lf 1044943972181205062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959644171) (lf 107212853379100) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 10469670940) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 8265105228598277226574) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 8707601867903835865096) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9002893894868871446548) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1597524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197967) (lf 105557411659820) (lf 13893197967) (lf 13893197967)) (node (lf 68726792233005) (lf 1099000914557960212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758603397) (lf 3195219) (lf 8707836070477622345764) (lf 13758603397)) (node (lf 1966254) (lf 95661001654288) (lf 1966254) (lf 1966254)) (node (lf 118211661586583) (lf 1080976068271767604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315731) (lf 1044957721042681906) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282175639) (lf 3187075) (lf 8560262128882793775160) (lf 12282175639)) (node (lf 35737953542169) (lf 1134990677303001112) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 119860458373196) (lf 68725987057693) (lf 68725987057693)) (node (lf 136904835801273) (lf 1098989367538212938) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164982626875818004) (lf 119859854393384) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 1134992876326518812) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 8855446081551400173658) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 7969822176946659196936) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9003056024455457079316) (lf 13221798021)) (node (lf 1035923583015338118) (lf 981897981551394894) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 14362001452) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 1004421475165995044) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3440987) (lf 8707691956389057855526) (lf 11745222791)) (node (lf 1089973376620322978) (lf 13690830864) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426865689) (lf 1135030259721961524) (lf 66526426865689) (lf 66526426865689)) (node (lf 1135043461982863588) (lf 1004421476508172344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84626873552489231146975240) (lf 107212852920336) (lf 9002983993249698086980) (lf 84626873552489231146975240)) (node (lf 136351858475160) (lf 138548666662936) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827031) (lf 119861129461846) (lf 1827031) (lf 1827031)) (node (lf 16980598971) (lf 1062968266563772504) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 878301994572759086) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 11677319208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 801715506838388744) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 8707908112678497615880) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 7231925407792333471780) (lf 13355901063)) (node (lf 1400875) (lf 1080983770423492698) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 1008923970718318636) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 1004413778718703654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3195235) (lf 828755796099006506) (lf 14161191059)) (node (lf 1499191) (lf 1117010363385823248) (lf 1499191) (lf 1499191)) (node (lf 136354476007576) (lf 864793388674187322) (lf 136354476007576) (lf 136354476007576)) (node (lf 16577781975) (lf 1004421477313478724) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280490633) (lf 107212584681496) (lf 9003074076237361938520) (lf 119307280490633)) (node (lf 12953542813) (lf 10469310492) (lf 12953542813) (lf 12953542813)) (node (lf 843843) (lf 1008918473160163404) (lf 843843) (lf 843843)) (node (lf 139105067245805) (lf 6124985639985762959368) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564823) (lf 13086916660) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 12885426216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282160193960349040680) (lf 1044909887320743944) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293449) (lf 7231871355800711905300) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 7748461254658811691028) (lf 1335429)) (node (lf 1008911880453062808) (lf 13087752250) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15906480331) (lf 117653516222504) (lf 15906480331) (lf 15906480331)) (node (lf 16040943819) (lf 1004413777510744084) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3211591) (lf 8707745998485074772004) (lf 5033517067)) (node (lf 11745452199) (lf 2953117712) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254343) (lf 1135012667535654964) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679219) (lf 1062942977796333610) (lf 7852679219) (lf 7852679219))) (node (node (lf 702645114753925252) (lf 3539313) (lf 8560172056890246201400) (lf 702645114753925252)) (node (lf 1515577) (lf 83568521216024) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 8043699256020504772672) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554745) (lf 1098987168514957382) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253865320504) (lf 131951865233436) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8929278100447367282850) (lf 1008923970718318676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 6789149491433807593480) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 9002920916466635718676) (lf 2483200005)) (node (lf 125355399856260) (lf 15033172035) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 100061195714604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1004400584444756004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13691486346) (lf 3342675) (lf 1098968476817260580) (lf 13691486346)) (node (lf 1466419) (lf 5637570576) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1008919572671742004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867093) (lf 1098976173398679602) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 3416479) (lf 1062950674377703480) (lf 12282159239)) (node (lf 66524279119897) (lf 8264961083723387158552) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 138552156323916) (lf 68725718491165) (lf 68725718491165)) (node (lf 9187586568371679461560) (lf 115455097012306) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361557) (lf 136352529055784) (lf 10537361557) (lf 10537361557)) (node (lf 11953868503918561476612) (lf 9298167905236374257692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443613413) (lf 122606552866852) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 9002839845076273135624) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 22542605918217) (lf 117660831105108) (lf 22542605918217) (lf 22542605918217)) (node (lf 63227757748243) (lf 16643981356) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194343) (lf 1044957720103157796) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 3244381) (lf 9002956955159259398182) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 15033171984) (lf 31339638579221) (lf 31339638579221)) (node (lf 103972048137830297584173080) (lf 864791189650931766) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 138555110105316) (lf 1044957721445335096) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 84628054252200188107210760) (lf 102265520603152) (lf 9003056050843736145988) (lf 84628054252200188107210760)) (node (lf 11585104751532957909034) (lf 1008889885857841176) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517664) (lf 138552827412566) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846250171) (lf 127558314950748) (lf 16846250171) (lf 16846250171))) (node (node (lf 778255) (lf 107214061338670) (lf 778255) (lf 778255)) (node (lf 127008023044231) (lf 5637570600) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 882780300131205128) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 6789140490831622602772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 8560090981101837107236) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 1135030262339436640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 1117015860944044076) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 91265841201190) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161240211) (lf 3342691) (lf 8560118010396182773810) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 7084252369413516525592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 138550948364346) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 119309428072601) (lf 13087473688) (lf 119309428072601) (lf 119309428072601)) (node (lf 12886425756) (lf 10469408796) (lf 12886425756) (lf 12886425756)) (node (lf 106994141370981130044981282) (lf 8265105227498765598796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050861) (lf 7748299118475156291592) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214830105) (lf 123156241842228) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 1008911876090232872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 1098953083654496264) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408145) (lf 6789167512429386874900) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 8707691946493453205524) (lf 1335431)) (node (lf 417827) (lf 12885426211) (lf 417827) (lf 417827)) (node (lf 15906480325) (lf 138546787287080) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 1004421474092253204) (lf 15772246187) (lf 15772246187))) (node (node (lf 1400971) (lf 3342663) (lf 909817290856939556) (lf 1400971)) (node (lf 16040452263) (lf 5637472272) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 14362001460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7718199347) (lf 891810589130145842) (lf 7718199347) (lf 7718199347))) (node (node (lf 85772108734596) (lf 3309941) (lf 8707755016679445807160) (lf 85772108734596)) (node (lf 66524279136309) (lf 95667712540696) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 1008911876090396736) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283625) (lf 972888576562495562) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 13086654504) (lf 14698111115) (lf 14698111115)) (node (lf 1581217) (lf 8043699236229295472668) (lf 1581217) (lf 1581217)) (node (lf 7047258181) (lf 1117012562409111636) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 8707809040083765051412) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 16644333688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16175079629) (lf 1008908577555300396) (lf 16175079629) (lf 16175079629)) (node (lf 139104127590605) (lf 1004410480049553444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973579) (lf 3490135) (lf 6789167522324991524902) (lf 1140973579)) (node (lf 63225878454323) (lf 138546787024912) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287348821) (lf 119852807913524) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582389332) (lf 891813887665029176) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1253401) (lf 3539325) (lf 9003074058645175894072) (lf 1253401)) (node (lf 66524279021593) (lf 9150449835259330035736) (lf 66524279021593) (lf 66524279021593)) (node (lf 105181121531399715324264476) (lf 136353267253326) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389615731) (lf 1062964968028889170) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805813397) (lf 102265520603180) (lf 10805813397) (lf 10805813397)) (node (lf 125358017388738) (lf 360488) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547813) (lf 14966030399) (lf 16443547813) (lf 16443547813)) (node (lf 8657969217) (lf 945830694713180168) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 79187223900077411688054791) (lf 3375413) (lf 747687704271306788) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 136352529055828) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 1135019264605519916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 1099000915631702052) (lf 16040943791) (lf 16040943791))) (node (node (lf 149535729000456) (lf 3375457) (lf 8707908129171172032550) (lf 149535729000456)) (node (lf 64324987412501) (lf 1135019264605519888) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509721) (lf 131953610063926) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 1099000916973879352) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 117660831105040) (lf 9002956974950468698186) (lf 119307280507029)) (node (lf 12550824091) (lf 8043744270026546003992) (lf 12550824091) (lf 12550824091)) (node (lf 17248821465) (lf 131956428636256) (lf 17248821465) (lf 17248821465)) (node (lf 70926889492573) (lf 134148203995228) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 138546787024936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 909801897895477256) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 7748371182666264117268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098951421956) (lf 3440961) (lf 7305739405685070168100) (lf 9740061028098951421956)) (node (lf 837765199679471754) (lf 702645106632753168) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158293) (lf 136351119769646) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 1062972118746890278) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801122323) (lf 3342697) (lf 9002902918560800620594) (lf 46732801122323)) (node (lf 135802102669491) (lf 83565836828696) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1008908577555513402) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077785) (lf 1099000917779185732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7969822190145161576596) (lf 1008913529116033048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16912957596) (lf 981870486713958428) (lf 16912957596) (lf 16912957596)) (node (lf 1876163) (lf 9150593979034708475980) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 6272631650169745866760) (lf 1056887) (lf 1056887))) (node (node (lf 2214797329) (lf 837769597188259894) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 688168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 1004393986301149204) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522833) (lf 6789203541226405904404) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p32095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22543ec8420912b0864417888911f208bc1dd86bb0be110862ba8faf223a01642f291f9058e170c8f3912722420e9c44a91ad08421a2c22252038aea3ebc88985e523f20b1c2e1908304ca08648f3912722420e9c8998599080a18fc90183b9223a222c44885cb0fb61f8c47d88370be208bc35c86bb1a99480e2bf857923ff01c41ef51fd8436173412f8057048247ee90585eea3f31604119c04704651cee3a787ac8e6f1cec3c98736a3cf00d401991f92225449e050857f0af6449c1d183a522264474207842b07fd47963e2877aa24f02842ba8faf058e44cc2cc857f0af6449c88985c12106099420783ff0092479410c822f05ce02e40e19018a3cb20bc3ec889523f546c69068832a24f104c89351a78e9a1dea893c2c7226602842ba8faf114222243ec88950afe15ec8fe48a18b3247941dd47df84ca45fa2bac7df0aea469c8894575858e44cc8d88695224e15d42b987df011a008c2cc857f0afa44b424691e7076a22243ec88a1014247fc8905201a37622228ffc3f509e211a28f3c407240146c68f391b1226216e488987df014244848fac4072259479e8d891310b72444c1d185bb210608643ef808d0046006c16391330b3215fc2bc8ecf23ce22243ec88a111da028404f912121da18342bb83f507e6173427884212192172c88e83e10b0215fc2be857904a211a48ed51b18fbe0b1c89985992362420c2e091132406479c44487d9240218243ef91b121061704889920307460234011801b0b32228447683f3084247fc88e85cb23ea15da8ffc57f0af20f728fac21d043e47d487651b18c461f7c16385e50452469c2e14807874e18242bb47df858e44cc8ff85810afe485c841921d100e444c021802d244a481480c80370b7244c410c8599244646c48768289046220d43ef891d2441489634a8697224e03e487a5223a42e420c9029019006e0b1c89991ff243a08642cc822f106a1f7c48e8807222616e48989221a25a487e3b084910d89481640391130086481290ac5810af60a2490a521d8b0215fc17382dd203243d401f80ed0059201e403921b880a486601e80b4900f00f490b9083007647fc16391330b3216042bf802d2432223c3ef880700760384902901901620b9c24981a5021d48661d191e1077a406423d80ef224d485e2c080410465485614290eca42702c40db81bd03e948460318061002248241b181f4a3eb47d487a520f911a48364908902a4170a4433482aea3ff018c03080111d963b3c8ff5209838202c28ffc0b1038206ec0fa422d84360b1c89985990b0215ec2e085b9210644c412c822d045e0a248f7c2dd23de43b28fcc5c12105211616890f4858f16dc89891ff108a16fc84185bd222600ec10c85990b0215e47658ecf241208c48bf825904ca43247d7806504a2093c14e91f920320b6c87a8307007a16042bf802d01020b1c0bf820b04220dda8fcc5810afe00fc8fc5209908a16fc84185bd222600ec10c85b7226216642c0857b051243b41418285052e0d7486490f504b208bc16d9019240f0114902c1c3016147be142835d21e946c62c0857904b247ba422c5bf210616f4889803b074616dc898859924060ee42df90830b6e44c48f6808d003616f4889803b043216642c08579111222443ec87e3108a20dc8bf82592192093c14b8291236243b2901c4092403028489051ff906e1f8c44885bf210616f4889803b074616641dc840d225947f61ff91fb884210ac88e85cb00b20f3a8fcc02d01d2059c04151f78de604ec18851f58b0215f41ae82d2a3d302748f451f3914224bc44451f18ec244b28f7d0c9052e093a8f6c289013e43b28d3c0270026469a8f5c01b002602128f4c01b0026026c8f18082a3cf0e8c1da91e5891a44b28f1c16702b607d28f0c5a90072124c1de51df8d621d6416951dd88fe039408751db8de604ec25b51d983fa07642ac88231286237a8ebc83523ab242440351d38e261c7c3d651d1902a23a4495411f8e9a142a08cc11f002a04628e7c09f0161022e11082251efd02260458011011147362fd91cb8e321cac3d651c5875e47128e4c5d7060201b412851c78c12102c31a51c58c3e02ac1ff51c3813e470614b828281d7008c05840e981d603a40fa51b9a37220ea8dac3ab236935e62a88665086d20fe1138d788fcf1f9c41f489d91ba22728dfc92f114146f61d583c4a3771f6444a51b9925e23e28d0c3ab234141a6305860920d146de4978844a36b10642dc83c487830eac1e051b3873a0d4a8d8c60b04e946be09881f491671f7c45951ad8b960f3a8d5c7db11f521663ef8858912f1f6c44b51a9914a248445851a788360f02480c8a1125e24028d2c5b3232d468e1d5841b234316f41e2519f8d1e17fa8cec2210465466e076811ca33305c408a519787560f0a8cac92f1075464e1108236a32303bc08e518f81be463647287fb92261fea325c135027200b2323c64b0af6191a8c5c137026600b28c4c12d025600b28c3c74d0332142a8c2c0c101b935fe038825095cf21bc4a1893287370e0c1cd428781460a6414346d781da0b42368c6d70afa1b42151c223054609fa570cae715ca13145704d7981da1aa41684b5196a235fc2638d78a307082c0978182a30306540cc8400a2ff0864116517d80d201b40fa517b808a04728bcc46f090240ea8bbc2090731) (ReplayFast.packedGroup 6 0x46021f0c3ad07c1434e1a290d2a4e716ec89052638762498a929c22524a516562ca9272846b16fc11a51db8a9e476a41dc227107547de1c791f6a56f01248d251c9844647228d0c04d23414ad62d886cea567054c958c8e3102324a440840d783f2035c957c1cf0355093e2f0824e904b20940ec52ad8a4e49da955c03907754aa62d885fd254f1614367484192522102952c86b117f23a445f48679252219a951c06903e9435636183bb1122247a7f8cff121a94a8614c80a305054a7e03480cb23f14a762ef85d70e650a963d682a503e90f8603885e107c1032e06780cb00590eee1d183baa53700642bf9192a287161c01091f8a1a70e3c374812f062140e62a187c10ab1409e81384710916121c8125027a07211fc23d9026a07340e4249914288cf0ec42334ff1a5363fc424990d2a53711fc23d8feea53311fc8a25297892611fc8a348bb8f72151c948844f119623344a1893711be22ec91781c7093d4a562d78600a5271ee42658529250607f447581af1043221c4105277841249da948c1910e8e113c27d41ada3de06b2853d0a7211e3f6423c90928abb150c2ae528f8996130461043c380860f0a946c54f0a961392945c5d70c014a2632b86550b2d4a1e1c7812f06194a1647189279252249a941c54303fa14a42ac52818bae17f293fc03f01010ab614f8681055948e62e09238a4fb40bc8a78473229549ee826915308fa45aa91dc7930f361dea86bc3a30072043491d83ba88cf1acc23350d59fe6435c23e90d4a4f338bc7a2847d1dfd119e07c8466a4ef150c3e0855923820e6a93ac045239d49ce2c3802104a149c60ed81e502f5212643c8848878b078c0f8817a809f013c1e2526f81de11a2936c01900420202935d26124c949a600e8080a4cf153c2a584e8a4cb019412852638a9a153c23152618bbe176c3d642c1843e0b0292fc20b02f549761d880ef08cd429e8538fdf08ea3f8a853c48f08fa429a44ac7c51129496e1d88466a4b3172c02c85f100fa23f43f7c8dd0fdd495e01f816f010d49561d685d507b9494e30f80ab050949463d786b90ecd08de11085bf046d493e2cf85f08cbf198c32f859689b3125426c43b787460eda926c4c9098e3582925c59f077549263cd87910e71491e09884b6a48b0e3435286a906d909de10e809704ed490e2d283bc91232374448524183b607940c1480991ba2022346c68d0d021eb291fc72902e20464368837506a548f62db87790d9d48ee449880b90f2202a91cc04f23253efe7df849108f23f027dfcfbf08fe3f3291bc5830b0a1d6a6bfc5e11afd48d608381aea46716bc2eb80baa4631e843ce879b04920c540f682a6a45f132c2ac522d926a24dc486522b8ca218ac33952298f6a0e62913c5430f7a156a912c0bb0f861eb2911c3ad0aa2153c1f052218292122c086521d812e09d242bc92f10ad360690e862b0c5a360290ecc5d0c5231e211ac221009608d290bd21704c2096c82c5217a18e095c83e4185830a16ac2d39158830b425c2d19098830306040ee8184a42b03e423542f7870e0bda163c2c7111545de1c19176a42300d41dc424f844601c414f824ea41702841fe5205833206541fe484f9286213a901c8e1103324dc40c51ff842247f60988182a23b1b7488e40bb8e961d242cb40b7816e004c05d51f98446093a8fac0a107fd35fe1118d7ea3e316c439385fca3df073c06d51ed814210028f3c5af0c2619128e3c543041245dc2ad91c19106239e47488e6a24f16d4890c047232544761c3823b0ca20a540e982f8920704bc1088341030523ee3a3819106b122861c68757112b19543d648458a9a0e343ac87ac90771acc07c82d0900f0b7c24980e3021d1fb62d0822e8fc7173c02e83d08fb701ec3ecc831058f24c43f6422d8b3208b489785b50b66420c889821900761f6c16387d904610b1e116912f0b6a420c2d791310fb60b1c2c0857f0af63b2c767828923da447490a90ed21920a0c1b1825705323ebc01e9209242207d48c480808fb720dc3f188910fb51f7601e80b28fb708b489785b322260e8c2da9083007616c445091328fb308b489785b50b62420c89982e705ba406487a857581da108602281c302390b1e116912f0b66444c2da9083007608642d891330b5e44c42cc85810af645fc117828923da47ba116c5990b0215f416391330aea3ebc8f3912722420e9c8fc90830432099421090c90b9a015c1169113112a1f6441d824305de1f6c11782e705ba406436b90f48fb720c43ed88fb23f908b62dc91310fba16e489885751f5e108486480570b9a47e484182650432479c2c0857b051247b4876822d050620bc14887d9107609023eec5751f5e108486480570b9a47e4841826504320b1c8f39127224244cc2cc85810afa45fc41787d9107623b4121880705de1a5c9128844884315d47d791f9210609948f38599084216e4898911d22fe20cc3ee8903224e4484163913323e2471c896511d8b0215ec14491ed238243b2210c5751f5e47e484182650432479c16391330bca16642c0857d0b86108488e822f05ce0b7480c90f501da0b4409d8045038604540c18211070218fc05d511d8aea3ebc88991e7224e44841d38599106e1f8c44891f5077110862bf8579240647fc2ba8faf222647e4841826523ce449c89083a7058e44cc2cc911d0b96)) (q (ReplayFast.packedGroup 6 0x4c02935c20924d54d1696d8672a56315749588156a68701241e0534190221fe299fc1cf264d4cf6117933b9072224a99cd18d0ab94cde0f6817aa66b084c2b15333a3160c4a3ffc7ff01b54cc629792eca65f1d6428752ed83fa4afc97688e5039e4cb63fd80daa65704bc18852e78c9e4b9a994c04501654c9e1cd92f301b54c9648b8672904b2064412493f904224fa991c1910e8e0d6a990c19109f94c7e0ef81ed02f94c760978312a637175c98cc06523f14c5e40f886aa62b0fe428453138f6614ac3179311a522156a987c5d723f14c360bc8088a61704940ab53098f6a0e6a983c1990a194c162f083dea6071d0c27e530187f21432976c1fd25d94bee3d892fb257d4b5e3a289410ca209c4485884f10de4b5c14952ff87f24bf60d087590a1919de08181ae8ce319dc3c08670a5f307ec97c52fb91c22394484891125ed4be63df839aa5ef1da43c38672a5eb09c414952f38ffa220a978c7c107354bbe0209192a5db4afc975d203036149ae3e0926aa5d30604097834aa5cf030c21352e58ff60372971c5b10c014b864888674a5bf06240d852dd8362480c2ad4917910a245a96dd2cd0ab94b6640a8882a5af073c1ad52d5a45e0212969c18b0e86113c27d52d18c9e19d2967c55b259b239c48a52cb91561fd2964c65305294b1e2eb92649087210c48b52c58ffe19d240ec0df0ff62072961c8b3111d4b069168768a53f07b40c152918ed24a0648488e0a4fb463406e526b8736492e44188e70ab5490e47788dea46701dc06f518f840e463c2ad522f80c2018c0fa522b8fc2209a426c84d127d17f62d785fca3df47bc0d85229a31e4afa910c1d911e5487e06d86730fff1ffc48b521d80360202909c8f70aed48462d79280a413030c06e51d9808246728e3c0f90d660b4a8e1c011003a0472152c391054906b60fc81aca35b011490951858a86476245dc6db11754476111926a92970ca488e494984464a7a4a3d02724f92516018922092871ee491749418f6248aa49bc5a3243d24d61c191c692631514948492f806a492a44ac74b112924a6111923292470e0c91449218746490a48ec3a324212466306921c92270e948d647ed84321fb2474c03d2411201e01c880691bb00f404248d1844a470a149c389052509ce10e827284f3087413c4275843a09d21fbc3a707ed221e10291848ab7150c2ad43cb874a0f2a1e8c3a507a10be61c382f88487086c121423f843608fa120c21b0481091610d8244852b0e2414a43f3874e0fca17ac38705e90d5e1c28356845f08641174231843208c2162c21f05890b0e10f82c287330e0c1cc439787060e5a1cac38307290ee61d183b8876b0e8c1da43bd87460ef222ec3a908b90f361d283cc879f0e941e743d3874a0f4a22cc3a908b111861d4846088b70ea422d44fd8a8a13f2213c549084d1fce44387f2910b221c4424877910e21da436c88710d921564438854909b221c4264843910e210a3ffc8870ffd076647481d8903f23a440f487991d223423fec8e90ff920564748814801f21e4007483990f220e23f8c8790fe1217643c885c8fc323743f048db91ba236a463c8dd118d22d646e88b48133244c04c405f9226017a488c9131221214e489885290c324a443048bd925222f2484c9371269233649b88cc90e324dc438484b926e212a477c94311dd1f964a187e49197250c46548b9928622e2455c943115521be4a1886e90c7250c43146e192121b8247bc9091239236648488d8918b242446248d79242235a452c9211149230e49888c2905724bc41547d7925e1f5a456c92f11591e3e4a5878e91eb25143c748f392921e3a478c9470f1d23be4a0878e8dc3248c37046a192321a822bbc8f30aed23b64788576905b23bc2bb482b91da15da414c8f70aed209e47a857683b320ac0ec4823905207623f9c82d03b11fa641381d88fcb208c0ec40998fe6026202fc7e900bd003e3f2800e8fc31f8400747d78fae003a1acc38506b10d6e1c2835a89f7151427d449f8a8e127a24ec547093912862a384a08853152421443f1874e0fc21fac3a707e90fbe1d383ee88bf0ea422f45598a8615622aac5430aa9155e2a18556a2f312248bc52a1844a4a8281cc20920710f0e1d583c2823f153408f526584464992027c3ab009d491e2a79246a4df0ec49374233844208ca95fc207244d45de3e0917684ef183413b5205875e4812905c3af241548563599214a3db0ebc8f651e1874647828efc22723bd23ee1c288faa3eb0ebc8fa47e3874a1f8a95ec049232d4aee025919ca57301341e042a787220a9a21bc551086d09fe112827e850708941414281844a0a02283c54d0a0d0efe1d583be88070ebc20143fd875e0ff21fdc3af07f51b5e11386d6861f0e3c1874313871e0c4a18ac38f0629118e1d8846286db0e341b6425184460942126c2230499094e1118252850b089414242a381460a8a143c225050d0b3611382cc85a3089c168446b876211aa232c3b108c9092e111824a87bf0eb41ef44bb8a9e12ea25cc54f097112de2a784b6861b0e3c1864311871e0c42167c227059d0b4e11382d287bb0eb41ee43d9875a0f621edc3ad07b50ffe1d783fe88030ebc2004469876211a2259c54f096512d62a784b48ac7152c2b1450f8a9a143a285c54d0a1514262a685088a1b15342865181875e) (ReplayFast.packedGroup 6 0x3dc67b882dd05be3db27b8cf7105ce3e02a7cc45d00120f42a7bc39d06f153d61ae8284a9e71d3428354f18c260ffaa77c58323f14d969b2917ea9db04fc27454eb852e47e2a74c17702ca07d2a73c4ef0dce139aa72c35d05a5538e1b982d2879f172c02c83cea9c30bec12854df8b9a4f42a6ec5cb0be1536e17d82d0a9b318a46a454d7901604329f9c6f327e5535600d83fe846300ec11854d3a5860ef2a68c0230169533e2d58697045e0b0442b882ea99b16c435387250da5532e0fd9382a70306c49c08922a993039c34f845ea98f16dc36a54c58b6e105c3098648a9871ca4368492d910a24b242ec2c310ba20a2a60c7bb0e1624b44428398a97f1eec1cc54bd881a2482a5dc21b011e016c0074823808a208a8c8c57b2925208e0e191908133026441147e78fce224aa5cc60b0c6552de00d80b4a8f700f4a3d54b5802a008c05954b3a5861172a58c06724ad52be38086c2a4d30054934547d882e51f28d8d1b10c6552b62e585eea957019492b54a98022465aa53c6a724b552962d89196a917522c11754a3838602e2a50c7250bf5527e13380351126222c3f891ab00fa0cac927549d8022464aa3fc28128fe09fa320c5830c8147468e88152a9371bfc6a554998642339aa4bc61323e9523e01d948f045d525602c807ca84300dc0a382612841524e2c586cea8ab04fca2a54918022007408d548f906246aca26537da6fa08baa46c059028e01f2a45c837291322441dc4427806a20dc448891d0812172c02c882f106e20c48dd87ef2356244c03e807b0bde07fc061866b084d1fb601982dd0fd9521e9b285eea90b182c4155483802246f21f9c60d07e552062c183fea6c34d8443554658b3a0b7ca3247d98fb245faa32c69728c922d645a8836a8af00dc170814728ad51fe2c1801b04a551f630991eca8f7020ca3cc01b016551de2d8919ea8e300ec2d69470a8eb22441dd547388564712a38d37d046151be2e583caa8db128ca35c06707bd51a604b860d07e9519e3438646a8cb1bfc24586c28c0316c439286cd0b0a1802a31c5b3077d518602691a4a8bf0e341c89440a8bb004c8c9545b8d520b3aa2cc7790da14a969529406a8af04348eb87eca8ab1bdc1a654538b9601641e85451806e513e08691d7045d51362e5924ea897128c92e5449894617541ef54478d3e039c22e544581de046aa21c2310d8623dc41a5441813e09faa1fc57d002a464a8d0c419234150f62de83c2a8770e441c582aaa8734a9425054378b660f0a937c6a724dd50d60208236a8670e3c1c8943180ca092aa02c4c9280950be1c2874511dd50b63df9350a85700ec1da9429a67645fa9b4c6b126d1509e0fc81b0a84b04c40be5423839e03729acc5150e861ecc0fe93b526b1508603e87d9045d507e02b803500fa0b1c1db541d8406054c40888e30ab9506e0d087590a154ede3d993b6a8331f34a075417a5e60e62a0ac18928271d141ac54118de20c52a07c20f0ac550363e09408a817081c9bf5409840e1572a03c6df02520be2a02c1250db6127aa01c41d0c8d500643888f4a7ff16b41dd4d818c9e19ca6becd7d1b0231d29fec1fd0316145c975d2eb0ab14fee3c3866e9b670cac09186dd05f135f66c08db30c5e35f29fcc4c91aa14fde5a4924da49a35429f1d3e316994b462f592d0a7eb18ac3b653f3827612ea958c20325614fc63a19310a7df080c0ab53eda7da35542688b46a7db13142638b4ca7d71b6c3854b5189a22d429f4c0f701e607d29f3c043010d4f962668d4aa7c7132c5a253e18a5614b42928baea7bf1ee410184d125614f761c6819703e94ebe09493aea7b709c499153d990e221f29cfd39f07714bc610492f0a46b1aa4369490b8316147491a460591de242a301c6030af218128f7c1f90ffa207c8f753d781864f560fc932d26b14dd69ba80daa7a700f4058481d903a06aa9e2d3c503360b329e8c05704854f1641d93c5059d4f3e2be9120a79b034c22253cb8c3a0a129e4c10103ee06ba9e3c1fd26b11da63a18768a3bf0b4c8ef86b30a154f16358850aa7871e6c8ef8310a78304cc18653bf857223ea9d9c12927654ef609d84b8a77704c425c53b98a4e4bea9dbc559276b4a043b353b38a8e0e1436f82b905ee21b43c753118f664c429d8c3b1075e14229d7c6df05ed4eb600e8114a7571af4083904ca7531ec40fc93a78c56487a9a0d341029d24fe49f81b090a321c442853a582e2046297dc62b25f54e8e49f8766a7430114058539f8be24e768d5888aa73700fc917802c8783010c1e05399902221fc1cc53018e9a4c029cbc81903614e56097817ea72715ec2c586d2a72316fc890538fa33a4484009857b05054e3645e88e2a6bb193c0618427a6ba109a9c5c5b10da54e2646688e0a70f4bcc8bb538583fe01dc06e5383873606c49c0c81f11054dfe06180daa6fb4cec1dd537b8b6a18029bcc193032a00b29bbc6a724b94dd63fd8822a6e708e418953719156242e4858672a6df0304996d32d11c94db63da9350a6d722ac21353698d5a1eb29b3c65305254d968d58830a6c7220c9b0c8e70ab94d7e0608651243d4d7696580daa6b7030406d53598a5e4d5e3d9855aa6ab06243a2835aa35f153c8d75353921221f29a8c205264d4d3e089811100594d36138835aa69723c445e84a0a693137c8fe53478332))) (q (q (ReplayFast.packedGroup 6 0x50f42748df10e52051c76b492b834e545c79e8d6b12552d765f9832317c92d463de87b30c612ca634f845c9257241c09f854b0a9e139c6a18d47098e3d320d3c1a7080a24ac77b952b1e52101c7ab492b834e10142a6855124163ca41fd8f6508163d5a45fc41b2a51069e0d3892b1e990fee02491b4834f069c77b89070f2e1e9425e8731117e106c1fd48bf8f4a1e5c25e8731117e241c2a584c9098e368a1fdc13f0a96153c1fd492b920e04fc5b248cf8a9e15342329263003a161491148bf9ed2241c09f854b0a9e233c713848b117d233e7b48907027e152c2a795151e7a11c445fc4e71e99069e7b48b5d2a5e069a45ec6db0e1e24ac49288bf11de108c25041a7920e04fc2a5854f034e1bdc9338f4d09a24fe21fdcb511aed069e7b488bd0d2a069c2d483bd111e23dc35f8f5709e61d8479483fb1ec922f60d38f690b520ef444788f71112215c44989071b82153c2a0854d1e7a0ec490a8eaf2a7a1a5c40585a907460b7c40380e30d8a1b0c0fb818b2a0a0b0c160852309f6048c46788d310ce21dc3f98db329764d520d3cf690b520ef444788f71126202c44488570746241c6e0854f0a9a2ca479e83b1242a3abc10f86971eae545471382df100e038c36181f7034e0b0445e852f0d8922f62a5854f0a8215342a88da91b2204a4a0280c70fd322f43f44b299ed216a41de8889115a1a5422f80e51c4e0384483813f0a9a35b408c80af0235241ea9c8f29234218244838ef708123d5c9b38f3d09e611d4aaa8b291ed21a5422f800d000a0fd48f9892096532ca474a8e56aaab102430488b11166229444783f500062482594cb29046a389a74acb291c4e241c77b8f5726ce3cf423a95391e5213cc8d084090c1200ec4908889237e22b41fa94c9012e3abc74a86a901da5392594c9071dee3d5c9b38f3d08ea54e479484f3234210243048b29007203944908889112646fc456880b07ea532422f810b021a025c75786930d2a069474a8f6906ba4e441bb82cf1cae0d041708ed6a6cf3d5c8d095391e52241c77b84090a9e15341d892151d5e54547138039091e038c49088931016043416f82db26ce3da2aa9c57b05095546033922296bb124c23d8b5d1c4d241ea928f3d120e3da48d086232a723ca43cf87970a9a3d5c3bd84772a9f13ccaa6c7611b4154962a7854d08ca498c00a857d232d241ea9285bd1652241c7a683c31e22552e1e295478e524a32788c5bd0099241e2de8b29120e07c40f184bd092a3c448de817d009b01348cb51bd8a9e1544a8451a19eca153c2a691a11e7a0ec490a951508ca498ca8b8eaf1c4e0054070857d1ed20b7c7ab841d092246f477b85a921ad46867ab91a11ed23d94a9c8f290a9a13cc23b95470b723bdcaa4c407083a35b28d0cf571eca16dca9c8f2909e6551c23c84751c4e468477b55479eca54e4794854d083a4af46b684071ded55160b895438e664a32aa0c39d070154fe1ce837c84630ef499d8230aa7b5454713553b8b1611aaa6bd4d7112554e62a685510826482aa9ac54b0a9a2ebc6d085171b4954ce2a685510156187c2014d6b88ea3d5a5b5c0ed09331aa416943fb88220fea212c49b09321094211922096cf006c0584b658a96153c2734b5daa2a3cf2063c0c5018e1f5a595c9270e1d2ca65948f570a9a2cac7ab854b0a9a2d745b24b2b8a2a35aa594cf570a9615345948b6716562daa594c79f0f2e2ca472b953324e61deaa99cb2926cf4e4472b4b299eae549c7138b2905b63abca988f3d08f24d9a6cac54b0a9a3652a98c54f0a9a5432a93c1c302314d9e583822b162d4c9e076811a9b2f081c06193269b2b2d545ab851715f535ae2938b5496bb146c5ab4b2b8a222d72594cf570a9615345958b290a222c9a5b0c6a90da92d7e0649366920f241c2a5854f0a9a35ac7ab8b5f16c236a428c8d771b2a545479e84f308ea3ca42078ef69b2b389c1e28491091e3da4a1e8ef696c33d5c2a7854d0a4a14442948d751762106c77b95270386389a5afc54b0a9e15345af851116c135ae2a6854f1b2a152c6cb879f0f2e3d5c28995331ad654c4a9a8f2909e63cf493186a72a6f10743bd55359eae153c2a68d950a96365c28984131ad552260fe92cd0ab5241ea919529080a19a47ab841d0836104c7b28ef71e521694a9786092a6a54cc3189489120d54d62a5854f0a9a36a46cb84f3091e123479e8e2724de3da2a99c54f0a9a14542938d94aa63153c2a68d9b0a2236b2a97c03b0072395c95d8e26aa5b1354461888aaa5715342a8920aaa5315442a58442aa4f124c23e8f692a4b545c79e44418a96154422052e1a5c20e62a00c7bd257e4b369668674a77f1d1ca0093beaa470e7415a55218f7e0e5a970d2e11101547e10487c10e861454491951da6a61d9a926c6f70a96153c268924c810f0194043551b80ca00fc0b68082aa2b153c2a69514aa33038c86b813f24cd545e3539262aa2b03bc23255138a96153c86a95118dee13a2a87c72909d154361d89214aa170b9c11743fb8a9a154430983faaa13019c1ed53838f8e503a99fc53703f21ec499f9382aa0f14545d455058d3a1d14161530580e24c124a1c5430a4e1adc4a192850e15540e3e587388e771f1439d55018b3e110c22484050cd20ed4a7fd39d0bdd53f69f4925aa9f70d541424f8180ba0902438c87106b1) (ReplayFast.packedGroup 6 0x15bc2b8854b0a9a1544a8b92671e0a1bdc23e80e507762d5c5a98b551112224c44580c710161fc48d5810b00fa17d40c5851700aa1ef48c24809818a172c2e685c52af22024abb8ea105c22d8a750c0c50b9617941198827280a0b542ba8ea09e53031417195889013179440485c52af203142e585cd1e523b5c39485bd0da61aa475082db16c53ca606282e716c748e4a0241458a96153ca8740c58b9617342e285e516c655ec78480c51e9a55e473586fd1bba0514404c82723423aba37ec1791e5105162e585cd028a3b5c2e2957b2af239ac5b18dbd0b92171c2b2856d0a9e15042a68031267a5014478882f106e20d442b88ad101223dcac586fd1e0a563423246fd81ca11fc22e810d08be1b0c36281250dfa1d0c9a5533d818a55f2478c265045d05162e580c51e9a03f42e6957b1b463c22062c5cb0b9a4cf4062849308fa560c76b40c5a67a00e42e585cd2af63c245b18dbd0b9215942b6856f0ae217142a785410aa223c476b87290776222444988ad1016563c1f09223237a01446ee95191cc654c478280e508be117486b810f0fae062c09284a1028a550c06287e8ab1f4cf401c856516c6172c2e6957b1e1223c476b87290776222442b856d0b8a39acac595191d421aa4168958d803a0942a8cd5191e11562e17782fb1d42038c16048f1a67a00e42e585cd2af63c245b185c90b8e15942b685c50a96153c86a83bb0dee1bf42f488930fe223c47359223237a01446ee94ed00f923c601c83bb111e23dc36290d5062e36f42a785410aa20f84ac588f110ce563475082f505f62f42ac6c0390776222442b80e3058236cc86b558b8a9a1d0c5ec4dbd8a9e15446de83e11b714cf62e585cd2af63c245b185650ada17941198827280a54548d0803b1e0a3b5c23d90d5077617a499e558984665012ac3ce6b2b0b0194a705583aa2e3c12ac0c037021955ee5b28c9ca3ab2234906863096cb172c2e691d516ca3b5a8eac5cb0b9a1794238848b23aa3c125b2c5cb0b9a545cac08f0496c7172c2e68b651e122d8c782957b2b0311b474a557b8b9a172cabb85e5046650141318b651e121c143d287970e7230725b1c5e516c64756a8a882696d33a841f08e6296c707c40f18b6501fa05fc2e585cd1e1255dc0a587a50bca1e5c39c87050a962da42a78b63097e2d6a5b2d1d52af603f41e28b649e0b153c2a88e7107c23c12abdd57b2aff1794ab451d5a3aa2d92aa1c55119654756abd95310b9646f47828e2726725604abf80e50aca179409f810d23aa223caa183bb1e99550e3cb87a5287a550aac0c5cb0b9a11f423f8f4d287a3b5aabfc233006e5012abed2391e9955eeabd8b6503e21e9418885cb0b9a17141e291bd24ca39aaabdc1f10f4a0c442e685cb2aee15942e28233280a098c5b2813f02de3774019822f106e1fbcabc8e6b00fa014412855798a9e15441ec4ddd8a9e15446ee83e11b9955de2a785511d820f8473247ed84ca1fb2abad5151ce155ce02295718386473a3f5d1950fd555be12c82651b9955b6022811aaad700ec9be55698aea209aab3c09f29e950162a785512809559634582aeaac3027c141555faa2a468476482d50aea3a928d0c7292341555e02281f10f4a03b441f950506254f9e23a846d1ddd3ca603293e6904f209c7158447883a111a6ffc2fb059d111e2a585510d16111a413d561046637ec10c95571bfe38bcaaf81a7267216841d38827112222fc707803b08120ee26ffd557034e08cc6fd85a104324ce479485790af616f470783a30076558c70b84090772222444991b7232a20ac41c95651c0223446ff8259045e027c142828305220d7470282bb047d55962d08219051224648bf87df052209646e293191bfd558e2a685510142100aaabc6090c16385ca998e009e53555c1198dfb034e3ca495e8e0e882b15342a8841524153ca67949561aa72385a794c2190b424ce41d4803b08120ee4444882b0d3e38148df854d1c4613cc1fa80971c02300c131825904ca382c6ff8f291b89557e2a7854d0d2a1a5c70d950d1c0948a61039228aabb05bc9335485843a166ca42555b85a20db29ccc32f2732054aaaccf2d09e63d02aabd5171c35552e291852f1b394e769ce924eaa8b1d8435f54bb8a9e15442e685cb297554f60118114aa5f03b408a552b8b9a015c12f82408fbf16843ef55118b4245faa82c16d023553e601f8084a9773c541f08e7ea907185414254058b9a172c721ce3307c2390a81cc2090f820e648e09038a7f305e42765367a4d6340a9aac54f0aa2520c1ed53398a9e15442e685cb1bfe0f8470951b59732145c6b05197802a465a8d0c17124cd15ae2b9856b29f13da62cf82650be13d9699c80dc9eaf152c2a795109e9b153c2a885cd0b963cf673483e11dc53ca603282fb052e092a78cc5cb0a961544a804f098a9e154473a83e11e113bde13294949daf153c2a88e8307c23c62757c7970f4a55145b24e958a9e15442e685cb1cf20f847864e578ef2190a713c54b0a9e05bc2734df18a96351a6e0c29704a5368e2de83c32a962d926bbc4f3299135ae9118f0c96a303b4169492b911a483444788d9120e14ec29c81f70ebe1092483c20316a210920d3c1a712563bdc2de8907009a389a483c1a712563bdc2de89071ad63d340a483c31be135ae4958ef7034e241c09f854b0a9e)) (q (ReplayFast.packedGroup 6 0x179425e848b1cd220d407e83a907da031c6e648358a9e15342a888272a2a10547388e6f092a34ec6a783e5083634b2245c05500a617942cf84d9091608cc4138e33043255d41d2849508de0eec44491bb115a15ac1e8882b00b21a5434f8dcd1d06555c731448b89b2167c02a854f07520eec44788f7091639c43f6c4951a85122e2a7854d091516e62a7854d01ca038c738950d1cc515c609f808289b300ec1198e32893b00041dd448b87624854a8b8e6328ca3a0a1f6c043075212f43cb87a50bca468c3988d4b1d061bfc73a43e185f60d3a13cc7970f4a179417382e105b609e477f8e831dbe3ae417d86fd0e620d3e1ce834a84f30b6c1708279287a39a475e8e9d05f61ca40bc834e84f30b6c17083a900aa15342a883e1287a39a475e8e9d00ca0beca7095310d520b44167824b0b063bac00a802306aa0d741488403010e3a1c773813f012e18341ce82790696211c37b88c709b10f86a1e8eee87530ea41f683e12a2e123c23e8f3887c3545c1f08eea883f152c2a7872927f10fb620f80370b4208641d48055074a014c2a7854d0aa2122c7348eff05ce11fc77583b1242a11949318e9d01c2008c00e85850d26162c2018ee707da376493282ef23f20b0442c8577052e1834743448b8926123c7b043ed8b4208641d2805911e220bc8dd87d710560fb41e7441f8752107c245849d1c7e124c72f449d81fa153c2a685710926127493c45718a9e1534775849d88ca50fc931448b883e11c6a8b93911c95107e1d4847d07c311e477943a9875215f493185bd083d0ea607e83a907c2368c20fc41f1ec211fc79c441f892211e47a243e18a9e15348cb846487530ea4a8b83e11ec2122c7a443e1892212147a943a98752121423c8f3487533ce42398f48818b00c4a4640b9aa2e03f424284791b463cd202ac0550466153c2a88e4280ab179424e882700aa545478240558bca12740628ddd0b42086402983a90ae23b5c34a80b91cd60f84415882f0fda55a402a43e18c0e558c5868f00817315c476b86950752127423885e5104e01142d08219018a3774029854f0a9a15441f08b5328fa39bc5ab882b0c0e1834730809f050a2d8c41b8891125e20d42dc841f0c920dcc05c4b63818a37743f6835d00a92d5e23880c51bba222449788350b72107c9aa4b538ae23b5c34a83a9018a377401985a10432014c73f8b55105620bc5a987de96ab181c30495631cdd15c61d4849d0bca209c2b88f11106915c624e84710bca209c0628ddd0066153c2a8892f088e224c41c87df16a60f8478a8289038615c25a9c5e5093a209c0228e7f051255c473048358a9e154479e45958386466a238c5e5104e153c2a895151e0a11c41f085951dc611d478645958bca209ca8a8f050aa2153c23883e11e223b5c23b8f0c88e3179441395151e0a165476b84711d5e3c222cac5e5104e54547828045234639a423a8e78893b153c2a8849d0b2a3c1423f847d08f23b5c78683e11cd216f4a5483da8b2b153c2a6951708ca498c76b801d0b0a12446b5449d96aa2d5c78480c51bba00cc13285a116c608bc417883510ae22b447b9457289e2d94abb813f0282165402a8b531e0a2da424e94cf2a2e3b5a5b4c54f182d1276952849c96a71a7c160845d280e1b7ca1c459585f616540a28ed716a63d5c3614b5581ca038c5aa8f050d6601525b2ce6b075a03146ee826500661684117883511ee152c2a79457289e55dc09f84ed0dee1ca476b8b530d852d8e5ab8f0905ce0b8476b95472aed2d6e13285a105c2515c004942096af03146ee814904ca03f40f181f1097a05f42a5854f16132c2c58484bf160d03168de80c496ab153c2a680e101ca11ac7824b538a9e153434a86971e0a485402a4b0d8c1a23447444809807a027c059456f90ae087c41582c30c0e53ea062ce6b00ff019446e40538bca17142e685cb00a63774aa8807f104e031402a856f2aee1fa60b69526818b17142e685cb00a63774aa8807f018a3a84abb40c5aaa2561a03fc5cd0b96014c6ee80c50b8a39ac3f4940525de50d42be8ed705ca0b7cabb807f00a91fa616d82e100aa5614abb405380a60994ac440c7829205f45a240538b9617342e280532af239aa029c5cd0b96031c02a805316ca03142b2854f0aa217941f08233280a0b6c16e8827088e3b5ca5d81c31d2a3c447a6840d28560a242b8d2751d1115be06282d52b11031e0298b65097a01cc2e585cd03e21e5c0f187a50bca031cabb81830e7205343828b5a818f014c25e80730b9617340f8879703c61e942f2957f01fa05240be80c71dae1cc437f8b0c818f1aa42e685cb0b8a55e403fce6b05f60b4400e94e080a703142e585cd0bca3c2406380531dae01fc1198827280a05c402282dd264e015203fc5cb0b9a014c76b80c7018a171417382df280a015403f8011233901fe91194e11cd501562a7855116d1014e2e585cd1e12031c8d093390e5220247a680351b7a17242b2856d0a96153c2a0951709d23c1409f847d01ca0eec4448893115a202c3f8845d08be042c0c5805304ca4e44a02405380fe01f40fc805500a61fa425040c78b96173406281f10a9e1e942a885e52aee3ca476b80c70466209ca0282d51d420f8418983c5907e398a063c5cb0b9a55dc03980fd078a051c2e585cd1e523b5c1338f0910123d3401a8dbd0aca) (q (ReplayFast.packedGroup 6 0x1546f48f19001609949c88e4e828b03f400581e303e205f41d48b44818f002c0f881e31dde051407e83a904f2031c6ec427984f2545c7754279828a0ea40058eef00aa153c24a94351c7e09e465e414580163bbc02a85e50466209c71f95151dd612542d08eef00aa043c2a5854f028a376413280331aa2350c26684cb24b105160438eef0f2e153c3d285e502da1ce475e870504c6308a005c00b08a605142238efa828b002c9c884531c7e168410c95171dd605140878055074a014c1f383a901ca00dc228917f105e115c74395391dce025c3eb805100b2376401e82790ae2513a22bc0372a2e3bac228917f105e0864a998ee70c1220ac349869f1d3a0d7416782fb1d7a11561708bb888a3039410c82891d0e027c14b88d104fe181c1aa835d1d3a1a7c16d885c87cf168410c95171dd636ec2f288272a72389c7738dd900660f9c3ef82892ae63a1a1f3c0590c120e94029854b0a8215344178837106646ec41587ef241a0f3c1e884510d36115c22a94950fc2367404a83e7120d114e22985bd0bca0134413445381fa368a0a2d3910016126c22980fd1b46126c71f8ebd04ca1ca40a28dd888a7179441391a108a5126e13182671c7e50f46e444278b6e185472b414582f246ca005c0550b3e545c0058145075200e41dd88931072109c9c88e4b04c6122e170822e884f015400581450072167c1d483bb112620e408795171d921ca421393911c9623c416d83e11d49109e764848b1bc905162cf854b0a9e17941198827088e54548d08f411c963b2401d955f04c608bca4784270dee379404cc16f09d1002e02a85e500164e440a28827088e468472d8edb04c6026416a85751d6105169c8800b0b3e043c2f283a900720eec449880b0936136472d826504c6051476d44d987524e4426c8e530a9a51f472384f32a9113660059391093600e42cf83a90776224c40584d90b2916e609f80868b2b098c132810f0bca05146ea44d980fe043a24dc0390b3e0ea41dd888b2356014c2f885ef0dee19a424d80530b3e00e41d483bb111646ac2f886f7112620e40878e5b045e0b8416d8edb07c23ac224dc5b7247a1de42c586428133167c2a5854f0bca209c2238e5b007608bca4788370dee1fbc274813f02de52546fa4087807a021a03cc7b927f9002e2f2800b2342209c01c859f07520eec449880b0e52043c2a5854f27220514a76805500a600e42cf83a9077622248dd805907a2126c1e788930fe2202c45680e5021e0e942a09495021601e413281f9018636dc1f08e37043e1a7ca6487d7105652141f5818b0131051624593912342209c07287291b92051409f958105b60f846e8448b807a05e4043400b821e002c229826304ce4e4403f8dc888a7043c9c88e3b04ca01fc6ea43ed80ca0212005d39100a6152c2a8800b2a010f1614b827e801701542f283a908ea209c02283c50016394c76982d50b2a3ab21e2c03b1ca5002e23a859f074a014c2a683c507da46ec229882b00160f4422789f288a7153c2a6845108a6331a1f6c82f045e394a1e2c59f0c0e1824ab18e47291e08bc37b84272aba3782087c055074a014c0f887a50bca0fb473a810f0466209c71995150432168473883c5091616e48d08e650626098c41f8e630d3e22fc73484d9088e08bc73f882f16aa20aa2dcce8308ee39e2245c3ed1cea17940878827046638cc1e295151ce216842dc8e8309161a5409f85bb1cd21364a8945bb9d065454738879f0f2e153420a83fb1cde39e473f877b2a9d16e61f68e750bca043c41382331c660f142d091a11cca098c45f8e6909b24df2245c3ed1cea17940878827046638cc1e287970f4a3a0c24587331cca098c3808c1c891705c459343c5808a0f1474182dd05c6398c73280ed038646621e2c1f10f4a4684732831305aa0f12087c3ed1cea01541d485b9117e39a42cf84d90776224c3f885bb1d06043c349875f21ae122c37b86d30b7e38cc1708e65083e3734ab79494891716e445f8e690b3e0ea402a875f21ae043c2dd8e8309b20eec44591ab091639c41f68e750a9e1534a2688351b3211546cf483583e21e943948e6506260c6c66d475f8b763a0c1d48055117e39a426c859f0776222c8d583ed1cea07c43d2813f0ebe499c37b8729289a399418981a9864e3212087c3a9117e39a426c859f0776224c4058889115a122c73885b908be20d40d4810e906b0ea445f8e6909b2167c1dd8889115a16e42458e7108be224c405875f0352042a3afc5bb1d060ea402a88bf1cd213642cf83bb111646ac1f68e75027e499c37b8729289a0ccc73241a99cf20ea42a58517035214846b745bb875222fc73484d90b3e0eec44788f7091639c42dc83ed1cea1a542dd90d70d8604fc7ab45bb891639c445f8e690b3e1a541d484d90776222445685b908be0b9c71985bb1cde13cc73c45bb8752015445f8e6909b2167c1dd8889074a014c2a685512a66398410e9485105639fc30385bb28ba100a212c35d06fd06a61d48055117e39a426c859f0776223490688931016222445691bf091639c42dc8db90a821014a9c8e6f09e6116c22f85730d360fd41f78095083a39fc495810b03521094336875f0c61122e1d483ed1cea5494734859f09b25494734854f0a9a0ec490a8e630a961394a8b92630dee3a0c34982df21a90fb602a81f103c6) (ReplayFast.packedGroup 6 0x1ee42ae53398046007406a5309a566155a926c13b0629330e2948556893f04a424f4bad99862eb45c14cc38202040c6614bad820a2eb2901c387277d41de1a187329ee3080c0ff8aa2908f211c9269077217506c690181b09ea33dc47a852df8eca1e14385507785be0b9c83b52d986e20b4a3f1c7e31f014b4e3d985270ab14a966b284cf1a914a8e09a8468a4f3048c5ab526783fa4b7a932c50d0a0e066c92d524b8a5a492c8bb4db38f7236ca3afd2d90ebd36ce1018db2a4c71ef42ae4d278a32349a926c8471fc941c63a393b290bb21748385213a4261b1217cc86705f136ce6d984d126c148f601d83bca46713342688c68a44703d40fa52218b9e0f4a90ec409124110b6209842ca42b00cc3ef80590fb546e609d8312a347137439c5199807608ba8cbc03b232d3e062e78f809e7b03d479e5197a85236e2784c72f1e11461e0c5893f0ed1461639786029ee308a47b88f7b05b63eaa7a6cf4d0a1906d608381b3836607140da4159806e45fa0aac159038e05520d7c1cd035d44760368250a1af180c86ac347011141c684d8fdb05be41c261fc09d187d428e22b836f239d427e582810116dd35c66b8862b1ae5424e315862d1a6d42360d0836c9d5f3abc8519097080e42d282ac07123f13b9e0368ee6a00718ac3168c129eaf503c05b4f538b9a54ac8dc85ee9ea33dc47c84f4d834206641bf4f4180de12ac1ef4f3d86be0b4a794cde127c5206e430881a80f3134403c4f21a056241c8274f198f5e1ae43854f158dba048c9104f098e52170a782c7b9040613442ae4b6780222d9a780c32f17793bee19b8bb89def3f4416f9054987f06ec058489d8812247241ec2b9187d1f8e41e889d0fc53b9e18082509daf082476b4ee38026487276fc0311f093b6e07481149daf1f04762d36322ed3ac635c913e9d5f3abc849840b21193abe204840d213d3a8601a8ea09d4b019c92a4ea180f63a56163891c9d234a142ae4e89924e243a337c9110cdd3a1e04f80b48fd700d402b952b0fd601ea608cbc9182218bc615442d885a47d2741c06707b939fea7f83b89ceb038c0a24e7180360a0a737c59f273d39aea8b94fc9cd307e49194e658b3a52ba1f0c51107c1398e2d1954492871ebc4a14e618a2a4fc272bc2e12841390e3d893f49c7714d49d548bb898a22ea71bd433223938ce2438d6a961b1744586483381ea20ca118c5ad046123c62d088f0891700dc2454e278b6e395a6fac59f25551cee1c6873a9bc313449f24ddd8a3a4b4a6dcc5ad1b711f7e01987de9ba3097ca6f4dcd83f64c226dec213269124be1d1892e9233087448c4dbb8a9a461a6dcc03b077136de1bc8381032e0db26cfc59f1239366624483ba9ad716a41dd4cc781d20472642c03f02de046a611c6f327792da62d8872525152d962e885d30f592d8e2eb94ea9287132c4a14b578dba0bda5aac1990a152d4e17082e51f212ca62c3857f0bf52c9e03783da961b183c2d7859693e717641ee497d8f561e8c2a78139097225ee03581f4926b358c495cd4d099a2d3a483c48d0926412242ec85d05ba0b6c818485da0060b9c87f4847908e442c173900a908f0b7416d904e906b4984128812d254520ce0f581e90fc34da4169475f8402054a34dc223075a178405d45c192f625f42cb45bb83f608141008a7e84f3131413c4595889e147481d42eb85720baa2b8c65d0b2d15ae3e0893489b318ac3d886728853030c3278428893708543ea8562846300ec1184457813e0a12229c7950f3a1dea1f3c7c30e610f8625f89312712155a0d8c1fd036109e63dc93ea809f170402741458d2e0b02063c2e705be38da005c00b00ab01248d1400b801601541d280530a9a15442f280c70b3e05141198827088e54541f082791c9e3d4479a8ea9043200ec34f83e7105622241dc84050812482c79043e78c0e1824ab18f2084f30f842f28145104e545400580c70bca08cc413845300aa043c1d282792a360f9c71b8e4b08ae125434f80e708de52ca1f3c59f0076126c4448893115a1fc41f38ef71bca374424a944689370f9c1dd44538b3e015408783a50a96153c92682792a36114c47e889108ae00ec1dd84cd0986354222bcdc91c9611bc49744538b3e014c2f686690a96154422443e788de120479c43e18bca051441395150016015411980c7021e20fc17d82798f4a17943cb873904f2393c79a8ecf04c6014c2a585511e924f9ca8042798a9e153413c87051d921254a9c8d4f1d8a13cc76942798a96153c6aa8d61097e352a0a2c3e704f205141d480c70b3e002c1f08ea901c6435c16d94351c9d0f8613c810f028a019406383a9001601542cf80390776222c8d58889236e15342a895310d5250d479a8e4f01ca086486b82e11d9e0f8417d94e10dee092c16882cf0b065134148802306ba100c1158e9112323c821f3c279021e051403280c70752002c02a859f00720eec446920d111646ac44788c51126202c44488ad237603f435a805303e2152c0f18551011211242219501010a05fc334868b080a005402085ed07ce1bdc1f0845321ae126c22b810a89370b6c72584951651115e7528e371d62125422d856b045613549ac863488a703940718ea488a30d040bf43e78a9e1534353846a84f305142dc810e828b031c1d4854b0a9e051413c8d43098e351a13cc3a90016))))) (q (q (q (ReplayFast.packedGroup 6 0x327c65389eb0c9e1b6c3db85eb231219d40bd890f062e2caa51fc38b2b1628fc6008c09134a2ff44d487b70c9e46240bd81f527ba0c5c1a0819917d62f8c8388c02947f0e2c115958f147e352c52090a723124fa40fa819908c9563e11585eb066a0e748434a3b815e467421f84df015a083c2a58ca5147a28ec6a48c0718aa462411582b52b160e2c0fa841b0332064c23290a6ab1b0e2c0dd92d4ab1707b41ce817aaaf7019c042518783f2461a432c6110c85071e0e381c510c953fe43f887b10ce21bca7f82f6aabb0d4c8fb55518bf217dc05d550f825e0d4a005c00b034d4c963df9325072d435e86b82b4a9131ef4a4454a18ba2528259bc33906422cda744c49328e136667448706806300c46cc48bb8a2222eaa45c5ad2af549e6311950e951f07fc54751b9865649e2719c0351c6523c601988f0a0ab1d349834d558de646e2670c5e120a910b630b842c9087210ca458d61097e355266ad58b19c20ca419d8cd499c333841908d1093e710c44f946798cf25572a45c84309965542421cd471a9613146a1426d908609b2967c947204e12242379040a2db0ef429c88d791ae223286ec5ad0076522a854d16d08fa413a7efcfdf21523fa27efc47b09263f7a122c05d0489417e1928be49f373e6c82f826504ae43722edc5db049919ce3de92cf0ce5562e5f78c09064a2f8a610c4c318415626843828921e143ae304860b21d51f6e2d080590fb53f3eac48fcf04ba3e7aac4c26704b6437a3f5cfb5219e44643f5913aab0f562484495871f1d5626ac4958704aa3e7aac4cfb504ae433aac3c26104b6418aac1cfc51f3209647c4530983fa040c984557daafa437c85c82571f9d55f6abe8f8f04b23e7aabec2652af92f1e1049582977b2ef476b8bc6ab0b12341de558383fa2e2a1f9c09707e53e6e7cd8f8b04b23f2aabfc26104ae4342ab4c25b20c9417e859825f20bd42867f882572ad1416e850825f20b555f6831825f217144ae808902108f6405a7c6d0611f3a3e347be825d1f053e76895826304aa3e72895d12b1f654186abe826704b60984830557da19a415c12f9086a19b099412b90ccaaf716942cf90b8aaf316842d385ad22a955de2ed91f8aaeb176c14f91f8a25709647cb47eb84be1faa7e0cfc1092611f48954fc1a23611fc8884fb9a19e0a2485f4f759f723dd47bb847b1ef53ee67dc849308fa3f027dccfbd08fe3ee2854c47d215155c634b86c4a0b322248df83f49f0b425482c825f1f093e9e7d382591f2555a67f8825f21764a5c7f2508fa11e3f6423f9098aabf3b5c68741b183fa06c2aaec5d12aaf16bc2ff555189823542aa7cfaf2106095c864554989de139409884baaa8f1334683528f98124a3c5ff55459a060ce45a0554397de3b5c60250c1981230142688b04a0d741ac12f826520a541ae835825721811f6e01987db045d54668c48182a9771acca5d5513806e3dd2a87c5a5030952be7d182891f05439e873828920f935b628b8d6c98ef05ec0c0813109c91eae1958c768f531eac3d49465a7d21192a2ed45d28ca352c2618d54a32f40ec23d90289bc33ca46f08b4892eb16b48cb433da95e0cf44ba53458f7a4d1233bc1f70ced543610487c10aba4bc68e092f09d231af49db42798f721314748827890cb21945ab4877870a1b7418f82b90f1e21b443b950196ae53fe0e68358a5bb081c96e54fd8d6e132c29393b6a5034a0492852dd8a5a4b72a7dd1c727e553b602e824290e314d433b486590e22192a75c80b11fd214e4298868a9bf1ae43d782050662248ca67c92d27d52a3e10081f7151d5326104855c8ec724243b1524b8f82492aa5dc0f908d150e6a1c84baa443017491054b3807a020a3ecc7d900f9378609f8f291bc2133c6a35479802251e2a57c975064a25c2a54c7bf0731523e0778116a91b1aa416854859952328c28a8ca0a8cb133c2648d42a8bb2d145a384c11699515e28b85291a894fde2ec83d8a7db4fb49fb4cdd824a048c66e544f8b4a3a829fcc58727f1511e04e809b03e950fe07a835f059950e603583dc8c33186414153af85724ebaa19c0a703e945be8b782e3215d37866f08d60835f0cf426781aea6131334294930885031864140542b824a1b6c9dfc4cf066e4efa40dc1890d76041c175881b03554a4e0818bd69633011c8e74a0396320734081929292eb25d41958a02a843133458a54058ba217fa9fec01f07b948ce2939038a3a316142c58666835f040c1008535124621fc4418811103e06ba63bc1230dba474258bc311061e04dc8fc477f8efe2c6c9198c768eff1dfc58b8c66a7f3163433353f58c1e190a47ac223044e0c3a0d7c1af02a5233646688f4a7e3183c322466180661f6c3ef45718cc215c29f3c7af0d6e1c2a9f2d03f08de40b29f1c6c90ef5480e3df9202a77f041435d91d0a77b011408b4139896e12cc09c83dca5670ec41d684b2962f1dfc9198b16a5070b7c8394b19899a080c08192b3250513ee3a3819109f51dfe26784cb16311c4635386d28e1b1c443bf870ca7571ecc9d553b381aa07d2925c20924954eae295855498bf14942938c5e836306c42ab52a389724a8c259539fa4b6143a9becd691a9a1aec654536383ca12ea9b0c10516e14d5635e8ca6a6971ae435b8bd6a693249c48492df8d724b7a0d9c103036547468e8870aa67b) (ReplayFast.packedGroup 6 0x18cc17382eb2a663c941d382f50b56027c03c845d1d5a117c42b856f058617140a28355078a39e222fc2e7006e16ac417822f0992117c4688e78899316ac1738037105e08bc400845d05d607c43d285830af6117c73c8297263209346f68311128a09947a481a70e5e4a2a22fc25904ae069ca1b8dec88bb027c17380372a663c941d382f50b560864a98835d1e720a1413f86070b060a5c73c81451056200441791dd045e069412b85c6828b153c2a885cf07b23c3203cc09f1ec218cc173803705d654cc79283a705ea16ac10c8dbf0a9615042a88ef309260514756953106ba3ce4a41828504fe3d6c303840912420a5c4448893111e39e4456882b101620e447b85cd08ba117c8ee9581045e1b143618125099213e403c82550f5e22f46c441458c663d8424982e7006e0baca998f2505ea16ac3cf87970d423d6c3bd8409124222244498857101620e40a282c3100e5604117832706aa0694a9f8ed28d43124c17380370b56520c1aa82c328ea216a319d5731c45171e9e98dec88ff111c7ad43a98b5e1a1c321435785121de47ad42eb81ca038c175410f834e098c13282591da637b4005810f1ec20bd41ab83a905ce510c37f94711e921bf47794357aa36388a17ac6970d2a0bae75695311e7107463da862b2b5a4c920e3c7b50662248c43f934910f9063e072847f031b1a5422f4127824e403c23d9004824f124c23e910280bf0aa4222400f863e0ae436e87450f5e1ae4a7f8863038e217c492893312460bac1748f190e121d9c3b28037043212f4242859b024e21cca0a88fb06b20d5c0e781cd03a206340c7860b05122d5c43b886910da19ac2e382f504ca0964007810b10022014401920d118618cc29584d5105220ac3eb86a1092a017a007c4bd09a21324414800f1136225c4598849105920a64e5849b1445003e00788b71052212622d86a0801f2124007827500be194c1e542f5806e521c8bf41278d721d143d782b9063e218c49987650ece1b7449287090b36217c1758f19097a0ba401b80fd29fe071c49187f505de1bdc43382f523722d5c12c85cd03a604840ea812710ee19aca75950109360d2c581821302fd53ae242852f021653ac2f7550196162fdc108817d00e6037455141c7863e0ae40e3486390c621bca8053fba7f61d92b09d5a7238252a2b08c51b1261583e37384b2ac1b1a3c39c52eb8722198c3d6419f83fa4baa0cdc19f033557be01e95eeac1704c4b04c20b02f924fe49f8766ac0f1d9c9a994beac0b2e545a481011945580e2ea946a925b24b438453a38a6a4e8c43843bf8b7a0efaa6ccd4d29b234aa159c3470565066e0cd802ca65f55443d6475583424cba3a8c7510eaa165a014c0170052045aa9ec0132a791bae2e986eb0b2d58062a485431b1157fe14b8ce0800715242a28002abfb12347a355fb914e236429d47e385221f8a464c839119119f633e87acabf3028405a55f78a92151404b860d07ed57d62c18644abc357a4af095ecabe71f2c3738730800722648dd88a511120fc400183b8abdb15142a195ecabe315142a3869508b157be050802cabdb1d8429c55eb8a8e150c0a4847309aa578c45688c0abd315242a2860907dd51be2a4854728dd579e46284d4abcb098c24543b7807211f41db92c3a586578e2a2854701ca116aaf0d1bf11a9577e077802ca93f01641e643f58c120fd29e8c5cd00ae2224a4f919527a15776327852929114e36270959a8943498c9c684a087db01041f655db8d921b2c2b855d9871e1ba43d655d7845618ac84455cb80e2572aaeac5f90bee165aae9c6e70e65534600a94d0aba3005c01280b4a2fb45f412955c7ab8e0b9c16e9000ab9f2c94ae6c0771565572e2f083dcab931ae462b46ef8dde12e29e5c3652795571e7ec82df20dd57169b482cea6fb4df49aa8c9d0d72352aa21c5ab2885570e5b7807715f129f6ae18a6114fa1aec4fe55c3a6aa297c35c89eea06b412c816840720694d5635b9354ab831abc35587acab7f1bac3d686af097556f624684931fc556ee2eb825095cf2b9c1ad55b996822b3c03b8bfaab6f1a9435187aca99f08143dd94cf073156d62df86d4ab671d3c1b653b58f66149c35e874525934ed42aa4ecf81924b22765cecf1d9607d2ad8c81910fa0e52762c7bf04123b12ad7c6e50dc6165aad6c7870ec9505e1029416ab570d1498e55a9840a01dca0bd41701b9569e3de9408ab4b1f0c3bd55a382fe00fcabd55a18f6e502447188e5124e244438387890ce9567e36483e6ab3b12bc03783deab371b9c25c55998d761adc654559787b24fdcacac5dd0f59564e3e684e30ac54a5e08981110722032c0fa8195269d36666cc92971e41564611182a6ab1b494c153558b887e0ad251dca3b18150e6e102839aa2d7146c227916aa9bf27044e98a1725ae290aa49d41701b54ff6097817aa3af4c141534109806e08bc8eb8108a28f454423c9146a15316dca498642a0e31a9c2314d99a152455a625c58927f927a621f89e91657126c15a4a3f8af2160c32149e9887227a251dca3f17a927a6057843f13d20ad4107854b2b1927a60e184df09c612f451d89e918ae2efc6268c4f189630c43db85eb0d761b6c3278d990ce928fe6008c09153a537c5f749e9947602bc8ce843f09c6180c26f84bd015a083c2a582b5083628fc4f48bd51936)) (q (ReplayFast.packedGroup 6 0x55d65368755143955ae327865114a64e544ee5505897e28baa06c977098628ba959ca2f097a4acca8284bd281a25da4bcd56b14b6131c4bc556b897e130c4bf553f81864b92a8dd39513ad29563288a54aa0b133c520550186820e4c53d9143250d53fe1c1838914f62732a06c3ad07625032a78c1eb0f5935de01d85ad1aed534e93690729aef101ca698d76a9df1a2c15a51998b5a4662a76c6e9061d4e7653d89d6a3634f94ad344618a8e151423050a5a73a41ca84ed0f505ba44ca848c0330b4e46c48bf5073875627ac94d907329da4242839d29b13d6164401583af076253bc84e90a529e2281416890730572510c27990aaa9e34a6ca7794f113d653fca80832d13515406512890312ee0ccc4d454ff87624a6c85294ff08f628baa7fd29b21060e7451289a912b60eb41d893f3146201dc4bb8345299e2902a7dc7cd266953c67c494ef93d653b64d4822b138122762d2889ca9d716b48bf54c5a4020eea74ace9500f9522e3cd87910e694bc697894c8a0b313cca34460d8b9e53b204bc0970c1a4162a3ac3930569453e1d583b1204e453c8b3d04708fa459a535ca1527e629aa967c4bd259d51c610380daa65b081c996855aa89f04c4a2753a383ee27f453e93a313dd266627394e70975259e4b383751331259e2c8802b06ea259c4c492d921a551ae115839d1f05513e1d683b109be12d2958c125098e4ac2a21c3af0762285c3aa8a3296530eb41d88123024a257e50893f314c925564aa93f312bd29ee5128b29288529d6a278a750f7a29eaa27c7b70f7229ca594d3490b2200ac2bf858d0b0e4a6c154839d06ea0dbc1d0875b05a6297c09b944f0bfe16442bf86d52692574c0e18b28a89f15fc2c686432536270c4d589ef14ba282c530831b2bad2ca61d583b1214e171c6cc944f05c6098c4cf4a5f8b220dd42bf86d506de4a6c9a483ab075a0ec45948a7d0386297c85385c71b32513c13193f3133e26e44db89a1001e268a52fcb292536270c4d589ef14ba563c52f544f87560ec485385c71b32098c4dc89af22d626b278ac1ff1e29510e0138019016150ce1d783b129e550b63279344a85350a429a852f14b550a64c78527132d503609884b4a5671b9c95953e591ca1feca0553b38426564a9d8c6e709ba4aca9cec021003202129cac665075a0ebc0698436a2d345a423e9048a7130eb41d78659086d47063e0839ba81a47041cd534983324ec2997c3ad075e0304061932ea6830eb41d88123024a4cf26bcc0d31af14cf650593f314ad4cbe5258d7913ad4bce9ec88fa826f0d0c374838f06220c3c0f881372aea1eb2357c6af08c54b8e1a29394a59b082c9ee524d8b6e191284cd09922360b8481752238f5a13fc6df5215885653c28fdc5dd0de651aa0cfc529033d2ea6289852d0a4a2ea28eec52f03fa4c42895c5dd0dce51aa5f0c52b0a4a307a2a0d5c70a811846197831d17c1183e30786110f59304e2938c12a00f511c9d94fe18b5a44aa596d0471fc20b748034afd975a2bf40838b2ca3731f0c39c51658f861b528a6c6a708d1425e3d187950e714256abc948b212e166c84a51498d921b2c2cb512b807650a41dd46a18f9e1a82881c0ef007e5412822c417292d3d8601c83b89eb7167c2e68e7e9e9316b4ab54f39a38e47da792c1310dce138425b4f1983fa145c2ad4f0d8bae3ab2779c61508ad3b4e103933c9d5b04bc88e40918d2e0b640484e93977e2a9403b8b149cf31bcc9264e71a73a367a2a0c5412131394e10893fc9c470a5c0554ded88562c9a055c0ab0c3e0a0a6dfd5c108d135ceaf3889a939716142be85fa928b1a3c301492388560f7245ec5bd0da921de37495aa90e714a42b5486da5e60362434d4fb23ed19fe3e1867f265d218e2bd858b0da9217e132921490b7162c2344849853a47e20e4c03f2bbd037e14b94ef11a1036606c81c901bd20b63da818b0a46532a414c0c3285913f62ad938909f9201e3c28358900b37ec0638e5e9007574c2738736900315e42c286d48dfb093412585831ce11b1634586468d8709fc05194328d430d0c37487388c6b0ccc03b81ff02024d0473446338f7a4b34ad3462da6de569a2f7d01f08fa44622e3cfc12255150611495c721fa0b6c81744f98b4a167c2d49174899318b43178da688ff160c2bd85fa88bf0894ac8445d87221f4432d87ac888f0e3c099922308831ba418843c588563a921abc5cd0bdd0bae39292e285870b0c822914d08fa4592161d3e5091211cc8a442c1840208145454145825e0e3c3d6831506d220ca087c60b0c6902565ce8d730a5e35ba048c5cd05e209742f888f9232a215c1218009058101e603c82331ca501e603c88bf1de501e62d6803b00f20bd40d3810f00a645fc41b8831112246ac1dc85ef080a19a42204079828a0d5c79283c51bda0b0c77985ad00760e8c03c82191b7e15042238f5b113a102444488930fe2117422f807d289e04fc0ff95271c460bac0a087d7012a02449ba445f878a37b403c825704c2002c73c8ed30bae1a3c8f8445d80a2015c0058b631cf10d5e03c95331d260a241ab94c51eb50f162a883c51e1a153ca8443c5828a01e417a800b034e096402982c31de616b41e28db91112222c8ca91ab23f63e021e2c405013e486217ac54b0aa21a3c22442c380aa01e603c81459d260a2423f40799ec2) (ReplayFast.packedGroup 6 0x26223b4c6dd063e4f9a328c979148228bc52185270c0a23ac4428981144a154c2c8802b075a0ebc1d893f30ed219443aa82d32a011da651785910afe1b344bc802b003213a408d914e8ca325e45208a2f1486149c30288e11212238c4938a7d0f721d9c3c2874327ce0cd44d745c1945e29042e086511472290c064944312f2290451785270c0a238448487b90df71d0c3b3465187c227621c1c38307124e72324ca31089e510a302c7b90aa9170635b8a428a3f0ebc8b1437b8192510a0e2c3711449032649881c50c92032431789c281930714498864906f6032437d8a410f5e263c9a48a590a3e1d142e09321119624cc3b445c1931e4d2452c85450e8a0e141f28a4b272a10f44eb8a5d0ca21812064c0c90b2215fc3668931038a192453e8a5b0a5610142bf85c091774d244c6470d867626ca324c1c5126214c452086b7080a16442bf80c90d9a17062c683ab075e458c8a984090c9245ca0e2ca41126216442bf80c90d9a0eb41d8870d269207145228a490d6e17049f9916b148d17060e2896e867b07fc3d541c5945e03240e2870d075a0ec42e093f3087e27a42c8858d06aa4d243ad854b148224c43d78745070a1adc19e8a7b144a0e2c3ea843912c24fe43d686d911760c5c52f48bba85e2494477854514650cf63a28393067a252c35b87af12f20e64b03887f0a36249c53493e68e1b0dec4c641c58e1a0dec5208931132e263c35b94290f5e1d1445d94fd0ece071457348bb86f629044988997131e233453d898504e2260a386ca39269224c452088bb12d2296428a870d1416003c4f74969948224c43d7874512f21adc29392c891774d244988a41075a0ec45228a491176291c9f9896892df29044988969940e003c4f64961aa0a29544ea48cd8e8a0824a7e470d948224c43d78745070a25e41d683b127e6503438686fb14b62334525896111e6194c4eb927714f525864738554919b25e49ca843b13ae257452e95a70ca2490a386c3ad07624fcca068a4112621ebc3a285910afe03243668385075e1adc3868a6512be29b4b08844f10f2457c8ad88f3084655ac529843b14e51c364988a410d6e0eb41d893f305de1ebc3a2870d14c606444e294fd0ece08244998a7b10de4d344e7470d9262290445d874529fa081c4b045c193d226da1bdc0c914860dec29a8a2e86f728bc52086b701920dec3d787450ece24f440f8939124e06244bc870d279225a42e0870a8e1b4e8c4b7437b8b2215fc06486cd0e8a29043d786b70ece24cc43794151272249c0d2835513be0dec1c98a7b0e1a0eac1d885c7056e450c9438ff1119a0bc419a89a08e1b0e4c53d8979229e15fc1d5801907620c5c0bc870b0e1a4fac7ba919322861b742f290a11359277e0d2802b003204724edc11d24f524c652180c9a8660322466c9cd13ca08ec4cf40c9945e032451983e113b629041c28747141228a421f81910a3a277c3a38545070a28f451887b70c9e1b6c466893094130f840648a29141226dc4f4898c936f25e4010801909d626da504c0c9070a28cc3a383e113b628a421f819113bf151452083ad07624fcca278977147a256c50287b70c9e030c78a49d993b228aa4edca2b07c203244ecc4391451271e061935087c310141f0494b840225da37dca41075a0ec437d40c981920f86013801901690326064863d0b2215fc1d683b125665524369923a819329044bc83ad076229d40648a5d14e629bc45d851114ce4fcc509855511c6237c433884f07c229ec4ef894b13690f864bc89d8819329d44bc83e114da0324527939513b618b44b040c99412213c32780c912f24bc2064ca7b13b6032497a89c6941325e446f95a712c10f861f08a38893f113c24f43e194ea0f844ad49d9864a40e237dc6db0dba4cf21f0c1910e8e15141c28a4112f2081cad388df0df61b6c1f089d88df725e4ad388df0a8a29041d683b10df6295c9f98a0b0dba2766477864f0ca2546c52546fb92f2569c46f85450a22282437d86dd11de193c3288a4d272a276237dc9792b4e237c103958f11de500437d96130c5a29ec4e74a0992f2569c47588df040e0eb41d895752b1e23bc36c84bb02421fcc06080c31411563e3278651141328249ca89ceaaeb25e4ad388df040e1b74477865113a629ec1929612aa0b193c32989de94d30eb41d886db0dba29a2a7dc1ed086d50be4bc870b0dba28124dbc08320e5253e0fb81ff129d18b6103862c93030cc48bb4971875e0ec4477942f0e8655d24b4c981136e0cdc4b445c18b2215fc2c68587075a0ec436d86dd0b824fcc4b84981a832260419a896ea8330ccc19f8ca6a4fb081c93e439b8f660e6a4a5ca3d129628124afc3ad07621b6c36e895ea81b151c2a28a6294130eb41d88a0927e629324aac3ad07622552535c3ad076204940918a6a939f0eb41d889cf27e627624d6c3ad076226b49f989a0a56725e48524a6994c64fcc50647638ec623824bcd2b3281a12f44bc8a6929f628e2a06d50514614516239914494d3563c5184979897a16442bf858d0b0e25e4a0685c114ca564ca0c8a68ab2750344c8858d0b0e15fc2c885c100560eac00c83b114ae045c0819179205256462369024ab1f29042608a2e94d329a42678a56ab0307940bf49798aa616442bf858d0b0e25e452b84cd0b8155e61c1838914f62772997c0bd265d))) (q (q (ReplayFast.packedGroup 6 0x28941a386052bae26ca1f0c021075e1ec42bf858d0cd227041c38643038a00648c98127013225e476b8555144a14541a393492bae26ba1d7c387038a00844bc860514f2569c4b24387838a049c04c8979070e0ebc4c28a7b1dae0f821d7c387013207140938979075e415428f8375144a3b5c1b98099038a164401582d321a60ec4792940d004255ac4ee8a6514da28745088a7b0dbe480a1c3c1c513820084093809912f20ebc1c38a250f7e3b5c1cb887b10de127c82a83730a3e29b49ed8a1c8a3f138c9c1449f81320f862ac8996870f2704013858d05220a0c0e2813f024e026437b859100560d1c4b3837506e24b644c58271057243820e2c387004207144bf8979024e3b5c53d896d0c5a25321c3c1c5004225e41c38a7b07c2127c0918125139e18b44aa449f840625e4010926311c6204436e43e1838a28e21c3c021024e25e43df8ed704022ca49cc810514b50716328809927620e1c0e243ad840e4d7a1c3d349003200ac08d812701320eac1d88a3112ee28bc5198105089e405c812903b0e52123482041c58132138c4c680190056046c9d8812712f20ec45188977145e04944a781010b2a054c5199443101e50cc1c3881910e2290a08bc39d1f1900864ad83ad140a25e400c8021010a41cc4d483e1075a161c1288127013207147cb823b13a629ec08b929b0b8107164bc801900420214839858704a202642c8802b0afe1ca408b8a7b13a608ec168919313d63e847be82dd1f29045e4bc8019004202148398127013200ac1d583b10a3e081451c93b109c607145188a2f19ba055c36f8f75101a045c45c9349093e28ca1f0c9a90c9200841d6858704a228bc36683e114791b364bc807320e602642bf83ab00320ec4394872f02e2464c85043e180e64a6c1f046538a4a15aa324c70712ed0eb604c865306860eb41d893f30c922894100812712f21b3443f88110e0e055c0928a308e0f256c03b89a88d9b289410086cc8c9319244bb46fb8ff622041ca46dd824e25e40ab8153020a26ac03b895c8d9b049c1ca4653947a194c32480990dba06ac8a19395075a0ec49f989a912ee28c409286cc8dbb04840f69389135225dc366c2010d9a01dc4ad46cd824e25e40ab88130ff628ac904895a8ca7026451287cf14f61ba42c8802b0afe161c3298b1725b21b3434786d50e651b3694d91430afe161c4da85ff1f191adea578fb48ca71924936465192f2534a324c9790042006451e8649010a41ca324c0990dd20d1486988770ca20eb41d893f3024e25e42c8802b09c6450c32d8a39145e0b4c1aa92330c92290c764873a8ca329ec8a14605813215664bc84e32149147e4ad820512f21f042ae851f11ca28ac3fd9395110e274a0e2c09912f2008400c8977010a138c8394127824e02644bb89a90ab229ec8a188770389156619689ea838b281418d89ea824f049c18b859100560b4c2ac81c501321ba42c38a7b162d17063928f8c8ab315644cf831d13411566199832713c9147e0618f6487c31a3c7c643878322062445d8a3287071f3c3e582b0824f049c0e2c339065e267a0d5c6e90625049e512836f024e263c1d883af0eaa0eb453d8a25038a0dbc093838727e650340fb83e1066604044d7818b070629ac4f08965071203043f2881703550e0e0fb818b0a464f2440b93410706257499787e488471ecc2ac43e183ee0ec41d78755075a4fcca0681c514f627f44fa89cd29fe27c4291818b024a254c0608825284d0e1e5058327063a267a093c02b027e006408b81c507620ebc3aa85910afe0eb436a812727e60e1c082833307c2266c4c989910d7a113c82043e18056006408b85910afe1b5471d89b8870f27f44c389f513e207dc0c58ddd11a6208443841278b2207142bf86d5005604fc00c811714f600841d5858707620b441298ff1070e0c741788987024e040c80043878b2200ac16881c50afe1b5409f8019022e28544c489e50d7a040c80782d523263fa21bdc6bb0662533a192c0351d2903261b882b08133026406480270032285c1b980b08133290c04c8a2f0a360dea04cc0990e860dea04cc0990b2215fc3668a2f14821adc7ae851f0b820c9421187af0a920eb41d88767126623bc36e89b727e6281204cc37b0e8602642c8857f0d9a28bc52086b71eba147c2e0832508461ebc2a48767126623bca278a2f0b2215fc36683e1148200ac1d5801907621b6c52389e913b50c961d6915c813328bc52086b70f5e02642e08549019225e41d783b1143a55e44af875514da1d0c3b389391266249c4b893e70ca627743868a7a8133290c04c8a7b12f24ab4517409992f229045178a430a4e1814470890911c6249c53e87b901320e1c9f34099875a0ec419293f30ca225e45208a2f1486149c30288e11212238c4938a7d0f72154c2c8857f0d9a0eac1c387072286267c133825d1f42436c04c8ff0870f1e143b3432592f229045178a430a4e1814471892701920c9450086dd27ce0ca44d1432592f229045178a430a4e1814471892711ce1ee42e08549075e0ec43aa86fb070e1b749f38325065229ec3b488f30e8626ba3b4c65313391bee1d883af0eaa25e45208a2f1486149c30288e1121229f43dc86fb141919464bc8a41145e290c293860511d62214471892714fa03241d783b113022894328876914021d54506935906de) (ReplayFast.packedGroup 6 0x338461149858382473a4c1d50f062926061738ffe92ff1b9c39a497ba3563744177897092f30dbc1584977802e26924b9d04322f240a2480c10f120251a24b8c5f128aa01f24b7c819284d25b62d886d492d7327c65184bf193924a6a638731125216bc321496980de25ea3c0c523230d0f96061820526a20f9406d878126d61fd200fc1cf03a6007a4b3c43d0569259620e8e8681a303440134963840e53f24b0c5151805257e0c581fd09f9043600080090219257643495cb1aa91d7e3d187950e65130e082832f098604943af839492b712fca8649598bae17fa2fac03528a6016444f91bb0fe223e403e84cf289917ce2fa85650be517662ec9594803300648a441c9803207224abc0192bdd1d4600c87508dd70064375419b8032066a4aac01926f1254e00c955092a30064ad7494f80324a5a4a6c0192665252600c95da92530064aea4767803254622b8c0190ae11b3e00c8b0c8cbf00649a7464b8032197a324c0192735165e00c89488b270064944458f803224a217bc019244902ee00c80ba847700648c5408180324622016c0190c95009e00c802c804b00642cb401f90fe21ec433886f05ed005e08b82910556005c01389bb063600942c982270b02088c1ce895521860ae416e89bf21a20dc436a4017804a009c113801f0446005c4de89bb129a4a1c4b5833312a2020403b8f9684431af429387668117407412c8fd6804b045c11d8027052226f44a380271376088c1138593003e08842c08025002e4a1ca76896b01022544058952700ee163c3678f50804f009c08b8291044e0094111801712a6253494382ab0116253c4ab89e7045619224a7c01f002e0d543248085129d022e08b801f002e278c115895913fe09c4042808a92b3009400b895786de02c24aac1170442088c11d831b20ad254e08b82912ac9192608b823b0442088c112905720a60c6c3244027929a009c08b8291003e08840128017055602041578687129e02c41b7808b04e219244ab897300ee0ccca35408b8442088c112905304420894833825b0115253e1108223044a561c144894f04ae09847dc494f844608947d182551f25253608b8291128d252e8358fa71efd009e08b8291004e251e1ce82aa92830e741a440278446007c1108017004d24ce7dc9056926307a4a78492588ea35da09bc7cf026d242e12d93d091df16c4a504817902e3e72469c03b29d523363e094c891770d0472948b98b425792160c209058111762a5845c910f1b8cacf48859e22368a438c09f2795032e00c8291022e032a40dc31f10351ebe3d792de904b1ee4501466184ca1982410c6a71cd5205e13090cc8fb709943ed47e583f6242a318c5a50c61192608b89e704e226ea2c7c3750b1e045a1d6c7bd0759163e14882aa88bf1a3c1574117822e274422f87e514a2205c5138963018627244d88549044e088c1ce858f06ea0dc44ca89f7143606240fc83850c924dd450781210619163e3f28117102e289c1ce89d108be29444b180c3139226c41548a710c9e089c00f82210b02163c111801714ee190c31593a92b0e2654040836f250e286c4fb8649141d205e08b89d108be1f94528801f0442088c00b94750d1e258c4d880c3040a036c3fd808511023e3418b8394901b04c49c647e58fca288440689d0901f1ef432792c528152036154880c900f3f9c16b90788fcb201c3f2480d88be045c2244807844608944e8865b054e02f43e0935112b11f9608b89d108be11223b6c4cb25a51daead983768ed3030ca0b4755a19e44ec12c90888b13432412c912e822f574400f80170eaa27a4041843f0442160411185890ed217fc08b89a48ed3562cae84755802e0094058460581861812386c205295100ae19d85eb00551c1e061936c8dbb0ce4ad4445f81a6199422f46cd820201dc0aa467f8a5a49aa328c7b10c561d92324c2b90c91053e0ff8077029d19261138221063608ac83642f7900e0bda2f7c4e10bdd18163dd94168bdf1b9c9dd813104220d1cad191fe8b83080c266855c8b2b1db43be876a8b23006433f458d89464c122c3c61d2ac115fe12f826520b9156638a87210f59155605093288a3f358c5ca85231ab1127e247847d22510f862e685a104b217c21d8c7a30f2a1cc21d7c6e50bc50eae8138947259e459a021c04301090e1e3da951d072d071600c87530eae5752093c51d0a6a14a46d8411d81a60d1c155409983fa07ec0fc8acc80571efc970402781063e3200cc01913d500868419131051243b200cc1c514f60ebc472891113820084013801914c225044eb40198b2215fc01386d5004207145128a7b01320064093802b07560ec42e3811d06de537a0e2c3af11d6221401081272a4102661d788eb110a0714010812701320d1ca908a24804f0ebc4758885038a15fc00c89c1232600843348127013200ac013858d07560ec41c381a525f2047453d8a2505060d1c1f081070b8e3f5c80b8ff71c4e0a242f743e1813207142c8802b00420ebc4758885070e4be451292d921a60dc4471886707623c940938a5714324ebc50543af838a02642ac83af147200844bc81fd24c50ebe0e28021013225e41d787b107c24acc2718997285215521f0c9c1075e0084315857f0b1a19a41c38643038a049c04c83e1093e4c942ac956a893f07142bf80191382464c01081270132)) (q (ReplayFast.packedGroup 6 0x69c09380530a96153c27380c71d7a0fac17a800b034e0134a948405027e025c6ea825f283d025e17a81a7018e3af41d183eb2a2e3b24029800b0436013404b91bd02de3b044138df500ba00e407288890fae02349e9412784ba1062029c05305ea0fac0058419034e08cc227405380a60fac17a800b034e50d420c8259135a393a029c41907d60bd43cb87a50e72049ca1a804d0dee002c0d38053018e54a420282591c7e167c1da888b235617b43349522824f0bd409383eb0d96002c0d384192242113a0f5d1990b5a4cec91e41e386765262063c04d07d607cc0f881e303d616f420a847109ea05f427b84190a9a14fc6f48e1f028e3b2c3939239246a2654063454d834e002c91c844e8a7f152c2a793ed0e4e14fc705814d1b8914fe0a4814b1ba913de02680971b29106602680970a96153420c44f5a87a0faa238cf1107d5113e11c956f04be372220ccb711836145c60c4415910a0faa026c8bf009a11d4236847907d6025c0f887a51c1e3bbc8d081191d7a05bc6ec8415034e002c119825f047238fc189883f1d3a0bc416a8bd0882b26a41f5404d87d6545c04b9529080a0134775848f0902386c79a91a102323b240b78de5134a069c00580b99216367a026c3eb2a2e16f405c804d1c3502e605c83eb8f2e1e7c09383eb0ef5049e04b8127082a54d2093c54b0a9a049c20c85110a362eda20cc54d0a96049c5da852717650fae1f58471089e545420c8491135d1066a948e2f091e1062238d52908ee11d420cc4191dfd113ea948f45091a10647754415812e152c2a684152a0e2eaa20ac54b0a9a552a1f5cdf10a9a515c04b8b8e8793193c3de937125cd031e04b854b0a9a330465f851716f9025ea94879f0f2e152c2a683c91362025c4c98cc0812f025c1e495391e62031ca9480af05ce467472343c9812e031ca8b83c908f2123c78e84151dd50f26a94841d2722545c04b80c72a5202bc2278551079211c41f584f5136a13dca9c955889ef0fac2a8828909ee218c691956321463a2a27bc37306ea33bc5658d1b0e8e06444dc835a89eb4e4404b95391c8d11c604b80c72a520694202854b0a9a15445728d891b3a369429f837306ea236467f8d1f120a1d1c0c888291366391c72d9563082a181c3188e3e87934e4404b844f0a961d7443195631c8e3cb4467828919823a2cab3899e812f031ca9480af080a15342a883c908e2201427b939109ea361c57183eb01861d743d9886326a2106c20e8d1d1c7e396c85180390b4a0ef404b8e3489ef20141e484712a521e7c3cb854d110213dc4c9ccbf0a2a54dc6624881900a0f2423883e32a5208cc72f899d07d61d8420e8e5a900b0f2423883e3018e1e7c3cb854b0a9a33046ce84f309ea13dc4c98f4524e655643bd87611b4913de2a7854d08c64f3c4024471818e11e423889b089eb0f241f19517272226721e4c44f0a96153427a83c90a4e146c664822b18490f26063844f0a960f2427b8881199e08ac61448818a960dd464a822b17ed13de2a584f70a9608144d580c301b61fec440839505c2328a4d5c54b0a9a15446c88d93196e0dcc17082db19f64bcc1ca44f7957608ac55143c989ea113c2a6851107922ae41158aa087931444227854d0aa20f2465a822b18290f2606183c90a22113c2a684f704562fd42a68375184d13de6668375192513d62a5854d135613d41f58d9c89eb26ac063844f0a96154427a84f7136626d44db836f06ea33146c58ae91a020b6c1ac89b990ea1ff4a0549b7992208ac5f949b58f8226d46598d97156d26d617082db22ee220c43d87fd10de23ec4da940b15d20dcc56349b59b160dcc67c49b395ca33046d282e105b60dcc1ba8cff1a3e0d6410293d9072926ae227854b119e26ac66048cf889e153428a89b4843f030c32793a6818f070c227854d1366031c70d821f272237ec4678e1709e626d665f822b1831233e2a89533208a38041448e2a87d715342a88d8715c6368406183751a3a0f263e09350843f070c0638e1b136654a43cf87970a9a38bca9c8e1709e61074715877b2a99031e4d99529038602bc2a5854f0a9a1544a98907108c6233c7028e2f0d26162c2be8e13043e558c8c983a51c2e031c6fd8cbd198232fc65985ab0a2a0f241f59212936754a40e180af0a9e15344d98e1b20e226ba4d9c82708ee11d471794a51c1d26c60e19529135e1244247841b1dfd26be7178477091a386ca928e0e935b152c2a78842935708ac60d49a98e4a4a324d2d515251a1c94a308f45091a3baa227c1c3134a26ac28d89a92a521e7c3cb854b0aa22aac6318c79089e0dd4624882918ea18f43bd95171c36123c20d8eea935726a42a5854d18e126a64d2854d0a4e14444d589a918e60dd462349ab8a9e153463649a992b626962a68d45134a31ac2a58c670aa20dd46308c450f82365c55349a58a2a37c2428c8fb10a23b3a4d1cc6b0a2a31924d0c5270a2231ca227c54b0a9e15346378c71089e319a4cfcea303860b6c70b499d9c8e13cc72548058a9e1534a8a953120e220124cdc03d296e02124cbc1252839265675482db1c9d264e7a282e71c95031e0638e2f1bf60b7470240c7818e3ae416d8e5e932326442948d6c93232e7c2888b9c931f162c2be8644931b0044a5b468985a60c5233ec6890cf9262e31c863f12a12626295856a930f) (q (ReplayFast.packedGroup 6 0x2f545f7831917c526563e587310f4e2652639cc0117fe12fc6024a138016284c0fa49958f961cc4af9899498df358ca868d1298db15e4a4e49a9991e54346564503825e0e3c37993f3135217b407b850298cb308c42149958f362652631ce792b96308a630d0ad04ce3e22624cbef2a1a3012281c1e50976140c2344c47a6ce34c2613cd071dae351a612cd031dae34c254ac1ff15293086378831097af3d447ba8bd6982b051c24984911f752fd60a38fcd091e3ef25dbc35d176b0b3c2c58456932749c49fe8992809b124c0264bb38c4200925d6c1e103de05ea58bc5af162d2e7e02281808e1f1edc38747578b5216b493c90bc8ea70db43a98756886f028421b49938bae264a5cec0a10c412e4e3158e608f2b1e8c3ca873486fb1d341be4b7988a60bda5b2c5d50ddd2c361c685ed14bf1e9452f46eb8c421baa519c79b16191b0e51986c296b325443984b2d941e3b8a594c7790b6e2c5e307864284a74a7439986e904a52c3631086f0961303c45004afd8eb24232573d1cf013e0dbc13f4a9b94f22412540ca9b063a2a0209ec01b02792b960dd89a51372004405a4ae3a3ee4c12566c99f24b52b2e5d68afd16b12aee79c91da937b1f3c4de4aa38f9e4a72550c00b07bd1bd64ce86d30af21bd2544c9d904952a0e3cd8361062929f63f2899294f71bc42f64a798f360d841884a7780d2094253ad08b20da0b7c7eb4a7386e2467489080132aa529c62c2925a94df23a4536c03d121529168448a45203d29ae3e18904944346748908011144129a632d8291022e0e443e589510bd9299e3f2825094cb347468a85131a3d298e24789c094c32704249927a94bf1d4c0124a5d8a5e2de24fecb2d13fa4a0c8584a5b89de574c2734943840e258c3c2894294b3011c7434a578a4e4c42256c4eb0ac212b40fa4a5580321d7a3abc7570049233e08c8211119d294e4cf8a519102496a527ca4f091e124488d4a4fa22a124c89c4a4d891a406a525c5d907b91bc637886ed004929260cd850c948f186c2f64a4585b643e2521c58b0de91c8e38b87230bd904f6011813c948341f4842848f1fad28f625685ec94730d8c053948294670d8c0fa4415882a34323bbc7730eee17b2396c71d0e5a17b2518c4a90bd928be0168b26945725443994a2982be05ac0fa40918e0216740484a278bc602ea512c09d016128862bc8250943b09444aa823b03e9286e3cd87910e652866024841b1d0d285e10591ae942b107422248ff80761684a5688fd11fe1fbc4488839292a24bc08288f0942712ac1ed4a118b3e39fa0b9c17302c22692507c16302ea07d2506c9a5016924fe4aa81f48e87062c3a1893e820728340818a83020e29fa081c103020a2a32506ca89156e04045494a0989320b3c0998a08941702ec3bd4a0983560c4c2e985fa940f16ac01b950a940b23142694a038f4e1e6439a4a01912a0b42476c6812809100e30d840289e7140c498436b86d60a121d3c38d038a17b2063c5a30c120e9c279869511da15dc45288b3018d27fe1a387cf0e6927f659682e705b644124fbc2db05c243d24fac28920fd27c662b8c4f098a314a4f7c52f0a2a2e4a4f1c04502b6059c4d289e3016627b60db882893d7077c99b49e7871e04bc0fa49e586ba471a4f1c977134a011432f80b293c317b400589f293bf1f1c2b149dd8b5a48f24edc0cb054d2766036806903e91ace07c86b329b5275e1328f4893ab1a3c86b49d3a50e355423349d18b524aaa4e7c2df1ce9273646789c9836e07d24e2c40720b1270e37384e10e6927064e089c32082123481249c388ea11dc81749c1a32e41324dfc0a703e926f6374907690cb0b9c74443ffa12634cc3178d6687fb0ffc1fe861b0a15163e2d7858f10c919f62db94c710c61a8c352867d0c8525a64b4814d02923f5a4b4cf8302963db2005c00b12d1176600585d88cfb002c33e4591801616422acc00b0ab126ee00595c49373002c803460f8016183a4dbc00b244526d60058dbe9367002c96649b18016472a4d7c00b29d11b0e00586c2935b002c975414580160512223c00b088d26ae00594649353002cadf47e180161f824a7c00b129d26960059446933f002cae0499d801656da4cac00b2b2d264e005917c9217002c96a490580165762467c00b198d22fe00591e2906b002c41a48a180162d92346c00b0d191cee005873a912b002c9b4488580164f72440c00b27d1192600586489053002c91742a580160a92413c00b2359201600588948fcb002c93047d7801638da17bc00b05ed1eb600591d28f4b002c450479f801647a23cbc00b239903a600580e88bdb002c3d641f5801607d22a8c1fb2b621f922a7cb090a9e306c2638c168a9f1334610454d801606dc76d454b801625a41ee453f8baa51b227bc6a929c913d609f808888e316142be85fe889f173c415441f906246aca564419897e13345a344159a12131c59e43f58dee46ca1f5c5850da50b1e01993ff058e00cc02b825700f901e600893ac8017002c03c410f8512043a197c32f06660cb459e432f960a0cbc5f742f586ea0ad20f9d53b080507c62c19318834f0bbc168418da36a3572093c4951aa1031e1fa800d0319025e2d582dd2ae1014e2cf8039077901368f0803929ad002e1f5939100a60fac026841f05ea002c0d3844f083101361f582f50016) (ReplayFast.packedGroup 6 0xc8c35a8327287625dc1978a9d177e2f545828c05040e0c745f186a10b62190c2fb8a0312a625846054a038b621eb46bb813692c31cf43a88961276d190e2d885e50d6a501423885ff180e1eb42eb873d29da190c504874f1815194631586708c8718ac328922d0ce10c8e191864314063784573c22d224235bc945954e9407430489990c1045a4484841952720320b9c5ea45d39406174a321c3230c86280ea0c8a0316492a065e5941916360cd45874a03a8320cd45a646438646174e7418c0886471e5439b8a030ba60c8c32191331f5e44b439b9127210608b4501879529165694898876115021f2c4bb8e930e6a2414144895121da187c5db8f4d213a5212540c22d0bfe175c450954f0f9e30ac6148ec517f1190e39b8a030f2a174c32149358f9e3772321c6430d1b328c59284cd1939190e6c98323064e522cad28737224e08ac845908521121d8449a4327960a30142668bfe86471cdc50187950ba6190ca458795064e1cdc89395a506462f5463a868d04c242c4855876119511a367e18fc91f121d846b68289165e3e9419c829716c6325c0088ae68647522cad286430f2a0c9c39b912722de0c8c1158333216242ac3b08b4e86471cdca45879514060c8c3e789050c232c1418e8be286470ad434686e90c222a0419191c11605174e34385d28c871e54a4586430f2a522c58387cf0e6a2414373854f16230ccc18d8b30864f2c4c3e78905064e2bfe57f833306362c4257fcaff063a2eea5e9cbdb2a1a2f4a321c32f0f9e241464145d39c5616bc32185ff0ba61dda193cb0f17720c9c6164c8399062c941938bd4960f2c1c6eec7cb05692c1e3ca948b0e6a24143738b06985f1e9c1694b13985e2c4c6ee4eb98d1e0ad2608d00318212ce6a0c8335167125ce8bc8973090a56424b9d179228a25ca70fc58b1c3d2f465e883de9d53344c68685151a153a8e7ef908e8c7b18f415a4ce582463392513c453144d3a763de87b11b492f4691b85d896bb1dc44504b01838206ec0fa4a63871e1e9c9e04a338f4628ca194cca70652329c5e8832b1601298616991d10fc11e9e0788b5c8f331e9c3cc8738938329844e0849114c53a2e37487309d1315e42c2916486530cfc1944e8397aa0cdc5824e7f977e315c2f58c549ceb407484382db21ed184619986109cd716dc307876f0c85397e12483ae9cb72f4c76b8bda993f328c76b8c8c9103328c59284c7193d13ce2798880985f30bc587833917713366a4686a901eb03d40788cd9059d394e6538bd50bd63292727c61708012ce618d8b3896270ccc1968b1297972f2c77d8afe9c371f0c39949079e42241c70d4e4b8daa291e8e8899c8c2f185c523415582020552723c6170c361cb23d7c92712121eba6eecf0115fd30861f085a126c90cbe6ee832f1842323271fca6b069138ee4828a669c6f20440a74b2186662d12194c329164138d61c786e90c1d19062bc8640920f3c84483848f22e138be3e18a2a966b10aca408e8294f70e3c53d43aba4b60eaa583cb35160d38ae2c1857b0bfd2cdeaa28bfa966b10542a78b3706720c8425f8b349c4f14a42938b9a99af1e6c3c8873096672fcc76b8c1a960f2c1c5998cd7064e2d1257dcbab174e131c57d4e1f8afa190a70dd1570922454270bd2370b21384e2bc95f498971bc44a643a78f960e9a4cbc4c7132d257e28b895e8d1304bc344437b89820dea110c7b30441253e105894e961307bc5844a2f989628ba087c5a7021d36863588da09c1f00ec9ff44698afa11a2705c63b0c6e38164bb80249c03177c2f64dfb8f6e4b42690c25f1ea52ece4bb8bb283c7078c66b83291a4137c600a890a9bd306249e44c2186722c92186cc2104460c326f2c8890775298e23c8a63229537761978bd49bb30c3418982270de1253647a894c9bab307482f8bf297e3303c76b8bf09b9310248914b5d81ea07d2583cb5d160d2cce19c832116650676011819d2ab5371668884cb1a0d12de01684b69767164c5d94dbf8a5636fa530d27b14c24a644e040958aa64f8404a4ba38aa6210a440c8811369025604a85270a522e8a6dfc7b325224eaa3b1c7b30ec6156a6d8c5930bd9071e10081c69b470114a514da186c20b3a6cbc9d923f136561b087e09b273134a108c529b2326749c54c5d865a0cec653457fab0615fc86c825721590e5e3dd83968dd71e6c3754c4398ba543462149f1897a47f44f84d7b93ce3cf4943476b8ed60e026bbc6a90b2535be841912f04ca3eba6b6c26104aa3e62691cc412a1a314a68fcc4118a6313c4ad8c4c910f1bcc27247e5849a1646a1d87e487cf0e3c374859107ce221c3b886cb0b2629aa68dcd1b18a534762ec8aa09a373b5c62046818f961a0438d83a6930f261c73c44c38402130a638c51b18e134566058c050a5e2dba5fbc19b0a112fa62978b8e96173ec489a826521090c8e5858bf706462fa25d0cd152a1a35ba4c8c9911af635bc28e8ba093232ea44c84cfb897a47f49474b3f9a5a33ec69a4b23a8322c8c1968335167d2c8e653833f06762c8a67dc4c51a6133be4a883a699b30e340fa49ef89c24fda28fc51f13de515c5cd4cc98076173412c8a10998f08ec0408350996f416c7c34c958af24a9a5cfcb9f0ecd03a6040802701d205fa649cbfb1a065514190887719b1323e30e85ec98eb3f1c13090ae8633)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc347943b03c23e3438a868312d22efc5798ae10d6e39c42e689328cab25dc32a865714a92b9e6058c0515ce2faa2aac4130aa9293e347812710071f2c40149a78dca269a490c4130c2e47b2211c207084510de04d84368c6318c44904a4d949e404452690209607517c647845687372b446a3839b1a0d2bceac4913a824f13bc0934aefa22a44d47d890cb0b3e3482545d115226a3ec454590ca95db445c7d68d21218d178e2f18b0c936f2bb44db840d1b912bb688c9137080e4492545c0351eb523fe88f913b22323ed484488ff203d29fe0fc8a8a8657081c0fe8a7e86530cac59c83288c63483c3184ae78c5e1d146df4ae1a1ce4462560c4bd03c12a8688b8fad04ca41f2504d4b5277928167c6831894073ed4867825f227526de88a840b221d267e4d280b292073edc1738f7291fb267c231488195c223f457684c115e50cc64408bef17aa0cc460448fd899612fc5774619803a1862467cbc9179a18a45e048158fa23d5a37acc070c56302a377c5911b2d12c62588a5083c3078424d82b50fa210fc7ab45ddab9617720f0c1e1024e177e0e1818083c3078440a82b4844b19948eb8d7883df1b443b886f50bd90786093818103c2070c21d80b683c3049c0c088fd044a240c0f081ef03861f2c9249097008a2d9c71d82a7119e0aaa0f7c1270302070c093818111fa08942ef8b670d0607bc15582a72b961bbc9478c488ddf04c461186ef04a107be1088cfb180a302454e8bfd27ca3b4a0f0c1e103de060a4d3c79b0dc62eca112c225008a027ca2f8081104d25a61d085870bd925866048be3063e2f5247ec1df253d177e2ef943b024e06044818737249208d47c688fd2482460c1058183106a3a2488e48fd91fa0ad447e82ab1206049c0c085df0e6e08d47c682972492425c92087cb120a20fc1b6837692073ae447ec1270302070c40a486b8baa2a8240ac1270422060c0c0812b22f5177e0938181257621ac09385df056a0aac40a82492306251419386ff18c9220662e8d11066a32322efc127248250ec4a2886b0556205414e83270bbe285c42145df902a25146bf8327024e2d9c12885df2776210a435c017128a50ec0938181248208444818183025a21ac40a8d7f15122e7c0508d79089120560938945102a0602435c2a90496205695d8f8c8fcb19946bc80d32b1913ce27981f48f33070c05b45dd9aaa0f6459385dd06251e0633286fc8e271b9c1ef432b86562c1237fcb67016e10ec1ee43279ade318413183268dfb034c15346d996de2a746028c0b27ae2ff2195cbe306563022363c5cd290d1b0615382aa8d472d9c125468d882602d2321c2970df9186600d81a313b11846378830e8b6b16d44ac45f3806a00e47b944b3883a02da151c3a1073e161ca3f8281054617b418586c2892b223c37f8a0488d71b1c2b486c0883318ac3d88780882b0aa4670432784c23f12191d13f21120b9c16e901f0dae43e217cc27d05550bde70f94c68483027c0e8c29b0c31054eabf908a828709547b741398e3e1c4c17b413599062c443084127824e174c19181271bc22b9c5ea8c09045a04d460081390eea1b4209cd43b0da6161435186a7133a04e421884b2826b2c1460282030f7250ac5ff4127824e190c50441278c861bdc1919391024e425c9248799026a19a43e5950312ee24140a1822d1f5e420c6b7912f12a208645ea89a7160a2f8c2d085f30c0e3dc447c81531a421734148882b05560aec87a883f137640641b7909e8287540c37386d92492425c3e589050a9e22047c687e5045608e420a8f8308320b041ca8077028621fc17c8ac0826b049c32186f706464e4409a8faf210635bc8978b05180a301c10181d102a61f3caa14153a1922f543cc9249212e1ce448286e717c6300466e94071c7621ac00e8815291a27dc0a941d180660f8402b85cd11f223f48ca87ef048218b403d4135864e04d4115868c826b049c19193911f1a190c35a813516922d2c20c87cf0f862cf45a7917726a6074220ccb250f32492484b8739133a241471d85910dce2cc41268d7f003a2d1c14b907f291a12548369081057211ac57e8b3a826b0c8c9c886431f0601dc56b8127098e133409a87cf056904d639c86e71a85049e32183230d1e4e4450187130e3e16c4a0284710bfe175c2ea8b03287625844508b07024e2d245a5862b169e1d345a292a30831049e2ea907f12d204d49bb8b0f024e420209ac5d50e261c7c2d88b652c1e04d493786d5136e415408c4b0f899a131c6a14b07960e0a2412b8871217d2c1e31188710d6d2c0e9c88327140528267498d931f5d280e389871f0b6250ec84188ed0f5a280c89886871cd5280e144887121d90bde17b899d12d9190e19193910c862c1c581832f0fca280c59747e58f963e3492486a105521f92501c3230c862c1c1979391160625dca1d85b10bee28245928ab3190601dc5018fc30ea2254ca424b078c862c3c5838b2f98622c6e1998b14961f0cbc3508b0f19052c1e191864312ee1a34504c32f28760c6c1998b3114122c1c5014a098b624e44a1d940508e217fc4b08b4b0f5a175c31594ed169e1d3c5044b138dd2540a587c6a116212c1e352895312d92c0e5838d6d04c2098c5818fc4960f3e24133825b215a4174581c5b112b12586a1d85b10e3e1c4ca0285ff0bda175c73595868c87) (ReplayFast.packedGroup 6 0x2e54a868b8a86830d04943931d0d5a35ea27cc4f90b3a455c2d191548b3b166c2ce915897031bd45df4a5d94ba2e0460e4a5d996229746564c15982a30124c8c991188d07ce07b81f2861b1e6c3c88e6a83e702a428081f283e34a1c0f8830c983b2e142968cce982b35842f58d5e982715ac689418d831a13145c885171a9d303e85a904b05b6441a53fc1f714fd30362068409206528062cf83b481f725dc01380fb0161143e2878a0087fb0ff4284400f986e31a46358c33001e30f25fcc09b01a927f64fe8e5a95ef1a2ca9145bb8b762bda5fac47922212f6e2a185470a92363a5e5c65b2aed26b600c89511359176e12685db246e38025c0c52b0a6e2e025d6cbad1982333c2988cac975b2eb4655852719612eb6292852b19890d961b28fcb04c63e2a532c2611ee925563f7800900f903ee4aa80fa8bf317e45324993a636264a063c40b018d15360f4854c843f1ec410f4917a8f2245a4b9c4bd12e5198e3318e5e943b1a3c8c248138f9a204a4f8c411242912b625694e68f47088c50e477f93e21dfa375c7a30dd529963e58cee93272eb44c94743982a2fd2291c5230e85031e23b80c6939b01144e6454d83b61532442c88514c92a2e0e885ec869b55741a6432b8cca034c545420384060caa5e0c2a10561046e02294d102351b5e5a886d7025e26ca5cfc7a7059927b63df83990dba21fc0e98e3689e750fc6f882cc837f06fc4f644a5894e1294279450f871a0b320cdc19b0a1d12dea9e948f096d255e6a485eb1a95245e4bb94b512ad1b7e005891689431b7c2504b5583fa157259dc03500723db217ec2fd05fe2a2e1b4893103e9034606680d09307260c1a54a2b89ba137c1a94a259afe093c53d4885910a14942888d1686d307d41b48c2e940b08ec18a46af8e9a1aba499d3630a11245e26e83da8c6f18dca5448ff968a2ffc03b8ad0910b349c68c46fd8332142236ccc911dae3302338c3d5089118ee7c890bb04be419231bc9170ce103d607a82d08c374c143c046058f0235fc6bc439b8c3647d21b2c26104ce42ca093c977144a1f2c347812706ca18ec31b877914550d96512868f024e1f2c18c8a250d1e049c32a943b12d2078218cd23b0e65049e0938a2503c2138c25e831916aa0d921b5c1b924e10d965f58c0517fe302c9da8bd486331a2c3478a250632195439d81e1071a25a491d431986d61a3c51287cb024e078427184e1071a23fc43b839b04160dbc0cb84430cb20aac37e80d306ca22145cf855902562b3418c8c931a3e3f3c52a862f1a990e6e05b836b8d1e28943e5836b06de049c0f084e309c212f41c688ff10ee1a0c36c83191f1a0e6c95d919d0c0a200a36cd39114090dae512812703c2138c21d8b550db1029e053836a87370e6c6a648ff8d1623fa287c7510a1d23fe11989330386049c512868f03c2138c25e8f8d2a8625dc093893324be2c3c096812b24e2289434781e109c250ec7c687cb0cd20dd434188ff159a37b42848bc091ff23fc51dcbfb177e18bc6054933824e50ec59d80eb144a049c34781e109c23e343e58a3b0e661b8c4998bfe947728940f0943b147619544b44a3b824e289405b840503c2138c3348a8a944b1a2c0938a2514762f6c089811106ea2f2a5edc127144a082c9fe8a3b06ea33541198977024e289492f8b0f13d628ec1ba868f1f1a0dcc5ed89b717f52f6e9298b5c979706e45cf8bc981960aaa5e0c7d306de2f4251dc68b024e289451d811108412c1e01a80571d2928ee0938a2504161a3c9fe8a3b04663e344b04a3b92ee049c512925f041649c4587812b175a27ac8d78181097a1a3c58382331f1a28ea583c7d30d062c1a5ddcd0715a235343838d38968f303c6098c0c83c7078c6ea4a25824e2d1c02293a1144a026c5cfc1e116cb50ec5144b47824e060425e8b47016e10fc5aa8c4896bb0aac34182a696ab1a3c1198f8c968f02dc0938211087e31da545cd1515152cee0228a252742078404d8a28814b07d456680a507f9152e219854a96732d741754b3184264ff2597c00b03ea152c066802696231bc498e49bf8102497a051c0a3137d03ae00a80ea961f02bc0568080961b057c582c9a527412bbe07687e090271b9c8d14605802a2b32093c813024e1814a1d86830fa204d4a7681ab120a03c46ca4aed87b20f6c2c194d49027174c3024271990209c468046058d16204c0938605080a02dca68843d0fa20784a1d84dd136e47d4905842d0c362b345aa4813960a049c30295b915da2b3c5a0843d102607fca9f8d2895db2b3c5a081ff03c256e425e84dd261634b2302cb0529a202dc34181e1024e158421e868f0fa250ec3348b0705560a445778605136e02848fa9205016a160c02380450a963e3484a88ff081a2bb2302cacf2b7234d469486051a052c1e1ba836f038608cc3f08f8d177e2fec5ea8c0b0c5e2912582c43f024d2bce60e8a9f17e6533c60b4a558b8e200e7ba825b1fe1049e401868f024e1f2c52a4ae7803a03543d34803826a200a389c6e50e252956a7681ab0dd204cc399849906c22952560d1ed136d29563418904949f195439d480390064e445274933a4b6171a401c68b0d1e049c0f089330caa50ec40189698ee21562499c9330d1e3e345609543080a02dc1b78ae7177d24ce3478f8d1582550c093868f03c21f2c52d82a9024e)) (q (ReplayFast.packedGroup 6 0x251209ec13d0145153692490971c75037e14b80df055601a4036839f0d851156049811887f70a9c4ed81df03da346213dc023002609ec4ed43c182d6057c4cf42778926274213ac5ab00660b8c130822e82830954245408d811a4314119907b0282095412b825921f63eac4ea910a828308cc83d875721fa00ec0ac910d0b4e050441b88910772103488441f188360f020acc68b07f612ca0a0c14122161a3c119907b256e43f42d688d302b2443414490e5013e481c807848b2a4643ea0acc68f083a12cc17a9466828302340a0815921fa09d47d581f104ee4424202840d024e02dc88683fba9de0dd4a014277873a07c4884840d29de443213aceb5007a09d40b98c3f14dd09d601e823320f63ad487d88b9187e2de480741f1846641ec01d85a10772222c8d588930fe222248ca808d218a173402b80b91ba243ec177839d12e10566119907b1432439414483fb22190506119907b0b423ad446987df2a22056487e8fab005e403c20d89e300f2020a084c03f02de523a047c03d12c902360469523011e1a3c885408d811e442c2eb81f1052e439414f82911d6a01fc7d581e1011a443434392950b1e26c2046c23320f643ec13080330b4e0a24305917f105e46dc48c8275220202342098da308aa403a047c08f21f608cc83d807f1f5616840f8829721ca0a4411c81090512182c3ef882f236e09d400382771cae403a084c23320f601fc7d5808f03c243ec8868141201e051c1708109034a12ca0a0ceb52a4e070c049c16b1619023e0f8829721ca08cc83d808f05122bdc886408f846641ec03f8fab03e20a5c87282910fbe20bc8db91bb1232023c87f841f10be15341e781ff26b9023e119907b00fe3eac13281f1052e439414887df105e46dc48c91010142168414e8eb51d6e3acc2f08ee710a244343058275000e024c04787d90cc207fc413900f02824dd2428c0a113e1107e2d08265083e1f7a2a6c5a104ca01643ec445f8dd2386a084c23320f600dc2d0826511e204244aa883687e7044407541f1928e43ec22f910b046641ec0f88fab0b423ad467082ab03c243fc1cf80591cae403c0e18b0d023107c698c80872862251c2bc812f03e109de02281c3046641ec3ef882f236e46fc0589275016e02848728405220251a41f9891910a209da0b9c1731dc501e603c8061002215340de88288a9707042a58b0091d300f461f91eb11d2242a606c03d187e2de6903809b117e3b8a579d527038605a40ae8b049457104ca394a0b93b256ea4fad5c918b121b620980b68e1b21b438646d79aaa338443446558112049a256c6a90dae4c9a22ec2c1073107a602b82570fb1017e17a938303d2017c39287290caa0f96a1d896883d34e0c02f84e306e60bd44bb843f03d21f1c91d877b06ea1e843a5874912a6115c500831918d208cc1a4923116f21d5c7844391a1d227d488f4323936e34aa02fcc6903d20bd421f938306460efc9c8899b0ac2196c3e3839129a21ad421e805f097a06ec22e81ed053a049c18b8a2b294e02946dd8c0d1d5e0f946188c4d189e2a94620837b18ad0f961f2822b15e62fbc6048a9d06f6300222ec2f506461dc422e81bb2706158432d83910f8e2c0451e81ef13ce12b2191c2f5087e07a43e3877b06e61d24119832314035344169432383d21d5c0c2837305ea0e4491d880508ae1f1c3bd81c3087a1d344908749087e017c4bb86690eba1a3c2e18a0b24620d2c66a8a4d136e32ac2a088470646280487591d487cb326c6468ab307ca3282606cd03159e34b4a678d34895312a468e4a398b662562518d035181a40a4205902293c3151c2a28d748c7b158401e88292966058c4f48a0c8c37257427541e98d160dd40f4863d088907a621e8d4f0f8e4e0c1b983750ee6186c0f48a39056235e43c0866514624c1230dc5611de650ec1588d7913c212a430d4d4fa70615843098411230251f48fa8dbb087a10bc4c78d27a876129c0fa4c85990a05bc9344d1f8e921dea46bc8d7077914362ee93f2896b12e425a87930f3614344da4d19807e05fa68bc4b103e920760fc881c8b47364c2d1494f873a078217ec15b129d03d617e80f49a2b20eca0d93c499f7138c2254cef91ca074c9724cdd8f7a4b6c6fd4cc5898a3b4a47ac61324990c3e47a830f0d520092545d3cb151532fe19993ee99630e748104cada31a036264bc08903c1248e2ea8922992711d44ee4c91891e10340f54c8f8bda0bfc4dd47d980661f62641c297271d31de00a801d010930460fc821e8a3b300c5ff851d16dd233e60888ce98eb22b422d4c6d8a2e32fa264c4c91ae128f62af8a3c894f129c5284a278ef648ec5134a478b9a090a4b6d2a912da1c7c5234c6986ea0aaa632cca9194a18a464c47858f0a1c22630c72707d647c2623c73723721b52622cf51108e099412f8ef70c7517662ec83de9397161479e94109263272c9c5470fa50a1c3a250c129094110068e19576815302a4200893094cb299475143d987b631b41ec4c3d96de2e642f58b9692af255c5ff484d983654345f9475788364d0a146c595109a0a320c2c757030930de1118071004d30ce8779085051244da616d115093e406a585cd0f2a1a357a282c7250c050d961b28b0a880314142004c2b8f860c6260ecc4d18fa33c46a492d71a990fae2bc83ea8b47319ca868c448b3b) (ReplayFast.packedGroup 6 0x1ee14490f2808701ec021825f04f6548c0f0425f82b241443ab902f209e12d403d9047064a408438282331fd2098c3ab902f04be05648288e6f12ea17341d88ff2864b010ca91425f8eae40bc01d80351fd247647bd407b8eae40bc0ac9051096a01ea023c04705f1015e02b80350b4a367c12f85cd11123d6c75083251ce2465433681ff0f563742042cf810fce247203dc5f702b241443ab902f010a3dec3248975067a413c1d8807a867b05648288757205e02147bd864912ea0a247fe809f03a221c420f9037008638b42d78a1d136240c419e847f11a23fca324c04304c209948109185209d16be021904d0baa3d040ac90510eae40bc71682891ffa027c43881d10f2e15ec950845716020d745b3808d28922494820441f882602147bd841f209e010c8c2902104c22fea20fc15920a21d5c817826500f625d41448e231ff9021601e91d91fd205648288757205e4c34042957b00ca40c419e8ff2871b191c4c794d129c602da021c5f70d16414420f8ffd0c16192481785a50b5e010c7bd866905124244469840510621a3c8d5904f295a0e3403d441f8d1641440218f7b0cd21a3c82786811fd201ecaff90310762107a340c649205e010c7bd868f209e1a2c82885a50cd2320c7f98d2105224e3a324c64914323ff2324c68b20a2010c7bd86690d1e413c20d92391fd201ec144841f071b40c41c68ce08b5f16bc0218f7b04ca17de1198fe88087010c03390310bee106c4c640438c8640c402185f68c8700f4abd45f7a3b23fa4817803b04f6413c33485cb0bee28442fcc405133517de8ec8fe904f6413c12c807f1fe50e362d780b713360a747168b011ef60e341d885f6871b0994334841f206235fc1c68bb88bef1a2c82845af8d1e413a1d8ce2d0512037c7fe435780be02da19ed021007616b41dc8889232a09544ba90dd0c1a0a2416a82ef1ffa2edc046427b84f650dc817427b8d1e0cf413d82ae867b1a3c3018471011231dc823833d0d1e180c044912b13fe0ad219ec3b32062203492d9041259e1fb213dc68f0c06022467d84e109c6580c2248243882635e20f4c03d2bf101ee7f9827b00f61d5c817407b8066097ca888831235616842e68fe11ed201ec26781e880f7097c2e68057006654444179195048620c48d588370fde16847b4807b06ae07a43db833c84f70ec47f9827b02b2414213dc5a10066097c02b85cd05123ff450c902f1b3e02e4444889311164084658827a876310141d8905105123ff450c902f096b103482643b18d160e9e32382f509650e36180830720420b54046438b8856525a1b6c37706fe0e2c3bb42fd8d4e129a17cc0a10d190a0e013800b005a25f425a427ba32a1fc44bd41618fa2503a08ecb5d0569018e4d08c7118f101860b79269296613bc9de806300c2083c4e440fb8b5e28fc07d85fa819f1afc34986ce819b082c1c68197019a033c13d811d02fa26cc0bf8829068e1c6c15a8977074e196432d91eb01a9047613d80cd019e25dc0b081810d02033c0668161023a06020b0c0cd04f6033c0f6828304164b8c0cb8161258e522c3ca82f906da0a9c1c18b0885f30334141816106de1e5413d8977056a0be42fc428384f6033c10580cd0e4e05fc0c092e303da16c40cb838d12ee33641b9886310021b543a9813908e247ac32d828284f7033410580cf25c603d40bf81810e6e49240f6827b12ee00f45878e8684f7065c38c40f581ea082c0cb838d14d9071614c82aa81eb0dcc06680cf2c1204ac096931f068e082c971819701ea52340e2836d0f3a200412886c0838b03d4066820b019e4b8cb04812d068e0e34400825105560a6c13d93cb0e4503d61a382b5019a0ec466b823301ea033cb04812b2c16082c9718197071a1f2c2878835188a503c4b5857e833b10f45dd40f584660334067931f068e082c1c681c5076206746ee80f4833b03340e28cd7019e082c971819706da190c0ce41c5819a033c10592e32c1204aca468373033a2004773419d823a1f2c1a380cd019e5824b05931f071a25dc155865b054e09ec13e8081005e071421e8b2717aa06744bb813f0dee2d642cc8f51108e496442e41c5862e071463989fc838b1f2c1c6819d8e2e2a2a08ec3470569033e0678113022205744d980cb128d033e0898111019a065c1c6820b12ee033c00d864905fa047443b86e926360e0c39c411d871a065c32488bf041603340888113019e0dbc4bb80d100360bf408e83730bee0674a4581c512d906760ce8db70d521ab41c187348c9303340f045f78e6e4924922819c823b082c1c68197019a0444089809f019f25dc3248766819b033c2718977019a04440cb838d1452044c0688442819b033c2718197071a110c066811d135d03361c68197019e138c22185f7141e033490c45f7819e138c22585f72686049a2fbd25f025a138c067844b04164ff412887cb0bee1b9494e8a4f10011c6666c836c81f71cac38c8b16819f033c21d836f0569033e0cb838d06de033c0888113179228a2067c4e30892104c1c6897725fa1d5c05780ad161e10744d988e90f9613841c689eb0e3a1cbc39482330f4a170c4a3865b019e29a447e836101f5094e1a3887721a622ec032899304a61aa463b82d28c5b32046d28da70c5a2ba207ac89501e91b0e12c8c208cc319849b08b6c8cc3040494945ab8dee))) (q (q (ReplayFast.packedGroup 6 0x185ea1d8616904f50ec71d4821a8762ca23bbd43b0eed206ea1d8d1c900b50ec50940e9a87603a23f0d43b14dd1eb6a1d8a0e8f4750ec5254797a87629f23b2d43b14cd1c8ea1d87228e5b50ec3964763a8762a22380d43b142d1bd6a1d89d88d5f50ec3d1467da87619f2005d43b00151566a1d85588cbb50ec4dc460fa876183a324d43b13691916a1d89b08c7f50ec4d7461ba87626aa30cd43b0fc117dea1d89a48bdb50ec4ce4541a876242a28ed43b235d13cea1d88a088d350ec4104455a8762252200d43b10510faea1d87ac875350ec2f641f5a87607d2194d43b14a50c66a1d84f323b241b216fc69b0bed0a1e14388ef0d190a1ea1d855f0e9a1a3445085b10f2d06ae1fc8d78827b30546058c0718122a74103813d244e23945df89110dea13643c3934b0ec504f62938bfe814708544ef805f0146047ea1d84548147047c20d80a3063204f41948c9c827b0e7405187d5042a10fc4ef8439027a06ac14383a905be010c1f582d920161c046a543eb92ae407216fc3eb05ca0b7c4ab90f687d7023416b895722790ea608f841b01460c64194c32913810db616b808c86d7123c3b24329a4e644843468468823f106c05187d5042a10fc02f89df087204f41ce81ab050e0ca4423854112ae047c61e43298836028c0d5813d087e394c4838c9c823f2934083804305c656f2051d43b0ee21de418c821513be10e409e839d03560dc405188e9023d07be16a82e12015047ea1d93912726004c14287d50022017c10a886d023e13aca5393fd29e6299c1b5411fa87625745338f8d17c62ffc5ea8b6f17d62a7460481f91035028e09e8319042a10fc4ef8439073a06aca1d823707d64e4c3b8877906e2017c10a82af023e022427582a712ba0ca40f7829b050a28f405141ef92ee30cc4368b67149209447c6851c823f50ec11b83eb0ef2017c10a87d509be529c1b493fd02f649c40f78ead023e0a6c1b5cf8d177e14744b08c3286d350ec474431980be03aa156c2e300850a1ea1d837112ee0a1c15686390c7e1dcc18c87a7054229ec4dd4319a8761f84166829f12ba2c4427542ad86e20ab496c84991a3d0ab6a1d82870f4e31dc15089eb0c3626ea153ce931cfe2a047d94287a87629840118ae6835704f421f8602835307b4a1c413da87625dc10a89df087e0abc09e86cb0d92192c4b4413da87610fc1ce8215055e277c271808906e2017c08c84dd12ee1f5414383192b4a1a3423891270d5e04f414e8a390c3230bc4e095bb168a11040908c9d1ea22b44227863517fd04f610a89df09ba10fc02f897706e20e7414395a50d5e1f5418c91271c5611c491d8453055e138c0448119027a0a9c0f681ab1b420ab47a88c310d6e4adc4e08bd703522d12156c39d087e0854157805f12ee0dc414384530faa277c26e84e324760c642388e2b027a0a9c0f681ab2b4a1abc893868d0112046474982ad256e1912156c119026a30cc28e92b700ee29545a242878c7218fc4c5836d11da38ba09ed43b050e2a2c61794ed0279094e14f82aa8033094c413943b00321ba41564253a87600643748253055b1de43bb867908bd094ea1d87cf1c6a0ea433e89bc803321dc00c87cf055a094c482859106d60a7c98c84011175094e10887cf025e21dc86986b106d20a74129436ba87608443e78877068a24142c8829f26320dac37742ada876006410887cf025e21dc869834506be29e40fa85910d010066097887721a60d143748019019a0b2453c838114d64ecc32482ad08bd19264bb86cb129219242244019a87604bc43b90d3068a0de41bb87c3041620c40f3806900321e7440287e118ee4ff200cd43b0f861ba44bb89050b220a9400c865d137120c6a1d87c3185e0da49f142538422434c5a8825288bf0d1422f89bd104f0e040668378900b50ec54d8aee8fe71e6c52f47efa876082c49f47ed888256ea3f3d43b1c9508c620682308c1b10ac57643d1a876128c410431fa87605d4485412980920be202ec2590b9e017401d821b0b4a0e8c6dc8cc91cde25d486e88890c4a0a248dd91951056244c1e88f810c1a2d7c18f82bb0252214c5ab47d980e607823dcc28929711eaea1d8d908ecb12340214173a87605ca06fd43b01bd16ee38d876483ef07dc54785ba8f4b1a9ca2547a18946529a045c08b1fd90c96192824a8f3f17ac6054795824a33923c2c1930a02216c8c0417382e64862322c9c115a1113eae18a908823184c34584110c890e961d2844e8cef073447088190ced1df626c862b0f624b023b3c39d22751cd61ce8fb48e57449c9c88e1a871f0e3c37988048e371df43c247198e361024205871922a11c9e341844a8e371c648a0840d22c11c6620293428d9f50ec4e64079a87601e2049d43b01251b36a1d8af2844b034c11246c183ca272a1a0c21106810da63d08368871307741c446bfa876278a356d43b0f3d1a363e391a68d0301a4424466d83fa29fa324c97728761f146d844b7808a02c40de943b139104e62d88138805300a425b45f7844628922e6c775167116be19986cc86d31ac41b444b1a8762c121c4c1ed0961006600c95a4852b237c42788eb07121fcc14a812126e512d626693b4883f33bc9ef41f783ee07e40fd8a84876311dc7bb433d93624842192c343055509ee039818284bf097c3dc87bb1a19097e6b087c11a21) (ReplayFast.packedGroup 6 0x24dc73182e70dee4dec71e404d864604ac0268ef91de2375c0b181bf02ca3b920dfc40b2bc1058e0268dd71de204ac241849108ee3bb470681631dd10136095804d091a11ec0f886091bd63cdc0b1d257037e0422026c323009a3d646f581631c4208cc728803b063f1ea4791818f838615520b1c3231eb200e43d481651e450136191812b086200e446b8df3007a01347a7848710090136191812b0072235c0268f6300fe39f401e854502c63c4c32e889b237622cc444818f23c23cfc20284071e56022418f8785122d058e4bb85450a860f1429f80672c062fdc04184df1b39013601e812b0072235c4bb83230c3612547a78f1300ce020c09f816302f205d42fb8ed9004e0b9428580e11e7e01340f9896c886310c44b3897112f200ec119891a92f30c8c09588d7092a38a46f98f4f29623c4a4b8c32302563d8c4b2803b11ad259e2188967224e246e191812b1cb239346fc8dc71236495ca5588d500ce38c48dd865d1c81259e191812b0076235c7148df3190a3d3a218c3230256259c7148df30466396401d84311ec601fc3f484871cfa3b64789825505c60f140f5896d880e3caa4b3c12b0b52103448d88d9111e0ed24b2c2331ca9235e2d488d692371034af6427782de480413b490b825616a41de888f11b21ea4af68f371e463c2c0f98f4691af103446b95ec90bb37ac2068df28c1b028404f860c908f00d401c8dc2903737bc8938dc68b0715242a3854309aa230446291bb111e160a402d57b1e25124e191812b1e9e387478f803909261ea23d5c4930a8e150c71981492a591ea60b091f324391a562a485431a56351c21c8d388cf7279474d465d8a92151c9104487864604ac24385470a8635ac444888f237623140b784d509ea37ca0f9c4a308560f6c5ed81f30ac2002a30dc4870861183674295f71dc9182624395fc8b0712741e6455f8cf64fc2218c5470a8610c2285d5f10d2a22b448d8e6489c7128c30644959ad61196900946e886312546b543fd87fa371c1338e5487fb098c1308dee876f13743e6897e86471a2c19183a78c4612cca01836b8f1a15140e581d70f06150c02f90551b5e487c57843238d16105c1d341f1891a124c710412b825605647b5412b825608cc72e41e388262cd20cbc3cd00a22372095c7571dfa04ac41b88911b7210347af416f8a92151ca4f4161881257a2095c16f1ece058401985a70d1e04ac8bf8261032d04ae0b78f670d1e169c144812b1d3200440228b6300863a040a08197aa463b720b7c7571dfa058447887df05123a6404f92071ebe010c20682db076e02344f28f4282c337dc0b081f11df905860b08f2f02cb00f417c4161807a15242a285470c1210241f788a3112e55ec46e8f1700a201941e985cf1d0104ae2a485450a860a2417c8e991e5e3a1c8e78a190386182420281a51dfa3d7c1f7836b2bf5044e3d586d082231d5c0b2843d041627a40b084df0abe05bc09581130222138c02f81e30da22704191836f032e35e460e4197a3da160c0cb4323825e22ec2fb921883c7259c0b24197a3da290c44a4165841627a40b084df0abe05bc095811109c6017c222920b032e0ff4154868b08624d0c4cd898d03c6059441441e3824e094464a89c103c60c8a218c3fd13d21114154819700be04bc4d9837887fb27a49a181bb032e058410589e9088a1eb431f89e70ec6049a0cbc20b13d207b4485811102c2082c4f49343088a137c2af816f0256138c02f82a90da227045dd412b8c36228421a84450cb604aa0b7c1610abe137c4f4820b0332065c0b781650c7e17dc1fe94d110b50ff6284842f07f905be0888161032e27a410581992686157c26f805f0c7a534442d816e837311d481f416fa8364ff40b741978f3a10b4983416fa9a20b3427186d10a1614244e0839b008e10f4423412b8f524ce4232411382c2137c105811303ce10cc4b2411382c227a426f860d0abe017c105811303ea2014005881b025610f4218887110b60894284897910b9044e0b0855f09be017c0cb819910ba27a44c64111837225dc4f481610222044c5b280cb01a24ae40b8816f02be082c22281270dea19724b5d2e92c1125a610294928e0f34a46818d370e0e2b3a3f7c9770866019c3f7416182c22caa4b2c00b07b5148e0fc85228f2f0e7c3cb4955897a5432498c6f50ec919ce31586728f5724c43e287aa92931a3c630493f8ee20ea2423c60312ae211c64e42dd94ea0b7402182db01190b7616e8980924b06241ac43b19f7e010c1d88f789243246490c425d84ba095413190de9233026c04e891884bb42e412e9062867b50ec19e42fda8760bf2141d43b05052466a1d8b2c80c350ec03040fba87603ea1e0d43b0781244ea1d8c0c837f50ec0df454ba876152a488d43b1a2d242ea1d8ae4895350ec2544907a87629b236fd43b0dbd1536a1d854c854750ec151463da87618f247ed43b141523bea1d8a8a91d750ec64745d9a8761762253d43b094d23a6a1d8b9e865750ec19545dba876176a252d43b094922fea1d8aee914350ec47e4895a87624822e6d43b0b990296a1d80a490d750ec506485fa8762cba1c4d43b07111bbea1d86ee90bb50ec5e84139a87604e242dd43b1599214ea1d8c2e90a350ec4354849a876393a3d3d43b0f4d20d6a1d8e46861b50ec1864831a8762942414d43b1601)) (q (ReplayFast.packedGroup 6 0x65e79f841d09661a2c1b58646818b10240b091f31b71011e02c80610142104c02392191bc5011e02c87ab00c23ba40238e49007616b4209816f113e46ec3f888391112383c0629495045e04fc08294d12ada3862062c26504c23cec50e8ec680c31eac0268061018a375c0b7889f113220e4452819703aa3be41438ee5008e38f41758e8505121f7c2e68ef485d71eac2a38e230c3e399cab082570fc50a1e2058ef083ab1eac084847a832f01340cb85b70d1610441d341978f5601840628dd702de226445281091a5646ec47c889f10721fc43c581cb03aa1e0c77c95e91dca011c71e80330b4e065c77a88f104ca52549df94dc832f01342a285430c021a3c69782871a610426202841d08263be4af48ee4818b01843d5804d1242101420e84131df23b94af488a3112e1974a378e6716d23bd2030c109080a24840cb8061009a1a9c36987290e4a3b541e28def113e00d43f882eb292a031409f8e25008a5112175d12107f9065e030804d0d4e17942cf85cb28de46ec47c81970da6448437b87290be20ff471c8f691ba5065e2fc8108821b4e44026410980c204342cf946f224225dc084410d821a46ec4448db90c122592086c5490a8e0f3402888dd0f09018602685490a8e16642c085b10b7e01840848197078904262a191bb000622246dc891d1ec2371c7228df90d5a04240e48413036e34c4107840080c3018402685b10b6e3d8c2068f5480c3101402685bf0b6e15ec353946f237622240868e591c1e0bac79580a123da47d40308501085e123c6938e29037a4ca2175c4071eb10436204840d1e460186a3791bb11f2222444f88390fe2172c202804d0b7e16dc2bd86a70f16072c0ea8783085a47b48fa8e5109fe1404217803b1c1e1564693856100c221744788f6904ca4efca4a40618f5a13ba02cc7ab00c2043402c8e0c821b0bac23680611dda578c45b88af1016225c32e8e670a92151c3428ef508e60f3c2e5813f1bae0f4c0bc83ed021a3aec1708e3c88e7197473385491dea0f3c0438dd685d7018402c849508f23bc202cc46d00c23bb422683c708e6039c45788970cba399c02c94ab1bad016602685490a8e0164a2983d31dea17141754473808a03f402685450a8e150c74d883f01da2dac8cd93f3093a506c0888da888db018402685b908da11cc24a8f111de116e603085470a86186c4578897118619743d487ab1c1a399c0958dd70b7213523d5c05500991ea6457889700c2013478884608d3f01fc6eb461b80c215242a285472bc6116c22c800901c215b41e9889b118a151c2a184d5027e1272303cdd11bf91276ab68495809a0c7e02a8e0c80c315242a2854700c211bc18f845b08b2001430d431f8a92151c45788b3112e223c1e583cd0aca1272030c31f08ea3d1c18f847508fa113424a80e7115e225c0304495878e388402685490a8a151c0228eab044e20fc0768b6b092a4fcca0d80d11b190c7e18f8889237622b40b7865d2bc61a7a18fc5450a8e181c18f45698ad20eea303c8af112e05bc32e86070d3f1a7c030d46f0cba01343c287a90e4a2da40308dfc8f533894a558e7a8f0b19740b78dcb078a1a165b4804c8c0f22bc44b865d02de01340b1869f0c0e37bc5b48dca8c0f00e40b188af112e1974303807f1cf5181e32e807f0c8239f4a5e86068c8301343928685252a10743bc86408d3f379c03f8e728c3700242b494c507991826a66804c8c0f013432e8b691ced17362e686008aab12242408e2087a3128ca84843307a114fe23e95e288f711ec026453ba352039a285d1c302225242256cecd09023b4224ac4ad2335124e033927e89234fd42ac90a8890f11e4af144838ee21c8a23dc68b0ef2191a23bcf131eb23d3c232c485025511862a4854702de0f346eb805129f110c647a804c878b51bc0b78dee863f116422d8569000a0eea13bc235009909d62ea94770099039e34f80e708c107ce2cf83ba83e315142a1848f00721694206916c837f101434a416388ca37d2026c757009904ae2a38543029235cc0b7404d864604ac0268163037e3be4778848309223bb470682331c7a07c4417827502ca3aea0f8d1bf031e3b9420595e8837f058c02683230256123423d81f10c123d6479b82331ca206fc41791bb237e05bc0b08f0b03e63c8a0dfc2751da205960b8952682c70134191812b02c616a401a8165046606fc18f88d7031e3cac20383bd04ee224c41c8274863f058c026803502ca0c8c18f8f5884ef04ac19188d70d9a3b620b2c163009a00d4191812b0a8a150c0b284310f5609dc8df88ad078a57c423b84050826242c8f08f2b09263d6479f8893111e57dc2c6883911b23a5c73e853b034a2c6472c8257140d11de191812b0a92151423b88d71e9e3cfc27184a31e56101cafb83ef13c23a5c30392fd08ad11de1918f591e8e3cdc3d484e31e4510c60b1804d006a04ac2d48de4878b0c8c0958f0b11ae3c4a0dfc3230256394446b8e5882cb0c8c0958e2111ae38a20b1c323025615142a18ef91de21d840df8ee502c623540b2416382560c8c77c8ef1037e3b943b085450a86058c0b2c53d034a21b20b1c12b06463be477881bf1dca236c48f818f025646ec1918ef91de206fc7728761009a15242a285431c1a058c770842b1b12361c3468d8a82c715242a38059079e0f4c77a85c50ada) (q (ReplayFast.packedGroup 6 0xc00584890a8e150c0a4807909aa3904462888f125e449c787400b80020134005803180aa3b82014c97700a200f43068109004f02043ee81110fde110a005c7ab0016190c6eb400b8f56002c13a8ef480171eac02680310f56000caf58ee9004e002c1918ef8804f1eac00181490a8e150c41b88c709aa1214778400b800a23c474282db0cf5001614487de80070134001831f0006002c0de8005004645ea002c1bd009a00a40de8045009a059c109816912ee4ca4002802701de3c4404d4005809a3c440028071009a026c09386a70ce24972005c003000a12f40308977010602740db800b0cbd0276001806112ee011425e8083010212c204dc0451dd2042445388b301ce466c74d4083809a026c050809d0a3a4ddc04185490a8a151c2a18509176236345758da9087a158c24d84391b561f1c69289e1267e36b2041c04d26ee15142a3854302221bf46d44061809a070c014cf11008a5114a978a091dd23a6c29d8108800b00040268f111dc1000e02680030d4e0014022925d0052018404185f702625112041c04512ee03bc285802680c3084c107948e805303bc0308029037a45ea030c97701de0114000809b01a2009cb00806b09023c2a014c02903ca1b3a014c04d0d4e497402284bd122214740e1802880b322748f98160800b152400285551a7100160008e11085638542aa8e21080e1a52001c0010a8a151c2a180031c323844237806100a204fc02c84d5000a31d446040618006386423785470a86211c0418e2500c216ac26940838006370c4238e1908de0164023814d1c11014603394b2808f01342a28547125e22248ca88ad08b6039c0708e03291a0bbc17d8606800f16c42ea85fa8007000c4bb804d000e16c4041813f008e011400085450a8e150c7078889111e46fc45688c511b2134c37b80511e06175407485fb124649540cd843d1ab101462a485450a8e116c22c800d01c215cc34983f7008a01342a28543277a4ad40d2875d0a7a0be47914007810604fc02380510a8a151c79d846f1c1e2224456800681d325dc022801d022a01bc00e8045036e06f442f4083808e00ec02c816f00f3151c2a1952d1c1d01662a3854308de018426a404780a212f400085470a8609dc72a8e411c92175423780591b8e00d403084d509a604fc37b8047252a22cc72c888f297a3942030c5450a8e230446288ad111e15a422c4059800209dc720804500c21fa40338ea50d5a25dc0b3843301d10146028805904ee3924030846f037e1afa030c00104ee124c720405980760164028859f0a8e150c09f816d0d7e10141dc888f118a135426d846f0e0a3b1a02cc051008a01e404140518a8a151c2a180511bc611bc13b8dc71c1e222444788ad118a116c26a80e1027e55b2028c59f0a8e150c01a80030776223c46284d5027e549a023c5450a8e3924003c45b01c255b2001c46f02dd0006026854700b2011c000800700060f148dd888900a23ccc6f18f3b00c224bc2fa8e1904ca08d4724405190460142030c003000e0004244812b02c637ba028c003000e211c0008047078a46ec44480510b3e0eec2aa808f1c3901460018001008e3d2c7128def08ca3d52001c001008e01641e3804d0a92151c03080031e763894353925d1846072c32e83cd079639ec02885c504a1072e000800312ca001c0e591bb1112383c2408f548007001ca3791bb1112072c02c800304663924707816f89023cda001d46f02de001c0238405083a104c001416f80c2075401e804d286a05bc6fc41d5800e51bc8dd88f91112172c0e580611c1e12040eb81d5220638820ebc70504c6493a0eac007008e12b20e5c061007a001c000804700b23ccc7a58e1d28de08cc8dd8e4d111236e4202816f8d7e5112030c0070002011c0308f4b02c6023e2478f46810f3d3c0478e8e80c3001c000804d0912058c03094351ca90186003848902c600042d68e0f0b06222409f91bb0cba021c73d4031a72238f2003c7ab008e3bb402c8ee91de2001c6eb846510463832003c7ab00023bd4a378899114a183408492188003011c3d5803100023bb477881091146225c32e84611cce3834232869e800300c4209841d080a011c0008003a376222400180071e3d000e44c88a50a921514001856707dd001e7958f230b4a12041da40018062104c20285490a8a151c0b7865d079a0f2c00380010aca0ee444491bf07e2377c03f8e6c8063013401886870b62157c709830d07d617f2018c1cb00c200c405b81d51be500c63d58ef902de46ec4448899114a011c7a781d71e5657dc74b8e8714b2011472c8e290b5a00c20ebc047078e0be402284771c51072e03080591e7e1a1c218819680c317943d5805903963ba4030840d1e6d072e02686a7039625dc31185b1008e0f1c0ea94b5122e2024a3d925b0dd64eea0eac04d03aa31dca5341d5a432026c04e87011dc5072e2f280610396102420685a51bd605bc8dd8889008e3d1c0188f231c4202846d141cb809a16c402387ab0a8e150c7768dd702de226c44c88c5114a18340e58da31c1a052426d86f72515072e3d58dd70d1e1eac733816f113e20e4023844b224e38f42d381cb07fe1f1c7ab41cb8066095c8bf40618f1a15240e581d70f06150c6988d29087a34cc56787ff0ce9011e02c87ab00c23ba402680471e36065c06293911c91) (ReplayFast.packedGroup 6 0x35420994d081ab1aa41b982d3059e007401187750ee20dd40778dff05fe23ac477811d054203545e040ef8d520dcc16782d302660dd4077808304a60c4a077c3730d520b4c01182cf026620a40768f3d06ea089c1848a330b7a0ad43f0812681db0a6413f40d58cb20352074d18d2b4d039e4bb859281cb0dd4068c00b0569031614881170c9502ce14d82808003000414a409d80024dd204dc00103b1023e000878e810f000447940838eea24fa03ec2a50ddd01e618b8cd527fa2c8a02cca1b104d014e2768c96809b02649358d1315924f1c9ea88e1039e4e5a023cd6315ae2e5468687b526a2073ca6540318052358c5ca85351a8d00a67138be91a99009e00586a50da9002e4bb86c90d96164c241800a801b05740b486ce80171dc434587cb0d9625dc36485930ab20ea448286e512a200344368621013e28645b393d3001500363e589770b260ea437289050d1600345d9841303d20782006c6e5001a02bc61f8985120e0782006ca19013e263490c800b9b82049a004c3651542123c520901d04ca3dca003c2ab0cc60d22001c1bb0a9500060008275000d0006026800100064e44720400380023c2c000800700063c1c02687250b6200243888f02801300040018f07000e190478992b71dc2103402687250b62324c44488ad01ce48d474f40078002013400380310002001c0018f070012002c0b28e1080170024000800700063c1c0268f0b29861d743bc81f11e25002600080071e1600040038ebf1e1e009c0868e41001238442478b5a8013208c00080071e1e009c0868e411e060024005818f1c21001e00680471e76009c00380291daa3d5423a810d00e60ff42a480830d2a101c793400d80a6011c0038029004e1524132808300123c8c02c81591eb1002613280350a9215142a3807908ea24bc4eb88891126222c8df88ad0fe246ac22d8459001a00242b9856d00fa0fdc92783371d85020e2158bfc80f33c6c02c819680a7011c0038027021a15242a285471caa3924728800b08ea37e40228d39145a350c6a283d508562fda023c029004e04340018547008e393472a8e390946099c6004047804e00a4039810d000601e40238f47000604340138073005201e42a3805280f30c9c2c68816808f00a40018547008e3b34029c4a31801011e0038003009a011c3d0805321ba0b8416a8e1d0aea3a9a029c003080a101c2068f1f07163d3a023c00701de03e402382e105aa380a023c0031e9243742478405080e38742718e14800f00a4013810d009a151c00387ab1dea38f475d8ef104ca011c77484a30f4216342338e6727823a6c1788be6808f1eac77a8027021a38f413285a100523aec0238e0d00a603b474d82d501ce22d447840538f561084706404785c2051c072847928a100a6013810d009a011c00387290f563bd471e923f1de238340148ee9090e22dc4588839114a23c43ef810905b63a6c23d94d11df213dc1448e84808f009c0868003008e3d2c72680531e6601e423a8f4680f3000c799800b1c3a0114a93813f02d205741f982c70bee30dc7394053800601340298e1d008a4ddc077944522f604c40b481b712ee17dc17c828280a7000c0478003125e275c44482db232a3a9c41d86b305de37447394047809a15242a38729247e011c7aa8e25091e014c79d84a30f42361427580f7086618fa029c48f021a395401380350a7e22cc4478c93297a10142038f6307163c9a023c04d247e1ca4013802900a6002c7108475008d014e013810d1c32392479b8265091e3f840ac8f3f018a0a2478d8a2b1d1900a602685490a8e128c3d08d3b09ca13ac00a8023087204440594027821a000c02685450a8600a401380531bce371c043923f1bd6370c24789dd111e236429c875d2985014e321800300024c3478340278052000c000804d0a8a014c7668dd31d7e019c04d891900a23b4492b8ec3004e05d4704841d07a2123c76c8ec72aaa578a029c02900f2167c0868003000201340298de71bb6371c1fe8deb010620dc448808713ba324c2478de30f4a370a043c0011bb637ac202885d080e0e2c6ef4083a332122c16a8dc30aea373a029c02900f2167c086800300a639341318083115220e424589131c39020e00180011e0e026c78f95f702c2021a029c0010c86014c6428e1080a701e408680010052190c7208919117220dc4488053091e3c2a029c02900f2486c029407980023c3c3218dee80530434000804d000e01e4a1e8ee11c7a019c028802924ae05e44548e0d1d7620e445c8ef480f3013402a8dd6800f000c0268eed0b7a001a030c919004d002e23e92c3125d001e00192bd1dd9000e003809d0006002c24480390a8e150c030814909aa231444783bb0b4a01e47b192731ca901e600580030072122403085470a86052426a88c5111e0eec2d28007224e056472c4061800e0274041881a800f027404180610006002c244804d0a8e150c2d680791bde16c40688dd302961a3c4ac80071b961bdc0a088c909ad034606880798006002c244814900f1034604e8083009a25246f7409d8106000c00584890072151c2a181f3013a223c09f8149029623146e983f509a50276001800b091200e42a385432a5a07ca013c97700a200f4013409b8142078a041c64300c300040308ddb0006002c244810d1c8213d403c40618002))))) (q (q (q (ReplayFast.packedGroup 6 0x51a44e284f12976405a0a0c15d202200d406f8fed04ae05040ac901e828308a48088141112620e40a6814682bb1a3c03980578a0a0782002c6b500e640440028ff701be07847f68127097a109c80f814d00ad00169c88fd700e6001480f81e128b21c8438a868b1041001601a8141267600120a3cfd72022234c86e828902363fda0a0c5a507720eec0a0814720220536206901a828f010c20283be82831ad43ab8a4c825729340218fd720222774446920d021e1d8480d411b85ba03b61ae8457013e162c07682d310a600544c240f98d7a010a07ac71701061b24365864a818f031c08b8902818f3e0c5a98f6c80e3178403886ae81770dd419740b18f6202c449385bb0e1224ec3c4866e81631ec4487893927f501ae26c922d1c8501a60ed958080cf2db45dc8a9917ba2f7c20c8bd880c31f1c99a4059842204bc22840518b9e0912024c8df11ca21bc3fd942306b5009e4bb813123fa491c0bf806723d60722012c1171fc60b9485b401b90622702006cc31195218ac6524009aafa0a244a54007995a3b4a001c68f003600240038233001a534405b898d00061a2c3e588dd0886078421b80b500920114012800b0bda200438b872300a2009cb07959b254613fca7d405191ba0784192829d0255009ea6894a7131a23741198027058628ec4b9857e804f34ac6268bff1a9a18bcabe40258f963a2c3988cd72be6143c3b286e307562ffc6228c9c8037002400687268013001c0068814800f08cc00680b700061a2c3e5897700121cbc3ab8f090036017c08886830e5a251c15480070fe653da00dc2330d160024001800d0eae3c244c684430e4e10dc07c871d0e5e1f2c4bb8835015210bc0a3863f075e001c154832480131d5c0068921131a049c5e5800d1242049c347898d0036002c034868f0036002c15488010d1e1a2c3e5801b0e2a002c0068921024e263411982510032046c1bc8845112a0cbc4db8008803700344c687cb0e6e016449081268023110c04491eb02221f72006c00d06d2106c008400d8036002c3e586830bda1b54001843f0d1e006c1b486830e461ca40128051004e0aac14e800b0af23b9c1c0800d2c11014601382ab053a001c7738050804f0aa41a1824d0af2009a012c7230e2e002c1ce8381015e02b401280cd29ed00964bb8349140a08ec063401b86d2106c00d80118022049a00dc39d0006106c209868f05561a0c00d83af0d161f2c4bb82330b86289c0358025134e178ca7b402592ee1154012806104fa23aa035c68b0f9625dc11985c3144e0aac1d794f7028209f44a885e280c325dc3cd87f31605006e20d8413087e1a3c34187cb0d1608cc2e1894705520a7414b89a70752006c00c830100a1006e3e5868f0d16106c11985c30826000c21f8683128e0a5c4d38731053a0aa400d4051905203ac10b81f50bee0d9c1be81a2803712f43e58349101a05dc194815e802301fc34786830d2210fc001841312ee078400880af015a070c4df80508023004438a9391001603ac5b3811f11ba006c0308069900247e2030c4e7097a0aa414e8217094a24cc28f83651891006e25e84e1003249c4a53824b0a120aa428f8060802325dc39987371436016452d86e90fae004400d8093137e02c2030c59d009a011a004cbfb1a562cdc0044051815a02bc21d875709ce19544bb802d105201a414e8bf88007000ca68868f00a202ec030806b0f9605343989503001620041ee84330016200407a812b9dce20a207ac781128d02ee00180b680d7000c05b87cb13e605341d48b030e62540c2c3874f0eb203d440082a90c920d248ed83de80c301443ab87cb13e605341d4806101761f2c0a689f30752000c1ce806a81771a2c3e5897704661784aff841529c23c2405d814080c3000c0308757024e4c142f0858d095604ac037c829016d01ae438811d0556079c0ef80d30dbe110a028c00300de01ac414947880071f2c20d843b087e572c0b08051062e190c0b1801d00061cbc394815d09c221dc0b889ef068e216c28783d913822ccc62286d882bb014421d816300d601bc0ae83d710521bfa0aec003087e139a001c15d000601420b1c7cb029a49541ee81630e62002c40041638f961e8c1ed84ab2b9613841ce83491cf2031e18b8a8306f2031c1bb415f862e1b344e08c2680a310ecae5841b024e3a94028950909c2057a0b0c43b2b96106c25e8161024e3a940af4161897a000c0aec43b02b9000e21d800b073a000c1c0415faa0644ac093415d8d1e2652001c0af015a28bc4008002829b1e6c37385d88297183c49441499c161dea0a3c3a90ea22122019c0332a2505064bb83790fe636da095c4bb086606a208bc2e10559045658a8c57186a36cc629409382be05ac2fb8977012612dc034865e821b16a4ac240b38166186401180ed0f4d04263f282ae818f1d241b98b510e961e443ce861900460a146ff8a01080a1d341558781080600548ce91c7059e0ad433487730ee20a4408b805f0eba254c1f3845f011212f420d85c3138200942d186d9109a17144a58f9b045655f47c28cb7043a18ec8348631018e00e401a8f7681ab1de406a40f99af2251a06ac0f906e20ad406a86830105035606a8b6701d61aa416880b705fe0c2420d88dd024d03e635480d501d60b4a07bc5b109e617fa077c59123f10356354837305a6) (ReplayFast.packedGroup 6 0x29c1ba80cd042225dc6a480971a0233fc563862b040e4bec28a852b19fa34ac0cc8b0f043e0eb40fa821d19f1025e00c8cdb068e029c1ba81c31a9225dc0848c1f18362a7c97d8097015e02b41b489be8213029c64e83470386033400c82110f9e08ac18d82b9063208644f5812d11d241b422491272722288439987130211029e6a480a700320d1c3e78a9316e62e1c5d587bd040e2dc40a6837116fa2e24115831b0446238c2ae84bd044d088e15c886110ce0ba49d786b513862e9a0a6cbab16e62ebc31592fb012a147c1bf8113a5fa4bfc1f183c91749029e15780a7034a4ecc1118ae91a923694976851f03fa00646748347044a36946a484bd09c2044c6cd83c70941029e9d981a5068e08443e78371044e0534224866507ca30ac33284e100320da4322822d014e49c43c091c3253a0942116c85111fa0422113c347044b0da40f04223a766351c6a4815f189908760698c7c8437046456580048433070c92f421780be04649d28060807f1d7401f42038cda080c54a414d829a555c33c86e50eed05363e182af029a185431c860f0c261b9c1128444829b25dc157820f0f860534399898b016d05363b7814c841f000c17a41038232040c00241f3873a06fa026c21309be5092023c031008e01342b58b8a80f701ec89f41f18b7e2d820f4c0e50cf905ae297816a80db01b43f641e7899635320f2d1b704e5078e0e19608814f1874053404184224aec02041df861624c20edc745070d076629b91ee8293195c3ce87c501aa05220b8d1c718c5023616e808d05c605c20ebc4c918d618a462d41bf86d21d5c4a787d5042a0754088836f00be0aa4093805b023606fa0eac43f016d00ae19d85eb00560e643c4892c835707540eb837503aa075c02f81d91836144c60c805f18362a7c6dd874d17e61f0415a82ab0f8a196c1d481ab26a202f441441d983aa075c292805f1809075e605853117fd07565b7853317fd072e04f88ee839314dc9c041bf800613aa0dec29d0dea1aba0a6c7c3029906a619c81a8836f086c1d2419b8f36066a0b6c297054502a630b80a881e703cc0b640238026008a067c7bf019d00ce01d803282ef07b40bb41ab8d560e220c6c553031906a610089ec834709743aa419b8f2612a20cbc4a50651063e0f682fc82f301141e0417783ba129a0bac50f061203220b8c2d905ca3f52046c043011a0b5c16e416f82de41248158475207905be8a3848f22d105b62578a712b3905ae9ea93c7039e25bc4704169a5ce059e965940a82cb081c98941638a524c2433b855682c3573c5ea415f83fa14bc31586730f0e4772011c023013e276a0aec2e505c63f9a0adc5090a0e07949e1414d8d9626b20a3c79b14f222fc18841419f5a3ec4206813982b23ed2095c7b10a45046e154836f0dad012e2778020808301040c080690a810106020804b0301009e09880270971032e11a9435030102665e38099171900fe3689355008500863ec8faf00fe1f647d7822d219204ac84181592262169c09c912f0b1200840659113007e234c33486c6819708b43ec83c31f5d00860959083045a1f647d781390b12056401092190836046c889403f8fb23ebc1578c9718ee47ac0a0803f02b6032c25b41418fb23ebc15a8c97042201a4483413992ee1a3c044894511da38ac63b91eb055e24d44a888ef07f5008604f802082571f647d7822d25dd046e8989083004255cc002912d192203b44fb410f985a127c5fa406d8d1e01b478691c9192d01b6087858f00da4c3c14f833c821f3c3404491c9021e01b42da8b6318622f5459295cd0d6d044e22481ab0895043e2eb806d04a20c1c98791c9053e044c087912705b9044e2eb82230272044a087c5d71d5a01b412881332ad9043601d8b3a806f00e401b8ede81f748dc27940cf8f761ed46da40c987520d8430c4097968e2f8461485311835023e0e0886a811738fc1a9406380c6268c633405d824e013c7c6405b8ec606642ed401789c2496a002c15900b608cc00b87572022173480e805d000a3dca02ec03d2af601fc02e901280b71d5c80882331fae00ec80d901f081a010c5268761021a224c447888d107223dc9068097021e3ffc7fb835d023651048cc846b052e1bdc4a2808a802f016c80e8757224e3f5c00b83691ee5016e80d875720224064240901f081a033c07d86f70e061be409585e70bd6016c4ba808e80b7407c33586690c4a016c047d3911fad016e3ab9011203e406c20685a5076a22248ca83a31c0e08641448f4910563fdc0768fff0d3a0aec047885501923fb4523823f00b60a4a064c09f11a20a5c8c880c904fd04ae2069019090216941da888d241a4e447eb87b919923fdc06f8fec81f71d5c80c901b2022120406780fb0bca4924001901f081a406424085a5076a222c8d5889310724e447eb83e11fda04ac1448ff7013e0a5c13f82b107060d8c350879682571f7c03f8f7281f71d5c80c901b202212046a540cf8bca010c39b949a80bb407c7f6901d1fae053402e401782823fdc0ae82292022005c80f814d0255005e3479011002e10148f39015080e406a00bc68f02ba010c80885ad006a01cc1dc888f11ee051c00b825703c203ec7f6875d0ee64844526833d0dee033a0a3d011006a16b41dc888902823fdc347815d0452437416e838d203646fc8088417202a)) (q (ReplayFast.packedGroup 6 0x154c1c98331006215aa098c13115b9085e3b4856b0a4e23fa101c39306623b5c69e80c312d107fe69f8d3d198a34ea0d7c20507260cc41cc88830ffa06bc9bf8d38835f08141c983310732220c3fe81a1040a4dfc69d837b193506869bf8d3e8263302c098832d195104c60988d37040a0e6444187fd0342358c3298d4c834310f49bf8d408263302c21d8d4101861b745a7843f1ac606840988d5712b63532098cd41101a04c42708d4d2b9621dc671832104aa15ac03981e31c4d06861028393066235a41cc888311ce068421f8d6303ce50220d0c1a11ad20e4c19881af1ac6079c76b41af9816044421e8b4f0dba030c6a041a19a6e2e6c0d085331a990686102839306620e6444191ef173503e636d84c1298103d60d78ad0808f10fc02340d7840e07fc11f8d0d02222cf2055cd131a222b2419880aa81773aa49409356815734344a18d06809b2b3c552862f15b9009e6a4802716963294082804d0156035c0e180048157013465280270342086a025c0f71025009e01393b30095009e02580ab1abe03e456c8d49017603d45cb8529004e359c21188e1103206d465240279abe352407c80f5172e14a4026804b004e354c06b837119ea00646528cdf24ce4c5c9d740f981ae357c0268b4b0406086c6a4837506de329407c8d668407035c6a48d5f16961334aaf40d781ae32940d0cb4b0666301a07cc4b519e903d66a4804b041e359c29380cd19ea1d1456c820701763a4465240d7994a012c603831b0032337a013c21109c2009a05dc211009601346a484bd097e354c013c6e7004d02ae1018d0e809735940258ca5066a301a051c0a3016d012e0258b97009a35246528107029a0012025cd491aca012c0888d5f099602ac6b38375161502ae6a48d65009604446af84cb15b2149c4b192770e8a343c1b78cf480972d2c952804d0096359c6a48ca50da2070c07c404b8176017c025404d9a9201346af839d015635942658b0a8157329418b804d1abe0e7468791771106239c3e08d49015617045a540ab81562e5c18b804d1abe0e74687917710fa242444188e70442083c6b340ab862e01346af839d1a1e21cc6a4404d809a1f346a4839d1a1e02ac0888b4b194a130c6a984dd281d02ae5cb804d073a343c57b83171a9225dc652838106ee15446ad868d03424bf406a80f501561daa026c04d2a8204448d9404d80be2e5c6528af7062e35241ce8d0f0aa2356c346821701aa2b646b283171a1e0e5c44187fd103e3524652810706f6035c6a98073009a0d32110cad90222357c1038d4904421db43a28d65019a33d2133c91927a5095e0e1820b12ee2c3c0bf4255840e4e1c90442538662550a128c35d016509368f593d2802310fc21e8010810325dc663802d0102014a101cd5f049a2e5c1078d67040649aa126cd5f24d614a46a441db8dee0e4c1a98111070103feacc8205062e52fc43e890910fe249c43082ef146e28d46028ca3049a49442ca81db0e361d0439f859b0bd215dc42c80ff0456314a07fc2ed05d203fc162424d99461eec18b8031049a082c0cc89e7017a25a2126c24d1a8e146c6ac424d8d72250ca8f8d44848b2e645c88b95098a233211fc1f9040a2e2a11ad3b30836112a117cda10ef5008642184e5004108b612a8fa0844f355423394ec8447378476b421d806249aa101c5271a9107a607b873883af517401041538386047a0a6c42107e6549a096c5ed2b6904963478e2a82470c342db849082271a2c20e838c821f201c844410985c20b5480640f9820a03e2081d56902a503de4a2868f0e3e16c42ff80f70ee2200202bc94900ad036e06d820504122aaa06dc39511061ff406d8aad155609e455440c1821e001201bc0371fb1025e31890e680af1a3c02b4095a38e260a000c103014e025c5a281091a92000404a80c116fa2e9c57d81252b4e238c4088b71020301dc65f40c1812e029c0848b450406040c00080951a9204640608101197a131cad388e50ff639a433040c19a921ef45a280c1062e0d0c4cb8795182e18d465e40c1968a001406084c70a9e2c8465e40c1ab4e238447288190ff64abca384095823202545a240018212025c08c80a7168a000404acbab198204041ce80051642306a000cd49014e04240818097168a080c0008371012a4cc46a64095975e2dcc97d862b012a044c28f400182322e3c6a486e70f9e048c1a18abb10d247dc25e85dd056e569c46f886f19e20624492873d0f0e0ea43328c7d01820002091cb45025a321c66981230c6a2fb2096cb4503123274080812d103a01dc5f2412d968a040418e89410009040e0848097156e04b41a1810316422a7a096cab7168a2b0c18e8941020504260848a9f02122a9c55b80971a922c84115836f06ea0e74574812d05ee28fc70f9273029a555c4de414d958e2adc56182cf057241b2096c62b073a0abc148812d2bae01cc8939391247226f451087ea82970f8c1e4412d8c563ed48ec95d682132ffc053820f012e2d144bb8077011235345a28d491d3a351c64e8b212562350c37387cf189a18ac09681090bca2bdc0f48e1f14b6052a096c651045609b2053c0a71a9a04b421c8d391a92025c5a28ad1189a18ac0ff87b10186360448a87fd11fe0372096cd49014e025c32381d7011223fc084cc9d17fe2c8439a40a781460d5a04bd3b3189a) (q (ReplayFast.packedGroup 6 0x17403787f71032340c04a808b1a26310434580990c5e08cc7c7408b967a017c045409984520964abe8009238a1c6204acd030d163e7c620862f06ae344a037c23906023b3c63d82490d0201ba02ec011159200bc21e8d050186035c5f7804d167a01dc06e87f91082022421f832f191a1a3c02e823904d208ac620408b9716341c29981b2809b10f421f81f31592340c68281f301ae04445c5937f0fee20646468d070a6606d2017c04d005e0c5c00c833104221a0c3e9812f06d2060c45d8147110e0ea203aca9d16de05ac602404d805e000c2e9402f8022022c5f78ac91a1a035c0178b3d00ee03540018d10805f00440458ac901ae343400c8d11191a00bc68482790d76341a017c011011631040268c8d003202646768d1104be2b2406b8d0d012a1c040cc8d0b0e8e00bc05d8d12805f00440cc8d0b0e8e06540c981870de632345f7822b1592035c5118a1f0f8a0e3c34181450a0608e416f8c372b961664017843b1a06144c8c7932d0ab613f403a80bf11c6237c1f4884110de09ac1ac85e9057e0af491540958de62fbc620818d191a08ac00c81c306f21f1434182ab07520a743a48689012a00548ce8d070eae429a04cc3730155022e026808b073a0632045c003009a0e7408d8052809b000c04c804d01162d246028ad700ee03643fc881115ae2d2403b8b952c0a053c0e6881c8133013404c8b9901162a44103844f15f2035620f8f048133026406a8a8715b63c1426888e3102203d441288fe81eb055455940d58132378404c81fd009a035407a8b4d1da623943fd935b05522c7a07ac07718123c1447287fb26b60aa45e740d583fa001c5a681631a950266026808b842204bc1b484b11175018625e8224809b00446868b8b0132013403087fb11ca035412f808a81ab00443748345029212f46618d0680c300446868ac900c2502c682408b9b8a2d52030c011171601346868ac90876340ca3881cf0032097c96e404d80222b245f78b3d00ee03640088b3d171634345648bef0ff2204464695470b5d00461c980d500220c5c026806103ee022c6028ad7169201dc37d80d88117022c21e8393009a01840fb8011062e0e5444187fd03ae0362045c43f0726013403081f700222a4456780f506a62a1c18b83930dd22acc1ca8883103e1a0c045873b0e9a2b1456a85211bd103d621f8acf150e2a443e88add1b9a14dc441882d103e2b5407a86e9156637a45628683108903d65488add150e03d456d4061809a004418b834501fe04c45488adb156607ec0ed806115a22b4c35d80f8826303fc21e8011068a0c5c102813100c206bc3dd817080c3137c0304131809a0e4c1c040ff80220d1406a8ad71ac204c407f8d62826300441a280d51946351c3e280d5009a2b5c6b08011062e2e541c9825f06f615446a88d590de61d341d4865904110136008831701aa01341a28111038635846518ad7040a52fc44188790262196421d8d3102ae358c3e2837319e6351c1bd8d510de60ea43a68d590a3213ec2269343010627020abc111068a35840ab8ad682630354026811115ae0e4c008834504be04bc18b8d3d0ed201cc0f184bd0261055e3ae80ff81fe351a098c1110726097c101404d80220e4c010c00306a5004606a83930d16068437b87bb066200441b4818d004210fc21e805f0bba04c40ab8a87040252fc43e884b0d1e325c552804d097a071c7da911f22761f6c147415782ae1eec1c986f7066225a20abc3930dee0cc410294bf10fe204402f843d03a6030c5a18bfd00ee055c267819c8043301456b82c11692117403b86dd10fe074c4088157097a325a008c39303421bdc19887bb004203540ea932b02f20adc10294bf10f621bc0088b95039208264e38d3c8393081432c843b1a6225a40e781c91ac61f1439d83a919e61cf44924011887a00446de81ae83ab0e4c0d086f7066203540fb94bf11061ff40ea8c0515ae2d247348b9483ff1d5c7d641d7a6fe2d0c03b8bfc834306840018ada8343081406a839300060cc46b0843d02e31bec0d041498f965832010c0d50dd20524097818d02f200840b88d6082f306340978ad702e310fc1098011166205e40c1402187261ba419886f302e210f4010418d825e088a0b8c6e90f761bcc0d7414987261ba419886f309d61ba437981d681ab05c406a812f044605220b8c2171dae12f406a821b047d035600182171dae12f42b581ff0aa60e4c3458209044205c432d845301aa261c5d14171897a1f142a9873b07521d345d4818d1322476c21d8170847f085c7948ed684431f141b986831bc20ea43a484bd025e078c63b807f0d11082610487c1042e0e6444188e71dae12f40ff85530de60c0c18293ed110206bc21d8b3f249609141b98c6903c647ec3f2414984121f0410b83991106239c76b84bd03fe154c10d81490de6220412281af0cfe10ec59f4149897a086c99582210592052439d4221897a2aec5d1421b8d1e2c4a10bc393062e0cc434786e9044107fe10d8217025e07fc18b822386d208620ffc217025e086c3e081310412154c1cc89891dae000c44184bd11ce078c039822311022cfc3b4843b03fd088e10d8217025e3b5c25e81e30c86308a10bc5530726085c1988222842f1ba410b83170d1e08864aa9502842f1f04098856b0a4e2624695843b15a2085c69c421b8006) (ReplayFast.packedGroup 6 0x29e00180a68003000c000417d800635220bcc003180d05ce00182f482e3000c62a40cf8006033a0b5c00318c9019e0018066801b000c006413d800604f20b3c0030fcd0476001811c82c7000c316415d800633ea0abc0030991055600194d8829f000c73f41498006394a0a3c00308e1051600195228287000c6be41418006199a09dc003089104e60018b82824f000c6444115800632e2086c003157904260018cd081ab000c2224079800632ba02dc0031b05014e0018cca809b000c157404780060ad2016c0030895004608b815d217900262658d2a80070da4001839d0021000e001800901aa0042004c01100420044026839d062e0024023401180061d5c093869100121a2c01681bf087a10fc4c6833100221c1c3b2839b136d00b63ab81270d220434004802d05520dbc10684150386016c43493fd00a500b619881e10eae049c15582970d1e12f41198009005e00b421d868b1a36094c6128079211218bc637402d8eae049c155829d021a110c05680af0212014c0168828821b002405b8115021a011a08ac331021b06fc1548b6703c2047c3ab8127049622ec27741098176013410c40e788264bf204fc089005d015e0d18c08805f07fc09c802f0386047c0f0402f876608cc31181090d6e037c31181090d6e3e0c4388241013e07840a080051f5a16941d181271f2e039c02b86451f6e031c08691e103d62224017847f29ea3ea2084cf831f5a17cc00285a502123ec4206848f297a08c444682db241a3ea406f8fa3297219a415782b5053a040c1cf87a6821b3eb47db848d1f6104267c180e700ae3edc7d688650009039e7d6810903c2054c0734109824e3ecc15a800112ad039e002848f1f6101b603680110895016602c8c9680db06fc03693cd055d01b60368341011208545318d5503c213ac0df82af00da1ba4a7681090cca1112036c1bf0faa01b4073835f10660a7c15740e7842a06fc036830703ea0a74157406d816e4d0c3cc80e7037e0abc123806d02b2044464b84eb0faa0dd40df82af053e0a7410a80a7021a0ca49c890a7018205bc13188cf006a2f52036c111011206fc157829f053a08543ea8a390c0603dc0369127022a029c5ea832914c9045607b91270119039e10a87d500fb47dc09d86f300fa0d84358895d06561b5a03ed1f702761bcc1d4807d049e0d7c43440e580161cda068c63324c61e2438740c58386082c0c0817d0176008204ac1670851024e00587c3234d00f625e820f02b2002c3e18b77194604543bd874d1941002e01e800b03c20e74068400b87ca002c36586c9018a0aba01ec03d07ca022436586c90126039c9d98448807b00f40a1803d0d921b2c07380c50566022201ec0f709061b2c3648c4724920564365809501ca00f49e991cf1739050e07b9096811f023c05b40238046218a098c1dd031d048e3458e1e823b0224153411b884a023204bc097061d007e15c801e809b01341ce80cd041e0de2074c0e928e104560c585170361043e28b92ec8123010c80080911fdd04364de82b482130e840644103874203e207fc4671d4503e614f817481eb1a2c50a40efa4fa569a071c51525f50376345812280eb01d460540db822e42641728fd881b31f3c0f440d79aaa274c11384ea80ef2d3c01bcc0b00ee2b72019c10d006600da011c0e527250086a918173073a02dc0dd81c30006008c010863f12d5008601080d7128d008ea9180030d2200844a3839d016e0d4401180d781a6110a011d523128e196c1ce882906020c140114021aa460e7405b81110041035600883508047047401188ee817f1a4c0d340bd92ee184205dc977161d02ae4bb8752814b25dc625409992ee28ca04bc9770de102564bb8950812725dc2b8408b92ee08ea016c97700590206040825b04c23f42040c1431ed901ee03d908a80f309948788289227501be83e82e7223501766058b6f0a6a2ffa02acf8d01ee01547db822d1f210156abf81028097012c1db4035948a0424087402f90ae038c4e78697047a15ba004c02f016e00bc01a817304660c5c3e2868b06e6000c02f8c69038607040dd837529a2196c1a783530c32279c097896b017a034c0e2829d062a12f43ab8e790f361bb491d80f7294e02949cf86b500aa3abc5188009177a396c0d58c0f05b60a2487140098d163e6c00480db110901566218bf117420024853403586d200bc3e2868b0f3202dc11994d103c20dcc001805f18d207040dd8375097a1d5c32d81270c320a74414868f00aa47940468035073626a45e98079136d01563b881df010500d6017868b23ca170c3a5874d0d3647b46bc402f8eba1a2c3348405005e4794438868f000610fc209841b04660da402a812703c212f4008805d00de0aa41988c4915421adc6198081006a422c8449069091a025a040c4bd0456327a037cc690d450176008836903c212f411c81151a46024c93882a9073e1d8a02ac003009b00441a7402f805e47ac02693d2805f1dc402e804d005e1f1402a812716ce03ba02ec02f128d0136634802f805e0aa40018011069500be32d841b087e0aa4001843b06d2049cae5829d005e02b40578081105100be1b481e1024e2d9c075802f0f361d348a69548805f1f141d488870ec9004601781f30d1e0044017843f009a022421e8d0517de2b2459e80770186035c06e87f5109e)))) (q (q (ReplayFast.packedGroup 6 0x4df40154007800e30c2004c211068e05ea003cca300620694013815f000e2afc1bf92ed14ba145c66692ff25fa32ec1f18168800f328c01387bd0062011c1d083710092001c55881890012067c55b40099946056402e8ca709962ada003c0491946009c0ac8093194e1d3402383a10ef61ad400384bd02925682003c049194600c401392ed0a5a05640498ca7007a011c1ce81e100e6001c0048187103a03f4034808880134c040044049807a011c1b88ca3004e1ef4018804f07420e7c1ce8ab1157206243a38f1912be237c1f1886f269a4c8c557826f1af21e04302807d260900f6023802700620e7465180490096193c0278ab91532145ca4485e50bd6329c01e80e4809f4bb42948c6c80972ad40878cb48093012455a8159008e0e846518031004e01746538a990bd6577455b4049994600c401392ed02b214a40498cb30292203a018c047073e328c018804f021a04e41ba836f0212049c3a2816500f20134069804903320fe498a81f501e635e2024c04d009e04346518047073a04e41ba810906de049c01880530a2a064402484bd0846237c43788cb28264c8c98182b704de0f8c3c0860515c635e2024cca3009e011c09c83750212014c28a810d06de049c3a287b3009600c41ce81e1038601cc0c8804d0ab613f402483e300b209bc302404f809e011c5bb8375003d013e025803119461d743158e61009e4bec0338b7f06fe4bfc52e40679946013c97d875d0062011c1cf8067009a5214069819903ea02ec5d640678096013c023839d1946058464b84bd195a498a027c04b194618ac0238a8d06de2ac43a28a57156d012e6518207156500c60238ca30062043455a8a8d0c9e0dd41b78abf15621d143be8527156d00c6025803116f6328c09c8207008e0e840ac804f00ba2e141bf862b02964bf202ec00b234d013e09c8ca3194e013c66e8b6c809f329c65184cb16f900c6651804706ea013c0188cbb277232ca018c04f008e0e741ba8ca3040e502c407821f00621fd43fe85e5097a22ac48a92e707c64c1c5ef92491bf6329a027c04706ea328c08a8109009e149c0be404f8f66030c996404b9946081c023804b009e0dd402e811500a6042406187b30a2a4cb202ecca300ba32ec0718cb480bb193c033891500ba1364666406799461ef410388e7290a156a02ec0c30c9e328c3de820710ea245426c8d810cea27e44fd8c8b0c4e18941c281910e8e23ec04386990b9200c404a809d0aee1be424b82f30dc1013e6518047040e012c1cf839d02b20dfc09c8b7b16fe2dd43de864f03220e145b6804f122a19d46fd85e50146329a027c0c302721ef410388e70ffa026c2ae93852412048425e827b15e9012e1b7837102722dfc5c98b848013328c0048ca680370534053839d0faa012c027801b00ba051c23192b7138101763af88a10eae270200dc01b009e4ecc053839d0faa012c02f907100ba17b445e808e80bb0e7410a93910036017c9d9808900ba10d466c80ee80bb085400d939100be2004431814105423364082401b809e0854053839d0faa012c02f86e900da10e400d86b501ee218c400939120e2035422380970afa16f403b817900ce19343ce813709320dbc00f805d00d62efa033c6e902b22414064875b06de019c001c0030069025e40088631c0a059c04b829f0bd9006e37489bd024a006c2bc8aa301f613cc1b080bc809f126c10a80a7073a1f54025805f009e1ba403680cd137a049400d8579154617443608dd9017a211409991de8037051c8cf80d50b66006a066c6e91002033406a84470826056a06ac1ed0d020c4a066c4690d02035a027c05f276602241ce8d15009e4e44077408f826a0302027c215073a1f54025849b2766029c066808f01aa34540448a1b0e661d7c3719265085e065c1d889c102c2013c046408f8b9a518c0a389c124b605dc00a808e819b345424d93b30112029c1ce804b01b21734066814724724694046801502c2496c1d840d99a2a029c1ce87d5009603649c8810580be4ecc044839d01df056409a802f02c200d40148e9281b34ecc50d87330dc6499420780cd826a2932051c00b1855017e02f80a3008d03167f282e5217501de853816f04c60302018c031021100de0be8d8b1b4a46c45744031957e333c8d88cba8053007c3158026803f007c6b18029169e044405b801f1ac600a45a78c0b087200c49d98d6880632b7400f8d6300522d3c0888b9b03f2009c6a080c30ffe37ea014c02919520ccc6054029981600c46898add004e32a401481a880630e7401b84f5005d00a60828d4c803f007c03b801f169e009c56e82070052498c07788e303a620440a88d4d020a32a2014c92b003f154c00f803117362b749768026803f2b741038027003e12f493188e310ce062c2708d57019a33dc00c8ca919c64ebc18d8c0a803f2b7401380c500e648a42a98031003e154c12b802c803f031403980d919c6062c01387bd15ba0c5c86a80291a2632a40669177282e007c67b40c5825e0314014412f831604bc18b8347182504be56e8207004e489c47287fb11c220642ef8181173603f40d640d98316154c097834502fe036410e8d1281b30d1437480d913fd062e6b481e715ba009c6b4820703161e7c068418b9ad2302c19a8ca882ff082c0e1817e8007000c5c040278006009a0c1c0030469) (ReplayFast.packedGroup 6 0x25140ac8005004625842e9834101a604ec02f8111009d008e12e91d91f9d0086172836c803b2514002836900563e32008c021003a011c00d814500be00a44a280111811008600e8145008e006c02f802902b200148ec894500ad00760108023041e00a40ac8047000e00741ce836f0062022463b81c300320b3401a4031841e011c00e801f0052009c0188a9d180a4ee4000402380420014023804d006e00ac0238037073a002c1cf8935009a001401c8119004a09440114039808e0e74005837100720e7c00c814d004a27ac4744039801647640448c77122600641668024806f093403a8029008e00c400ec145224e0072018c159000a0e74ac340238f0204ea010c0210046352a010c9450042051400e40219ac200840238adb040e009c95f936f18fe0014015c13b14e61e02010c0211a95008e01180211ac2011c4a2839d15b6009c0028c0920c248a2011cd6115b6009c9dc801e8043358429285110a5234d46ae8b990e9a4d1c09d401da3b200a4008802923b208a40138005009a078425e8a9d003a3014ad3820711c250b44258bfd0f0209bc145401d953a011c013801f0052056400d9391181200740278b6f005610e45fd401d8036044400385d31d6100460ac80051f9e280a002c23300461d5c0188153008e00b41ce816d02b20074a6880b709320dd40088007000a2b846198035091e055200ec04d0046011c1d0839f005a00c40a9801d053e0a740cb802103760dd405680af0dfa385c0de4021805a2d9c133837f00be002c3b880830eca1bcc010403180fe00c2011c233008e01340a6829d028a0e841cf8023004b023400340238f4e03e2010c8bb09d10076209801c80230c5c008401d8042007405b81730da10086023801d01ee24d4010839d03c201942a640218042011c49a801d009a0a7414f871501520e7c0fa81310e52002c0ac94d1016e04a40a6802d0932001c00880350182055a010d391003b00740a2804700da288200ec0a129a202d421680450042011c1d0800702ea0232008c00f04660dd41068007097a053401680dd0da2006c000801129a2126401a801d0286317c292852700b62b7cad380e911c6074c0ae88111682040480140118046115c36886f7100203742e681bb000e1d5c00891c70d4e04c46938035088200740128a77006e0b548058ff520023fac144803b0d8500de3ab802501ba00d42e690951faa3f4c014840500c613c42098fdd1202149c41e8c38804b0b5c170848f20dd007600e82d705c241d200ed00905aa3f8a008c6d10e2a20040038757214e0b8416a801120121264a2d80d50f4d00463ab80dd0022008c22b81bb003a3fe4144803700c5007640086d108ea3fec80282890932516c031801d01e2006498a83dd1331004682581b92059003e1198375000e1d5c0a6802d011a471c4e0800f007200dc0128159002100de20986fc804b0534003837504661d5c016808d238e27040078039015a02bc0128001037612f42098037022218f421c8b4509d6143401e403782fa0834031862b01da058c01b80d30f0201c46bc40398d8a0554008400f8eae05340168007046602348e389c103760dd400794d10d8a280469591df0b162b02007c3a1015a02bc016820d06ea08cc003814d011a1d5c8e389c1000a003c045882900720a740264039800e0534119808d005a08341ba8757238e2704002800f015e02b40458829007e0b4c070840500de00e400081a51aaa01242cc83bd1126202c085813f09d5012605680af129a08340168007029a0234059804d01a603d42098098807f16142c5857d0596165c052400f82fa000400382cf176a23a4007812300f60e84173845520ce4224150862b04e100f6003831d066e339c6758743007d00b6016800306de047a001c233000500ce069804c800700b41b78371016e03ac5b3814504ce00cc35a803d00060134024804b0486013e5b7817917fa302c6088a9c80970e841cf837100961e0440083dc80970d8c0cd81ca809305e405b8b73152e2f343d8852301ce2f12001c04d06e205640038103000500f61b88159005a0dbc13380330b9a1ad40a2800701d63e3406f804d020600d457e802918b23144552802702562dca019c757000e0514026836f06e2046c07583a1011a03e43c080f5030a0a4405b840516ce031c019803d0092561c90b906100aa08ac8f0925505ca419c82b888920fe182c8ca81b7017e0142024c18500922b8403d91e105ce222482b9195010a54ac1c89255210d012608b80db05ca419405c80852176495484d403d818e001408b80db01023f4405c8085018a49547ed403386de2dcc3ab8033000e05140268371023603ac1d0808d01f21e0407a8291016e101401e8005008602045e686bd178500f63ab8355020e00f402a8bc2807b061417282e700de422483383bd0c1607944444031828a0782016c145044900ae3d8853703b2245449e92f6801b10140164007993a001c0158c8d003600c49aa805f02b21b444a28149001a45d2018c00700be007a015cbd5004e00ac559800700be0814018814918ba05ac31b4031956600c401e81610e1900f6015800700be044400f8c9915664cfc5bb402b80563174018c339000e4ecc592402b805600c40138ab3000e1efc64d876927660582018c439000d00ae003805f019e329c5598205004e)) (q (ReplayFast.packedGroup 4 0x9400480cb0e6d00260238019000e449c91c91d9073a0e841cf875d097a0534004927113d6000435e8027046e16fc0f8812d1002004c0e880ab18a64ed461d4027808e00040a6875f00862c240cb80211f81009602380070006449c1ce8e932722027c4de8afe8007011c1cf8025030617bc1ce814d000200140a6813b006611a40014025808e0e740038bbf1d262c6c04f4023811200747498c57162a0cfc01740038006429a007c003210d001600180ff0049000e0a2801d000a001c0a68002800b0da41318265005d000e0018229011a03dc0114003829a051400286a90d6a00741b4822900aa011c026839f00060a744294005828a08940a28113000e0134002804700060e841b48229018e003c1bf8e93117608ba011c22903de39d200ecbbf00230134002c0110dee011c002802900be008c0a2801c8047011c002802900be301454e802706ea2dbc976852917fd00160238005073a0182002c0110dee011c4a2802702b2008c00285eb0ecd001601180470022009c3db8159000a2a74015805f0f9204ec60287812b4e081c13788e311be4d14493886f0f121c2c35a91a706e2300c9918bea8057008c0038011004e1edc37b801f0d7202c409e802b17fa360448787af121900ae0028781087209bc5fd81ab0519008e00886f7008e) (q (ReplayFast.packedGroup 3 0x11c02f8111005a0dfa000caa5008e000c0b88007028a000400e8945029e314c62b811d040e0cd400780d1097a0102000c225008e002c10881830bde006409f8007029a000400291d9224e46748909391144205ec4f580150afa2934004801710050016023800b000205340c185ef001a0012005c0071d26022400e814d013e0ccc57f8b1d0dd2002c39580c6801b002c00f4009808e00040a687cf02b213e43af8329161236642e38ff11eea0084048800d160d000e0238003073a0e7c3ae8171000e00248ec877f029e27d462995a118ad00260238003073a001c00e8945029e315c19a800e8007011c0019127073a) (ReplayFast.packedGroup 0 0x88047073a011c000801b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32095 : (runProg 6 (evenMask 217) (s32095,get4 s32095 0) p32095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h70 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z7097,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4424,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1922,Z1922⟩,⟨(R (R Z2697 u84 84) u100 100),Z6112,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3617,Z7232,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1071 u86 86),(R (R Z4734 u72 72) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2147,(R Z5493 u106 106),Z2147,Z2147⟩,⟨(R u88 Z2892 88),Z6291,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z471,Z3810,Z7611,Z471⟩,⟨Z1375,(R (R Z4923 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2339,(R Z5692 u106 106),Z2339,Z2339⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5111 u90 90),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z5813,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z6751,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7117,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4514 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z5299 u84 84),Z1977,Z1977⟩,⟨Z2750,(R Z6155 u110 110),Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3661,Z7269,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1165 88),(R (R Z4779 u72 72) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2214,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2214,Z2214⟩,⟨Z2935,Z6416,Z2935,Z2935⟩⟩,⟨⟨Z512,Z3854,Z7662,Z512⟩,⟨Z1399,(R Z4966 u90 90),Z1399,Z1399⟩,⟨Z2357,(R Z5736 u106 106),Z2357,Z2357⟩,⟨Z3109,Z6612,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z660 79),(R Z4204 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5161,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2545 49),(R Z5846 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),Z6778,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,Z7162,(R u65 Z64 65)⟩,⟨Z940,(R (R Z4584 u36 36) u100 100),Z940,Z940⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2800,Z6199,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z308 15),Z3725,Z7304,(R u15 Z308 15)⟩,⟨Z1259,(R (R (R Z4828 u36 36) u72 72) u100 100),Z1259,Z1259⟩,⟨Z2245,(R (R Z5568 u90 90) u106 106),Z2245,Z2245⟩,⟨Z2988,Z6460,Z2988,Z2988⟩⟩,⟨⟨Z567,Z3880,Z7745,Z567⟩,⟨Z1426,(R (R Z5012 u36 36) u100 100),Z1426,Z1426⟩,⟨Z2401,(R (R Z5767 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u63 Z3126 63),Z6668,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5199 u84 84) u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2577 113),Z5942,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3274 63),Z6873,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7185,(R u65 Z115 65)⟩,⟨Z984,(R Z4672 u106 106),Z984,Z984⟩,⟨Z2109,(R (R Z5390 u86 86) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2849 127),Z6236,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3759,Z7411,Z406⟩,⟨Z1302,(R (R Z4883 u72 72) u106 106),Z1302,Z1302⟩,⟨Z2278,(R (R Z5615 u36 36) u100 100),Z2278,Z2278⟩,⟨Z3042,Z6535,Z3042,Z3042⟩⟩,⟨⟨Z599,(R Z4032 u72 72),(R Z7812 u110 110),Z599⟩,⟨(R u94 Z1480 94),Z5043,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u104 Z2498 104),(R (R Z5784 u36 36) u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3194,(R Z6700 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),Z4368,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5236 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6000,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7103 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4440,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1930,Z1930⟩,⟨(R u49 Z2706 49),Z6123,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3632,Z7236,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1083,(R (R Z4744 u72 72) u106 106),Z1083,Z1083⟩,⟨Z2151,(R Z5529 u90 90),Z2151,Z2151⟩,⟨(R u88 Z2900 88),Z6316,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z480,Z3823,(R Z7629 u110 110),Z480⟩,⟨Z1382,(R Z4931 u84 84),Z1382,Z1382⟩,⟨(R Z2343 u110 110),(R (R Z5711 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3093,Z6584,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5819 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),Z6759,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7133 u110 110),(R u65 Z31 65)⟩,⟨Z864,(R (R Z4556 u36 36) u100 100),Z864,Z864⟩,⟨(R Z2002 u40 40),(R Z5309 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2767,Z6163,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3670,Z7282,(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),(R (R Z4793 u72 72) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2223,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2223,Z2223⟩,⟨(R u113 Z2947 113),Z6432,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R Z7674 u110 110),(R u15 Z531 15)⟩,⟨Z1403,(R Z4974 u90 90),Z1403,Z1403⟩,⟨Z2361,(R (R Z5753 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3113,Z6620,Z3113,Z3113⟩⟩,⟨⟨Z684,(R (R (R Z4216 u36 36) u84 84) u100 100),Z684,Z684⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z5853,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z6806,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3525,(R Z7167 u110 110),(R u70 (R u65 Z68 65) 70)⟩,⟨Z961,Z4604,Z961,Z961⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z5369 u86 86),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R Z2804 u86 86),Z6211,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3732,Z7338,(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z4849 u36 36) u72 72) u100 100),Z1274,Z1274⟩,⟨Z2252,(R Z5577 u90 90),Z2252,Z2252⟩,⟨Z2992,Z6472,Z2992,Z2992⟩⟩,⟨⟨Z580,Z3885,Z7757,Z580⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5017 u36 36) u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6676 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4298 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,(R (R Z5205 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u49 Z2596 49),Z5964,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),Z6877,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7194,(R u65 Z126 65)⟩,⟨(R Z991 u24 24),Z4688,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5401 u86 86) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2859,Z6256,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7425,(R u65 Z434 65)⟩,⟨(R Z1310 u30 30),(R (R Z4888 u72 72) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2291 u106 106),(R Z5637 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3051 127),Z6547,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z603,(R Z4056 u84 84),(R Z7837 u110 110),Z603⟩,⟨Z1492,Z5052,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3201 u30 30),Z6708,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1879,(R Z5243 u84 84),Z1879,Z1879⟩,⟨Z2656,Z6012,Z2656,Z2656⟩,⟨Z3345,Z7052,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7108,(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z4456,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1953 104),(R Z5282 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2731 113),Z6135,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3639,Z7252,(R u1 Z207 1)⟩,⟨Z1129,(R (R (R Z4758 u36 36) u72 72) u100 100),Z1129,Z1129⟩,⟨Z2155,(R (R Z5535 u90 90) u106 106),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6332,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z486,Z3829,Z7646,Z486⟩,⟨Z1390,(R Z4939 u86 86),Z1390,Z1390⟩,⟨Z2349,(R (R Z5715 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3097,Z6592,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5151 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z5828,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),Z6763,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7144,(R u1 Z37 1)⟩,⟨Z889,(R (R Z4568 u36 36) u100 100),Z889,Z889⟩,⟨(R u104 Z2009 104),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2774,Z6171,Z2774,Z2774⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3701,Z7286,(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R (R Z4814 u72 72) u90 90),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2231,(R Z5558 u90 90),Z2231,Z2231⟩,⟨(R u113 Z2956 113),Z6444,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3868,Z7680,(R u79 Z545 79)⟩,⟨Z1407,(R (R Z4981 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2365,(R (R Z5757 u36 36) u100 100),Z2365,Z2365⟩,⟨Z3118,Z6628,Z3118,Z3118⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R Z4238 u84 84),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z5865,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R Z6825 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7172,Z88⟩,⟨(R Z967 u84 84),Z4634,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2086,(R (R (R Z5377 u36 36) u86 86) u100 100),Z2086,Z2086⟩,⟨(R u63 Z2815 63),(R Z6219 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3739,Z7342,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4861 u36 36) u72 72) u100 100) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2261,(R Z5585 u90 90),Z2261,Z2261⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6479 u110 110),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z587,(R (R Z3986 u72 72) u86 86),(R Z7763 u110 110),Z587⟩,⟨(R Z1445 u84 84),Z5027,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3162 127),Z6684,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4330 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),(R (R Z5222 u84 84) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),Z5980,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7037,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7218,(R u65 Z130 65)⟩,⟨Z1025,Z4710,Z1025,Z1025⟩,⟨Z2139,(R Z5408 u86 86),Z2139,Z2139⟩,⟨(R (R Z2882 u24 24) u40 40),Z6272,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3769,Z7431,(R u65 Z446 65)⟩,⟨Z1343,(R Z4894 u72 72),Z1343,Z1343⟩,⟨Z2295,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6555 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z607,Z4072,(R Z7850 u110 110),Z607⟩,⟨(R u94 Z1530 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2517 49),(R Z5799 u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u94 Z3210 94),Z6735,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4400 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1893,(R Z5259 u84 84),Z1893,Z1893⟩,⟨(R Z2671 u36 36),Z6020,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7113,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4488 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1962 104),(R (R Z5293 u84 84) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3645,Z7256,(R Z218 u6 6)⟩,⟨(R u88 Z1158 88),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2203,(R (R (R Z5542 u36 36) u90 90) u100 100),Z2203,Z2203⟩,⟨(R u49 Z2927 49),Z6347,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3841,Z7650,(R (R Z508 u90 90) u106 106)⟩,⟨Z1395,(R Z4948 u86 86),Z1395,Z1395⟩,⟨Z2353,Z5721,Z2353,Z2353⟩,⟨Z3105,Z6600,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1629 u30 30),(R (R Z5155 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,(R Z5841 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3252 127),Z6774,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7158,(R u1 Z44 1)⟩,⟨Z917,(R (R Z4576 u36 36) u100 100),Z917,Z917⟩,⟨(R u104 Z2058 104),(R Z5348 u86 86),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2787,Z6187,Z2787,Z2787⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3716,Z7290,(R (R u70 Z298 70) u86 86)⟩,⟨Z1236,(R (R Z4821 u72 72) u90 90),Z1236,Z1236⟩,⟨Z2240,(R Z5563 u90 90),Z2240,Z2240⟩,⟨Z2978,Z6448,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R Z7684 u110 110),(R u79 Z556 79)⟩,⟨Z1411,Z4989,Z1411,Z1411⟩,⟨Z2369,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2369,Z2369⟩,⟨Z3122,(R Z6660 u110 110),Z3122,Z3122⟩⟩,⟨⟨(R u94 Z703 94),(R Z4252 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1735 u36 36),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2573 113),Z5890,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),Z6842,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,Z7178,(R u1 Z92 1)⟩,⟨Z974,(R Z4656 u106 106),Z974,Z974⟩,⟨Z2104,(R (R (R Z5381 u36 36) u86 86) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6227,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3746,Z7389,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1292,(R (R (R Z4865 u36 36) u72 72) u100 100),Z1292,Z1292⟩,⟨(R Z2266 u36 36),(R (R Z5608 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3018,Z6487,Z3018,Z3018⟩⟩,⟨⟨Z591,(R (R (R Z4010 u36 36) u72 72) u100 100),Z7768,Z591⟩,⟨(R Z1470 u30 30),(R Z5039 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2477,(R (R Z5779 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u127 Z3166 127),(R Z6695 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R Z5230 u84 84) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z5992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,Z7043,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3613,Z7225,(R Z163 u36 36)⟩,⟨Z1049,Z4720,Z1049,Z1049⟩,⟨Z2143,(R Z5414 u86 86),Z2143,Z2143⟩,⟨Z2886,(R Z6280 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3793,Z7576,(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4911 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2312,(R Z5680 u106 106),Z2312,Z2312⟩,⟨Z3079,Z6563,Z3079,Z3079⟩⟩,⟨⟨Z611,(R Z4096 u106 106),Z611,Z611⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5106 u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z5805,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3221 94),(R Z6744 u110 110),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4417 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1899,(R Z5267 u84 84),Z1899,Z1899⟩,⟨Z2684,Z6103,Z2684,Z2684⟩,⟨Z3394,Z7072,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7098,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4428,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1923,Z1923⟩,⟨(R (R Z2698 u84 84) u100 100),Z6119,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3618,Z7233,(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z4737 u72 72) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2148,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2148,Z2148⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6292,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z472,Z3813,Z7622,Z472⟩,⟨Z1376,(R Z4926 u84 84),Z1376,Z1376⟩,⟨Z2340,(R (R Z5708 u36 36) u100 100),Z2340,Z2340⟩,⟨Z3088,Z6579,Z3088,Z3088⟩⟩,⟨⟨Z616,(R Z4128 u86 86),Z616,Z616⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5112 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z5815,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),Z6752,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z7129,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4515 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z5301 u84 84),Z1989,Z1989⟩,⟨Z2753,(R Z6156 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3663,Z7270,(R u65 Z232 65)⟩,⟨Z1167,(R (R Z4780 u72 72) u84 84),Z1167,Z1167⟩,⟨Z2217,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2217,Z2217⟩,⟨(R u113 Z2940 113),Z6420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3855,(R Z7663 u110 110),(R u15 Z518 15)⟩,⟨Z1400,(R Z4968 u90 90),Z1400,Z1400⟩,⟨Z2358,(R Z5737 u106 106),Z2358,Z2358⟩,⟨Z3110,(R Z6615 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z669,(R Z4208 u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5164,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5848 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),Z6781,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R Z7163 u110 110),(R u65 Z65 65)⟩,⟨Z941,(R (R Z4588 u36 36) u100 100),Z941,Z941⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z5364 u86 86),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R Z2801 u86 86),Z6200,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,Z7320,(R u15 Z309 15)⟩,⟨Z1260,(R (R Z4831 u72 72) u106 106),Z1260,Z1260⟩,⟨Z2246,(R (R Z5569 u90 90) u106 106),Z2246,Z2246⟩,⟨Z2989,Z6463,Z2989,Z2989⟩⟩,⟨⟨Z574,Z3881,Z7754,Z574⟩,⟨Z1427,(R (R Z5013 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3127 63),Z6671,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R (R Z4288 u86 86) u106 106),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2593,Z5959,Z2593,Z2593⟩,⟨(R u127 Z3291 127),(R Z6874 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7186,(R u65 Z116 65)⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨(R Z2130 u106 106),(R Z5393 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2850 127),Z6244,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R Z7419 u110 110),(R u1 Z414 1)⟩,⟨Z1303,(R (R Z4884 u72 72) u106 106),Z1303,Z1303⟩,⟨Z2287,(R (R Z5616 u36 36) u100 100),Z2287,Z2287⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z600,(R Z4034 u72 72),(R Z7814 u110 110),Z600⟩,⟨(R u94 Z1481 94),Z5045,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2503 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3198,Z6703,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z746 79),(R Z4370 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1871,Z1871⟩,⟨Z2645,Z6007,Z2645,Z2645⟩,⟨Z3326,(R Z7049 u110 110),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z7104,(R u1 Z10 1)⟩,⟨(R u79 Z785 79),(R Z4444 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1932,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z6124,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3633,Z7237,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4747 u72 72),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2152,(R Z5531 u90 90),Z2152,Z2152⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6320,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z481,Z3826,Z7631,Z481⟩,⟨Z1387,(R Z4933 u84 84),Z1387,Z1387⟩,⟨(R Z2344 u110 110),(R (R Z5712 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3094,(R Z6587 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5138 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5822 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3242 63),(R Z6760 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7134,(R u65 Z32 65)⟩,⟨Z875,(R (R Z4560 u36 36) u100 100),Z875,Z875⟩,⟨(R u104 Z2004 104),(R Z5311 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7283 u110 110),(R u65 Z239 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R (R Z4795 u72 72) u86 86),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z2224,(R (R Z5552 u90 90) u106 106),Z2224,Z2224⟩,⟨(R u113 Z2952 113),(R Z6435 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3863,Z7677,(R u79 Z539 79)⟩,⟨Z1404,(R Z4975 u90 90),Z1404,Z1404⟩,⟨Z2362,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2362,Z2362⟩,⟨Z3114,Z6623,Z3114,Z3114⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R (R Z4228 u84 84) u106 106),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z5854,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R Z7168 u110 110),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4624 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R Z2805 u86 86),Z6212,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,(R Z7339 u110 110),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z4852 u72 72) u106 106),Z1277,Z1277⟩,⟨Z2254,(R Z5578 u90 90),Z2254,Z2254⟩,⟨Z3002,Z6474,Z3002,Z3002⟩⟩,⟨⟨Z581,Z3886,Z7758,Z581⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5018 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3152 127),Z6679,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4299 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R (R Z5206 u84 84) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z5967,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),(R Z6878 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z7199,(R u65 Z127 65)⟩,⟨(R Z992 u24 24),Z4692,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2135,(R (R Z5402 u86 86) u106 106),Z2135,Z2135⟩,⟨Z2860,Z6260,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3764,Z7426,(R u65 Z437 65)⟩,⟨(R Z1311 u30 30),(R Z4889 u72 72),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5652,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3056 127),Z6548,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z604,(R Z4058 u86 86),(R Z7839 u110 110),Z604⟩,⟨Z1493,Z5053,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z5796 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3202 u30 30),Z6711,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1885,Z1885⟩,⟨Z2665,(R Z6015 u110 110),Z2665,Z2665⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,Z7109,(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z4460,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u70 Z1954 70) 104),(R Z5284 u84 84),(R u104 (R u70 Z1954 70) 104),(R u104 (R u70 Z1954 70) 104)⟩,⟨(R u113 Z2732 113),Z6136,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3641,(R Z7253 u110 110),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R (R Z4761 u72 72) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R Z5537 u90 90),Z2156,Z2156⟩,⟨Z2912,(R Z6336 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z496,Z3830,Z7647,Z496⟩,⟨Z1392,(R Z4941 u86 86),Z1392,Z1392⟩,⟨Z2350,(R (R Z5716 u36 36) u100 100),Z2350,Z2350⟩,⟨Z3099,Z6595,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4172,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z5152 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z5834,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),Z6764,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7148 u110 110),(R u1 Z38 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4572 u36 36) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z2010 104),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2776,Z6172,Z2776,Z2776⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3703,(R Z7287 u110 110),(R (R u70 Z295 70) u72 72)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R (R (R Z4816 u36 36) u72 72) u90 90) u100 100),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2236,(R (R Z5559 u90 90) u106 106),Z2236,Z2236⟩,⟨(R u113 Z2958 113),Z6445,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3873,Z7681,(R u79 Z550 79)⟩,⟨Z1408,(R Z4984 u106 106),Z1408,Z1408⟩,⟨Z2366,(R (R Z5758 u36 36) u100 100),Z2366,Z2366⟩,⟨Z3119,Z6655,Z3119,Z3119⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z4240 u84 84),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z5870,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z6826,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7173,(R u1 Z89 1)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨Z2089,(R (R (R Z5378 u36 36) u86 86) u100 100),Z2089,Z2089⟩,⟨(R u63 Z2826 63),(R Z6220 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3741,Z7356,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z4862 u36 36) u72 72) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2263 u36 36),(R Z5591 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6480 u110 110),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z588,(R (R Z3996 u72 72) u90 90),(R Z7765 u110 110),Z588⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5029 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,(R (R Z5776 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u127 Z3163 127),Z6688,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4332 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R (R Z5224 u84 84) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z5983,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),Z7038,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7222,Z141⟩,⟨Z1045,Z4712,Z1045,Z1045⟩,⟨Z2140,(R Z5411 u86 86),Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),Z6275,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3771,Z7433,(R u65 Z447 65)⟩,⟨Z1357,(R Z4899 u72 72),Z1357,Z1357⟩,⟨Z2300,(R (R Z5668 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6556 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z608,Z4074,(R Z7851 u110 110),Z608⟩,⟨(R u94 Z1536 94),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),(R Z5801 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3212 94),Z6736,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4401 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,(R (R Z5261 u84 84) u106 106),Z1894,Z1894⟩,⟨(R Z2672 u36 36),Z6023,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3366,Z7067,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7114 u110 110),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4498,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u70 Z1963 70) 104),(R (R Z5294 u84 84) u106 106),(R u104 (R u70 Z1963 70) 104),(R u104 (R u70 Z1963 70) 104)⟩,⟨(R u113 Z2743 113),Z6148,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3647,Z7264,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z4771 u72 72) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2204,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2204,Z2204⟩,⟨(R u49 Z2929 49),Z6411,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3842,Z7651,(R (R Z509 u90 90) u106 106)⟩,⟨Z1396,(R Z4950 u86 86),Z1396,Z1396⟩,⟨Z2354,(R Z5725 u106 106),Z2354,Z2354⟩,⟨Z3106,Z6607,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5156 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),(R Z5842 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R Z6775 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z7159 u110 110),(R u1 Z45 1)⟩,⟨Z922,(R (R Z4578 u36 36) u100 100),Z922,Z922⟩,⟨(R u104 Z2059 104),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2790,Z6188,Z2790,Z2790⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u86 86),Z3718,Z7291,(R (R (R u70 Z299 70) u72 72) u86 86)⟩,⟨Z1239,(R (R Z4822 u72 72) u90 90),Z1239,Z1239⟩,⟨Z2241,(R Z5565 u90 90),Z2241,Z2241⟩,⟨Z2981,Z6455,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),Z3877,Z7685,(R u79 Z557 79)⟩,⟨Z1412,(R (R Z4992 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2370,(R (R Z5762 u36 36) u100 100),Z2370,Z2370⟩,⟨Z3123,Z6663,Z3123,Z3123⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z4258 u86 86) u90 90),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R Z1736 u36 36),(R (R Z5195 u84 84) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2574 113),Z5914,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3271 63),(R Z6844 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,Z7180,(R u1 Z100 1)⟩,⟨Z978,(R Z4660 u106 106),Z978,Z978⟩,⟨Z2105,(R (R Z5383 u86 86) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2841 127),Z6228,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3747,Z7391,(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1296,(R (R (R Z4866 u36 36) u72 72) u100 100),Z1296,Z1296⟩,⟨(R Z2267 u36 36),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3024 63),Z6488,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z593,(R (R (R Z4012 u36 36) u72 72) u100 100),Z7786,Z593⟩,⟨(R Z1471 u30 30),(R Z5040 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2478 u40 40),(R (R Z5780 u36 36) u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3175,(R Z6696 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),Z4352,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R (R Z5231 u84 84) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z5995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3614,Z7226,(R Z164 u36 36)⟩,⟨Z1063,Z4724,Z1063,Z1063⟩,⟨Z2144,(R (R Z5454 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u104 Z2888 104),Z6283,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z455,Z3794,Z7577,Z455⟩,⟨Z1369,(R Z4914 u106 106),Z1369,Z1369⟩,⟨Z2318,Z5683,Z2318,Z2318⟩,⟨Z3080,Z6564,Z3080,Z3080⟩⟩,⟨⟨Z612,Z4098,Z612,Z612⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5107 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2526 113),Z5807,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3224 u110 110),Z6747,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4419 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1918,Z1918⟩,⟨(R Z2694 u100 100),Z6104,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3395,Z7076,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7101,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z4432 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1924,Z1924⟩,⟨(R (R Z2699 u84 84) u100 100),Z6120,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3619,(R Z7234 u110 110),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4740 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2149,(R (R Z5514 u90 90) u106 106),Z2149,Z2149⟩,⟨(R u104 Z2897 104),Z6311,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z475,Z3814,Z7626,Z475⟩,⟨Z1377,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1377,Z1377⟩,⟨Z2341,(R (R Z5709 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3091,Z6580,Z3091,Z3091⟩⟩,⟨⟨Z617,Z4132,Z617,Z617⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5114 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5817 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z6754,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z7131,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4516 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,(R Z5303 u84 84),Z1990,Z1990⟩,⟨Z2757,Z6159,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z7278,(R u65 Z233 65)⟩,⟨Z1174,(R (R (R (R Z4789 u36 36) u72 72) u86 86) u100 100),Z1174,Z1174⟩,⟨Z2218,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2218,Z2218⟩,⟨(R u113 Z2943 113),Z6428,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,Z7665,(R u15 Z519 15)⟩,⟨Z1401,(R (R (R Z4969 u36 36) u90 90) u100 100),Z1401,Z1401⟩,⟨Z2359,Z5738,Z2359,Z2359⟩,⟨Z3111,(R Z6616 u110 110),Z3111,Z3111⟩⟩,⟨⟨Z671,(R (R (R Z4214 u36 36) u84 84) u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5165 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z5849 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z6788,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3517,Z7165,(R u70 (R u65 Z66 65) 70)⟩,⟨Z943,(R Z4596 u106 106),Z943,Z943⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R (R Z5366 u86 86) u106 106),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R Z2802 u86 86),Z6203,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3729,Z7331,(R u15 Z315 15)⟩,⟨Z1261,(R (R (R Z4839 u36 36) u72 72) u100 100),Z1261,Z1261⟩,⟨Z2248,(R (R Z5571 u90 90) u106 106),Z2248,Z2248⟩,⟨Z2990,Z6464,Z2990,Z2990⟩⟩,⟨⟨Z576,Z3882,(R Z7755 u110 110),Z576⟩,⟨Z1430,(R (R (R Z5014 u36 36) u100 100) u106 106),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3128 63),Z6672,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4292 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u106 106),(R (R Z5203 u84 84) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,Z5960,Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z6875,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7187,(R u65 Z117 65)⟩,⟨Z986,Z4680,Z986,Z986⟩,⟨(R Z2131 u106 106),(R (R Z5398 u86 86) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2852 127),Z6248,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,Z7422,(R u1 Z415 1)⟩,⟨Z1304,(R (R Z4885 u72 72) u106 106),Z1304,Z1304⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5632 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3049 127),Z6539,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z601,(R Z4048 u72 72),Z7835,Z601⟩,⟨(R u94 Z1482 94),Z5047,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2509 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3199 u30 30),Z6704,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4372 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R (R Z5240 u84 84) u106 106),Z1873,Z1873⟩,⟨Z2647,Z6008,Z2647,Z2647⟩,⟨Z3327,Z7050,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z7105,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),Z4452,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1941,(R (R Z5278 u84 84) u106 106),Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3635,Z7249,Z194⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R Z4754 u72 72) u90 90),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2153,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2153,Z2153⟩,⟨(R u88 Z2903 88),Z6327,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z483,Z3827,Z7632,Z483⟩,⟨Z1388,(R Z4935 u84 84),Z1388,Z1388⟩,⟨(R Z2345 u110 110),(R (R Z5713 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3095,(R Z6588 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4152 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5144,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5823,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),Z6761,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7135,(R u65 Z34 65)⟩,⟨Z887,(R (R (R Z4562 u36 36) u100 100) u106 106),Z887,Z887⟩,⟨(R u104 Z2006 104),(R (R Z5327 u86 86) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2769,Z6166,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z282 70),Z3697,Z7284,(R u70 Z282 70)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4797 u72 72) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2225,(R Z5555 u90 90),Z2225,Z2225⟩,⟨(R u113 Z2953 113),(R Z6436 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3864,(R Z7678 u110 110),(R u79 Z543 79)⟩,⟨Z1405,(R Z4976 u90 90),Z1405,Z1405⟩,⟨Z2363,(R (R Z5755 u36 36) u100 100),Z2363,Z2363⟩,⟨Z3116,Z6624,Z3116,Z3116⟩⟩,⟨⟨(R Z693 u6 6),(R Z4232 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z5856,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),Z6819,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R Z7169 u110 110),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),Z4628,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z2083,Z2083⟩,⟨Z2806,Z6215,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3735,Z7340,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z4855 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2255,(R Z5580 u90 90),Z2255,Z2255⟩,⟨(R Z3012 u106 106),Z6475,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z585,(R Z3976 u72 72),Z7761,Z585⟩,⟨(R Z1443 u90 90),(R (R Z5019 u36 36) u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3153 127),Z6680,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4316 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R (R Z5207 u84 84) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z5968,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),(R Z6880 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7215,(R u65 Z128 65)⟩,⟨(R Z996 u24 24),Z4696,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2137,(R Z5403 u86 86),Z2137,Z2137⟩,⟨Z2870,Z6263,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3765,Z7429,(R u65 Z440 65)⟩,⟨(R Z1314 u30 30),(R Z4890 u72 72),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2293 u100 100),(R (R Z5653 u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3057 127),Z6551,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z605,Z4064,Z7841,Z605⟩,⟨Z1499,(R (R Z5059 u84 84) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z5797 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3203 u30 30),Z6731,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4388 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1887,(R (R Z5251 u84 84) u106 106),Z1887,Z1887⟩,⟨(R Z2668 u36 36),(R Z6016 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7110,(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4468,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u70 Z1957 70),(R Z5287 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2733 113),Z6139,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3642,Z7254,(R u1 Z212 1)⟩,⟨(R Z1154 u24 24),(R Z4764 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z5538 u90 90),Z2191,Z2191⟩,⟨(R u49 Z2920 49),Z6340,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z506 u90 90),Z3831,(R Z7648 u110 110),(R Z506 u90 90)⟩,⟨Z1393,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨Z2351,(R Z5718 u106 106),Z2351,Z2351⟩,⟨Z3100,Z6596,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),Z4174,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5153 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2539 113),(R Z5838 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3250 127),Z6766,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7150,(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4573 u36 36) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2013 104),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2778,Z6176,Z2778,Z2778⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3704,(R Z7288 u110 110),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R (R Z4818 u72 72) u90 90),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z2237,(R Z5561 u90 90),Z2237,Z2237⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z3874,(R Z7682 u110 110),(R u79 Z551 79)⟩,⟨Z1409,Z4985,Z1409,Z1409⟩,⟨Z2367,(R (R Z5759 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3120,Z6656,Z3120,Z3120⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R Z4244 u84 84),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R Z1733 u36 36),Z5186,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2571 113),Z5872,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3268 63),Z6827,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z7175,(R u1 Z90 1)⟩,⟨Z972,Z4640,Z972,Z972⟩,⟨Z2095,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2095,Z2095⟩,⟨(R u127 Z2834 127),Z6223,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3742,Z7361,(R Z349 u72 72)⟩,⟨Z1290,(R (R (R Z4863 u36 36) u72 72) u100 100),Z1290,Z1290⟩,⟨(R Z2264 u36 36),(R (R Z5598 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6483,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z589,(R Z4000 u72 72),Z7766,Z589⟩,⟨Z1447,(R Z5037 u106 106),Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R (R Z5777 u36 36) u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3164 127),(R Z6691 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4340,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z5984,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),Z7040,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z147,Z3595,(R Z7223 u110 110),Z147⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z2141,(R Z5412 u86 86),Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z6276,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,Z7573,(R u65 Z449 65)⟩,⟨Z1363,(R Z4907 u90 90),Z1363,Z1363⟩,⟨Z2303,(R (R Z5669 u36 36) u100 100),Z2303,Z2303⟩,⟨Z3068,Z6559,Z3068,Z3068⟩⟩,⟨⟨Z609,Z4080,Z7852,Z609⟩,⟨(R u94 Z1542 94),(R Z5103 u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2521 49),Z5802,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u94 Z3216 94),Z6738,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4404 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5263 u84 84),Z1896,Z1896⟩,⟨(R Z2673 u36 36),Z6024,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3392,Z7069,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7115,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4500,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u70 Z1966 70) 104),(R (R Z5296 u84 84) u106 106),(R u104 (R u70 Z1966 70) 104),(R u104 (R u70 Z1966 70) 104)⟩,⟨(R u113 Z2744 113),Z6151,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3649,Z7267,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 Z1161 88),(R (R (R (R Z4774 u36 36) u72 72) u84 84) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2211,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2211,Z2211⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3847,Z7655,(R (R Z510 u90 90) u106 106)⟩,⟨Z1397,(R Z4951 u86 86),Z1397,Z1397⟩,⟨Z2355,(R Z5733 u106 106),Z2355,Z2355⟩,⟨Z3107,Z6608,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z658 79),(R Z4196 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5158 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2543 49),(R Z5843 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,Z7160,(R u70 (R u65 Z62 65) 70)⟩,⟨Z926,(R (R Z4580 u36 36) u100 100),Z926,Z926⟩,⟨(R u104 Z2064 104),(R (R Z5356 u86 86) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2793,Z6195,Z2793,Z2793⟩⟩,⟨⟨Z300,Z3719,Z7292,Z300⟩,⟨Z1241,(R (R Z4823 u72 72) u90 90),Z1241,Z1241⟩,⟨Z2242,(R (R Z5566 u90 90) u106 106),Z2242,Z2242⟩,⟨Z2984,Z6456,Z2984,Z2984⟩⟩,⟨⟨Z562,Z3878,Z7686,Z562⟩,⟨Z1413,(R (R Z5002 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2371,(R (R Z5764 u36 36) u100 100),Z2371,Z2371⟩,⟨Z3124,Z6664,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z708 70),(R Z4262 u86 86),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1737,(R (R Z5197 u84 84) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2575 113),Z5918,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z6847,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,Z7183,(R u1 Z104 1)⟩,⟨Z979,(R Z4664 u106 106),Z979,Z979⟩,⟨Z2107,(R Z5386 u86 86),Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z6231,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3756,(R Z7392 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R (R (R Z4867 u36 36) u72 72) u100 100),Z1297,Z1297⟩,⟨Z2274,(R (R Z5611 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u63 Z3025 63),Z6491,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z594,(R (R Z4024 u72 72) u106 106),(R Z7793 u110 110),Z594⟩,⟨(R u94 Z1478 94),(R Z5041 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2479 u40 40),(R (R Z5781 u36 36) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3177,(R Z6697 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R (R Z5232 u84 84) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3322,Z7045,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3615,Z7228,(R Z165 u36 36)⟩,⟨Z1064,Z4732,Z1064,Z1064⟩,⟨Z2145,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2145,Z2145⟩,⟨(R u88 Z2889 88),Z6287,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z459,Z3799,Z7596,Z459⟩,⟨Z1370,Z4918,Z1370,Z1370⟩,⟨Z2319,(R Z5688 u106 106),Z2319,Z2319⟩,⟨Z3082,Z6567,Z3082,Z3082⟩⟩,⟨⟨Z613,Z4100,Z613,Z613⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5108 u90 90) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2527 113),Z5811,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z6748,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4420 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1919,Z1919⟩,⟨(R Z2695 u84 84),Z6107,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3397,Z7081,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7102,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4436,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1929,Z1929⟩,⟨Z2700,Z6121,Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3620,Z7235,(R (R Z191 u84 84) u100 100)⟩,⟨Z1075,(R (R (R Z4741 u36 36) u72 72) u100 100),Z1075,Z1075⟩,⟨Z2150,(R (R Z5525 u90 90) u106 106),Z2150,Z2150⟩,⟨(R u88 Z2898 88),Z6312,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z478,Z3816,(R Z7628 u110 110),Z478⟩,⟨Z1381,(R (R Z4930 u84 84) u106 106),Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3092,Z6583,Z3092,Z3092⟩⟩,⟨⟨Z618,(R Z4136 u90 90),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5818 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),Z6756,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7132,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4538,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5306 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2766,Z6160,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z237 65),Z3666,(R Z7279 u110 110),(R u65 Z237 65)⟩,⟨Z1181,(R (R (R Z4792 u72 72) u86 86) u106 106),Z1181,Z1181⟩,⟨Z2219,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2219,Z2219⟩,⟨(R u113 Z2946 113),Z6431,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3860,Z7673,(R u15 Z524 15)⟩,⟨Z1402,(R (R Z4972 u90 90) u106 106),Z1402,Z1402⟩,⟨Z2360,Z5743,Z2360,Z2360⟩,⟨Z3112,Z6619,Z3112,Z3112⟩⟩,⟨⟨Z678,(R (R (R Z4215 u36 36) u84 84) u100 100),Z678,Z678⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z5851 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z6790,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,Z7166,(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,Z4600,Z960,Z960⟩,⟨(R u104 (R Z2080 u72 72) 104),(R Z5368 u86 86),(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R Z2803 u86 86),Z6204,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3730,Z7333,(R u15 Z318 15)⟩,⟨Z1273,(R (R Z4842 u72 72) u106 106),Z1273,Z1273⟩,⟨Z2249,(R Z5572 u90 90),Z2249,Z2249⟩,⟨Z2991,Z6471,Z2991,Z2991⟩⟩,⟨⟨Z579,Z3883,Z7756,Z579⟩,⟨Z1439,(R (R Z5015 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3140 63),(R Z6675 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4296 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R (R Z5204 u84 84) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z5963,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),Z6876,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7190,(R u65 Z118 65)⟩,⟨Z990,Z4684,Z990,Z990⟩,⟨(R Z2133 u106 106),(R (R Z5399 u86 86) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2855,Z6255,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3762,Z7424,(R u1 Z426 1)⟩,⟨Z1308,(R (R Z4887 u72 72) u106 106),Z1308,Z1308⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5636 u106 106),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z602,Z4052,Z7836,Z602⟩,⟨(R u94 Z1483 94),Z5050,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2510 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3200 u30 30),Z6707,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4374 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1875,(R Z5241 u84 84),Z1875,Z1875⟩,⟨Z2652,Z6011,Z2652,Z2652⟩,⟨Z3328,Z7051,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7106,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4454,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1951 104),(R Z5281 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2727 113),Z6132,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,Z7251,(R u1 Z206 1)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R Z4757 u72 72),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2154,(R Z5533 u90 90),Z2154,Z2154⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6331,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z484,Z3828,Z7644,Z484⟩,⟨Z1389,(R (R Z4938 u86 86) u90 90),Z1389,Z1389⟩,⟨Z2347,(R (R Z5714 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3096,Z6591,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z632 15),(R Z4164 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z5824,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),Z6762,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7136,Z35⟩,⟨Z888,(R (R (R Z4564 u36 36) u100 100) u106 106),Z888,Z888⟩,⟨(R u104 Z2007 104),(R (R Z5329 u86 86) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2773,Z6168,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z291 70),Z3699,Z7285,(R u70 Z291 70)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z4799 u72 72) u90 90),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2230,(R Z5556 u90 90),Z2230,Z2230⟩,⟨(R u113 Z2955 113),Z6440,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3866,Z7679,(R u79 Z544 79)⟩,⟨Z1406,(R Z4978 u90 90),Z1406,Z1406⟩,⟨Z2364,(R (R Z5756 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3117,Z6627,Z3117,Z3117⟩⟩,⟨⟨(R Z694 u30 30),(R Z4236 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z5863,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z6824,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7171,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4632,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,(R (R (R Z5376 u36 36) u86 86) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6216,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3737,Z7341,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z4859 u36 36) u72 72) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2258,(R Z5583 u90 90),Z2258,Z2258⟩,⟨(R Z3013 u90 90),Z6476,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z586,(R Z3980 u72 72),Z7762,Z586⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5020 u36 36) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5774 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3154 127),Z6683,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4320,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z5979,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),Z6881,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7217,(R u65 Z129 65)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z2138,(R Z5404 u86 86),Z2138,Z2138⟩,⟨(R Z2880 u40 40),Z6264,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R Z7430 u110 110),(R u65 Z441 65)⟩,⟨Z1341,(R Z4892 u72 72),Z1341,Z1341⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5656 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3061 127),Z6552,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z606,(R Z4068 u90 90),Z7848,Z606⟩,⟨(R u94 Z1529 94),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2516 49),(R Z5798 u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3208,Z6732,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4396 u90 90) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1892,Z1892⟩,⟨(R Z2670 u36 36),Z6019,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7112,(R u65 Z22 65)⟩,⟨(R Z810 u72 72),(R (R Z4476 u36 36) u100 100),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u70 Z1960 70),(R (R Z5292 u84 84) u106 106),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2738 113),Z6140,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,Z7255,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2197,(R Z5541 u90 90),Z2197,Z2197⟩,⟨(R u49 Z2921 49),Z6343,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3832,Z7649,(R Z507 u106 106)⟩,⟨Z1394,(R (R Z4945 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2352,Z5720,Z2352,Z2352⟩,⟨Z3101,Z6599,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5154 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),(R Z5839 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),Z6767,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7151,(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4575 u36 36) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2029,(R (R Z5345 u86 86) u106 106),Z2029,Z2029⟩,⟨Z2781,Z6184,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u86 86),Z3706,(R Z7289 u110 110),(R (R (R u70 Z297 70) u72 72) u86 86)⟩,⟨Z1235,(R (R (R Z4819 u72 72) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2238,(R Z5562 u90 90),Z2238,Z2238⟩,⟨Z2977,Z6447,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),Z3875,(R Z7683 u110 110),(R u79 Z555 79)⟩,⟨Z1410,Z4987,Z1410,Z1410⟩,⟨Z2368,(R (R Z5760 u36 36) u100 100),Z2368,Z2368⟩,⟨Z3121,(R Z6659 u110 110),Z3121,Z3121⟩⟩,⟨⟨(R u70 Z702 70),(R Z4248 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1734 u36 36),Z5189,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2572 113),Z5886,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z6828,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7176,(R u1 Z91 1)⟩,⟨Z973,(R Z4652 u106 106),Z973,Z973⟩,⟨Z2099,(R (R (R Z5380 u36 36) u86 86) u100 100),Z2099,Z2099⟩,⟨(R u127 Z2837 127),Z6224,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3745,Z7387,(R (R Z374 u6 6) u24 24)⟩,⟨Z1291,(R (R (R Z4864 u36 36) u72 72) u100 100),Z1291,Z1291⟩,⟨Z2265,(R Z5601 u106 106),Z2265,Z2265⟩,⟨(R (R Z3017 u90 90) u106 106),Z6484,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z590,(R Z4002 u72 72),Z7767,Z590⟩,⟨(R Z1469 u30 30),(R Z5038 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2476 u40 40),(R (R Z5778 u36 36) u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3165 127),(R Z6692 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4344 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1811,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2624 113),Z5991,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3596,Z7224,Z158⟩,⟨Z1048,Z4718,Z1048,Z1048⟩,⟨Z2142,(R Z5413 u86 86),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6279 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,Z7575,(R u65 Z450 65)⟩,⟨Z1364,Z4910,Z1364,Z1364⟩,⟨Z2304,(R (R Z5671 u36 36) u100 100),Z2304,Z2304⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨Z610,(R (R Z4084 u36 36) u100 100),Z610,Z610⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2524 49),Z5803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3218 94),Z6742,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4406 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R Z5264 u84 84),Z1897,Z1897⟩,⟨Z2678,Z6027,Z2678,Z2678⟩,⟨Z3393,Z7070,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7116,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4513 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u70 Z1969 70),(R (R Z5297 u84 84) u106 106),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u113 Z2745 113),Z6152,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3651,(R Z7268 u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1162 88),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2212,Z2212⟩,⟨(R u49 Z2932 49),Z6415,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3848,Z7658,(R (R Z511 u90 90) u106 106)⟩,⟨Z1398,(R (R Z4956 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2356,(R Z5734 u106 106),Z2356,Z2356⟩,⟨Z3108,Z6611,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4200 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5160,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2544 49),(R Z5845 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),Z6777,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7161,(R u65 Z63 65)⟩,⟨Z939,(R (R Z4582 u36 36) u100 100),Z939,Z939⟩,⟨(R u104 Z2070 104),(R Z5359 u86 86),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2796,Z6196,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z302 15),Z3722,Z7295,(R u15 Z302 15)⟩,⟨Z1242,(R (R Z4825 u72 72) u90 90),Z1242,Z1242⟩,⟨Z2243,(R (R Z5567 u90 90) u106 106),Z2243,Z2243⟩,⟨Z2986,Z6459,Z2986,Z2986⟩⟩,⟨⟨Z565,Z3879,Z7687,Z565⟩,⟨Z1414,Z5010,Z1414,Z1414⟩,⟨Z2374,(R (R Z5766 u36 36) u100 100),Z2374,Z2374⟩,⟨(R u63 Z3125 63),Z6667,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4266 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2576 113),(R Z5938 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3273 63),(R Z6870 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z113,Z3563,(R Z7184 u110 110),Z113⟩,⟨Z980,(R Z4668 u106 106),Z980,Z980⟩,⟨Z2108,(R Z5389 u86 86),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6232,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3758,Z7395,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1298,(R Z4875 u72 72),Z1298,Z1298⟩,⟨Z2275,(R (R Z5614 u36 36) u100 100),Z2275,Z2275⟩,⟨(R u63 Z3037 63),Z6492,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z595,(R Z4028 u72 72),Z7807,Z595⟩,⟨(R u94 Z1479 94),Z5042,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u104 Z2497 104),(R (R Z5783 u36 36) u100 100),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3191,(R Z6699 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z744 79),Z4360,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5234 u84 84) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z5999,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,Z7047,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3616,Z7229,(R Z167 u36 36)⟩,⟨(R Z1070 u86 86),(R Z4733 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2146,(R (R Z5471 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u104 Z2891 104),Z6288,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z469,Z3800,Z7604,Z469⟩,⟨Z1371,(R (R Z4921 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2338,(R Z5689 u106 106),Z2338,Z2338⟩,⟨Z3085,Z6568,Z3085,Z3085⟩⟩,⟨⟨Z614,Z4108,Z614,Z614⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5110 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),Z5812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),Z6749,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4422,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1920,Z1920⟩,⟨(R (R Z2696 u84 84) u100 100),Z6108,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3399,Z7095,Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32095 ok32095)
