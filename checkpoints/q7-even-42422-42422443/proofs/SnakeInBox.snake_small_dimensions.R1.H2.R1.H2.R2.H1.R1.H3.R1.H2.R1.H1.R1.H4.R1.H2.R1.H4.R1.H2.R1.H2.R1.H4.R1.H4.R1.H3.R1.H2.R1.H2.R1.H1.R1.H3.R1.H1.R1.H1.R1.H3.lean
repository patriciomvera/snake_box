import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95669054717996) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 114360350015526) (lf 32438747504683) (lf 32438747504683)) (lf 15034163414) (lf 141304224653533)) (node (node (lf 10537279621) (lf 119861129461846) (lf 10537279621) (lf 10537279621)) (node (lf 4362543159) (lf 118760544075846) (lf 4362543159) (lf 4362543159)) (lf 1990885) (lf 3522845)) (node (node (lf 12416376981) (lf 1098993770618060882) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171361) (lf 8707908145663846449220) (lf 106115557171361) (lf 106115557171361)) (lf 110016824881924623630630956) (lf 3244397)) (node (node (lf 1564827) (lf 7748461254658811691028) (lf 1564827) (lf 1564827)) (lf 62128917192721) (lf 16309182643) (lf 92369446043676))) (node (node (node (lf 4630814725) (lf 113261241024556) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 111062083518506) (lf 59926403964965) (lf 59926403964965)) (lf 68725987057755) (lf 1007727)) (node (node (lf 11745239183) (lf 860285394489851912) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 118761349382226) (lf 102816351084699) (lf 102816351084699)) (lf 16443580645) (lf 3522871)) (node (node (lf 972865490509791368) (lf 7674593206973476683784) (lf 972865490509791368) (lf 972865490509791368)) (lf 126458200178887) (lf 16980484325) (lf 3219847)) (node (node (lf 1319057) (lf 11140382756) (lf 1319057) (lf 1319057)) (lf 133605092909203) (lf 16577880279) (lf 9298023790048298139676))) (node (node (node (lf 13355835527) (lf 102266795671606) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 114361155321906) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101304989) (lf 2105473)) (node (node (lf 14026940553) (lf 945860936517435434) (lf 14026940553) (lf 14026940553)) (node (lf 68723839311917) (lf 7969840217733447778360) (lf 68723839311917) (lf 68723839311917)) (lf 16577781959) (lf 3162439)) (node (node (lf 14698111115) (lf 127552476479496) (lf 14698111115) (lf 14698111115)) (lf 1663173) (lf 16040911055) (lf 92368640737296)) (node (node (lf 100616656707719) (lf 14764703780) (lf 100616656707719) (lf 100616656707719)) (lf 6241853509) (lf 8389615707) (lf 8264916056523206393896))) (node (node (node (lf 756683911430455428) (lf 123157516910646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 65424633258023) (lf 115461338054716) (lf 65424633258023) (lf 65424633258023)) (lf 106390194929471083827036192) (lf 17248821441)) (node (node (lf 1220629) (lf 945860937054306354) (lf 1220629) (lf 1220629)) (node (lf 9298023808194401632412) (lf 9002893916859104002108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 131957033566376) (lf 3440987)) (node (node (lf 12684861589) (lf 7231871355800711905300) (lf 12684861589) (lf 12684861589)) (lf 44535523139655) (lf 141303419314385) (lf 105562780467216)) (node (node (lf 57727112241161) (lf 1062960569982205988) (lf 57727112241161) (lf 57727112241161)) (lf 135804250415303) (lf 68727329235005) (lf 102265856147496)))) (node (node (node (node (lf 1138821) (lf 105564659515436) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 129753513033766) (lf 102815948431499) (lf 102815948431499)) (lf 121510733439179) (lf 139104664527037)) (node (node (lf 1417361) (lf 123159932829786) (lf 1417361) (lf 1417361)) (node (lf 12953526455) (lf 114362765934666) (lf 12953526455) (lf 12953526455)) (lf 133056612319460) (lf 3309861)) (node (node (lf 14564139159) (lf 7231790284410349322248) (lf 14564139159) (lf 14564139159)) (node (lf 9445602264933595545760) (lf 8707854109065387671632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13429788193594314358828) (lf 3482023)) (node (node (lf 1564815) (lf 7748515297854340235284) (lf 1564815) (lf 1564815)) (lf 16174948559) (lf 1024117) (lf 8264916049926136627228))) (node (node (node (lf 1220741) (lf 138550008840236) (lf 1220741) (lf 1220741)) (node (lf 130304812884139) (lf 120957688315946) (lf 130304812884139) (lf 130304812884139)) (lf 68725718605853) (lf 2105591)) (node (node (lf 11745222791) (lf 936853734980976648) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 134154512400466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16443547845) (lf 3375425)) (node (node (lf 972878685320413320) (lf 7231889363602151653384) (lf 972878685320413320) (lf 972878685320413320)) (lf 1035945575865442438) (lf 1957999) (lf 3441021)) (node (node (lf 15100813457) (lf 828755793682972708) (lf 15100813457) (lf 15100813457)) (lf 133055538421906) (lf 16577650871) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 1523770) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1378164161762451474) (lf 108863999754296) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 794719) (lf 8658067521)) (node (node (lf 3422724115) (lf 12819300408) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187741) (lf 7674728341350577111096) (lf 106115557187741) (lf 106115557187741)) (lf 1908841) (lf 3162443)) (node (node (lf 33537319477269) (lf 9002893888271801679880) (lf 33537319477269) (lf 33537319477269)) (lf 14832771269) (lf 1974385) (lf 94567664025616)) (node (node (lf 127005875298439) (lf 846777889042399268) (lf 127005875298439) (lf 127005875298439)) (lf 5973254165) (lf 16980599019) (lf 95668786282536))) (node (node (node (lf 1400971) (lf 123157785346106) (lf 1400971) (lf 1400971)) (node (lf 135802102669491) (lf 129754989428796) (lf 135802102669491) (lf 135802102669491)) (lf 141302345441489) (lf 3219847)) (node (node (lf 85771907383428) (lf 1098983324385181746) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 8117540273311982485564) (lf 516155) (lf 516155)) (lf 7181262891) (lf 3375457)) (node (node (lf 270363) (lf 101165002326036) (lf 270363) (lf 270363)) (lf 131405666967751) (lf 1153054011731837136) (lf 123154966773776)) (node (node (lf 57728185999369) (lf 1098993765584617508) (lf 57728185999369) (lf 57728185999369)) (lf 135804116164759) (lf 114852675792889672658288700) (lf 117659019165736)))) (node (node (node (node (lf 1204363) (lf 131952938975276) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 8707755006783841157158) (lf 129204361715851) (lf 129204361715851)) (lf 138003407855771) (lf 9445872513900345000124)) (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (node (lf 33539064487979) (lf 129755928952906) (lf 33539064487979) (lf 33539064487979)) (lf 7047258149) (lf 3457321)) (node (node (lf 12416360585) (lf 828737101985251336) (lf 12416360585) (lf 12416360585)) (node (lf 178127595151364) (lf 9003002015344788996178) (lf 178127595151364) (lf 178127595151364)) (lf 16980484331) (lf 3375481)) (node (node (lf 6509830173) (lf 7748569341049868779540) (lf 6509830173) (lf 6509830173)) (lf 16175079633) (lf 16913441010) (lf 105563585773596))) (node (node (node (lf 2617319431) (lf 100067235512366) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 6936804527508742930474) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 8389369885) (lf 2056439)) (node (node (lf 1187857) (lf 860285395295158292) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 134154915053656) (lf 1548349) (lf 1548349)) (lf 7047274535) (lf 3506497)) (node (node (lf 6107389979) (lf 8117333079141820743688) (lf 6107389979) (lf 6107389979)) (lf 14698537163) (lf 7584210991) (lf 3408255)) (node (node (lf 1315106069458231300) (lf 12348489764) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 7852466259) (lf 7852466233) (lf 9298167905236374257692))) (node (node (node (lf 9740061023700435124228) (lf 1687630) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213598867) (lf 120958627840056) (lf 133603213598867) (lf 133603213598867)) (lf 1843423) (lf 8657969249)) (node (node (lf 12013707411) (lf 14094426194) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 9002947957855609290808) (lf 139100906021021) (lf 139100906021021)) (lf 13282160193960349040680) (lf 3178833)) (node (node (lf 103914386186389) (lf 8707800026287440527368) (lf 103914386186389) (lf 103914386186389)) (lf 1810641) (lf 13577380161132323209296) (lf 95667175669776)) (node (node (lf 1035927981128999046) (lf 1098979471933243428) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 7852498965) (lf 16846315707) (lf 1376296))) (node (node (node (lf 13624369291) (lf 123158187999296) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 114362363281476) (lf 135801968418983) (lf 135801968418983)) (lf 9445746397716005191840) (lf 3326217)) (node (node (lf 1499287) (lf 909835989198389318) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 9003056046445689634876) (lf 1564859) (lf 1564859)) (lf 15906726059) (lf 3490145)) (node (node (lf 221199) (lf 115458653700116) (lf 221199) (lf 221199)) (lf 8191291231262545068174) (lf 16577896691) (lf 8265105194513416765456)) (node (node (lf 128104447402121) (lf 93469628776486) (lf 128104447402121) (lf 128104447402121)) (lf 9076798002144061472918) (lf 139105067245805) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204810) (lf 101166478721066) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 9224371956933029609626) (lf 1056891)) (node (node (lf 5301739535) (lf 9298240000213807661152) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 120960238452816) (lf 138001394393267) (lf 138001394393267)) (lf 7852564549) (lf 3522863)) (node (node (lf 14563942537) (lf 936823494652755976) (lf 14563942537) (lf 14563942537)) (lf 1468229559387742214) (lf 132507057823917) (lf 3473785)) (node (node (lf 1319069) (lf 8117513229723985657876) (lf 1319069) (lf 1319069)) (lf 1080987069898670224) (lf 2023543) (lf 7084387479601361141788))) (node (node (node (lf 10134560903) (lf 138550143057966) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 8707755008982864412714) (lf 96218744414351) (lf 96218744414351)) (lf 16980353243) (lf 2023615)) (node (node (lf 10035389081661512728584) (lf 12819152934) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064438813) (lf 129757942218856) (lf 33539064438813) (lf 33539064438813)) (lf 15638257863) (lf 3195205)) (node (node (lf 14698127515) (lf 114358336749576) (lf 14698127515) (lf 14698127515)) (lf 15906513099) (lf 16175194319) (lf 85771570872336)) (node (node (lf 10847144912192706764806) (lf 13556596772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 6241804309) (lf 13872483031964266987576) (lf 94569274638376))) (node (node (node (lf 11342520455) (lf 1966192) (lf 11342520455) (lf 11342520455)) (node (lf 133053390676114) (lf 107764756545596) (lf 133053390676114) (lf 133053390676114)) (lf 1843297) (lf 17249050849)) (node (node (lf 12013756563) (lf 15570821224) (lf 12013756563) (lf 12013756563)) (node (lf 139100905906333) (lf 9003002001051137835064) (lf 139100905906333) (lf 139100905906333)) (lf 1080992019110461608) (lf 3424599)) (node (node (lf 10805813397) (lf 945837291111481364) (lf 10805813397) (lf 10805813397)) (lf 1941701) (lf 132507192074449) (lf 113259361976336)) (node (node (lf 22542605918217) (lf 1044942872669356068) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151126) (lf 9298289549712696230074) (lf 131952670539816))) (node (node (node (lf 1187979) (lf 119860592590926) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 127556503011396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 876647) (lf 3522833)) (node (node (lf 12282159239) (lf 1098989372571549770) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 9002956971651933814852) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9224444023324234301610) (lf 3211625)) (node (node (lf 1319055) (lf 129752305074196) (lf 1319055) (lf 1319055)) (lf 1712209) (lf 16577880275) (lf 9298239956233342550032)) (node (node (lf 127554691580040) (lf 8707628905994274553894) (lf 127554691580040) (lf 127554691580040)) (lf 729175) (lf 139105067049149) (lf 8855446054063609479208))))) (node (node (node (node (node (lf 90117) (lf 8264925065921484406828) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 118758396592166) (lf 102816082665643) (lf 102816082665643)) (lf 51133398278219) (lf 141304224653501)) (node (node (lf 11611021445) (lf 123159664394326) (lf 11611021445) (lf 11611021445)) (node (lf 3825655849) (lf 127556637229126) (lf 3825655849) (lf 3825655849)) (lf 1925351) (lf 3178789)) (node (node (lf 14563860629) (lf 1099008064269221996) (lf 14563860629) (lf 14563860629)) (node (lf 141300197728441) (lf 9003074065242245660740) (lf 141300197728441) (lf 141300197728441)) (lf 13429734148749317144620) (lf 3342701)) (node (node (lf 1826971) (lf 8117396136133673811988) (lf 1826971) (lf 1826971)) (lf 1513271052884099088) (lf 9224480056519836713138) (lf 8043537106642709839900))) (node (node (node (lf 1122437) (lf 117659287601196) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 114360618450986) (lf 59927477723179) (lf 59927477723179)) (lf 53332555816989) (lf 974959)) (node (node (lf 13892722831) (lf 882810539452432392) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 120960372670546) (lf 138001260109995) (lf 138001260109995)) (lf 15638241477) (lf 3391803)) (node (node (lf 972878685320429716) (lf 8707610875103090622472) (lf 972878685320429716) (lf 972878685320429716)) (lf 117661570228358) (lf 139104127590573) (lf 3375485)) (node (node (lf 1581217) (lf 936839987327189028) (lf 1581217) (lf 1581217)) (lf 133055538446547) (lf 16577880247) (lf 113260167282716))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 127555295051826) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 139103322218653) (lf 1056893)) (node (node (lf 14027071633) (lf 990896932791222314) (lf 14027071633) (lf 14027071633)) (node (lf 68723839311901) (lf 8560136028093227171896) (lf 68723839311901) (lf 68723839311901)) (lf 16577781927) (lf 3211591)) (node (node (lf 14698373275) (lf 129751499767816) (lf 14698373275) (lf 14698373275)) (lf 15906611403) (lf 16040911023) (lf 7600815242275805528080)) (node (node (lf 127005875314855) (lf 15570108452) (lf 127005875314855) (lf 127005875314855)) (lf 7852499033) (lf 8389615675) (lf 8855211866882985787432))) (node (node (node (lf 5033517067) (lf 105565599039546) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 118759872987196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709890961617) (lf 1157563658807279808)) (node (node (lf 1243008891726479364) (lf 972882534818578482) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1135011022429847708) (lf 8707800054874742849596) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1925227) (lf 3490139)) (node (node (lf 14832345237) (lf 7748380189865518874644) (lf 14832345237) (lf 14832345237)) (lf 100949364644900102929465358) (lf 9445818464107210014928) (lf 113259361976336)) (node (node (lf 31338833158153) (lf 1044949469739221028) (lf 31338833158153) (lf 31338833158153)) (lf 119311441649815) (lf 68726792364093) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 1409068) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 134151559610406) (lf 129205167038635) (lf 129205167038635)) (lf 138003542139091) (lf 139104664395965)) (node (node (lf 11611119749) (lf 131956025983066) (lf 11611119749) (lf 11611119749)) (node (lf 12416639145) (lf 118760812511306) (lf 12416639145) (lf 12416639145)) (lf 1876069) (lf 3326245)) (node (node (lf 10805747849) (lf 7748299118475156291592) (lf 10805747849) (lf 10805747849)) (node (lf 1153027620231151776) (lf 9003002014245277368400) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 139104396091627) (lf 3506545)) (node (node (lf 8191210140627507527822) (lf 7969876226739257507860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 14027448465) (lf 958565) (lf 9297933718055750565916))) (node (node (node (lf 1613957) (lf 9298122878036193493036) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 127554758180906) (lf 15906218155) (lf 15906218155)) (lf 8389402717) (lf 2105583)) (node (node (lf 13892706439) (lf 1062954524547579912) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 120960775323736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008067021611204) (lf 3408193)) (node (node (lf 1269787) (lf 7305676339897124077576) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 7584211051) (lf 3506557)) (node (node (lf 15101075617) (lf 909820588183601188) (lf 15101075617) (lf 15101075617)) (lf 1089990970954113170) (lf 1112522164304265398) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 114361557975096) (lf 102816619585683) (lf 102816619585683)) (lf 778331) (lf 1056881)) (node (node (lf 5570453523) (lf 12819333180) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 7748515317645549535288) (lf 139101174472891) (lf 139101174472891)) (lf 7584161895) (lf 3195211)) (node (node (lf 10478164998020239958042) (lf 8707754990291166740488) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 15906513093) (lf 62129722695761) (lf 7084324422609508073488)) (node (node (lf 819750800968704134) (lf 882806686598234148) (lf 819750800968704134) (lf 819750800968704134)) (lf 7852466197) (lf 16980599003) (lf 100066832859176))) (node (node (node (lf 1663115) (lf 113262583201856) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 134153036005436) (lf 101717107859607) (lf 101717107859607)) (lf 123709622460577) (lf 3178761)) (node (node (lf 5838921751) (lf 891820491177246788) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 8560262131081817030716) (lf 516151) (lf 516151)) (lf 16040960235) (lf 3408225)) (node (node (lf 270359) (lf 103364025614356) (lf 270359) (lf 270359)) (lf 131405666967695) (lf 1153054011731804368) (lf 131951059927056)) (node (node (lf 10920940896786378440740) (lf 1098997064119549988) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 9076798002144061571270) (lf 114852675792889672121417788) (lf 119858042454056)))) (node (node (node (node (lf 80273610948740) (lf 138550008840236) (lf 80273610948740) (lf 80273610948740)) (node (lf 837765199746654346) (lf 8560226090190170095654) (lf 837765199746654346) (lf 837765199746654346)) (lf 9224371956933029675210) (lf 9445872513899808129212)) (node (node (lf 774704907479498884) (lf 138554572243056) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 94905178124558541550600218) (lf 134153975529546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852630117) (lf 3359023)) (node (node (lf 14563844233) (lf 882780298319003656) (lf 14563844233) (lf 14563844233)) (node (lf 15302434948) (lf 9003002018643323879512) (lf 15302434948) (lf 15302434948)) (lf 139104127639725) (lf 3408249)) (node (node (lf 4362346513) (lf 8117504222524730900500) (lf 4362346513) (lf 4362346513)) (lf 15101206673) (lf 16443654372) (lf 1277980))) (node (node (node (lf 4764803079) (lf 102266258800686) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 8117396148228301717546) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15101305051) (lf 2056431)) (node (node (lf 1224996691971784712) (lf 1062954525352886292) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026797) (lf 127558113624156) (lf 35738222026797) (lf 35738222026797)) (lf 6912794663) (lf 3522881)) (node (node (lf 10537361555) (lf 101164197019656) (lf 10537361555) (lf 10537361555)) (lf 15772278987) (lf 7449731119) (lf 3473791)) (node (node (lf 1315106069726666756) (lf 12616957988) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 5973368853) (lf 7047159865) (lf 94569274638376))) (node (node (node (lf 1188972292462395396) (lf 1753174) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 102266796662930) (lf 127555697705016) (lf 102266796662930) (lf 102266796662930)) (lf 1827035) (lf 8657969217)) (node (node (lf 14161191059) (lf 14497079384) (lf 14161191059) (lf 14161191059)) (node (lf 106115557073053) (lf 8117513249515194957880) (lf 106115557073053) (lf 106115557073053)) (lf 132506789404841) (lf 3211601)) (node (node (lf 121506572230805) (lf 9002956938666584981512) (lf 121506572230805) (lf 121506572230805)) (lf 1941713) (lf 13577380161132188991568) (lf 100065222246416)) (node (node (lf 1035927981531652230) (lf 936852081955274788) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7852302357) (lf 16846250203) (lf 113260972589096))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (node (lf 135801968320663) (lf 115461874925636) (lf 135801968320663) (lf 135801968320663)) (lf 9445746397716005126304) (lf 3375377)) (node (node (lf 1761431) (lf 936857586962661446) (lf 1761431) (lf 1761431)) (node (lf 1564855) (lf 9002947964452679057476) (lf 1564855) (lf 1564855)) (lf 16040943787) (lf 3514795)) (node (node (lf 188431) (lf 118757188632596) (lf 188431) (lf 188431)) (lf 8781650092566125297806) (lf 16846332147) (lf 8265123208911926280208)) (node (node (lf 128105521160329) (lf 7305676356389798494246) (lf 128105521160329) (lf 128105521160329)) (lf 9076798001593970114710) (lf 139105067245789) (lf 8265069178910537269288)))) (node (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422538) (lf 103365502009386) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 9224371956382669815962) (lf 1056887)) (node (node (lf 5301985295) (lf 105012487553032) (lf 5301985295) (lf 5301985295)) (node (lf 103916399583387) (lf 127557308317776) (lf 103916399583387) (lf 103916399583387)) (lf 7852564517) (lf 3162419)) (node (node (lf 14564139169) (lf 990866690986508296) (lf 14564139169) (lf 14564139169)) (lf 127008023109831) (lf 16980517101) (lf 3506553)) (node (node (lf 10805813393) (lf 9002956945263654748180) (lf 10805813393) (lf 10805813393)) (lf 6107619411) (lf 974935) (lf 102265050841116))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 8707773023381373927466) (lf 131403384971431) (lf 131403384971431)) (lf 14832853149) (lf 1958111)) (node (node (lf 9731956873) (lf 12819185706) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860077) (lf 134155988795496) (lf 68723570860077) (lf 68723570860077)) (lf 15638257831) (lf 3227973)) (node (node (lf 12550627475) (lf 115457848393736) (lf 12550627475) (lf 12550627475)) (lf 1712331) (lf 16175194287) (lf 85771570872336)) (node (node (lf 100617059377319) (lf 13959299108) (lf 100617059377319) (lf 100617059377319)) (lf 7852417093) (lf 13872528069060052320312) (lf 7600833269868454576168))) (node (node (node (lf 9731907717) (lf 2064508) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376620322962) (lf 108864268189756) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 106389051217826615441096736) (lf 17249050817)) (node (node (lf 14161240211) (lf 15839256684) (lf 14161240211) (lf 14161240211)) (node (lf 864795044787617948) (lf 7674728343549600366652) (lf 864795044787617948) (lf 864795044787617948)) (lf 1080992019110461608) (lf 3490135)) (node (node (lf 103914654638229) (lf 972858889278357524) (lf 103914654638229) (lf 103914654638229)) (lf 1941725) (lf 141303419347177) (lf 138548129792016)) (node (node (lf 57727112241189) (lf 1062957271447273508) (lf 57727112241189) (lf 57727112241189)) (lf 119311441748167) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 11611119755) (lf 123159127523406) (lf 11611119755) (lf 11611119755)) (node (lf 9076653869361651826838) (lf 129755526299716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1594336947366314084) (lf 3293461)) (node (node (lf 14429642887) (lf 990906280049344592) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 8117540277710028996676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1941613) (lf 3309929)) (node (node (lf 1564833) (lf 134150351650836) (lf 1564833) (lf 1564833)) (lf 62128917192783) (lf 16577880243) (lf 6346436651858344083484)) (node (node (lf 1044936279962468488) (lf 101166210285606) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6510288983) (lf 141304224719085) (lf 9298167911833444024360))))) (node (node (node (node (node (lf 1161938600137375748) (lf 100067101294636) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218878664843) (lf 120957419880486) (lf 96218878664843) (lf 96218878664843)) (lf 67626206978123) (lf 141304224522429)) (node (node (lf 1187973) (lf 131955757547606) (lf 1187973) (lf 1187973)) (node (lf 4362543145) (lf 129755660517446) (lf 4362543145) (lf 4362543145)) (lf 1990887) (lf 3195173)) (node (node (lf 12416376969) (lf 666607514057605128) (lf 12416376969) (lf 12416376969)) (node (lf 869299194305118368) (lf 8117513262709334491216) (lf 869299194305118368) (lf 869299194305118368)) (lf 13429788193594314407980) (lf 3375473)) (node (node (lf 1237135) (lf 9002839851673342902292) (lf 1237135) (lf 1237135)) (lf 1513271053890756624) (lf 2007157) (lf 8264898035527627112476))) (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 115460130095146) (lf 59927477723173) (lf 59927477723173)) (lf 8389369947) (lf 115457138689183988937637950)) (node (node (lf 11745222795) (lf 891817738707189768) (lf 11745222795) (lf 11745222795)) (node (lf 138001260044443) (lf 127557442535506) (lf 138001260044443) (lf 138001260044443)) (lf 16443613413) (lf 3522875)) (node (node (lf 972878684649324680) (lf 93467615510536) (lf 972878684649324680) (lf 972878684649324680)) (lf 126457663250566) (lf 16980484269) (lf 3391869)) (node (node (lf 1843361) (lf 1062940778772611108) (lf 1843361) (lf 1843361)) (lf 119861130453138) (lf 16577781975) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 103366441533496) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16980353181) (lf 8658067569)) (node (node (lf 936836693155233928) (lf 1062954526829281322) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570745373) (lf 8707709980683172020280) (lf 68723570745373) (lf 68723570745373)) (lf 15503777959) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 134149546344456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1810635) (lf 16040714415) (lf 8264898028930557345808)) (node (node (lf 100617059360903) (lf 15838576676) (lf 100617059360903) (lf 100617059360903)) (lf 6241853461) (lf 8255135803) (lf 9297933724652820332584))) (node (node (node (lf 1171595) (lf 9298023806540972556346) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 120958896275516) (lf 101717107957927) (lf 101717107957927)) (lf 141302345474265) (lf 3162371)) (node (node (lf 10537312403) (lf 990896933328093234) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898615964) (lf 9002947960054632546364) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 7315742795) (lf 3539291)) (node (node (lf 14832607389) (lf 9002758786880050085908) (lf 14832607389) (lf 14832607389)) (lf 100949364644900102929432590) (lf 1153054011731837160) (lf 117657408552976)) (node (node (lf 57728185999397) (lf 1062963868517138468) (lf 57728185999397) (lf 57728185999397)) (lf 135804116164807) (lf 114852675792889672658419804) (lf 9298023796645367906344)))) (node (node (node (node (lf 1138823) (lf 119858310889516) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 7748515307749944885286) (lf 102816082649227) (lf 102816082649227)) (lf 121510733439131) (lf 9445872513900345131228)) (node (node (lf 1286277) (lf 138553095848026) (lf 1286277) (lf 1286277)) (node (lf 12953526441) (lf 120959835799626) (lf 12953526441) (lf 12953526441)) (lf 7315726437) (lf 3162407)) (node (node (lf 12416458901) (lf 9002677715489687502856) (lf 12416458901) (lf 12416458901)) (node (lf 1153027620231119008) (lf 8117540285406610391122) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175177963) (lf 3539313)) (node (node (lf 2214830097) (lf 8117450179329202356244) (lf 2214830097) (lf 2214830097)) (lf 132506252353743) (lf 138554908754148) (lf 95667980976156))) (node (node (node (lf 13221666949) (lf 8855446056262632734764) (lf 13221666949) (lf 13221666949)) (node (lf 15906349229) (lf 129753781469226) (lf 15906349229) (lf 15906349229)) (lf 6510321693) (lf 2105567)) (node (node (lf 13892968591) (lf 860280997248581652) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 127557845188696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892455) (lf 3440961)) (node (node (lf 3959660571) (lf 7453250292487068925960) (lf 3959660571) (lf 3959660571)) (lf 1486246156383641610) (lf 7584211047) (lf 3539325)) (node (node (lf 1315106069726691365) (lf 936842186350477348) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 6241853523) (lf 7852597337) (lf 138548935098396))) (node (node (node (lf 9740061023700435124228) (lf 1572928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213631667) (lf 115461069619256) (lf 133603213631667) (lf 133603213631667)) (lf 778327) (lf 1056865)) (node (node (lf 10134659219) (lf 13154902084) (lf 10134659219) (lf 10134659219)) (node (lf 103916399599773) (lf 8117450199120411656248) (lf 103916399599773) (lf 103916399599773)) (lf 7584161893) (lf 3359055)) (node (node (lf 10478164998020239958036) (lf 8707773004689676255240) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 1712325) (lf 13577312605488510992464) (lf 94567664025616)) (node (node (lf 1035927981531660455) (lf 990893079265738788) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7852499013) (lf 16980598971) (lf 102265856147496))) (node (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 108864805060676) (lf 135802102669479) (lf 135802102669479)) (lf 9445746397716005191888) (lf 3211529)) (node (node (lf 1237139) (lf 909834889686761540) (lf 1237139) (lf 1237139)) (node (lf 516143) (lf 9002983988851651575868) (lf 516143) (lf 516143)) (lf 16846266603) (lf 3440993)) (node (node (lf 270351) (lf 107762072190996) (lf 270351) (lf 270351)) (lf 131405532717199) (lf 1153054011597586640) (lf 138548129792016)) (node (node (lf 101716168335497) (lf 1062977062656868388) (lf 101716168335497) (lf 101716168335497)) (lf 8191327264458147414166) (lf 114852565098911132447113276) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 7084369473998944649260) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 8707800042780114944038) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8191345281055680184474) (lf 9335178535360133824700)) (node (node (lf 1171471) (lf 9298167932724164952142) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 115462680232016) (lf 103916399648939) (lf 103916399648939)) (lf 7315693637) (lf 3408175)) (node (node (lf 14564139157) (lf 891787497707962376) (lf 14564139157) (lf 14564139157)) (lf 1630279) (lf 139104396091621) (lf 3424633)) (node (node (lf 6509830161) (lf 9002947938064399990804) (lf 6509830161) (lf 6509830161)) (lf 16174948497) (lf 138554908754148) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 8707691958588081111082) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139103322218715) (lf 2056383)) (node (node (lf 1225023080250851336) (lf 1098983322371915796) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35738222026781) (lf 129757136912476) (lf 35738222026781) (lf 35738222026781)) (lf 16040927463) (lf 3547567)) (node (node (lf 10537361547) (lf 103363220307976) (lf 10537361547) (lf 10537361547)) (lf 15772377291) (lf 16175194347) (lf 3506559)) (node (node (lf 1368103) (lf 13153894436) (lf 1368103) (lf 1368103)) (lf 6241804357) (lf 13872528069060857757784) (lf 6715389554328785485864))) (node (node (node (lf 1188972292932182020) (lf 1785946) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 133053390700723) (lf 129754720993336) (lf 133053390700723) (lf 133053390700723)) (lf 1827031) (lf 8657838145)) (node (node (lf 12013723795) (lf 14967046232) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472877) (lf 9002956965054864048184) (lf 139101174472877) (lf 139101174472877)) (lf 132506789388457) (lf 3244369)) (node (node (lf 12684861595) (lf 9932406804) (lf 12684861595) (lf 12684861595)) (lf 15906611397) (lf 132507192107241) (lf 102264245534736)) (node (node (lf 1384489) (lf 945863679390810148) (lf 1384489) (lf 1384489)) (lf 1761367) (lf 16846250171) (lf 119858042454056))) (node (node (node (lf 10537279627) (lf 138551351017536) (lf 10537279627) (lf 10537279627)) (node (lf 7010591510958326464662) (lf 118760409858116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9445746397715736690848) (lf 3457297)) (node (node (lf 12282159251) (lf 1062958376529264710) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 7969939303522319876164) (lf 1564847) (lf 1564847)) (lf 16846250155) (lf 3539297)) (node (node (lf 1319067) (lf 120956211920916) (lf 1319067) (lf 1319067)) (lf 8781650092566125265038) (lf 16443662547) (lf 9298140877041540218896)) (node (node (lf 101166412513416) (lf 7453250308979743342630) (lf 101166412513416) (lf 101166412513416)) (lf 1777753) (lf 139105067245757) (lf 8855364989270316662824)))) (node (node (node (node (lf 2483200005) (lf 8265006130714777223212) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 107763548586026) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 1056879)) (node (node (lf 9731956875) (lf 860280996443275272) (lf 9731956875) (lf 9731956875)) (node (lf 138001394393259) (lf 129756331606096) (lf 138001394393259) (lf 138001394393259)) (lf 6778560549) (lf 3359031)) (node (node (lf 14564139145) (lf 1098953083654012936) (lf 14564139145) (lf 14564139145)) (lf 118211393151111) (lf 139104396091565) (lf 3539321)) (node (node (lf 12953329821) (lf 8117540251321749930004) (lf 12953329821) (lf 12953329821)) (lf 133605361377491) (lf 974903) (lf 9297996768450533867548))) (node (node (node (lf 13355786375) (lf 113261375242286) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 8707800044979138199594) (lf 131403384971407) (lf 131403384971407)) (lf 139103053766813) (lf 1958079)) (node (node (lf 14026940559) (lf 860285396771553322) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860061) (lf 134156257230956) (lf 68723570860061) (lf 68723570860061)) (lf 16040911047) (lf 3293509)) (node (node (lf 14698111123) (lf 118756383326216) (lf 14698111123) (lf 14698111123)) (lf 14832722117) (lf 16040943823) (lf 9297861653864642740240)) (node (node (lf 96218610196615) (lf 14093533220) (lf 96218610196615) (lf 96218610196615)) (lf 5570600981) (lf 13872528067960540692536) (lf 7895981175048344272936))) (node (node (node (lf 11342520453) (lf 105565330604086) (lf 11342520453) (lf 11342520453)) (node (lf 1499191) (lf 111063291478076) (lf 1499191) (lf 1499191)) (lf 106390194929471084095537184) (lf 17248952545)) (node (node (lf 14161436819) (lf 16376127604) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730668) (lf 7969876248729490063420) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 128108541542568) (lf 3359067)) (node (node (lf 12684894365) (lf 1098959680723779604) (lf 12684894365) (lf 12684894365)) (lf 1062970472298791108) (lf 132507057856721) (lf 100065222246416)) (node (node (lf 31338833174537) (lf 1098986069003108388) (lf 31338833174537) (lf 31338833174537)) (lf 135804250415315) (lf 68727329366109) (lf 100066832859176))) (node (node (node (lf 1286283) (lf 131955220676686) (lf 1286283) (lf 1286283)) (node (lf 9076653868811560468630) (lf 134153572876356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 3391773)) (node (node (lf 14429905047) (lf 1098992671106433104) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 9002983993249698086980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68727060930605) (lf 3178861)) (node (node (lf 1269911) (lf 7231952420594004721684) (lf 1269911) (lf 1269911)) (lf 53331750412305) (lf 16846315731) (lf 92369446043676)) (node (node (lf 127555698237576) (lf 103365233573926) (lf 127555698237576) (lf 127555698237576)) (lf 794713) (lf 141304224719069) (lf 95669054717996))))) (node (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 127554489745446) (lf 129204361732267) (lf 129204361732267)) (lf 104576584825608357357961242) (lf 139104664527069)) (node (node (lf 1286289) (lf 138552827412566) (lf 1286289) (lf 1286289)) (node (lf 106115288719529) (lf 134153707094086) (lf 106115288719529) (lf 106115288719529)) (lf 1990891) (lf 3227941)) (node (node (lf 14563860617) (lf 81372987424776) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231151800) (lf 9002956978249003581520) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13429788191944845590572) (lf 3457393)) (node (node (lf 1564823) (lf 7674692292762348781588) (lf 1564823) (lf 1564823)) (lf 15101206735) (lf 958579) (lf 94568469331996))) (node (node (node (lf 13221568645) (lf 131952938975276) (lf 13221568645) (lf 13221568645)) (node (lf 12684992683) (lf 118758665027626) (lf 12684992683) (lf 12684992683)) (lf 6241869853) (lf 2105595)) (node (node (lf 13892706443) (lf 909832137216704520) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 129756465823826) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906676933) (lf 3350935)) (node (node (lf 972878685320429704) (lf 6789167505832317108232) (lf 972878685320429704) (lf 972878685320429704)) (lf 126458200121478) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 12953329809) (lf 11408850980) (lf 12953329809) (lf 12953329809)) (lf 133055269986450) (lf 16577781943) (lf 119857237147676))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 107764488110136) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1135030266232520860) (lf 8658067553)) (node (node (lf 1204243) (lf 1098983323848310826) (lf 1204243) (lf 1204243)) (node (lf 106115557187757) (lf 9002857885863061717048) (lf 106115557187757) (lf 106115557187757)) (lf 9076870068535266164902) (lf 3342663)) (node (node (lf 1286173) (lf 7748515291257270468616) (lf 1286173) (lf 1286173)) (lf 1941707) (lf 8855513644349823500462) (lf 8855193839290336739344)) (node (node (lf 127005875364007) (lf 16375513124) (lf 127005875364007) (lf 127005875364007)) (lf 7852466245) (lf 16980599027) (lf 95668786282536))) (node (node (node (lf 1269899) (lf 113262180548666) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 127555966140476) (lf 101717107957911) (lf 101717107957911)) (lf 123709890961569) (lf 3187075)) (node (node (lf 10537312389) (lf 1062954527366152242) (lf 10537312389) (lf 10537312389)) (node (lf 532543) (lf 7969939299124273365052) (lf 532543) (lf 532543)) (lf 7315742763) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 93468420816916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 114912858300615) (lf 1085498367919587536) (lf 119856431841296)) (node (node (lf 57727112224777) (lf 1098992666072973348) (lf 57727112224777) (lf 57727112224777)) (lf 118211661586583) (lf 114852675792889672658419772) (lf 113260972589096)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 9002893904764476096550) (lf 129205167055019) (lf 129205167055019)) (lf 120410684874907) (lf 9445872513900345131196)) (node (node (lf 1417349) (lf 131956428636256) (lf 1417349) (lf 1417349)) (node (lf 105565532897448) (lf 127556905664586) (lf 105565532897448) (lf 105565532897448)) (lf 7047258181) (lf 3375401)) (node (node (lf 14563942549) (lf 9127100424) (lf 14563942549) (lf 14563942549)) (node (lf 1613893) (lf 9002984000946279481426) (lf 1613893) (lf 1613893)) (lf 132507057873069) (lf 3252619)) (node (node (lf 4362346525) (lf 9002893894868871446548) (lf 4362346525) (lf 4362346525)) (lf 132505178595473) (lf 138554908754148) (lf 102265050841116))) (node (node (node (lf 1105927) (lf 9298167914032467279916) (lf 1105927) (lf 1105927)) (node (lf 129754989961386) (lf 134151828045866) (lf 129754989961386) (lf 129754989961386)) (lf 68725987057693) (lf 2105535)) (node (node (lf 7600842263877932630150) (lf 12819005460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227823600260169882) (lf 129756868477016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047274567) (lf 3473729)) (node (node (lf 6107144219) (lf 7674611221371986198536) (lf 6107144219) (lf 6107144219)) (lf 1486246157188947978) (lf 7584211023) (lf 3383707)) (node (node (lf 10773348923201055662084) (lf 1062942977795899428) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 5973368901) (lf 7852597305) (lf 9298086840443081441308))) (node (node (node (lf 1188959098322862084) (lf 138551351017536) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602945163411) (lf 118759604551736) (lf 133602945163411) (lf 133602945163411)) (lf 778319) (lf 1056833)) (node (node (lf 10403094675) (lf 13960208464) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021037) (lf 9002893914660080746552) (lf 139100906021037) (lf 139100906021037)) (lf 7584161833) (lf 3490127)) (node (node (lf 10537361557) (lf 8560226073697495678984) (lf 10537361557) (lf 10537361557)) (lf 15906611409) (lf 13577380161132323242064) (lf 95667175669776)) (node (node (lf 1035923583082487942) (lf 1062950674377408548) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6241689621) (lf 16846315739) (lf 105564391079976))) (node (node (node (lf 11476885643) (lf 119859653066816) (lf 11476885643) (lf 11476885643)) (node (lf 100617327796375) (lf 111063828348996) (lf 100617327796375) (lf 100617327796375)) (lf 8302034753247350751392) (lf 3293449)) (node (node (lf 1237127) (lf 936856487451033668) (lf 1237127) (lf 1237127)) (node (lf 1581247) (lf 9003002003250161090620) (lf 1581247) (lf 1581247)) (lf 15906726091) (lf 3473761)) (node (node (lf 221207) (lf 114359142055956) (lf 221207) (lf 221207)) (lf 8781650092566125297862) (lf 7718199347) (lf 9298086833846011674640)) (node (node (lf 128105521160359) (lf 1099008059235991588) (lf 128105521160359) (lf 128105521160359)) (lf 9076798002144061571222) (lf 114852675792886373586534460) (lf 131952670539816)))) (node (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 9002956955159259398182) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (node (lf 3154255887) (lf 9298239990318203011150) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648923) (lf 118761215164496) (lf 103916399648923) (lf 103916399648923)) (lf 7315693605) (lf 3506479)) (node (node (lf 12416458889) (lf 909801896485879816) (lf 12416458889) (lf 12416458889)) (lf 1468229558850871302) (lf 16175177957) (lf 3449251)) (node (node (lf 6510092321) (lf 7969939277134040809492) (lf 6510092321) (lf 6510092321)) (lf 132506252353681) (lf 16913440996) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 1425454) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 7674692304856976687146) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 123709890977949) (lf 2023663)) (node (node (lf 1225023081257508878) (lf 1564708) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 68723839311931) (lf 134155183489116) (lf 68723839311931) (lf 68723839311931)) (lf 16577798375) (lf 3178821)) (node (node (lf 12550643867) (lf 107761266884616) (lf 12550643867) (lf 12550643867)) (lf 1053962173398212746) (lf 16175194343) (lf 3539327)) (node (node (lf 30239724216359) (lf 13288128548) (lf 30239724216359) (lf 30239724216359)) (lf 7852499027) (lf 13872528069060857626680) (lf 7084324435803647606824))) (node (node (node (lf 9731907719) (lf 1835104) (lf 9731907719) (lf 9731907719)) (node (lf 133053122240658) (lf 134152767569976) (lf 133053122240658) (lf 133053122240658)) (lf 1827023) (lf 17249050865)) (node (node (lf 14161207443) (lf 14765514844) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472861) (lf 8707854095871248138296) (lf 139101174472861) (lf 139101174472861)) (lf 131957033582820) (lf 3342673)) (node (node (lf 14832345243) (lf 882786895388770324) (lf 14832345243) (lf 14832345243)) (lf 1810629) (lf 132507192107217) (lf 1179664)) (node (node (lf 31338833174565) (lf 972885277557686308) (lf 31338833174565) (lf 31338833174565)) (lf 103367511432038939215151174) (lf 16846119099) (lf 123156577386536))) (node (node (node (lf 11611021451) (lf 117661569302606) (lf 11611021451) (lf 11611021451)) (node (lf 9076653869361651925158) (lf 120959433146436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 876645) (lf 3490065)) (node (node (lf 14429642899) (lf 936859785985917002) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 8117513256112264724548) (lf 1581121) (lf 1581121)) (lf 15772246187) (lf 3162467)) (node (node (lf 1319063) (lf 127553281785876) (lf 1319063) (lf 1319063)) (lf 8781650092016033906830) (lf 16443662515) (lf 9298167898639304491024)) (node (node (lf 127555698237606) (lf 7674611237864660615206) (lf 127555698237606) (lf 127555698237606)) (lf 6510288983) (lf 139105067180221) (lf 8265123222106065813544)))) (node (node (node (node (lf 4630683653) (lf 8855301941074556616748) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 108863060230186) (lf 33538124898341) (lf 33538124898341)) (lf 6510321755) (lf 1007735)) (node (node (lf 9731956871) (lf 12818907144) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393243) (lf 134154378182736) (lf 138001394393243) (lf 138001394393243)) (lf 15906709733) (lf 3424567)) (node (node (lf 828750302433935496) (lf 91268592222216) (lf 828750302433935496) (lf 828750302433935496)) (lf 127007486173319) (lf 16175177901) (lf 3187075)) (node (node (lf 15100813469) (lf 9003001981259928535060) (lf 15100813469) (lf 15100813469)) (lf 120410953375891) (lf 7986667575) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 101167015591986) (lf 131403384938639) (lf 131403384938639)) (lf 16980386013) (lf 9445859000902036996286)) (node (node (lf 10805715081) (lf 909832139498405930) (lf 10805715081) (lf 10805715081)) (node (lf 35738221912093) (lf 7231970454783723536440) (lf 35738221912093) (lf 35738221912093)) (lf 16040911015) (lf 3342661)) (node (node (lf 12550627467) (lf 120955406614536) (lf 12550627467) (lf 12550627467)) (lf 15906463941) (lf 16040943791) (lf 92368640737296)) (node (node (lf 127005338443943) (lf 14496235556) (lf 127005338443943) (lf 127005338443943)) (lf 7852417045) (lf 2056315) (lf 8043555127638289121320))) (node (node (node (lf 11342585993) (lf 113261912113206) (lf 11342585993) (lf 11342585993)) (node (lf 31339772796967) (lf 114361826410556) (lf 31339772796967) (lf 31339772796967)) (lf 106390194929471084095471648) (lf 17248952513)) (node (node (lf 7748434236364146507923) (lf 860288695843356722) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730652) (lf 8117450201319434911804) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 131957033582760) (lf 3391835)) (node (node (lf 14832378013) (lf 91269397528596) (lf 14832378013) (lf 14832378013)) (lf 1695823) (lf 141303419347153) (lf 102264245534736)) (node (node (lf 57728185999399) (lf 1062958370958917668) (lf 57728185999399) (lf 57728185999399)) (lf 119311441748119) (lf 68727329366077) (lf 7084387486198430908456))) (node (node (node (lf 1417355) (lf 138552290541646) (lf 1417355) (lf 1417355)) (node (lf 1515577) (lf 114362497499206) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3490077)) (node (node (lf 10134659209) (lf 1062964973599031378) (lf 10134659209) (lf 10134659209)) (node (lf 11806492703664705568800) (lf 9003002007648207601732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 1269903) (lf 7674674278363839266836) (lf 1269903) (lf 1269903)) (lf 62127843434513) (lf 16846315699) (lf 7084306414808068325404)) (node (node (lf 1400875) (lf 107763280150566) (lf 1400875) (lf 1400875)) (lf 15101272279) (lf 141304224719037) (lf 7084333445201925619756))))))
set_option maxRecDepth 524288 in
private def p23362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98a11bc2ed046d08c6176823084670bb411946b585ce2c5217dc2e705f50be617382f886c7113c1b146b38d6a1aca352c6b50d491a8635a86a08d331ad434c46798d6a19e233fc6f30cfd1b3e37986ce8d4f1bcc37146778de619da345c6a70d1519c635386708e0f1c2438346918e121a4236cc7170db11c3e39387248dbf1c9c36f46a38e4e1a8a36ec72f0db91b3639786cc8dab1c3c36a46d38e421b4a002c71f0009189639986248e6b1cdc31247318e621892332c7350c490016332800485270ba414944078896101a1ebc44d07ad0f6622683d886cb113c1b2445d8892117222dc44908b52c661e48b18941b065c506430d83560c325dbc455176d2dd61788b74973f06545cf4b7b8caa2dea388c2f50e21305e2518312965f10f4597424385ea090a1bbc45706ed104e229841286e3115c1b8436f88ae0dba1bac45706e909de179827684f70bcc13d427d85e609f2157c2f1055d0aa617882a8854f0bc415343f388aa0fca1f8c45507e10fbe22a83ee84eb0bcc13a427985e609e22cbc2f10b2d0fae22a83ea87db11541f6430785de0c1a182c2ef060911c62288470964f14e4593441b88a6106a20bc453082d105622984148833114c20c446f88a211ba236c45108d911ce228847285af067416b4b5188aa2d425a9c2f316a53056250858e93a3031401f81ce9397272c1e989d0848b072c0e884bf0489304e242858e8db71bcc36d469f8e2e1a7a608c03f0315303e29d856492cb0684062496192c22592606c1a30615302e31f823f03150ca602384c50651301e05480a500252836224865508b9258e4b183b107960f1c4c44997856a301a4b1c963077e0eec4c54963932e0f4c57a496192c2258c1e98a0c92c30efc1dd896098130afc603c42d17c5301617a80a10e21300e1df8af69803050404e818a97ff127c26e46818d6a1a025f1c19717c52ff609885c50736101a5fdc1a1023d1186224846097f3009c1894bf788aa11442004bf5897613725f9c5370a6a12225f8c13300252fbe224864d175616d45f6c6ed0e2b1c5c38a4beb88920644216845c97d312ec26c4be7933e2bfc1de8b10942f18a4318860c941f195c28e860e92cb259450b83bd141d2f9653e897b077a2aa25f1c4490caa11745be82fc97c313dc24442ab85e20aaa5efc17502fa047a5eecbcd17b706640be816697b3034c1d44bd797a22f5601d81d097a7114c22a83a297a3130c25f863e979f080c1544bcd8332047a5e5c0d3074d2dd62e682aa8df7195c5ba46e78df619be373866e979306840934bc781e209ea5e2c4b906492a1e5438a9306c22a7a364c4bb03991a4e36486929787025c11b42ad85e20ab25e0c2f10b9a0ab25dfc4f700e60862123c2f5048d2ef61218bbb8a8614fc244430d8cc20c325dcc6450bd12ede07983ee976b05d40be81208d7b1b9c35e4bb382ea05f4093467b8dce19ea5d8c4a50c12163a5d7c60b0b212eb624184850bb12ca62628b2897570ff422e430985de19840d5830897530e040ca8097174f1bbc33ac7090cea02da5d2c66103560c2a5d1c53105da025c11a42d785ae196c1854ba18c920bea5cfc4490ca20e0422f4b9d834e0c2a5cdc49506212d062498b4088eb198423a469b8e3e1a6a23ac451035611d2581cb9b0936125c5814b9b93b6124c4ee4129936a07644ff4125824a05dc0944b9980360c44027866d8cda1ae25bdc2e716f52e5e00d8310972b004c07a824f04f12e4e3978692972325540ec895e8cfb1bac393867c971f03cc0934b8d8b92171c2444b8b834e2e2605080c4970f07644f24b8585de0c325c1c5cb087a184a5c0c5310aa10dce22b80ad06e52dfe224819716f6117c5bec6b10de31bcc3784b7b832e0bfa5bcc029019a004a5bbc2f10baa2dd629a863e96e7114c17885d70c7d2dc62c080dd04ad1bde2b8859288f711ec37b850696df12440d84b6d8d0a19b6390866c96d714ec2b44b698066014a5b3c5cd0c7d2d9632b860c96c71c0434346fd83ce06ba37bc6fd0e3e1bda5b0c54b09ca140a5afc19902452d76049814f02b2062a5adc29b03152d66188850716af1aec380c70f0e012d560ae80bf01252d4e2d480fd04f1042e08580ff03152d462d480fd07dd2d3e1c48b4d8a7215a25a5c17902ee091c31b827a8e2314ec123469d8b761a743978710969301a40494b4788a211d22b6c4bb03de142613585058086074223bc50908ee14122b3c5670c5615b25a2c4e50a0d2d0e24485470ae618fa23cc47909a1033606780cd03150dce2a28372967b0bd4122461788ae15141bb46158c2a189c30b400380062cf2382c45706e51b2639787048d831c7c36446678cce1b024d5c4e709ca26aa361c6c30d952d062ef8506967f03cc0c546f9800212bc18b46698cd21be2361c6690d852cf6272832c96771b2438f86fc84830bd4120468d8e3e1a3259cc0d301d12cde3778b358e1219d2599c0f701f6004a07ac0f901ea004a598c0ef01da004a185c2ef06152cbe2e58139082d2cb604b80b8965715a424f856a9653011c0e84b2788a60e2419883728b2f0b240ce830a85fb0b9c17e45918b2e12042c84b2581a215dc12b4b23879a0ed456a4b218c5e189c09b82aa963f29a42a58a668c5b18bc3168b1d807e010c0c54b1b805203a258cc3af0782266258bc223044a269a58ac19705f5) (q (ReplayFast.packedGroup 6 0x1afc33880529aef00645b74d7589d20cb25b6cb6d035d35ce17982f51ae3131402381d29adf120c00681d29adb125c0d98b63168935ae1ed8d69807a0c9a197c06309d20cba6b3c5750b19359617882f301ba160412d4735805a305a280c7010a011a6634c87349ac715ac1a985649ac30bc417a8d509abf0bc417a8c8e98cb061c0bd8c649abb15dc12a4d5b856a212a6acc5db0b29355e0168c8c9aab15d46654d5382c62c6a3cac6070b211e462ba86070b291e3e3c8878f056e1e526a8c0690425353e1ed84b9064d353601683129a9712a45fc4d4989462fe26a3c57517b1351617982f51a8700ec0e54d41871e2f1a69fc84d056e212269ec65318db064c6364d3b9a7634f443d837f0ed134f61c0837b0ec534ee3b5887d06fa223a69ccc7f035d34de24283250aff0e841f9457b8afe15ea66ec013180e33721cbc65d03520e5c2394d3583520e5c32e8b469a6705e43824d3181e60482697c6290c6e1592696c1a3060934ae0298d2996da06c2678c64719e1349e04e8d25813e004a691c135026632ce02d8cb29a43069462bc65918ad311e62382fe9a3f10fc68f4ce78356339a68fc6590a4a0b3c3094d1d8b4e09f268dc19f08e13466315862d048d330e0ca837d1985098e2cf80eb04c5189638386249a2f078c4e14d159266294c0f389b096f301a45bc4d138b3a098a58ac589162930a62678c289a2303f41f94d0f8b3616da06bc0db01ae062a5dcc5c1084a2ee2686c2f1026e062a685c139066a1062684c6270ba2175459584889887151405683748b8b0a4c68482fc8263080415985c50262310c1498d098d461aaa683c06909e2085a5e0c2d1178134160cb8c4298a310e46284d03826e2dd2270c5770b25137e26f847d09c1340605481c5048d33fe011809299fb12942c74ced8a8a33b267dc4f5043117ae2e085ea99f309d42d1825899ef03441294cf581fa0fc2679c0f307e133c622e8c190bd11a86350873499df301c1234ced815a091a675c373177e308a672c33119c92f3e27e8bce99d304f40c54ce78cc211ca672c6270c5610640bf870499c70a1c5c28cd98c5218ac66c472d8e5a052a670c0291691337e014809299bb081459e4cdb82fe106266bc1bb0486090431b8cd699b306ec1238cd7830a09ea66ac4c5008e0c9a64bc2c7192d308e0568c2299a719a435c41fb809606d426481fa99530bc46544cd1804a00e40094ccf82fe0312666c2bf0cfd332e2508592999314742b44c3b832e30ea663c47f090e164a65cc489146f168c5a5494f841232e2490c221146d24664a7891903b6248236fc6df0dd5331614483088cff0bf40a5867f0d61330e04c80b698b3196462c4bab8cba2eaa660c6570a3a2daa65fc65f181932f629c8c8a997718cc6344cb98496004a5cec65f1739324e0968c92996f04cc09a8012996b04ec0c54c93857a324a659c05700252f0609b8bc0996312a42c94caf8c5218c43094cad8cb217343094cab8b4218fa654c5d1055615ee2bd863e994f197c1854ca58a6608d2651c6b10de21182650c5d50559327e2e584350c25327604b80b6993710bc323845e9933196c6064c97981a325610186270c560ab40bf8c689927170c1494c918cba11ca647c4f1042932362548312967f115459f4c018cba3002645c65f0ad5322617e85eb190f1c3c3554c8581ce03940094c8387fe2e3a628c5cb02723142617cc2f0a9d30c632c843f1861320612082470a7e086263fc68b0d7d31f604b8201016e2e8c63dcb930ce531e60c2811e98ef06942384c5d8cae3172632c27f023d0d9604d8364810710bc0414c418cbe19d60d18c64810706441c08b9f18821bbc0b8867480ef020c03b801298eb147c2b34c3f832230fa639c0f104f131c633081ab18c931be04b8c6d85fa311c05b4c6b8ba204ec12882ae98d3080c59e4c678e1a153a632c28d17091cb6340872c9873049461c812098c705e40c2812098c300ec0e74c5d8722317262fc4bb039d317621f8c5b834a11ca62cc19f088611ca62bc43f08e530060cf8c0098ab12e41b74c5382721062628c3310831313e5b18506988306446204c4d823a2e12625c3310c3b050c2eb84188aa718dc1f8454d8aa618742a64c498ca60bf2623c6770d6131160508b3c9887195417e4c41973e30fe33e814a987b02846124c3b8caa30dc17e4c3981e20a3a61bcb7d08bd30d625084dc98671c1c2a8470d8d661c32618c1a9072611ca617cc2708c130b601c8060985704745a34407825e17041cd8406985314bc2a84c278de21c2a612c53b1679308e2a28b3c984314cc11b4c1f894612e426e490787a6241a4b1c96317c919e633c8550983b17042034c1b830a049a60cc70f0dd52cde5cf8b370171302e0f089c2861b0bbc1864c01888211ca01cc0370072062a5fec49f09b12fbe0d18b84979f02dc2a786798cf21c325e3c53906e92f0e29c8562977b0eec4b64bab8a3e2daa5d0c53b04851a9635286f4972b03742c0825896ff001c00780e896bb0bd46054b5580522d725a5c2f317292c561fe8bee8e6f0bcc5e3473385ea2ef2397c64d17550b9e1738b7e8e4f114c600444b88962ff237dc5c90df51c961768bc28e430bd45e7471f85ce2e8238bc65f0ad11c260bd8b4a8de7008c5aa42ff85ce0bfa11ac2ed04691b8e0c98b2c88bf112422f426385d6) (ReplayFast.packedGroup 6 0x22a2684c6331a112d6624a8b589163190c4584c6f832631ba5ebcd4517ad346600e81b0915b0bc44564b61891a2d8264ec0a91a311cbe0c98c9c81070b140414407884e101a224c4490e5d240e24e89029a83197c5c24d1781f2345a37ec0190df922ae07888aa8aff16842bf4d1f8b9a347a685c43b1a15326e0c88c9a9907069464146b58caa1ad2198c3870661341e1158d06965f028c6a0445388a62cba6d1c2e5026e0aba6d0c48f172d367e06680e899eb16a467a4d9d896a12dc31f48b187fa22c26cdc06900ca2cf26ccc8890ece0df443c4d918c6e18cc2c18bf2882f173c20b4d8f808a0c8a20bc139073a10ec20b4d37801e03dc69b4d8b88760ea26c4c4bd064935f631e863708aa03ec1f88d7b8082062a68bc1c104f507a60f48d169aef15ec12c445788ae028c0c5453d8a7a1222198c43306623394239817502f210643198704999b064432a8ccc85cf19541734d7389fa19142a74d59835619842384d3980d20862674c62b0c661832393c1a10e4e32cc2298ce89a572cc408f4d1b8dea1acc5bd4d1182c201a41138cde99ef15dc2c74cd385a21842652c0d101d119ee0d980e38d1219ec0714c89801e095a619c1e71aed3006034821697a7058458d4b67806234aa5a2c0211b1d240e01083109203058417248ff802203a247ec51b05c90c5e1b083168dfb124437e48fb89e2086247cc1970caa0bfc5be8a0c91ef00b4253831291eb13c429348f38aee23c606882588d8712743614317806a12cc18b48ef888a059a476c1650c1d23ae24383aa91d301cc27b833691cf15dc12c48e5801a024a471c29505b9238604d8ca491bf146c1cc48c78322230422f48c58a361592461c88306fa21da45ec6530a5e064c1bf88bd05fd23066138550917f194c17c48bd98661aba45cc57517a5110e32c84431a3522d632485c1191122ce1c88c009163112421585890e5e2fb42db48ad8cae2d9a455c28b04f5134666984d09153035c1d348a78976226a2b1c6370ac5228e10b8483039d228608d8109031500562578014913709940e847038b523442361c0210365098632a845e8293233413081488cff15d42c94261915e0f3c1e982608523063c33f426191ba235c17882ef02ca182c16f4149919622dc44d88cd093a008400082f305de052445883bd07a60f3c1e488e304c2237c148821f051e06cc08e81d50d122284337803100a5098645883d311d20ef41e788e5093a008400081d703621a1c3808261043e16442ed860711ce138e273850684c323a44708575117a1b0c6b0870311ce0874271847f114616520a4c14904c20ef41e983cf05231b0c24e80211152229c11281b30d0e1c041484791856e2022361c6c3118e230446184a50f21229e48188ff118a15d445387028523139414848a9915235ec3818cc711f122a64618345117d229e23f85928523141c2ed82910b22231a148c5070bb61c0c23f84870b2a2372130c49d004222b46b086c30e06087445984e308fe121c0d986870e022d042838d591169052624e8021043e06cc344867b115e0a4417882f310820004130825f01920f241e982f105de211c07181490c9e16dc17f88a58d661c72451c5db0a0d227e0698b1a9137233444d88af1aca0ef41e98901113b0bc41798d5c91370bc41798cf68e070bc417a8d7e8df300040da81f48d870bc417a84f11afd0cb65b18502802b00cc6cc4001916e1be42488001065a0054015834d06820d5c38186c3035e1a1c34287010cd2227444d88f711f62d142ee8c8d11f922766c8832c8e070cb41a0834d06b2005400088b70df2124445c8d7311ea23cc478854b09ca140c381868b035e07540f38d4511491b0e37c88b7117207540f386c2913712bc2a584d0802b005419646c780a21b9c2684015861e005445b432d865a2332256cd890d110cb61968001116e1be424884ad03ce34e444d44ad865a000445b86f9092222e425681af03aa1b0e6a2889e895b22dc37c84911b150cb600088b9119a0cb46a281d5116e1be4248831118fe2dba196c001119a22e410e8d6f116e1be42488d7306221adc36084ad114a227411088ab068e0d4c45388a900c613a41b0832c895b1afc3458001116e1be40f38b6e800322dc0108001119a22dc010801591720d641a08d7d1b25000645b801900421be424888b9002a0004363868b035a07546a283591145000645c86f9116e00642568021000235cc1ac88eb068e0d4c4768d9911dd005645c88b70042005417982f50d8600ec0e9847d06262332361c8b70032008437c88b91ae6228c45288ab069a0d0445486c3114d36661b08316913722dc00c83108df3226c46c46c386c2000c36186f89b2f12bc2684d958d860cb26c9c8cd1b230d6446d4d798aea0e9a44dc2f311720bd425d81d3000e305c46688b905e60bd436481f1113e22dc24e82f311720bd436481f1113612ec0e9802f03aa35e26c7cd8b0361226e010801b113536360d78d8b8d121af41884d6f85e20bcc17a82151ade084a6c4c66f16d1096e068825a9b0f121c2c74d85806635e66bc83109b070bc417982f51b0309541298485001e074a6bfc069043512b66b982f305ea12b425781d3007622926bec63505e218f417982f5043a35f424184f903a600341094d7d85e20bd410e8221042a22ea6bdc2f105ea13dc039821a9af3))) (q (ReplayFast.packedGroup 6 0x2e1e25f8da6942b1edc14087b492a32ae44a181e713891eee50a8b8712a11cb639687ba9aeb1f9c3f6837b0fdd31fe3f187b9057e1e02386cc490e1a398a5fdc0631ae91e0e20f878296032cc45fd498192fa26141dd8980902b0a141418814923f078c48f49038d8631fc4814ad586ae18324f6c49b1579254e24a848f13d925262488497093a2c024a3c4bf039d243655e83d312f1242e48583d3077a2b52485cacf077e2b2a484c9471212242c1dd890c928f251c1e983bd12a5251e4a483bf128d27a61de89e8809b07640264e818442259a513ca2704422aba73dcab107a625ca605ca7d14ea0f2c4b649419816250473d890e98173a0460589a09d03079c0ec8a069cff25040f2890e9cfb2f941df83d314e539ee0f381db123d27564ea8957077e277273cc943121e08844924e2783b2389a73bc93d140607644df4b1f953a08845114a2b9cd2297c58f882691070fe44414a139456299c10f89c288af384466780c508ae38a24d1c40101e60fca096c2b502591fa63f683fb0fd124664d1891893c70ff43f649a393c607840f389a293c7278c0ec8a12809b00c40264e27806239da11dc23b1c4d39de24b804d8032013273acb31024d015602a8b969ce700cc0188a109c9f16047274e71803a2422493c495160524464938221122139a658b8e689cdf270c5158221157139b650e8221136939ae4db8221143d1e6e3cd879f10360ae44314b17962e28b410f89c49cd3286c53482211365206632888c088b7064422d479b8f360afc15a88188f371e1c159879a825b04b414842fb831e0bea707ce0f023d06e632781b905fd18ee31e863b01ae0e926f1c63d0c76378a4ccc99907762632733c65305fd399653a8d8d137d398e329854e977b2ef44b84c27984e1532730ca4f155a16bc5584c2f8ca230ba64dc1970caa11845be8d0487af166c1eb4c9384060b3c11746a599361a946494e5f80ba07f272ec00f0289396e2c483fd085633c272cc37d10d506e645285b8806b00d40dc4c5386fa20f221bc43718a5395e0bb830a9cab0ffc0914e53832e1182291c523091139466f680129c8307f40fb805903a5304631e863b1c8230440e94e4f81ba0ea221ac4350c19393616f822e9c970a043a94e499c520fca17dc59d05020bea6c6c49d1b192db60d28b4680a72db4029445b825a116a723c0dd0e0537b631e863b01aa37b2722c5930c1919b624e866c85f7193c17d4e43813e012271ec633044e0aac71e4e418086388a71fc85b10ae108442a4e3d89e6086a71dc1a9168d38262508e089c73128c7044e37897a0c8271ac47d1c692d2e68b8b4a9c2305dc708414d8322053271ac47f0a8d38ce24a866c8f1b1e3416188389c4718f4319863b0c56388a718c2af05bd38be0338065031538b601580929a5318f431d823b047a34a25adc63d0c7638647008b5a9c57001c0744e2980820c92713c4f3042d371e6448dc69c4b01bc0c54e2397a2074a710c3791a41387e12c827c999f05d46674e1d98d62fca6ddc51b1b75386e0ca8dd09c3313cc10a4c81801a02a46404e178c6618ac307835b0c212f2602f80f105162f226e0c391168d054e0d285370a7218ac31b83ff1b8a11c46e081529c1f383c0924e15832a0df4230471f831e0b0c38f88a51c0d384e24284870a8d09de222851b19d103e613c827701f2073a708c1850189383e07984009c1b13ac2934e0b89e63002391c7230bd1136625a84d89c1312d426b453d8a8214f2703c6430b1216da641cdc51912320a07dc3ef07d603ec1924ce38b02122230dc28719c606ec38445bd96660fc22dcc5bd0c3616e20a9cc8906420c94698800f1afa054c0744e058b1217a2701c5171bfd30fe057818a88b730fc22d4def87e237bc1f54e0180da085a6ffc3950acd274663089d0887b10f46294dfd8c9a11826fdc5171bf30e442b34df78022003c0574df581fa09f26f9c3910356315a075c0eb07b136f66de8c808d4300f41b8426385d6167c35082629be310bc1618db69bdf03dc1d44dc1800e0c9261bc419082604f41d346b58caa30dc35a4d978ca21182694cdc103150136694804c8dcf00cc3738d969bdb03640c54deb828604ec1d44de981fa09ea6f3c021036136360108d8c9253006401089288a0314043434c2b834a30aa34ec69d04c537960b28ce89b9b03646e64de381ae0ea2396c37b0f8119f6097872d0bd505362178c9b0cfa05326f0c325015209023a3c16505c91d0e3a387430e8b0dec3a24dcb80ce372a1b6c36d06b9377e5ca827c9bbb04d409f82e29bb710e43064dd982860aba6ebc047039d36f60528dbc85f70bec6eac8a50b75374e0b280929ba316744584dc182fe37041204dcf828604e41714dcd852e09626ddc6330c5636ea472c00711c9372e0aa80929b930a3426f4dc7823a04141f84ca3832e328a6e2c3ff19e50c6635b86670631370e00b89129b830a6c0378c809b7f0a6c10c4dbd80d209026ddc43f0c1936e605089649b6f28345be86b49947195465186b48dcf1b9c0284db5834e2e126d9c011012536c604382e49b5f06ec455466d803619b26d6c03d178919b6028866d172d36ae09b82aa9b5302841204da78476151a6d2c0a10336031202ac01b0d7e19c402a4c89807a0c92268c4d106210da61b48d8891370994644889a9173003410b48a99172) (q (ReplayFast.packedGroup 6 0x2adc53585e3157a0d64749419f8882067c62b83530c29010605a804107fe023445982eb06260d341a0847d18b20d8c190826310fa0cac4494263811a02d4175834d00820c4c1ff834108fa0d8c1908c59010e098c3b1876d065716245434263833e110404680b505d60d34239804106260ffc24083410c4e10dc1d1847d06c60c841318a87155221dc1cd887884c702d4175834d00820d64046831307fe0d8c24083410882067c2398627086e0e8c228807d012211fc403862f166231640778c7102d639a458b8155031602542c488751d1a21fa0b5c589105102d6077804107fe11044598451114a0d342268c671166021c0488041016a11440cf8441011a01f407783ff0b0a22941c3834d08d21134332816b02ce0ac4312847d09020524598818b0ec61dac32983f5089e14bc3b2826304fe217468742638eca34ac0fb8059036a02bc0dd823f0b561d7431f82810b7e098a0b5c0b5114a0d3445980ef008211341bc83ff00fa0234220819f08a2319c0b382b1166205240c580951a7a0cac0b54625889a1b342c98149090e15dc2ba857116862cc406f8c070c491b3624285928ccb128426b8485199502d645980ef00821134452834d18e2021c05a8760889b045408981fd03ea12846054443894a361c29343638882067c239862f0c5601f40468b3100820ffc048808708a20d8c1758b55080b02ac642436386260d0423e8e9506dd05ae459816b10f90cae04c864f18da0de445240b581de31c405a88b310e50ba62ba83a282d70e1c45240b5833e1104228804107fe319c0b382b105d616140778c7107ea024403e808d103621b4325844d0b362cc40b58d0f04fe047c02580b510d60cc41c38443177221bc62c883b0e1e21d417685310b821cc205ac44d06fe026429780b50ce619dc36686dd0e160d8c6b9832b10ea10f4168886f10c6112c20282e90cc905ae2cd819f08821144633816705621614048871b0e261c6436d86770d9e1c3c383881b177221ac1bf852f013202dc6b9836302d621d419583d9087a0e6c4374bb986620e1c4378c59177221d2725ca7115320f3c4b74c898ae2332a61cc1f5181712ec26b4bf1890a135a452cc590b21217645282f88c4b0bd4686818b1b7a06f45f84443833e11441c380ad1a1a33aa175c4411ba90106077807d088222cc0cf84511ab211c423784430c4e18bc1bc8387069a0cec21b82eb0c4a11f42428041007a32142c687f79d0e18b673d8c0a808301f40468b311d2e18b40208c848c4b01f40468b31191238a431642eb8c5233cc31786410122021c03e808d0c4a1fdc17587fb901619e642682c110b50bae73a827f051619e417547f780fa023404a8b310c5b01f43fb81208c4b18a4679862f0c820244043807d011a0164316809502fe02bc6d782eb0c4a0ac464281668c4b31b4725867885d721ac40d886d10e621d4437885d089e14bc2cd85c105d618946b9467998da1dac3b1876d0e9a13f429787fa8c5b18b40aa8b31031518b6316810b02cd18b602c8bf081df021c03e808d088222cc0cf80ef1ab211c423783870cf230e4072814f09be1f444a0862d00253a7673487b89d3712147144e979a62363c0904dd59d0629dc55b83d312e9319e0be817f027204cc1d28c491baa25c4515c3cf14e50c2623e84830a4d03be459808709be0ffc1fa807d011a11040cf845106120cc41c38ce708e63164320862b18ce3a5c07787d11282335462183750396073c0bf8185190a004c242811f0746099406f40ef812202ac07787051a1a0d1c5df82dd1a7e28aa74bc061006e00f41ba43099166021c1848679809619e2746c37f1a7922f65298e8d136119e63e8885110b21d5c1bf80990a5e192c267867901690c2645984df117a058408a83090fa221341428d14917b3a5c459808709be110474d8ce70fa221443ab884d099e0a1445e4e9b869a1f442678e9994f22acc1e789769d2f22cc42c4e95864e010438248079662086460081371a1a32746038c8501be0a540b34791900e1e444094ddf807a01826eac07d076a0ee446687f712d9319e43a88930eda1fc44438193050a133c2cd8dd505fd312653b8aa3077a25d2351c2d90d2b149430a467d831a0b1433e45c585aa3262149c6330c4e159211ac0fd19ea2d446eb8dde82e318cc313856882db03c413e416985660804329853102d208d40b681710b8905a634a8b930d461aa414981691891231e26984d517191fee3298c6705f1136e25c84da8fef02440438b548fcb07bc26f47df8ca2231a3bfc77f0fca0af43ef47858fee1fec21487848f0710b43c14e939d261f0c4e085e1138d3a4e53b85e114f93a4659887268263065c0984b8789e62e1a4a9c49d12a5249e27d892686cb14cc1b24d378b4234da21ec5cb087937a62d48de89baf13146eb457f81ee15fa685c5d31a15340e1688d02903320646cb4e8f940e075c4e14da79b4e0a0c142885c9d1b076c4fd46ff897a122227fc4ff0da61bfa745ce610b6216cc55d4e898182159a441c3fd11053a1e6058e85878e0f244bd4e7d80de0a8406c814497cb00f46c44b45937e2ab40ed8a0293d300ec4a3495d80e2103c0a247c3893a2d12396c72d0f8525664ac89e912b925661dd83d312b12ef673e8bbd17c93a0e741897b079a25b2741c3d1079e29f2731c4bf0399369e3f182810fb9) (ReplayFast.packedGroup 6 0x260632a8e528afb15f44c04ecd81563b3275bc53b1da53a2e32f8b6a9ae712446b94e3d88a23ada506c0691419304613f8e8a96b713cc5ad4b4b9c7a382a48fc5a3169522a62ba88a8897f12fc60841dd923e26844d881dd121d2c7e58f89ba94c329841da8a58993f028c3824ba38cb2327a349c5310ca22e8c349854e9877076449a4873899e1542403c87305b5186604c88068bdf10bc61d42d383260b4a2f6c5ef0c3217b2794c24b055d3c9e25d81f117a93c961ed8cd49e470aac15384f51801222644887a908522222790c3cf077a2b4a75fc53b1d7d3c7e24e848f13853c764b98ec712e93c6e013806095ef0f1c1d88af69a370f0c1e083ad15f130660c280a70156049c69e8122941f195468d4a0d844e31622cfc11303f903ae2cf80ea93f70ddc1cc491f93f6247a308c6c117f50f66319861082df0e6c1ec816f1839191e2e682cf141d0ade2e18197056d03ae1cd80ea8a9f0e042a745eb8c8e0b045068c190bd5346e68d8e5296fb196c6da4a19943226c41108a5490c7191c4318b7d1c290ece1d98af685a714bc1694f19875a262278bcd8d13613c564d88d8d148d379e32985508bd3170432485e8944f289c4df4183830618fa6adc49d1bcd1e3e3c78d5a8967006424b832d035d00d625980349e2718c430746df888a32ba22ec42f0322191c1fb84070dbe1172788c2891de60a541824f0f84da0742779c1a3051203c477982789e1b18dc1214bef8cb62fba785c39906b93c262978c2e9e0f03cc1f64f058dde2cd46614b0d961a2bec1dd8b128e4708043914c7b8a720dba470c63113451c8e6618c7b11c1185e05686168dbb170420386430b121b743914f038afa0e8a780cb2919d93bfe0cc8d0c8f1f0b0c3c74d5b9ab61e3a77ec1a30cbe0a245c242b7856e396a3c2c7830f091aee35d83829b9f15e41d4429f9b9e0a7c5d64efb8ad215ac77cc4b917fd3bde6f887809deb0dec3f34e9187fe11d25f2c05b1d2113b629c8be489d713ac276863e987f38bc61f4eed9dda0c2a774c53b1dd132d611c8cb511f53bce3148b84988b2eec24484f11679276e2118db686073164181863e8ff3084429f8c448feb1fd41be87f893b303745a849538aea0ea24a4c94912a6276c24689d89de3066409a81229ddf263c1e1898c9dc713c47714207890e081a776c179048d3bae00f83109dd3195c2b54ee780d208ba772c6290c6e15aa771c8fb042a01b41234ee1953e2a5c1e38a70871f028c29c838f0e093b7e28d8568845713c41158d389bfb06546fe4edd8cae303a76dc0f10a0937d62d48df49db3082c2ea82ae840f081c3994ed7890a120426b4ed583a21b2401f8b3c8b2b12a42ca440988120ea2769c1bb048d3b461fc85ba9d9f0a346964ecd8a720c741ba4c4f989e06ba626c1a3189932ae22a8caa9d97121424084dc9d93197428f870d872215a2169c37f0e1906760ce82d29a7b009469e47658c961ab435787150e0e1d942dd4ec7878a0f0c4bd42918c9204bc21482909d1b02647464ec58a720e242b543078cbe0c1a761c2d51a553b0667d8cf497fb0c245fe4c278cbe36d2609c47d18252e7e1c08c27173d3896109806d1c4927ee0eb81d91265247e48f89fa918314c4398c6510e620e04460498188160e8a485c90b1301092672787028197032c1244ebf8c6e27a413d4ebd87de062c0698d269d77034c1f74eb9890611fc26b4eb785ea197429d863e9d6b197c2b24eb39bae02b467d4cf1885e06446784e678e622df47334eb185ea150c31f4eaf97e615aa74fc4b9064105060a08e9e85a70b4c6534ead81e63aae0cc81209d53069c1824ea78942135a0d4c1a908dd321e64382fc8e3f0a0438f41438286175c1554ea5897235a2751c4390b213a862ba8bb69d3f04f40094e9798ce122266dc1a108ad174e1b783710c66336a2e7c5cf0ba61222749c5390e093a3e05183749d0f197462d4e7b896e168424446d580560c4a362c6d50d8938ee32c8e3a9c8b196423646cb8da61b2a5a0c2251681313e2738c4e9c6f01946f7c06b0e09361e02886710dad35ce0f28d189a7b034c009456f8cba11b2124c56f04911a8e22286a29a57196c183445f8ca2117a35ac1970d6933ee0238cfa9a1f06942374b1d963a074a67dc4c50649319e2d283f098b30a7467d4b178a761c4458b82429843120c23f84dc977315ec12a45798afa15e431f4b438b4218fc2be83f2962f029410c4a87978a12e471480470e2122f625d81d08d771b5435d48a5872215aa2b9c5730ae218fa43ec1ef17e9052e0c682c5029521ce2e682ae8bcb170421285e490c7064c16082fc90bb026c61045338a6606dc3924523893e135a289c5130a45201e0c98c4701711cc632887308ed7192c1c087310dda1bbc38a87070b6a1d9631185508e6306541c084608e2700ac60b470b88fa120407d8def0752003c19246db8b12216a34ccab1156e0f0453e41df917a3a3c0f281df13411896260863e889f367426b432b88fe121c195444d9872137a21bc94103f21ee21b1ccd5048e151471b413581ce039417a8c07031604d4642432b8b923912176c013180e00ec12342eb90b21d5c131c37f10a108de0c982fc8363113c17685330d3208da0cfcc47016d03be078811e81c7007407181b0816b064c0dc4041816a01040b0819f01de216c0ea84410b12)))) (q (q (ReplayFast.packedGroup 6 0x3f6e14381fc9fb311441934fd7802202ba7eac5730b2611f42d54fd39e7e072a7e8ca0d05363f3e5e88b1c9f5f0d1450b471f8b3a1c7a2fcc5f91f5d3f2e6b781791f953f3606180bd031530de61b83a29f9738042418b1c9f93142c32b85150bee3f1e7d0863e9f8b18c414c827885530b7412682a885eb0bd41218b3d007e3eea181c03f03a10bb600682ec86030c041814ef78fd21f8c3f88ef70fd93f0e3f18ca30fd93e7e0d080a1010a3e7a7e0c21d05c93efe5eb81de9f7b11d41a78d589f772f440e840f796e203da7dcc3cf13113ede4c483d317cd17462e8848885db001c1764cab9956169424445eb884217aa72dc6430cf922c60ca8e5b0c3e22c23bac41f0ee9229632e88a49f6b31ac15785d509113ece0d18d9e9f63035c1d34faf8c0a18fa7d6c165169123a662188e89f573eac1e783d1159d3eae56683d315b13ea61e689829f4f0f4c1e88afa9f4b0f241e583c515fd3e8e4c18ad9077e2b4a7d0c5a70b4612227cfc2f5041a0a6c7cecb3103153e6e2e7814108313e662c88593059611fc69c488f8c9619344474f97847208347c24ee39dc6090a7cac4f109113e4e17a86030a2214842bc84889f2317dc301863e9f1f0e241924f8d85ea2cc477a4f8b918e184a7c4c17b03120312578c0c50312115a575c06d015d2b065608f8915e216c45754f898b5e16cc5764ac78036123c3734ac38206043c0c54ac1958e2b0c2d68ac09f03019c0494f0f89863c3a774c1b5000215ec13884eb091132d609d818a9953074465b80f503150bb600782ec8d77125435d8b968f3f05fc0bc816682bf057c7c0879e82bf0b0415f87ac82af057c0ab818a988b0284622853b187a333c654822a808701a40218cde96f314ec6cd802305da0bd41158cb5027603d406a8f270556189c2b54b559dd219e2362c6c50705010e0348b5502b2010c5bc4f87814202fc5ea82ed0276368a7c2cb311de13e0e2fd85729f030b1443a44d1891e13427bfc1171efb04140c546c7806212c43634f7b804600ec7bacc0100d2120c7ba82128d3b1a7467d461180360144308866a9a1334241564f798d3a36b27bbc119020e062a7bac01303a604ec1258f229ee732dc0c54f7181a2004a2f1c5dd0bc629aa350c0370d413dbe2548d669edb2e343064b5f96622d7a402c805050220227b0cf610e993dae2698f348827173c2094f698c5218dc2b44f6781da037a7b0cf6110413d9631a84189cd739ac5424f63938228a41108ab49ec30df4412449b893634627afcb3307d93d7632f8c4c850716741414cef8a6a33ba434c57b04ad219e20881828ebf1d7c433837d10d13d6e3a0837d0fcd1d763ae837d10bd396672c87609eb31db443f837d11213d5e2e78418854b0a9410d4f558b9605127a9c39109bd3d46177865f1b393d3e42c885106f6215a7a6c82307f620927a5c42f08421e9a70dc0d7002504fe09f813b0025136629c84d88f971f5c70d87ca8d3b0d1c1c74283836e0a0c34e4f4985ee1e3c16f8a4498f305e463c4da385e603c40c542a99b460aa27a3c0a7013a0e6277ac1a10142062a747c7ef0e821fb47478ef49e8b39ec2de44db893e136a7a1c659087e11c27a0c4311c0939560d280f31ca93cfe021803f031536de150818a9337367c4ccc14f0315263e17a82f31b6e00024c4c999131e266c1e68988931f0ed41db898e933326644cf430385de09b413583031e2301bc0c54cf18b860af46784d7b9576079c4a24bf197e216320d6c497035911462288d7a897b114425e4eff88a23c425dcc451177132d62288cb4987f114461f44eb88a213aa6e7c4511b9d3bc62288efe860711441814ebd88a23bc2450c451114138962288e249d63114475e4e7f88a23ac25a1c451168535de2288d76889f1144227413588a204d2717c4511c5d15e622885788ae711442b94b1d88a22c72616c4511859367e2288d9e821711440854d9d88a23672456c451115915ee228857a9a1b11446864b7988a22de206bc45101ad33462288cd099531144654403988a200e25aec45116b92d562288b548df7114437d4bd188a22f425ebc45117ad2dde2288b76819b1144066463f88a218fa0c5c451031507a60f48e7e9c0b190c7024f3d850a0ff447c4d8786c200cc6c383829e7711446bd83249e7311442f885fb0a222f442444f37807607c462f47f387021fca6dbc861036e20fa6c2c8091b6e203a5b3c01903b22d9a677c50d0ad1229e0f788a697ef00940744bcf80363612271c22109c523ae475833691ab20344078421102511465fb845111a914be2508ecb0b25115604c852f179d1146228845511051dd62158774999300340304beb87fa2faa395c65719911ca65dd8cee82df1cac35387290db205ba79ac50d0a2e1222794cdd719e903de79480f707d93b7e2508cf69bb7195c76f4b3b8b96376a4c6c99d1632263259bc097166d0cbe2718b3b065d3cce59881209e63127c2934d7b808a35ea33ec4290cf93cbe03984f7042d3cb605580129cb7065472d4f2b9bae0dcc67d4b378702065459b474586fe1d12794c3eb19ea168412b4f1189121bec26b462587ee326a25ec4bd0c492e6624a8b989da718cc2b541838302060a57bc3c315ed379e2988de68f1f0bdc3c74e6783463c42148c2c3052134a60cb8e6696b734a45ad4b4b80d22d2a729c13b1e51) (q (ReplayFast.packedGroup 6 0x125c026807513ee27cc4fa8033000501d60ec87d0809b24bc4958931125a13941b087a308ae10bc43d402f809a271404083950ce230f403a84bb03d600bc30841eb834e2742017c6d70ce230f4040807518be00bc5fa848b036a01342648549016213fc13f86b70d7638cc5cb81eb0d721a3c34886d317261abc1c2885d16f620ea35bcc3d1e6e243a27fc6d700ea19c461e808118be00bc6eb8b2f17ea128479b804d01622e6448a891d12220f3448d8345122e0d8443582850fcd01d60268075138913a6274835e88af13fc1c140758102013445b86d70ce23b2c1ca8171134e18444d084e700ea1c5c0d38f510a722fcc25089c7079a3d8c1a289b906be39ac6d6845686bf018c1b08d95062d01d63388611009a268405880751cf200c45cc4337946a087c562404d809a19c461e808118be003c0068007072a27ba026c35f066e19c4058861114121274026435f8ce230f41af8f371cf10d7e3388e79072a01d438b84ed072a05c47a88671165e197c6da83951ed23d746e38d351106289a03ac3951ed219c40408e69017602fc765807506be368c0788dcd04f90d7e040828e80eb19c40408395143201d46d385690c6e1cda19bc671187a02041ca833718be001c006800f13dd0cde2a48081184219c461e86d7066e0d7c058822113e2184401881d91c650d7e3388e78866f088405880bb1e6e0b144f8861100422e6c35b86b90cce1b4c1c1835f1b5a39ac18b8a2100d62f9419b46d78ce20e5458f46718102308410e8c011a7230141ca80a100d214ec25d867112c901d610e82c51cd2195c03a82e48ce3008c7c342ad9662004c0668122833713d410a404f83360ab43cc82bb0f41000e1b083830da21b5c36086710006013a492c4f50c7d236e3f18c9b0fd922ee3f18a0f0fd9219642b8be310991e7652289b1044a2952373cec11be919b617980fd1b6e2d4a208c17d07e610441d446119cda29ea14dc9b314ce24d40f3829a871f26cc53381e712690b1645d88db044222da15cc4b70b550ab615982c10f39066e15f82c505722192061c6570c1d020630880811bfe017c0fc81b50002030c5ce80b10a92075410e8359072a333c769866d055a1e6c1c7819b098a115a336cb9d16aa341a1c7ca13071e087c5098929143e249424886e68c230754061805f010207e46ff854901621a7414d438f921e26dc56389b4853726cc533893514b6124400c86e68103020402f80c3173a02c42a481d5043a134c0f78c05053615741ac8d07199e3e24684838f11fa1e6c0cd8457068e19b44d0890f134e26dc4dc89b500620d84308466d843e288450f89251252361a1c7c9b313fa24d452c80310cd90a6e04081ef180a135402f80c3173a15240ea821d1cd2382c797838f072a15a432b86790162297c4d989fd14d224d452e80310032361c52d8bc5000e38cc1898a588103017c0618b9d03aa07f40fa84d509a602042ae855b0aaa31146678e111a0e34247578da51dd2143414d4da5843a36943cd4eaf86b226cc49a8a59093a02c402a408180be07f40fa80c3173a075410e8e6900d208ec1ca85690cae3abc7bd81c103763dd4040815e9ef73abc10e8e6900d208ec2b48657173a057c6d2cccf036a00040cd8da51fdd3abe0588a5f136629a449a849700323abc02a8a589d5f02c42a48341071e297467d8d8714b53a265578225137d2de65bc8f7a984f22ec10f88b691fb26ec10f8a2285f7218417d87a88187017c0618c3d043a309c620821d11fa310410e8db109a61354620805f0186087432b839512ca15a429a8087010a3fe416d4c27810e3f6a595c9bf0f8629d2564c6570a2a3aba247c48f091a29ea061c0c31a0e3e7c11549ed803e255214dc279201e18a431b8b2a8187030c602829b03de37fa14dc0c3180a0874613829b072a2dac6d28fdc853707c474440c3843a030c7058ff28187087402f81a11ac2382c6008d51090611fc243829b01860a2c58e81f91592068405e8561167e3fb2061cdff00be030a139c49713d9030e6a882950536358426984d503ea030c31486570ac20b94708819b04f23fba061cd6f1c16354414d85690ba2030c7e682731fa103ee07d81850e09403e7d08278a01b068c6a0500b9f4231ca804cd9d17fd1f2e3e587daa00f12dc25d90071cfd3ffe0898ffea00f28345d05005830a15b41234dbf80de36fa801cfa104f9370632e81a51b81400627c84889fff04540fa4ffd9fde07d27fdc06f04313fe62448c6b1a4d3fae24f8fea96032fd468e49ef9966349c4b245bb8c9616ea493c08500f22c0224cc499093a249c4f74ff7894217d42274ff58942163e2b9858e9fe70e5438b499f9f4a267a7f8c06b06ed3fbe25d8b1c91fb021c47e4ac9959215a27f6c4890b561bec2e882dc9fd3127c29183090c0617dc2274c6798022c7a4ecc9d916a52dde25c8c668ba30bc431f8b770ba13e7627c8e7a9a4718c47f44cb5966232d203ac0bb017e008c69180751f392b461ee80de9593195c6d8497f92fe2b441e98ac89fd713ac2934e1d89ea38727f4c4f91f4137662eb8dd89fcf13ac2ec4fe58cae15927f1c5210a223e827f0c57319f93f7e5a98cd49c3b0a7410a4d2585c6069c1ca8e0300f2021464580c51c3a34927eec65705c93f6e1ca85671f12333c28d8ed305ca3f6c0fc865f034e3f3a769c6271da5) (ReplayFast.packedGroup 6 0x21d4438842110dd1dbe69f885a86f725644ea40d981b20dec3bb837f11290dee1bd83810edd2c061bd8f089313099c14b818a925b24b4529447386ae11ca20dc141083522662fa8d9c827704ec7da489782ba05540c547798c6e348a06cc77911320df444b40d581aa0362496c54b14a9131e7728f350a6e131a444c88913120f444964afb8b9a3672352c85b10921a943c94af98f72133c4134af390ae283c42649f592da0ed44b8486793ea36a23ddc8670f752b963e884cf10b12b8e709857295b71cfc3ec83810fad269e27389a6849f093c13e4ac788660e924f3caf31b1a279a2a9ce7f0a122d720edc1db141513fe2a984fe8d3b1a7440d4ac585e63f1a545cf0118852a061d3896294bb308c5df861694b7082c0a24a3d8b4e318251dc42d08561eb251cc3791d1d243e09b890e946b25bc1e88a9e86d300f41b44a3194d625ac1e98a58945b0ed45874a21894e2fe234cc699144229d41e68aaa94430f1c1e18a7693ef3b1c78e83cb156d1fd624085268fe727dc53c47459822398452985ad14ad1d0e3a187f50e861d143f94a1f8a7a0dd2509cbbb048d28466808cdc940726cc3e18a5893f326cc4818a5893ef27fc0ed89b493eb351401d8d43014209121c5c38b193d27ce52389031361010e6b7804293e3148479c49ef857e31b24f4c0f11c3d05be212816e93c305e460c4135833204d24efc3cb1f4d274e1138fac937308e47e544e3892e138a103c47f040d26de3268bea935f0e445d546dd8a2a142c24441eb836a07aa328c64b1851153e328854e884f109c36e42358b5208d24d6c9691357291c1e98a56934b3a2453149a1815e062a4cfc3c1133d262e4c58fa51ddd262e57d8afd07a2262a4cfc3c7133d261e5728adb07a6261a4c7c65d16d925960048cc892631e3c498495f8ab215840c1494d81ea09e24a5cdd905bd24c669f8874925f2c0426e492d87723ee457c492b8af20fba06cc0d903151ad621787ed0d6a1f8a494c7810fe20b0c3f1492381e633cc31c84fe85f70bec438491b84a634dc12a4917931e1fb20d3c63d034d245659983ee92232fcc800490f80de086a45bc59b1da1229649f8a0503b22702444cbe71f6e300c4c4482388b2220a403c793109a0b0c42d477f8f1e1dfa3e4cb3307b601223ddc0d71b9d000e04480028f4332ac31f4799836a000401d8ccf1e7d1b5e6f68252805f06d400081a1199e00ba369c6570c251b464d98c3b13f91b2e4128a0f10351b1e29d8e628007000c40542999e7e073a0dbc95503b6257a0d8c2991aed060609c818081371674321809b036e170c0d846c5831e0bfa35dc57319951ae61fe88248d6f18cc30941818302060c09b8fe68d3b20a4161878685f3193c17c46918c623e72347c0d7075119e640382e48ce3368c0388cb28b4b0bc42d246258b52100203accb700e913a640d88250c4a208a157c1b5039a07ae0008bd080a3363c02840bf99462092040c26511460aba028cdd71a3a0c82002cf291be9000e001851b000a2e740018081017e07ac683867900a107ae2ad849f0aba301425d8c4480a3001405f80030102157452f85490162286c0288f890972336a05fc081000a2e7405f80bb0d1e07ac613808700f2013c02b829b804632d400941eb8d1e30f479b80030aba00140f5834703c107ae7bc800283c3286c52f89fd14b613a452e4081800607ac0408d070ce2301400280030a9202c434e829a810307ac00280810a9202c461e8a130ce226cc49a829b092200646eb81e113f907ae0028b9d03d6021c0af41eb80061a3c1ac8005187a02ec0408549119629640f5803b128e2294043807906b62f943358a6483d726cc0f58a128d1f030405f8005000608746838b79180901461a38a5b00a22972338c005173a19e20f5c1eb13f919ae4448f4b0f5a108c446442f8fe21fb421787808b4b04fc7bb456382821052258c1811ec90e563f882c10fc50e161e88fa2800b0014001821d09620e5428d838519162e2c7058562825b193c09641e983d234522b1c0871a4913fe5a18e9689a3169426344b1800a015c0018079017602fc01183950a36380c10e8db105de322c2c881a6872f14ec4f44383948e29441da8a4c834f394400980d71b2100160018383070a156c6da855d0962333c5c5835b072e15541778ff506b202144b2809f0102317c7088347034e15245ff8efb096e375405881151d62220c00244b18006069c2ad8db505de020410e80bb17fe3df414f8f50870b021c1c24457825224da002c005152d0e167e083838a36000e1ca80030acd0d7e0148d9e862f28c44e482211589087e314856283d7008425881db09a107860f086c680eb04fc1704063947a087c571405186c20e0c3658bfa809b26b411189d2805f3bd44e8400594062a04545831706c21b12001c081072a15247658671187a00bc0158c1f06ae128c6a4808706820e5c26e8bf517e612dc0018075000a26bc4d289df09d22782002c1eb00f202c41af804d1c86004c0638a91003239cc03180050cd61b44028838303b20d84508435f803227e451c8a3b03b2361a0f5ca2d1246252c274894c80eb2c243dd8a3d0f921e043f68201085e1f8445687f080070e54040802f09462fd41ab8397183e2cbc1a080871a9219c42a480b1000626ac36b89a7134239ac1af89b8809b01e459840038442))) (q (q (ReplayFast.packedGroup 6 0x202447c880e8f5f309418182428e7b1ebc3d8837d0e793ba603280ae9dab0f244b74ed187722b2a0f2ca9b137607945254d6f98c235bc6a14ec786963b0628f8cfc988f29644b583cf14c902ce0c98c4701653a7e55183bb156d2bae11c8aea937332dc06f442188423a7a22ac64508a922561fa88948363189c0d844f382fe26e211ec4f30479020604081ca85370bc414d47c9800e1f22758c6291fa93abe1138f98805f3b6c01746918c6e1a42208c631082119c60d086709d4317fc7fb499b8052266a74fc2c117c511561bf8454836318cc0d84ac99592159a74dc2ef1f6534ce3158d32959f2c8c56748fd91fa297a11ec23d1c013a5e14580ee9d2b06ec6f44d878c52361a711c1890c7a1c123d5c58101ba1eaa570cae110b126561df8a94932326541e883b713212ac601d8f1a93ef27dc78e8ab107a22aaa57acb290c2e2bd251aca3515312c161ac8cfc83db07bc0f6828b06e636c45824d9586e6375c6ca47ab95da14f438247a38e761eac1bf87a296172a7c2f08a98960b0dbc1b8803f1c45264e4ca8b05077e264a583caa312ea0efc55b4995932a2c1c1dc8b0a9277251449f83b712753a3e47b8cfc8eeb33ec1b98db28ee71dd43b94e8999ba074a6f0c0d31ebd36a66d4828e8cc7056c0a8803888d311a433147bb87be0f743dd4cfd99fa04746f04e7f92de2a541de8a7084a70bc41294def80262bb46f74e7394f225dc1e98aba9bc333f42928111135316443fb436386c635c2291c4b90a451cce4d481ce80a337d4028436398461cca191c363015202b41914d7b837a04d2399c73319f611f46f04cfd8a4a35ec10e849f09ae121467e84df1c6707547194e6d938e282c0ec89449b0317c42fd844e8daf36045dc823f0dad398e60382408eef064423047738eee10943b94e618e66375a728c64d0b6d35ee29285910a4a087436d8a7d138e35ec6c64e4396fe367c7eb80e89c671b6c6c84e1f8122201a701ca7314fa0edc53b4a2b98920ee451543b38766312455083b514e937fe00d801f120937c64da8a7903ce24da6f6c93113f101ee03d808b002536de5718592856b212442682b50f2536ce66a8b511ae136c60fc828b1ae136a67d0816c9b4b216c42688571be21e4a6cac37106de02ac4a34d91938e363453e49a19e7e09ac4d0432987b60ca2399cc2319f61ccc74d8240849f3c3412743ad875a29ca68dc6db14d52c464dd8a9b03ce24e2586cc0716792bfe4e08d8d14ed2bf64e08ab303ce24fa127c733048206141278c0695eb375c0e58e63007e0dda2a3c5470c7d2bb60538f2c89a314f426843d98c560f620b6c16d051d134618d84d095c31d5c1c088568a8f07ac2a34adf95c22b7a574c5cb1e05224e3b6889306fe21fa516cae91a3628b41e68af4945b346c5168afc95c32bb41e083c315c12bb657683cd15b92bde5a8828e95df18a46c84ae9961a2bdc57f83af16212b7e5748aef078e2b7a2a6c4cf0a992e062678b8093f70ce44fd4d918c6218dc3d0495d81b625726c7c5250b21361e31886370c721e825bdc6db0b22201c335844715dd2bd61db8af4838b07146c347b396f61eca6c3c0f1026a2f32281cc85179912f625e85029ac307340f585cd1ac135be23e8483090a23c48054d61836a00040e681cb1fa607ac006800f1ea934fe61e8bcc9a6f003447d49298f520df43d146b592521ad2685c7371b4d218e3f187f10fda1d043dc88630fcd105e6858417091134d60fa8d34968703cc5a14899913230d269ac1dd0fa13496047894e9a4706940774d1d971a183a68ac49716cd3426228818b1e76029c0094cdb88a2062c03680129993195c7c54cb59f421cda659c21d1e291f763f187dd0fe21c7c3c04cab811601ec651cb31179931fe21688f898db01b4788447790860a0442641ad88ee2d8c0d64c45801636ca61ec08d00fa2cc261dc103185f38bc66f4c2981a235da34ecd371e760c94006814482bf057c34e4c1b918e2d9260ccbf30ad12dde1ca87b28bb30a8c2ec47b78f82283c3db4b5794d629a42ee8a6491ab1e4446a8d84930b01947f8497d9f5625f47d48984924b35844928d388dbb396443844bd96ae0c4219bcf830be212f436e43178b9a0b6a111c33704460c5a495cb77091239ec495432d892e0cb40d94c058af20e8a3b8c4a317e90fe61fe83f90ee1300e29d8a10957f2e643e844b389ca12ca50ace951d3d140628081ae93932afc6c689c89353003c4d44815902a28522ecc4f50bb12fae3f784fd0fe12c3e0f5829887d30fa47d846ff99f62c3a27fc0f30f4213fc31b8ea10dfd2e5e5cb87d097cf00b46cf414d829a1f125f2cf5b0fd92f4663f88da97773c146fe48b987322c7a193c32706c622e25d5c7b90e821f9c3f687810fc60df415f88da973b05e460d45d58baa13e25cbcb9703d12e66142884c972f049426f81dd09763b6c09381790332000c4728043184a317a5bdc285101124f649e8a4e8f771eec0c54b7986ea02ac62f4b55937624e40f18a4a965f36742444b199f4209ea587cde90642363c260827a9613000c4728f8e939f12ec76a49a9801a051479f40f981f21b22111c223044a26a219bc337139d2756199835c927b24f40f189be933f000c3ab498d8a6230ba4acc0d504b10ece58c83b3078a3c621d9cb190766263244ac99f13151fd624387f490df) (ReplayFast.packedGroup 6 0x2062f085e3157901e655a85df156d01d62bd85d90c7d017e201832e805f021c017405b990a048a02bc80d083e203a027c62b0c66183a017c05700be02f40d0804f005e18bc5a388d307fa245a02bc0bd1f1200be01780570006169202bc057017a36e202bc02f0006169401781830e6a02f402781a1058a00bc00184df005e02240c180030342372458d80d316fe033c01481011c5e3dc475c8c0107261efc03a402f834200bc02b80810142016c0278079055a004403b805f1b3e048c07888670ff2083469c4081810200bc02f807900b603fc65280a31a8602c60ef87d0810300bc03c805f009e000c04040a384ea28f4639408191d6013c0d0812301e203cc02f80bd0006164471d828280f300bc05d81a11efa04ac044811100b6015c05e804f00f2164414d81411c76274464c8baf1a960eca03cc7f700ab0d5c4fb402f881e158c04480bd009e0684040805500560d6436a834106ae01e423e84a9035218547998be7163605fc05080a31c52034c20a8299005e3c1c4a0845c80ab158c05e804f0342000c02a828908ea2e2c2068b7f06be072c051891880ab0204058818300522c6c65280cf0182296453389b3126a3bd40f380548103158c0d080bd01020a245c58ccf124d0206044856303420b6c17285cd030604045bf8b1b06be38bc06780a1010220a22b1c0bd009e068414686790d1e00ac1ac86d506820d5c03c84a9035218547998b1b16fe034c2b18b7a8d1f060c33c828d011206840808b1b0052329471780d3019e3e3479180748cf3013c5e4808903420e4c0c1878906bd0e4e1468183163603440678678858b384409340bd809e02f404488d305e218f43178639124a0d4c1c982c50d7119c600081b503f1169602f84de8857173432c860e881f013c0d0888f024d03064038b75056902f606080bc881b34c414142a59af225c20c1c04f0342060a124c40d088d02f60d0804f017a0d7c0c1c88f024105360cb898c825b2fb42dd40c58b121f6a042c06f030613d41524075909a1e4c15a884914c204b2027c089010a047402f800309be0314186804f15f21ecc529404f810a02ec062814d010a0474186800300be137c02d80570342092446c8f7718ae169403a804f14cd0926042805f00062b92062c003010a017c26f814d020e047420082491e0a103c57c80c516fa077c215877b0f821ed43e281910b3a2c52124c05f00b6068412480a11a4e3acc6a18e471145092602f8d4500ae1c9c33881d116521214261824907e519c602f8d4503422d4c04f80d50ce23caa207c0850006017c26f811d07ea077c2078b7d0d1e028c4c1468f810a04742078ea916fa016c02b8f02881f021402f811d1e0a103c6d388c8881f000c042805f09be04740ef83f5081e028c3cc440f8006021402f84df023a077c0838f7702561e0a124c1a10e4e1a3a0a6c0c1010903160018af91e0a2054529409f84922d4a04ecffd03f9021638f808507ea0684001809d05de0c345be8db51d5218a431382b10f9203145c48ccf013e028c63c80e10052103c7e981dd13061dec3e0872d02991f2638f809d017a0c340d08e0f00523a6a04ec71f0f92333c0d08b89010a3e2470880c518f200a404e809f1ee2228c7e981dd01460fd400187dd1a421e623e4c71f0006021426f81e9010a0fd41bc839317a11c7e042800309be1c7c66781a1171202147c487c90512249e7e9882992821f423e4c71f03421e2c62b8591102d1e666ba8bd0805f068406280a31712000c05883590daa11f423f8e35005e2bc4700894114722c7a38fc003010a137c08a8003069a0d443e88afd1be20f3c5728976810b06840018799010a1c7c0628f891712333c63c8029194a07d47f78b531de63ae42008e0118ae1f24405471f810a07d40da8001017a06841af8926810b0fd414680850f320a2c0d080c51712000c75c8e01160220a4690871e905334843e4cf3105ca39a2042c3930342000c3cc8ed7199604243898115029238bc0f78401017a05240d0808506a222243e48e1a8f331e640fe481782be0b9468d4799851a0a2c1fa81a1000607e440b8829018a2e243cc84f303a6348418482e51cd21c7a414c393102f0a343c5c3f516011e2627981f888571e24216842b0f151c7e40b881b0f0e1c7c414449989322c0a519c3471c2e1c123c4c82f08621e224e6ca33139a088456b4be38f9e2f8c3eb4bdf9d6218fa4c1cbeb130524663e88f4f12312c063c9880b109a302442b49838f021fbc3f387ed03222c023dfc679054d1ef65668f21130503be0da800101de2f7c58e43178c1a0c5c30a445d8f8a1f043bd87bd08ba1efa782cde908011b3623e86cc999b361c1f9478380be1ee43c087ed0fc61c9c3c18ccc8537041405d805703421c9c14d428395ca210c42987d1106e220c141488f80f202145984283911e0a0a781c5a505c5274642b884d10aa202c3c98423199923ae26f8744914709d413c84c313a1103e04e87371a4e228c72982e280e3036c038840f11d51fa63f488ba853702ec03c8f7d0536035c0a2429b817638bc14d488187f61e9421188809e03061406f8aec9df7174461448d59cd223525b9cb7304d2050a4d0c0f5134209f276aca711daa2a5a77acf1f136a124453c40f799ea03da4dcc1bb19d921a600989b90125094e12988689ddf0f341da8aa88f63)) (q (ReplayFast.packedGroup 6 0x147c65f900d18820674177892b0bee03ec08a8f5d1d962ec424f8bf517fe19f422a82e3175a10ec45283591d0511566208cbf033a0bbc49585f70cbe13ec00185970bae216c3ab87931016396c42a419d8cfa32fc62082ef0006191445e8cbf0a360b1c0ce84548cfb31043e846459dfa31044a0865f0d8e0d4c2b54455997e147c17140838f72063422a86450f721f9c041867d0fda0cc43f5467187c20c8a326cc3903f902860508a128a8312e41788bfe84632e4c11844c187de0fb42608324863f0c7c2a08c630e0918b6326864f10e10c7e18f85410e0a06140bc817f06de0c6c64f8e230c5a19c461680250802048a316c6cd0a820dbc18d831f023a044423e8bf90b1b220c316431f8a821c140bc836f06360c7c25c84c5090a11f45fc833118ae16341d186f9022204744b146f9804607dc0304671898a12e40fb463d86b61e7a317c35911d5174617680608aab1244018441783ee07ac72042f186b603ec20b800d0aba004400485551bde2f147b5862f0ab60bc42bc88e10c5e0bc4286849f0aaa156c07d87a108010bc628d851f05e20bbc15982dd1195105e20b851f0c5e03ec001850d080203cc472863c882f146c286851f0c5e134c24f85550ab603ec20084171cf6174433a82b305ba38fc532463d8a3e000c269849f091215542ad83590c7a337c0a485790ae6222231ec3590006122464281490af215ec2b7462f8aba156c62d40bf9012201405f45a5939e34d2043c575010d0c0e0c282790605114603c87c4848b3094122898d03a5106628d85a48103004c2288b331afa106203ccb57010201e2258c4b1159e2b62258c4b115a60eec56644b196460edc56543ad89620eb453a44b1876a0f04550447382c61852179c5df14a9060e1f78af70c52303206cc18301b2233417988dd07762344187c163113d060e06c88cd05e623741e688d681b300bc23984b105e60d0446e830f0c6a18f40c4862f03060d341ab8d93119e1c1446b85dd01b111ce317817b069a11ca258c63d0c5e358c33880fb096119c600081b50226045469a44b185e6237431e862f0ad20d3446683cd06a2235a179c4b105e619c446442f389620bcc1778da68ce30bcc5928001036a18e4177816c896318e4258811511a619c46aa8665176e103a338c4b1022219c2258c001036a07dc37c811300b218f40c4862f02f618e44e88471096227dc71b83751a7a276a4fbc8d30c7226fa258c17b0c5e044c23888d3005e0cec25889f71a8e0e646d68f07081d27de089863d031218e425883771a8e276e5db8ea493a31be4089834506a2234c31e81890c5e18e45b68705137f36b46798882932712240e18cb492eb12943c18d80909f058c484484b893e0c2426b48479c1212842ba8bf28f2318f431586370aaa3faa15dc2bb079e0f2455542bb92e60f044ba42b38576213c40982b310950aee2ed879105760b0442347c180da1f02477c13705a223ba45fc8bf0fc524066688e748e430c8c621423d86de08f41b8456f811a21a21f5ccbb0e4103ee1a3856f120215742ad8555093e3dac286857913262bbc07d83ea932715bc4c9835503aa103c59549938ade15542ad89011ed615cc1ac86988adf147c2b7492382f20614091456f800615bc480892b0a36156c2aa8ecb0c6225940118cff00c206040cc80388adf14342ae855b0aaa127c0018ef91d963cd425d834706b631ec2b78993124626424c9ce7717ca2a5a4c8c98f110524ae2ad9008920315742ad817b168e234c177851f1abe1ae41ac8c271196052428d890081f712e450a80fb1255263626981fc930712a436a496197ea34d2493c02f1bbd075e0eb8d18924b07c448dc03b1233008c030491780760182484c10f1211243601780e5188924260178c3a91d70d342b348bd8046372c4b286f31859228e0b0810d020230ba381c28f0e062e546fa489b972a1c0c48d488f8c52197c0b64253865e094a433cf3f1179209e250837b182912ce2a584b2904b013c7f245fd8c523c4a1bdc5fd0be615cc59740c382e2030a029c90906f607644b04031806207640294501892e1402410c1b5000217d46638546902b021c0c547f99a8e2f642e3860c8fbb380c7778e9e8f931bfc38147c198b208f431f42d39042206c3a682d3104d10661f883ed0c5218c420c8dce8f7f0094091469380820e62100c2010d251ed60af8ac08f33120423e889a8f1307f45cb47838cae12842f8850b0aaa3e0c597458f894218fc463858e8ef7378c6fb83a8871b0e345a6472d92b20964008829a8e4f07bc787471f871a2f0a35bc5910bea2f7a347c3fb1bf919e6704804e8c1f29441e68a568bc712845f845e18c561ada2ecce351b6d169632b86150c1e0d440b8456380061cfa030c02f00c1147653a8903137d129e2b084de88bb05840148069044e10560178092881f220c1fa8dc0808708e402140538032014a206cb310432085c6038ef08807058453543df89122bec69c4393904e1d341c0882486bf1f0c53c432f8016003c03042c58a3a33f214dc037015d0a6679f8f0e8507243453d40519bae014213ac4450c29084e10b821309ea36aa0e5c77904f906a642b8793109a276c42a41a186b20d5c30a418386b22b520a0c4a719f904ae30f8e06818338745ad863e817b26444c940bb8fee118c6ea40a386a21852043c3df1f61) (ReplayFast.packedGroup 6 0x435b48278002209a3c1c0010f0524ae000892a8b1f00042c748bd800222f2396c0010e59219e000886687bf00041ef49898002262256bc0011b6d01d60008074813b000404e4ad580023bea4d0c00113412b4e0008fc88f7700043dd473380021cca2a3c0010a8d2b3e0008e42959b00046144acb80022d0a561c0011809165e00085968d77000435d433780020cda25ec0010979055e00081569583000466d4ab7800234221f4c00107d129860008b0e89ff000427f49598002256206ac00101a929260008fb0912f000444b4a3d80022b8a51cc0011f210ab600082ac8bf300042fc4a1580023a82509c0011fb127de0008fe093e3000456149e580023dda4efc0011fd1276e0008fce93a300047dd499b80023f4a4ccc0011e7d26360008ca892c7000479d494180023bfa48bc001177124260008c3e89d7000427548a18002228247fc0011c4923ae0008d76889f000422748e9800238ba2bcc0010af115ce000857291c3000458e48dd800230b246cc0011b3d235e0008b3e8217000408548d380023672454c001115115ee000857a81af000406b48d18002334201cc00100711bee00086fa819b0004066463f800218fa0c5c0010315233e1c08c9a919b19741c8843318b5205600088149197000432b85cb1b39232601e89188837111c1a2841a842b085418643eb879e0faa2ecc0011c2615e2152c497189d0856152821503563d0c21f83b5822a3752152c1ab069a315a10ac1ab18ae0d341da8ba503563d0c16a82cb087e30c4663821505490ed60008661174a17d41da863f0bb22cf412180a9051a3c3a2ecc001174a19841da85731d5d0ed65d282d5059606ac62b838718623d0c21f8df30bb214fc69c82a580820ffc08a860905aa202c7b18611188a0f3c1da82a48bb3000433085d8915f000445183f30316397419248a3830a3922004c00911fd227e00089f0913b009465248998002066471748739386089455c484f8cbe0672406c00103323dca1ebc31507ad1fe60788ebc850f0a1c76147f38016092c4a643198002134c17886570df60c62229c80f085a107c3c384531019077e30685cb0ff1076e28d8657169906de4a081df023a2d140db87f30796271c0ed8aba906b009c49347f39282352c0db894103be04743f98b448f1b1e3441a48299262061c0af47f387921fca0dbc94103be04440db89768fc300040178119185918e66868c808923026c147423d98863cbc11e442b8a72310c5bc43eb879a25ea1cbc80b109a0afc3c940c180020302177c059023d0a9e167842a830f080c153817f07d505ee24b8491157105260ea839703bd03662d7897a8003036446e81491a961f840bd88c901b2237444e8001036a18e417787e681b303644688d6500021f840c388d302f623240da863905de04743f3c1f902d9036606c83bf115d1f863898148830f03641e588ae82f71f8446c87e704fe05240c3817b1a92047a3f3c73502911f860a487e71aae1f823f3cc650fc2352c0a447e18b5e23722cec59d1ca11f2e01783988f8b016402e8012829303640a440f9897603e2362c3db1af1194e32986c486e32bb41b845958aee16523e0c02f0e811ee62b085591fe91ebe4c589df112a0f3c58947a1977e3cbc0a188e8895f09ac7e9406380c627921bdc64b10e50c6634e84d506f63472019c933148e29245298da1006612bc18c47859b2a34ea3bdc027122d1c8e5fc847d1ad51c162448b8d09d6184a37cc0d9133506260c487c08daf036442746c781b22422352c0d911450a6631c82988d3b0bc466443e982ee0fa21b4c65906d10e3632e838c8c6b00fc57541b18c6a06c20a0c51902811a56014809302b219f606c89988b2f121434e44bd8bfe226224ac4950979158e6c186d688b7036461743378cae0cda1f4c18507d1115621f8694866b122419a8910886b1bfc67a43698b9610d20cec56b05e215a20a9c85710a23d3c1be899e818331b410b409b833a026c2b38eb502a63d740608efd18821b1c1a88d5911062d143e84153833a026c75a8efd18821b1c41440c1833a026c2b38eb508b60da406082d702a63bf462086c7201a09fc22a445b8136067406082d71d6a054c77e8c410d8e34bc806827f19e63d7422ac9410f96158a060c19d01363ad40a980f31dfa31043638d2f0cbe303c65f81a305de115416582c70182116c67983f31eba2dc46ec844712821ee43c28f6288b732fc22a819d01363ad42b38537058e2c2222ac19d01363ad40d181530ace0de477e8c410d8e14e429b8d2f197e0ac48068dc708aa0fd44a087810fc21fb4216845a88ab33cc6988b7f1b11026e0ce865f169e115477e8597197e0b1c6208227013614ec80387ae8c8b3b2c60a409b8fa2216c42188511092026c41b45c58d4a215a22ac597033a310432f8cbf1dfa4034177800310163b2c60a84550b8a15a45b586c71c16228c45e86111cf21f4473685d787a62e422e2ccbf00060d44620819d201a11542cb8ecb182a0bbc4518dd48b2f17144058cbf1882197c1778899201a32fc2e2819d1882197c77e81a305de000c7658c2108aa165c2b48b6b169a228c59d877b1779165e165865f05de000c2ac8597139e2c5c5a78df3106e1d5c42888490e46215a2cbc2150432401463644559d96197c2518bf3069a15a20d3c29b034d0b8e0168b38833b))))) (q (q (q (ReplayFast.packedGroup 6 0xc647f2415b888a32bc2f080a50122066402081670f3e2f6c09c813702662be45ee812112a6331c69c8b3d1346056c6d8418983322b64206415b8d3a19920a8c3fd10ad04c60fc810502221e7c57c81f8814b1a8c22280a4817f013c2fe81c8814b02fc1ac80a51ba902fe052802f026233a430a8a1704ea010417a8dd4814b01f40988189014a02fc30a8a1703a232120a6cf71129902fe052818902620534301815102b617dc05f81f703fa276c4cc81eb004a3f8c275852100fa32e205fc14d017e277a0e8c15b02a2198c04ecd17013905361ec80a5029a0624098835304020744100807d03e908061a3836e83eb07dc0fe8d7119aa011c0898d3d16a10536052814d1a0e2f020a6c0a5191e00bc16b80bf031204c4020820d029a08040fa81f70226352434c414d89f634ec54f8a9911fa0f0c40887fd101e0534404420d805e02fc34942018a22180c0a8815b0bee151c7f189da817f04c432b80bf04ee231205fc2f1183502960488201041a10142228189026200bc16b8041014a185467482b10422308c1218b3d037a061475e83f5073234ec58f80be842300bc0c48445041a029430a8041177e10f40b08d3908fe121c1088155075611cc1d4850300162d7a281c199102a02b478544738312111410680a50c2a058469c847f042222241d5c02b17f2328a106c199088a04dc5e082d1041a0eac0b38c9d19090296098822b08e63b8c0df80a488e711140c4813107b211cc0a880e501ce301c08589df03f911ce22283591ba902962028199088a06240988ee3167a06f40bf8185014a04d4281816700ba180c58689171f263d9a202c199088a062409880f119ae36bc66c85a30b4e2b6450b83ab0a2623ea1d5c5cd19a50e0e32b853b033909d62fc8c1b1fc9072618c8824831309d40b28201039200bc020818905eb0d345708a34831307240c48274858b30f444b427584ea11141ac81c91ba9080628d86570262080460d88c711d9080632b88251bca15920e4c473162a23dc28d802f008207240b0806503420d4c11588fd080a34ea0e4c51b088a00bc16280410392237c7a3840483930e4c0e441d18a36148a0e4ca71153e05a61e68a9882630244405816902c204c2036c06d11f505a60e88091026200bc020814f02d2019428d8353034223ec57088fc834300a46818bc101a2301c6834169834204c4048810b02d1068609881610341071e5ae8a608343068422283d8834300bc09881d102020804288852105ae0a3c0e38601026204540d08698838f039c0728199158a3e842e385cd171a27a40e484c5038e321465b8985121108060e882d705ea0a3a0e8c473026105a64f88b96826302444ce8131005e22f469f413185ae00bc4ce82d102620664020828f02d2128c0c4c1651ba905a60788ecb18422fd449784dd1f4227a45ca84b90016004419789a31e6505761008a18826326742a681310cae180c0c4899d02aa057416b809105a204c431486050cae00bc0208bbf1aa234e421e8c9d0906121c0e88b9512b208e405681b70e8605a20e8c1d104fe08066398da683a301a40ae82b1040208e40e8850b112e002c015826b01fa0eac1c14201836e05b43a283f50401142e11c898c84032b6c7e141698732262a098c1310a9a26741688091005e0b5c020815d02ca05540b482011332251c11f8da284032674098820105eb3f8c51c42018a9a26740b285650c1a28340c4cae51cdd05a60db818919d218342b285bf141a090c3e787cd0fb205a43e34189836e0ac427d87cf0fae1cfc3e68201032e3b8c56987c715b631f43ec4131933a0ac401782d7008204c4319818909f605740aa8aa9036e080629487cf0fae1cfc68286b10d5e19dc3838cc30a9e1f4c29c87d883132bc4098c54d133a0b44048802f05ae0104285820105ea172c2e48515036e062412187cf0fae1f343ea81310f8d06263188e1d0312091a28ac091133a0b442a6802f008205740aa8d391336308c69d88b885eb01040178091133a0b442a682d70a160804222860c840313ec2fb8a3905ea06dc77187d70e7e1f643e682010f8d0bd615784c303a234dc17a450b8ad615941bc85f71472142c28a8d871b4e0a3c3f48fbf03d126764ce854d8122202a1c0c3810a99267613a802f0082146c61e83530c7a28cc7788d3b045623f24cac51b1a75262e4b78995153d1ebe51589f5189111ce0b0847287d722544c587af07d6267251dca3b112210c43d44b158202043437c4b1385821b72000c00113322422181c303167a03e2587c4a10ae61222584cfdf06c50116022800f0052053c0ac8ab680cf019403389e48d8708943614b078942158446984dc96070bc4495463b8c7637dc1d2467b803a19ea0cfc193033d2bee07380ff1019016e0cc8185006e029c02d4af980ba01644064af7883a339a3dfc0f3033220343df8b8e8b77133c1bd86230b752bc62228ce8955326644e8497b8cae1aea4b8cb07155225c41db897a90a31c045b0474b8eae213442c8e8d10a11c3632c8dbb0a361c320c6c787031e06343a544ad986600642564aa9960e0ee41e88aa895df10fc32c834d18b512be2c2861480030004257470580021c123dcc0010f712bae0008f7e810f0004043408180020202571c0011fe924060008900848b00041224975800225d2331c0010cc52b660008c6c8d6f) (q (ReplayFast.packedGroup 6 0xd4419d8f570d22351c0ff820b18361712100c4d510fa07c45c7415989aa21f426982410122053c0ac80290006080412a89d901fa2ada12ac363008635c2100c159029e266467a82010a762382120c73505e20754001840f1cca083610e815119c2289a100c02919ea074c6cd8de10025071e297820105e2071c10683911ed1083632e858f0ab2316a100c1c7087e16420e3c5911912134c25086571282163c2ba84ed134506860338868831325ec2c841838ac21aea0aece091d723b5c413415580d233fa09ac0110496086a099c02f0c1200ca076cd870666130202fc9290e7500ce02b805f059e31140198b1b0bfe2d3c2bb825711ca373430586cd1996164c0768ac9181e12a4132826f039e0cec48481fd0c3a05e44f28e4f076503b6019805f00ae0b3c2bb8c4504ae0b2c1588ccb0b262b2469781b71bf60de445589e311b500ce02b805f059e31143058b1b130600cc6258e4f0f5d00ce27084a11306015c02f82cf188a2c6c2bb825711ca0b2c14a860b0bfe03b413282711042335c09983d512322e5c3d78329157e00ca076c2cf188a2c6c2bb825705960a5430580ed03ea16a4099c3a70f5d03b625081b7188a2c6c71a8e630482008c0fc87af18c60e9c1fa83ff1755017e02f834d01d904c60f581ce80bf015c2bb8259188a089c10e8255172a182c2ed80ed09520d04577877903ea14f45f987131a7626ec5448a9515322a74511817b00bd03b63058b9511e61eba064cd8d1389029604b819e80db30f409140578262029402b857700da2f045ca84450b2612a43d7406d8262066404880a5198e23bc69c405781220294681813500da03b404882d70082060c32b80c91cd22e0c40787b307fa015a064c1330306195c098819900da03b405282d7028e17d40aa81f50a7629840b6873702ba369c52a8a3f136225a424b80c90cf5060e0998131033201b40768091014a00bc16b8041031217fc2fa816502aa260c0c1827f02ba1eca0c1c80b1432184415d81090305062673487b30e922024407881107fa34a2099c06d0dbe02946818091026a02940c4813309521bda099c15502ca02942b88131033203b43d783e9023e04cc091418982aa059405285710c6e04c40cc80ed005e0b5c14c828f0b26090c6fa80f11b4612a447487af05d235e40078c51015d060e0e3816c826b331c69c413380461f82098c445012203b407f806d02c232bc09840ff820203fa098c14f02c2039c072819900da03b404880a505ae23a437c8c8511a2301c4cc81311782331c0c441319aa2239c74e816d03b901b60768091014a00bc02086070c1204d409980290202039458a8347034201b4576843d0a360d4c69d88fd026104ce1ac8199026504d61ac8199014a182430381350267059c09c813312a61eba09ac199014a03b404880e5026a03fe07f8103172d04d601484a50bf61be428d8c07026904c66a386090c0e04540c1813082b725544bc822512d504c67a6815a81db029407686090c0e066410084a50bf602440178131051603c466b82b911d2039407386950a3604d65768ad68263029407686090c0e08045e08091026209dc10681bd026a0ae65ee8bdb0f3e2be209acc3d026909de09880a501da12942f885fb058a105a098c201014a03b425286090be217ec3038277057204c4162c783089d0ae62fd83470a360d4c44f81ed147909de5e080a501da18243038091041a06f41158bdb0f3e0234406422b820204d2106cdbd1902061409a879e8403029407684a50c1217ec30380911a0e08ac2788d030aee3e541ef81bf026207da0fac5ff0bea18fa02bc0570f6107260b08e6882b7114c555415182c22692076c02f0332056c0aa81c902a207d4076853b0a720832076c1f50122054431b815b05a202940e4828b1aba05540b085f50bfe0ac40cc802f05ae01040768201041a14fc2a18d3904ee07e461e8b5c84030a2c2a284bf03f201747808aea81db07d40a881c90516056c0aa80a5088a06642ba80ed0a8a14f425f84a903f2080457540ed814a15d40fa809102a218dc0e4815b02aa058416882b1033200bc16b8041041a14fc2a18d3901da205408e823f03f103b613b8eab1d5a03b41d342779b8e0e6469d8b1f09d1083614584bf03f20164082890883eb05440528e09014a056c0b08151094211145f987130aea1eba0a8c15b014a17fc35d819902b605540528091039217fc2b985f50c7e07d40c588e905a20a2c6ae8161005e0104106815118c607e41ee89990add05460ea811d1a960544595420d814a17fc14586b683eb0a2c08280f3057216ac26181f88393056c0aa8161014a17d42ff82d1033200bc02081c90c7e07d444b8da311ae0834034806b1b3613e420b84b7161d08362fa85ff0c7e15cc5988023057207f20fac5f50bfe18fc2b9818500ca31e409182ef00ba004c0fa820d0d7607da108c21113da26d2108c021003a25b2106c1eb037616ac2b183dd1ecd07d617781230bea17fc4848b4f142a189420b41c982b605540b080a5088a066401781c9030a31e41778d4b03ea2424100c36b06d907d629d823f1c1207da0e4c2c502b502760a780e701ca06640328c07190a234404e415b814a1114657815b0bc20724332814f01ce039405281990d9a07d41458b150262301c47041f583a224040fe80ff11d1074608a859e8393) (ReplayFast.packedGroup 6 0x10641a8882915bd094e2508960848f048c1658247024a01140018ecb065e248c3888f2716a62a02123c0450a7612845fa8923048d048e022853b0af6048c1298b97173a0494634825a84a7011429d800304a5048e29d8045000609bc2e880f1065e009409181790e123094138863f054623aa137cd35008a2e5c07d853b04de09c431f82d704063f1411742d7959a0492161c2c30bdd0b463bd81b68597352409242c599c6403a15ccea7008a30d214fc2891a590a765878b070976173458b4249911209241f542978326374214ac29716520a5452e4297852e015c6b0429595ea0b2c14a8c23052f07344cd829f055d0a5627b8dbf053a2aa213bc0f9001e096213ac1cd036d09562628047131909261ed8400848311046734223808a159a041c7ef0fe21d0404187808433196463b4213808a07e2107cc150942195c3c18c18840f13c473382188403009431586290e6e31cc01d8d6f01a233720d6c02f15b5069e01780f3171e2edc091803d12ca34f20c4c94303b227120c1c2230f6d05f601f8ee881ef01140fe40ed8c9e067a06ec2bb12da0f1453a40db80ca2c52066c03706ed029641f80a50ed102764ad83d313d5011606e804501b602744b98a750fee0ef40668aa081b7037404e8dc11106135404e80451352231c32b87f7198e13fa022c045081e02741788003041a1cd428e4045830603b4022800d178a029c0ba404581da134c06d80d3031238ac0228c8481b7134c0c180ed01ee027417883ef0c522d3c06d40f782fa05dc0c2817512c503b60798183013a135417883f10d2201a4178809d07e213541f680d30b42000c0c1869101da069c0038729035a344404880f7042506b604e83ed034e034c71541a781a60626014801283070274178802900d6060c2de833b1ed1060e035802916660274178818306ce0c747b48ebb0025060e26980db864a003c0228b1a819b211c0c4409f826633da04ec09d05e203740668f6901b6027c3d740db81b6211c0c140cd819a036a09dcabd044228ba06dc09d01ba027c6ea409d813a3ffa05fc0191ce1027e26a82f109a6000c04f865d071a118c233819d1ed205c45f98433116610fc2c880bf178a0c841ed89630b2e23942c18e7d052e08ba05fc09f01b60374178843f0b22118c32e81d516d6067421f84991c6608747058e790c222f3c735409f868a0374178809f169e195c2008389017e164408a8ecd18f6353c5de40bf85e2027c5a78657080203cc06d8d35013a2f3463c80af964e111a04fcc4108020fd426a82f109a602bc14587c90b521bfc04f839f073a345c2e7843b066a01a4009808f160102be1a8813b017e10040798c4101ba0bc40d381ef022a16440d682011c9e111c08d811502e2000c0a98241090e14d46c5800b0022003c06b80af040e090c4e9820f0566261a120c3f502ae019412080910e8d09060bf80910556086446a420181ba2ef20d6c43b07ea36920d3c2f101ba3da406d84d51a6a027467d89a31ace054c4bf40bf817e04ee6208476817f02fc02b8c41083a0fd400184c902761b7447c82fa82770d4432b85db05e207542a48cef070604ec4dd81ad153902fe32b840101e6036c17882b1017e08047b4819d108e0fcc67d8d3504fe054c0d342018ab225ea0d3c0dd05e20ac405f8657033a292c42381151cfd06861ab8ab4830713542c786571acd037626a86d481b7046402c805d0342071c26a80671a9203740ce865d01b5037600185390a76069a06dc18303420bc40e384d509a61cac02e805900ce004c62081710122036c2008447073e106a06dc05d00b2004c1ae81130802222406e83a101b612245f08ed91c99060e17881a11ed207c445584c905e20fd40f981c7030609046a48c4100b2017417881a11ed2071c0f884d509a6000c12481530a7233b46f7827505ba08041ae8f2f066631ac244424980821c3417242419882000c05f824108ee1e72120c8090e92201440980b505e629120c1cd49022606840c1420180ce374a0d0c1c703e207cc26a82f109a6000c2b085590482017402c8c410226041c033833b06a20e24009809318363e6c6d68af9057232dc057824311c606841008ac28483046412081f10226071c6a485590ac21354269800300ce09142bc87bb0912081c105424586a22222120c3910801082e1c4829a84032b2c24484f5041e18fc44d8ad0830729c44b78ed507a6071c54f413b843a319a07eccb7121103362ac8182813b135443e80ed021e080420080fd0006082c048810311d200a439a82f109a602742b0855906a20cec1c48cfb1596122409d89f1019a1eec208841314b6244209dc17f007e18d47ab8e891ee21a4409d8bd9115d082e081810f11d21b1c34a803f19090276087840101fa040c47480031ed2082c363809d0d29082e7b48401021e00a40ea821d0122082c3958241037a337406980cd015a228a120cd7111c2268c51d824915fd082e00185390a762b3a100c0ed021e00a4178800300820e3436389af159d03f601481c101fa2d4c4748f7082b324c452240ed848200a426a887d03e20bc4269820102ee05e40ac80ed00d201ac122869119ea2d445a986ff0f5614e42b08ad481db00a400980d309822454076817587123a4a0acc20102ea056401484d505e2134c001800d008e23947a285bd1ebe14d47b48ec906f2))) (q (q (ReplayFast.packedGroup 6 0x137c1bc84c904fe0fd4146881f141e063c41681b908c612ba209c0570f0e0de42dc864b0eca1c6c38c86530de21c1c3bb85510a621ffc10a880288231854202c07910250a6614c840480b7016c5ce440f808a10aa206c64b170107b60f68d94817f008405f440b80221fca1c9c003072510264d0894c880b154c530439f8516264a193c3f51321081e23e84d0810f06140434149805e22f2058c207022602c408e81491442369c4d6401b89be2c0c6a481130292006c1ff839e8037137c2ae801b17fe12e424f8153068e048a103c107023a081c286851712362c62103c405040e00bc4b2805719fd081e017832f023a10143fa82071bd205240898a21064d081e20287f5061204740a48113005e259419781191562318410383ff064f0e9c5de420786120f642a28c23015a23ec278866d064e27ec39040b1880a047404d830d1a5a3134017860317fa18a4184896507b202c439b8c61040e308a058cbd50161101608e8119080a2e143308d41005e1024570801a88130d2c0898149069e3752202ca2108122e642024409829208746c88525018910165108113023a25a40a489aa874b0e94485414982920d4c2c886070bf6316a0a4c35d02920d4c48d802f036e2b6c00d4149838e000c1a9811d080a14e40a48be500351016252851b1ace10241a181130809102648c80030a3e146c0e3835312360fd401e86a1098e15cc32f81b710c510166a587ae87e70e1c01643eb9b2a06da1f4c0691c59018e16e805705b50136031804d044a24821efc8510d0d0f76048807d16be06640a7890d12010eb61d68aa315560ebc53b43c38b220f0a1ecc39907ab34ec016426b84d608e40c542138426223a1e2cadb197a2f921e1c6db13cd0eee04d8dc8877318c47e28acd04f10ec60bf88d112450eae2ba8c368753224447c88748747064c1c1439f9baa15f45de439d8bb20ea206bcdf701ad0e4e29d85391bed00e600680070de600bc6e580388707192464385e886db21cc533436786ce298a1b5c02f07250d9e52285b314cd03566fb80d486bb071c26f40cd807a03320d3c0f3034e0fc20b4c1330b2900b61ae816912de00b454b83c507390d760b4802d1da907360e68e8b051d0c3e01789d282d300b454b830f14e23b841e083af153205a454a430f805a2a5c6ab8a9f07860ec454c830f15290cd625086cd0401079625c82f082d33a8c6a3402d805a0d9c39a8a71003607541c1402d805a0d5c4b78a7102d20d7400d804502ba00b20b4c96f06da2a7c0f2833481971284226402d805a392c0b48a9f019612a433f4169805a25bc1e88a98805b00b400d836b008a05a454f84a1022a11320b4c73502d229c200dc3670e2629c40658367073e0e8c54f83cd15320f4c4b7836b1272006c76584df17b210242a4840b151224ac54e84e5092a087436b43a3857219144a988cb09bd0e7e06583a306ce0e7c00580d30afe25bc1388c1714e2392c1e98a9f108e209a1d1c0cb06ce3b2c1d18401119a137a1cfc3db1a9e003c76583a686cf00b44b7833503ca2a7c51a83d306ae29c20f2c36b12722a6c4dd80cb18661a24362800b191a0d9a016ca9b022a292c0f28a71005a16bc1cf433586d624e454d89bb18661a24337801916220cd21cfcc8d153d032e54a80cb153e0e7c1df896e873f045406583ab073d0ece24f887c87572a540658a9f0e6a0eec53840e1808a1992065c3ab14962a541b589bb16aa03844b783b30e6a128453884e11482356c341869b0196097c1778a00876707946ab8a7081c32a5407083b9073a39fa1d5ca95022a25bc1de83b9073a29c21b5c11d06d635241b58d4b073f2a7c52585af15350e761ab8a9886d7044c4b78a7106d607960f283838f8626ea1bbc1331dbd0db61e98a7086d70dac0e3866486d70d74538436795361af45388da112710d761e98a9e866b2da453f432993f60dd2192c1e312690c8639c875b0eaa162467842f585ea0434080802f01360c6436d8591064229ac28f87fa864303945e943198a3e116a17ace8f05e90bee0db878516210bd61798443022a343c0178ae114be2c2c42d42f3805e1a92178c49f04010ba63de8f211da1040e2b682ef05d2040c5278a57078e1cd452342e98ada0bbc4b482e9149a0efc52b42e982ee03cc0c282e914910bbe25082ed89760802174c48105d2011460542e989763b6a16bc0211bfd0b2e00f801d1b8509c6241847f040109be469820084b726244ac42538cba1c7a123c49f03f9080626e804509ad056630a8450824f128c71c8c5509ad048e26c836e804b0114012853b172e0bb448c4025824e0114012865f1b4e009432b865f008a14ec0938123173a2ecc3888c6910ce066416f81588247011401285611516048c32e8629137d049e09380230a7601142e841278a7600943148c73024a03440148a108247293c01286570cbe18a407d80450a76048c1768d0b1e4e049c3fc82e5134a1eca093c53b02460bb401286291e4e31cc3fc8127113a248a093c53b02460bb479387f9004a18a463980451a92195c32f8c69040224c45ca82df12d62b9c1de8adc8247009432b865f008a14ec5cb8b9d0e22309463484bb1db6049c0cc8b97044e24f43bf8a62804b011429d8247024600942e84123808a094c5ce871109763b6c0938199184a03ec5b587710136048c0228b97044e) (ReplayFast.packedGroup 6 0xa4088806f043a09fc04d811516620fc4057887d0946201c4fc40af808a201c3688ef6811700a40228dd7011502ae03780451d963054021822f001e09c46bf80ab183e375c016822f02a614e45a68717111e0a3c150826704961fdc08d808f158102ae037800f008608bc0b880af008a09c46bf83f70a722d341ba80ab0e2e223c692828e815f01147658c1504e235fc43e8799081e0aac0a18153121e37ac22380bc8117329404d816c801f026c0218091008601bc007855d045e0d34101821d1bd901ee441851c801f03040378043008a003c676840f015a308c60f820500f6045408d80af01160952057c0af049101ee0078ced0186010c022840f183e2dac64a8721151636546118f69018214ec80283ef068a02444ae826b021a0922007ca8701863da429d9005001e0fc40218b6b192a0a8c037876f064e298a007c10900de14ec80282a30186010c5b58c95097608bc11c800f008a0fd413f81cd1a0201ec6d2400f87ea09fc005800f1142203409e893103510426543804301862dac64a804505461c0c20040c38a3e010a060c3b500df13240ae8418808709fc001804301f602a403780c10cae2d3c7b086b9031903060378181008603ec05480c10d72298a060c09b02bd01be6e0804380de1324021851b02ba030a021c11b0212026c03781810086011413880c1101602a40e481e5068e057c0f04181857e015c0228ecb101602a43c8855b0456060408a863d11410afe07d80a91015055e0008eaa8087055c15f80fb015214ec02184bb0ac2011461082ee808714ec02282431842010a0abc2bf01f602a413881570086308a15fc53b008a01bc13880430486308c0e480a902ad0a8e29d80450cbe3a2c0e48eec808714ec0228d390086127c2ad8b0307663bb41518da8808709fc00180a9008633b4388809502f2329c0ab83790e9a03b440d4157800600b47b481711c7a3d82021c2390006010c034823b097615b40548d39057e229c39388ad02ae0fa4160865f1d160bbe587835108210b0617788291461055e0ab8b21161e104215fc003000e3e5c47240a9800608747348271180234e429d9005080a100c15080a90472229c0c5819911c902a6734821d04e234e42028403054205c46008f691c7a14ec4568e8b005a000c0228ced0e2205e405486dd17ca246436883c305820afc39e800102cd1016734821d04e230040dc89a5069a158429d8003008a0e441c48351150e1014776828f19ea220a202cc010976010c5878894880739a410e82711a72300429d8003005a3da40b885691c7a0aac590817f07d233843888403068a1e8425d82b90491100e1b98152878739a410e8c0119da14ec1e180450cba129c1fbc15300590f0e1a8856882bb12840ae83b50cae0f0c2f9826e87870f0432b85e10d750f0632b84a10bea09ba1dacc15008a3b2a0aec15d0a36164219bc33713ed05761ac8cfd02ba0d6453c879515663a6408a83c115590e760148317805e2d22164c90507a62472115c4b705e10346068800101d107765ca86e68393127c5fa40d781ae0e720bec289061905ae0008caa82c3137c0a8cae51ce503fe08d83ff08ca15f4524817f0531039e017810d0202116a072c0570b2101b6000819900d9036e0088de0818b03dc5cb404d83261da2000c091009a03940738199005e03fc0be800100ae036c09b8ef10b222bb40a8815903922b6431a88d103ba0e54062840282b316440b587b314ad05461648d2c81b7058406d414f99f21cda06dc04d01fe066407280e7029e062c60388ff00ae00040be8d2d056629140e487b2800303946a980008103026c1ec400180ae164407280e7009a03fc0cc8041029e062c603811502fa08ac00081c902a22b6479780811105000607280e7009a03fc0cc8041029e062c088811502fa00bc0b08aed180e015c0ac807901b600041a0882f010239dc1fb882a8457045434c417d81ce013407f80e5033200bc1158317029e1be446e8aed02fa34d218bc0e7009a03fc0728199180e19f2115c05702c60d4c17a404d862e044402680e501ce00bc1158b1503f22bb40be422b81220c5c08080e501ce0664603822b1af618e218bc31702c23b3a1ccc891083e223218bc317009a07f218bc1130082013402b805915f603940738aed062e1bfc67a8883149e164460843178b221b6c23b8a56809b024402b814f01ce305c02281d501ca01040cc802f02c230f40c58c0715da0e6469d827107863804798804c84b7285c456425784b6095a14ec215062d06e61a8834d00de02841da8a150bc502860378045014212f43dc413b8276271a050c00300de0d4435281b880df028403780450aba09c41bc827f07ea30047348f530319028603780450ac2156413880a1053a2b8a050c06f0aba000c1bc83f501420e241a8861500f221fc3b68bbb1121063604d86ca81430e44037c35304e206340508e01042e01bc45040a1814200bc3f28ced0732118c08a81b9869a3752050ced702ba028460a415d92ea212a050c18d1dae1f9413880a3094205746008d3919da02846568398831b1f940dc818d0cf2090a0dcce6909be0de41fa828d08d206e423184051c122b8a0dcc27f0d95063673484df051a0fd413f84c906f2015c3c381b9082e1ffc20985310b0a00bc30a818d08c6206440e44178eca194a0dcc0570f0e)) (q (ReplayFast.packedGroup 6 0x18fc2fc81790b960e4413f8121022a077c516412182420fd40d44103844e013a044c04f00ee07bc16a828e80ef0224251807703aa32ca044c4df0cae01dc081804f009a128c24f8481044e02242ac89cf06a22d941dc89ac811333047b4827718bd01de02782d5009a01dc55f849f090201140f88477005e02244788c73142e10fc0754089805e348c075407780ee128c24f848106a204f450b8c7280ef013c16a8476809f013424f804f03de11fc1178d7f037634ac0ea84a30122087415a84771391013e24f8615009e01dc395845501120d146ca83d480ef127c051404d893e324c1678615009e0a9c32384df06a201dc044834506de013209ec13d172a23c4122413d859e028a09ac4a3040101de0f78cd51ae22d4c023822f04e235fc09a82a700ee03aa06acb63036501be02280d5038e12f40378d3481ab0e241a880570aba15640018657008a106459d825b0c1a285c5068243027a34d40dc82d502da06c408d80d4827b25941978023028a1f82057c0011799010e09e80af008505f62788f2f1c023a4a0b0c00105c504f61a9802d005e04f4570414d9076283c41f413d827a363c1a98d21088604f61ac8043051a04f421f8dd50297045410c413d99fa010440b4083890a070c10340438086020c0d2843f18ae2bbc7a1833907fe045405d85f107561eba021c13d0296020c0208043069e0d2c0a68fbd022a02ea0a6c2e502be296453283cd14d5010e0a580430fea020c0a6814b0106010c0208355102e3ef408a8160829b316c68782f50c4e0ffc6ea8971067e30da0a5c043088505061c78a02827b2c14021c0830722147c32e8c2b0085020e041813986a600b2041c347010504be3ae8860810704bc017813d17ca06dc04181391236010a09ec379025e04e428d8083005e09fc29c8d95191606dc5bb87f10fda22c43a04139825e0de40178d3b15b60d1c1f5412f8106137c07d811d0085020e0a08379005e3b0428f833f1a762b6c6ca8083036d048e3cd85cd02bd042601782fa820306ac5c240a7834a0ffc698404d8e560f62021c51b0086029c04d804d02be0b941c740a7809a02bc053809b04fe00bc3c087e30fe20a443f588cd0d6a2f9421787ed164e23e41fa8c628087013404d82e50085013628f8041014e026c28d804d176a04dc09c83f505660402026c359014e048c31e82b118c60fd4017809b0a3e146c1a9802d0212010427d827f025e10741a1843b1b0a0ea463d8d990dba22d4210804c825f029c084851b0246318c09785171ace3752097c1850a2e14340208ccd0801048e0cc8c3d031504261a9809b014e02bc28f8541025e3b4c286851b0332048c79a8963021218f40568e0105520a3a097c5170a1a146c02084fb176a04dc09c8ffb07ea39840db84370fc61fc43f685eb0fd5048e24284c50a8202bc020802f005a06dc5f28207014e04242008c6282130d1c74940af815e146c020828b013609fc017884d0eae210c42d829710ad040671f8864815f146c2c8809b100e346c28f82e4814f0434017800102020c62041c4db0245020604d8081005e020c32d85251f7a0a3464c8289034637241ec8295036e0d4c0574083810602441848081051a137c1448fbd07b20d4c05340838102020c7608355067e3b1c0178fbd07b2049c017828d05120bd418f80a6810702040178fbd09f60c24084828d05120f64053833915ea06dc04140a7815e2a2c13a408197de02040c680a7071214e442740a783462e143148305031a04bc0be8081027a052c706852709de03341c588f518461fd41788fbd00ba029c0c082ad1ad2377446b40a79246029c0a68e40831b05f40408fbd031e2e5c017809b03460cbc4b28b850c5218ac0d3818d07620ca20c7c17d01023ef428f808903462e14314862b034e0634194817f173a248c01488dc831b35a45d98a12830314f44fd8a1e82fb04f404d830882bb00bc1ec4081805e3ef4040414b894a127c3a2413d845a34b2097c2470cea197c326410981f6212a07fc02f15c1037615d80dd14ed03d608c8ad90f8903ae570802c8187031c07140c180022fda05ec341069a0dba057c3c50059022e0c7842304c102160458af70109022e42d80ab0f26022c42940ab87fe37143148b6c8117201c213408588ea3a441fa885b10a602140978792810b0e6c60e86e10db203ac042817d0f2d02161cd8c1d0dc21b6407586e50d0200bc04287570296202a042c84910860b1c6624075910a109c4454053845e010a028c0451bae103a024c0450922014c0428075001e022c1c48051009101d602180750c663b2203ac045034a12440298085071a000c021822f1d9603c449784a3094201d431a8da304da19744af898f18b6045407f8bbc80eb03c413e86371d91014e0228491018609940228ecb04e2010c773822f00ea19741c8898f1856083c62d8b6b022a0ffc1ab8135074e014c3e8407584d201bc007808b043615842ac8b7300e902161388045093e156c0e4892f1cae36a2024c0ab0086022c1a6806f008a3b2c60a822f001e09c46bf8ee7011e03d4042863104da09a4155817f027e012408e87f6810b000c0218ee70116023c2ac822f001e09c46bf856116e602ac1a6806f008a3b2c60a808500ea102408d87f68157022c0078003000200a41c4810d159d022e00780431dce3da405580010116) (ReplayFast.packedGroup 6 0x1b4a07ec19501fa006c0ce8e69133e3cbc0c0809502ea01ca0c0c1950c9e011417b805d0302067a0cec19500061d34400864f013e31ba07ec2f701fa1fea076c07301d90656620884c830b29ec2ef8a7c83030de407d40fd80ae0e5a060ca091416177450240b395722aec2ee8ab28107034c060407585022102035c54d00b30164806805c80b3087402c80450301016610e8023000604bc6e5818500b2006c035865701063b1477489e507ba055450c406b843a008c001812f1b96061462081290036012c03580fd13ca019c04a80750126085c14d816507122f0c4e68ce50c8221bc059877281fb0874011800307ba055400d8a1880d704bc0c28c4100460874001801b0a6a03f41ee8cff02aa0b8403585d481fb11fc10e8023000604bc6e5818500b2041c08c89e500ce024c0b2807501fa1b540ca4075843a006c03a8a1909e607da0cac01b071227520c2c21d03030524097c01b0f3904a609781850722000c0948045065e263c0898053030104be0978391131e1974083830d0036369c75f8568830b009c18984a31bf506064668e55074905f66ea8ac71779030e0a380c281ef006c32e8b6a8173006c2b440978b863d0202ec47704fe006c55f805d106e01d60228cd9181d01764cf817d0c5a11dc0788075157e09fc04b80b901ee06040c989ef030a012c02e8b2d166a1bbc0ca8001113210045af41958f4a1ea41fd8980830b267c0be862d017203dc04b827f00ea11dc078818113de02bc3c941818c5a21b443883fb032a2e9c23040f7813e2afa05ccabf003602e41bc82228173267c0be862d08ee01d455f8045003609fc05c886d10e20fec0ca84611a5e1ba439b8b93036a217402d886a8173267c04b817d0c5a11dc55f8045003609fc4058d2f0e6e06d405c82b101ee012c371822f0ce607fc11840b98326025c11b86b10cee02e402580f682ff0114607417d957e04be0228129803637e203acabf08ee09fc6f481c30b523a540228003025201d441d887100b61d846f481b51cb221ac21a885d07ea1a5c3788dfc8253006c1298c8280eb01d4094827f01ee2afa094c27f08ee000c55f8de9038216a474a8b5300ba00b4094811900ce004c48f838908161cb2094c02d08ee09fc1c4843481f7006c2b34075957e00bc03a809f15c101d613f84771c42010455f88070162216c02081a5005e0de403a841d0862109464887a706621e8a03ac5890c9e064c17e86ab0e1e1aa45c986ad0e2a01041bc8e05070617b430f862109f603ec31485a918b62db421983f50b6a13242a587a7043e01d207dc0f11b5e09ec0da8725106d02c60178756813f0de400d82228107006c0228edc810319641c38c5a80b7006c1c48222807b34841ec401b82720de401e801b068e31ea00dc01b02720de44c7801b008603ec09c851f000614344ca851701021d1402d8367013e402c00181390a3e006c07d80430e8a16144ca808100b61b747ac864309f604bc14082f90d561c3c2f385ed0b82170c20e8d990ebe0d1c30e401b8a3e04e41bc835b1d0e000c28d813906f200f41a38c7b0106006c1fa812910c602c402181e8825304a4033800319fe22cc09c8379007a0d1c63d815281073104001813906f200f41a38c7b00860c3400d80b103d22f9200dc0450036011428b804312c101ce04b80991079016e0398f58807b00f40228082807b016c058803d008633ec69a4083807a010c67d81f6807b146c02d80430a72020c058804502fa13141c48ed30a3e3cd466a83e11e4a00f402e8def0b2200442c18a3704a233ac6b8417d8106016c05880450345020e0418129808a0602041c1e50086020c6eb8d348107016c0218671064633b41f1831b165209e41c48c7519d6093479a405b8a3e010c02d81a680e72c4c7b0405b808601cc37f80830712016a041ccd50309016e02180730dfe03ec28f89b902fa04a40418b5116a627642c0805b091213bc749817f1942096202dc0430a72067432b80fb1dca345c18384a500b61ed2039c1290a3e06142628cd519f635c41b180ad09e20e247498ceb00e60e2407d8ee51da62edc02185171e6a338c1d082ab0f8a2eca0d1c04303ed04a607d81a318ea04a402181a791922e5a094c1a301f6061466a81291dca2eda02dc05b0f7d068e2af8557066e03ec0218744830b010c07d81f682530f941f380fb008613140238cfb0a7228e41c4884f025227843df82e48253010c28c81290a1e0b12094c04303ee08a41b140eb805e03aa04ec09d025226b43fb81d9023a24da094c09d03b206d44d687f7023a241c736409d830a027408e81a3036a04a44e3809d023a068c0da85d6830b272c4b4409d830a02744eb41a38592244a0c7c48d08f214020c6c4a305d9062e0148f70830b3a144ab83cb13b904ae0958f408303010c0fe41458406376209ec32f11ba25940a2412182420ddc02441218136011414780f1094224ba081ce8112a90386174896880a70384029406f8596255a029c05309420ae413884df17ea304c25a84b7115a34e46bf806f1981014e1ae84a109be258432284bd0086014a044cf69060501de65786fa809f12ec100804d8122127c251804d00ee013c0f786c90976137c32b870d16761ccc086811b046a1632027c07703de024402782d50112040c26f892504da15b415884a3093e195c29d8b6b184a)))) (q (q (ReplayFast.packedGroup 6 0x6dc78b40ab89be00cc001864506a2183a019ca47004f24cc1a680ab005a009c6a48a21125a00ca013c35703b2343c1a0802700c21a847a741cd83aa352416840ab8682352c52b81cd005a2fe424087231a920d5c05580fb01fd02ae62d80ab0c4e30da0e6c357039907666a480fa839b352c089838512d106be24683df035d00360fe81e9001904a608e812883930ffc63b412d8e62365c311812c821f043c07941078a961fba035c02300d5025e15e809681eb041c07a41678c4e059a0e3c01b13bd036e0008b5e8113006c0444081887e0202026c4a10099002e00580da81cf000407341c380021b1a0bbc01b0719021e0bb80868377006c7b441b980360a4a0d8c01b1d1505c600d8170830706740c1410983aa04220d5c2b11051059e31983b882af079c2564045866a01040ce8057008a07cc0f786db128a2af45058d15138d011602284de815b3d3c0f681b7014307e40d6408d835a00b2022c04502ca0232024c04901f50116022808d809206a203ec8c9178d018e61e8156808b011404d809100c50116000809b008206740cc813702ce0b3403e808d187a06a47c2804504e20a3c0a48157014200b40b88153015a2bb46008e52835303ec002c3790009067e6d983ec832704e40c983870339064e0168043033e04e400d84fb0162216c07f884d03260cc442a8425116a387c3fd41398036065409c41a792fa2f2c25841a39c4204e20cfc30d033b006c1a980ea81b303644b441218f9a1f5c3ed82b70f9d03a60008f710026033c7184089800200a408981151a6a043c25d804516fe03a446c80d1039e02b41c98121011102fe295847a80df0b5c05f806e800b152400280330921065e108803d019236344d38b58819308444da8073143900f60648a7a805f00bc01e4085805e021202fc02f00bd065601782ea830300bc7ac413d805e04f20bfc02f07a9035e01780d682eb00bc1f44173805e0c820aac02f02a9057e017820c829f00bc31d414d805e1d2a09ac02f0db904c60178e2c824700bc1694121805e18d207ec02f112503ce0178ace81db00bc62240d5805e2392062c02f1f0102de0178dca816b00bc6cc40a5805e33fa04fc02f19bd02760178752813300bc3a74093805e1db2045c02f0eb101de0af81230c2501ce11080d509c501ae0178067012500ce02d8858804b152c42c400d81f61fba001c003087e000c32b801b06a22d3c1fb4003803600345b28293003600345b2805b0006022c0b8400380b6003400d8a170c2a2d942e385cd00062834674801b02e20de400285a48007000c197891b029235244f4821d013612446d389f2801b016c02b8073001a0164035809b013200946a482b5078227e2012c05b00060034197807300d6026448d896500462cc40a7809b0252369c07d81b706f2278c45d400d80e6009400d800d0bc21b4c03b85cd1afe3f9400d8053045e0312006c6570bea0034250826e801b17d400d8003006601cc012805b0cae34d409882af000e0034697894c8133006c16785cd0da501ce02d807301170de40028490804b195c00d8025181d01ae001806b12ca33fa012c05302420092039c12101f50016002809b10990016016839110ae026450783f505ce1074045805b003601cc02b809d0a7633a42f08133000a208a04ec3f50cae00b4456863f0b9622045a8838903b901ce32a8099141e022c2ed8459005e16a403983f881330bdc02e408b811603c404c827f00d602ba04cc0f1011600bc32a819708b200b417f8a0f0d620fd43788157009602641fc86190712027204cc08b01e2283c1fa815700b6232467a408b88b20bdc02d8abf14760b9a042c0850ed901ce042807306f2022c04c409d90f61a3c43b409980b60bdc55f888315e5022e1c8807381f6076c0c9805b05ee2afc17f86ad0e2a0264039805b05ee2afc0ed84c9005a195c00d800317ca022c43d83fd1e7a107c05a88790b0a2cea045c1db000600b40c9805b05ee2afc17f86a90d5a1c5404c8be501e63b2c5c9865700360df46ed86370a7614dc5f9808b057204d4299885d167621840da809d0e16045413d4099899200b462e88b71185025600d8b4c810b064c17b805b157e0bfc35886f1010a02541c4839110fe22441fe8e14812b026404a87ac813300b400d8003116610ec7ac8ce5169d025646689b7112102160c9805b05ee2afc17f86b10de222340428891089222341cc80858cba0e44042841d18b5021645983910326016c17b8abf05fe1ac435386ad0db2263c1fa83ff110e112c1cd83d7010901ce1ff898e80b7006c039817f0c82065417b805d00061d5c0c982ff0d5a1a7c0c0809502e602643888eb7036a344c02d885e8117314c41f4073813e00b41c8802d00e603f40ca82f700ba000c0458769141e0fd41fc8001033203cc75688e90416225a045c19505ee0174045883f07fa0532045c19505ee017407e82b105f21ac433b872e80e7011407d8003032a0bdc02e80fd05620be435886f106f201cc1a882db06760e241c8861d0c5a0294076873b01161d9a039c3790006065417b805d01fa0ac417c86b10d9e19dc022801b1a5e023c03f8389072218b40528197141e0fd403987510ec60fe41b283150b7901ce03980b681fb075400d80fd043a088c0ba89b3069a363452c417581fa065417b8e1f008a006c149822306a2) (q (ReplayFast.packedGroup 6 0x25dc00b8033043a39bc03580c301e900ce018800f039a2aec089897709361a1c3808a2104e600241e88ab30b120cf40194017801e073455d8031022625dc24d86830d1a012c013877b106a281c541803504be097452183bf16e22a92007c0310e8a005c00783590011003e55d84fb06820d5c559800f07a225da00bc00303d207f43f7801706b2152c004403180060d340168031138500ce28384e5151d00c61ac802f804a002200fc003069a0094016400b8086176c10e822705b20b5403f808f0016182c0998335198e0a3c598801f200606dc24584a9032e2c6c06981150759007e16c800b0bfe17d436682d500fe023c598828f04da00c419a860b044e010c2ed821d0012007c4a4802e80632c6c5bf80cf021a2d740e7402f842203245ac84e712ce0f3c514401f8016023c646400b8006010c005802f009a12ac1a08aef069a007a017c0030016010c01884ab036e2bbc1a6808c803f36540bf400b859e089c16a807f011e2cc4005802f172a0a3c16c824f003e25c41ab8bbc8063000c26f402f851e010c0b68faf0395007e02180d1021a400c0e5833301e5002e11382d9011e087400f8dd7005e2c6c086811500163d0c36a807a805f000c5f4831302a1007e611801f00060c4c0ae80bb005d007e001810d022a3d0c0ae40198006057200bc34d00590056000810e801b00b4006854b06bd003e007873500120d340168037002a24fc57e8ab309662a3200ac0090bba00b400787350926161400a81611275005600c81b31ada1a14547866903ce152c0c7400f8012003c00a8a770bba24dc00c84930b0a01cc50e845d14b2185411283b714e6204c014809116710056007893700320024249802906a2058c1a2802d0d8e29bc10e84e503660cb434186870d821c045a08a59022a11740688a1d17f60dfc1b08e2714da2c244ff400f801e058c363821d1205003e1e6893f022a00c45284009802a250c0048113002a250c557801714f6352455c800f155e005c00f8a7a802f00544a18009075e020c5534015801200cc08a801700962544019803d06822a441a6802d138a2ae40fe803f043a1bf42aa86831412199c6ca801519f62a1201fc0330386002201ec009007a00de10e81c28067005c0258951001200cc01e821d00361e22019caaf002e2ae4007801f9aae002200bc01f14aa005c53d89c50063078c3e1401f8012006c00b8a7b1206271200dc0010052087417983171cd1005e39a80098036002455c83350505002600484c912a2271400d848f001229ec4bc8eeb0d7e1a2c4a1801716dd006e00d89831579006e00489c5003e25e44a18ab902ae2a141e58aaf077e2a9c792801a803f06844bc833507a22af200dc9c5128628245b3817b066a09ca004c01b003e0024557401f803629ec1e489788037352455c801b14aa352c2d78abc8037352455c811d155e352c007c5ad1579002600486bf0d1625e453d89c5093a003c08e8a5503ae2494504400f938a25e455c8d73023a2952004ca7b12f2007c1e98abd00a62ae42478310800b069408f400380060014004400380b6000c004809b00960174019400980060024094898e80130fdc001805b0046018401b807c8007002400280590e26000c02480088007016c02c8009001e3b2c044802d066a000c0b8809b008a046c00d803105ca089c04782df1ca6300c0a9809515da014412b82128063016c2488008803706ec0b8865d014e38f40bb88cd0172053c5de400f807e14ec00d805900620cd402d800f1e560d041a28698801f00fc0d8800f00b200c4016840f00b2016c0048135000601b425d833504020634022805f052202d43fb80e705be1e640a2403f931e026c007803100b6016462f80090ada00fc44b80d5044e1b241328051005a000c0c0813500be0a444a580b48037197405c400f803603dc004800f00b1006e0048059003602a4018805900a200b419a8003003601e44c7818080f301e41ab808513f2240c0c24085938a26cc2ef89c68063026c4c7800900620ac413f800300b601b404287ed11621f02042c00300da016419a801b1cda02141ab88a5018217740c4408580b20cd47368e77078e115a036c875112219540424031801201640228003100e24d400d80a9136629a44fe8497006101660d4800981360024092806d00b2014c02e89ac80b3016404d80fb00060e441a8805d14762942036c7130c5d016661e80ae8013016c00080090d8e2e5a004c0010052016404d800300b6006c2c880d11636034c067884d001208bc5a58ec900da3d24142812080db000c15581430372111c39a87dc801300045bf802901a2002404d800300b6089c0748631037203e469a40598136000c02d853b1b360164014800101a22c6c5bf8b31013e26bc0d580cf00da089c16f8ba1167a03a40bc81b91f8a219a036c18713662914192812080b3000c29d809b00b631e409283f5109a0164634816b1e921e3c6d382851a4601b202cc09b0006016c63c884d024a0fd4388815900b204bc6d38285038a348c1ca806d885e2f8a02cc00318f2026c16e82e5187a3bc2019c0ab006624cc036891b00b20762036c33b03ba24cc011892701560de40ed809100da0fd43f0891b12321f2c0a48137019a185c6968e19036e060a0edc9330156076a0eec0ab126601040edc91901aa087448d803303b3) (ReplayFast.packedGroup 6 0x4543d74009827a014c0f487d0800b348402c80030cb2010430a86130bc232bc656832b0d9a171c38284a9000a2e9403b8d39167a05e423886c7188d001600186590c2632b40cd86150b8e32bc3668705095200140ea80410bb600045d280771366286c52c800900420a92002c0031a421964020821908d6000418587b30346185430980770b8e2914658814b188d000e00185250006010c186800109f60ac404080348007196463b80050006196401281c9022a0204577800d03aa0a2c4a4800b0002176c35b801b032d00366908003000a020408a846b1a422bbc32c81c90f5e2ba405d829900e20eaa002c2150cb20724001814b000a2bbc00540058cb231dc00181c9034a052c029858507ea047413f82b1036e00140fa86b70b323a5c025864b0b6e1c7435988bf009500160298133023a18dc3f340038cb2000c63b800500a607dc0db87d0800b010432c8aef000634841c3860d19d231dc0e48a0d00b6023c12180150015000e6908041000a000c1b48aef070e016c0278011037e19640d28c771cbe011400a888880072bbc0028027001e19642fa81eb000600ec0de81a501dd000e32c8005001a17d40f581d3004e003c00981a50392000c11f88a901c1004e0068659020211da002c00d0cb2010400985f503d627445eb850516fe0012009c6590202003432c860d0b8e2bbc0e48da7034d0036078800c802319642558f6c801b003413c81330cb218340b386590c1a171c2e481a5023e249448d839f15de12aa006ca170b4e003410a8c3500622afc529400d8022003450b84a90916075400085db1016089c0cb4011801a285c250800f8cb2167c63b400d942e168c2c9400b8c1a2ba444440079c9e2ef2001c5ff0d6d000600980110016000c0078001043a005c6ea8bbd06a20c3c00680071a9e08f400c401780260044005800300020874029800d0f5e15d400b83db003208f42c9833b08fe185c6004017843a35e407280ec801b004c008800b0006003c1a28351061e008c00640138016087402380090006003c000804107fe03b40be8d790f5e182c02f40118016087402380090006000408186110022004c02083ff01da35e41de805c8027000c0088053043a011c005861100020024081800f077a0f3c02e8f63010e0d141a88165001a029408c88e88023011c09d8001008e0024081800b07a61842005c02b1306305c0054003801e087402380090006008c01c80170022004c03480291a92007c73740298002087402380090006008c0078039002e004400980690206289c1e486108023004406d80ec802f08740078003004602dc01c8001020a045c47484150026015c0b280dd020a00fc7b7816901bd000e02380090052000401e83351cde005c0008125007a0cd40078baf06820d346878003005900f602a834d06ae343c01e405580021fda014c0290002087403181750fed00a6031821d02ea000419a802914f225dc1e48aac80530004031821d02ea011c004801780c2005a007c029005a01540238009066a003c1b6402980520d34000806186a2037202ac029008e39a40348001043a01543fb802b026206647994055800200a43fb803f9a92002a014c029008e0182014c029043a015c64c8d210f15003601f800c80530004023815b1cd2002410e834d0052015c0aa83510c2a014c0a08225136a0f3c4e0402986a20d3400085911ba900060008029008e08741ce8e6880530874073845d00021b1c01480c5013e01940858789038e28640af80550b6204ea023c19d00b2011a030c00900bf216c27e805080bb26f41108a24807b0d041a6800b007a006202dc659053901661c38138809b26e400c401d899206d40fb400d801a00740fe400d808e002400e802d0096152c00689c2808f06746908192803b010c004802d003a010c004802d001e016408a806f009a010c0048a7917361afc34586c314ce04544bb804312061f0c10e8e6f03aa06dc0348a0d008e13146eb8b2904763c3c284823906020f4c31f8897157617fc172404d80860164004802d00a2152c53c89c312060874737823d009901664c1800a805f1f3c01782c30ef9000e00180ac80ab000c065405180062162026c0030329012e00187ee8093000c07540458006035a01fc003021100f60018126806f000c0a640358006048a019c00301fd00c60018ae4805f000c0d6402780062852012c0030fc9006e0018b86802f00b4007c0030049002e007800b06ae045400b897715760f44559401780060d34016800f008600ba005c003001e010c1a6834106ae00b402a801b004e005c018800b06d5005e001815d15de005a013c00300120094059400b80fe01541a0834d0056002c0698d4d06e2004c240831d1795002e007834d06820d5c018800b00fe0154000802d0056009c01985d30cd6220c5554033800604443ba8109014100c62378d3308d9009e00183731666067c1f78111036e07e4314846d0359002e001800f00aa0d5c1a680430c2a33a4722800b022211740ae81f902c2308c6d980bc803b000c01289c2802f000c07e400f8e8a003c089801701b2000c00b800f039a2884004801d069a019c01687c5020d0076018800f0022288413981cd018e038c0a38033003a005c004804b004e0d341a0802d0b5e06bc5494033843a029200bc031001e044c0e68a2104e6))) (q (q (ReplayFast.packedGroup 4 0x14216801507fa004400984cd0b161daa00ac4cb0a5a1f7a008c85703220144002842d08be003400886eb0e1e051c04b802f0f9a325c5d487c68027215c0288005001e0ff4000801300621daa009c42d0b0e16bc5cf80bf0fbd004642b83fd0dde1c1c02880050002133c1c0837b0ed614b429585890b0e162c23d400f801a002c42b83fd03220144002842d08be1bbc38386ed0e2a003c0088013013a0a1c2dd87c08027002c421805110ae0ff40c88005025a003c00882870061004642d805110ae0ff40c88005001e002c216845f0dd61c3c376871502560ac414f8842801f215c1fe884d18fe215a005c00d001e0044009827f1a5a0b1c005885a8027004442b81911ba2216a008c051001a003c024885707fa0644002842d08be1bb438a819d05aa3b0c13f859d0b0a028a007c85707fa21341408c7e801b0004405400b90ae06440288005085a117c375870f012e2122004cc23044e34b2002c0b10066192c1bc80030016098c42d88530662166c42a8009109a11d412083f50f261b6c203816f0dc2179438a80048017098c1bc833110aa0024748884c8013000c42d82f70082201c3c984290db60e8a002c54b0b69000e21f80050006348432c804115de149422a8d1f1746178410c846b03922b0c047800900a607443d740098012) (ReplayFast.packedGroup 3 0xcd40fb8e5f038204fc4a78b74800f17f430a8d1718e610e41a4818b000d005602888570126005c3c6401380220024006800f04fe215c1fe819100a20014216845f0dd61c3c3748b93028e3b0c0098017002a20e200bc531166e23040fd872480230024006800f04fe002c42b819100a20014216845f0dd61c3c00b884d1d86004200bc00b00a20034004800f009a027442b83fd033a233c4cb80750562080c117401390ae0ff4761801302e5005604b883300270b1c76740118c36325c422809710810026006800f04fe215c0c88051000a10b422f86ef0e0e00443e08f3d081a194442680990012022a008c85700a2)) (q (ReplayFast.packedGroup 2 0xc455d400585ee000400180050082201c01b400580a200141f980018002202c00380910f25001e42b819100a20014216845f0dea1acc009884d1a0a0ac41fe899705860044004800d001e09fc00586ef0e0e1ba45c98147033a00b411781ff002a001c2988de7003a08ca003c22f04fe20c44198209000e) (ReplayFast.packedGroup 0 0x20014426830d0006164436d8c710776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23362 : (runProg 6 (evenMask 217) (s23362,get4 s23362 0) p23362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100) u106 106)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s23362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5317 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z7313 u24 24) u88 88),Z1025,Z1025⟩,(R (R (R Z2289 u100 100) u106 106) u124 124),Z3217⟩,⟨⟨(R u70 Z284 70),(R (R Z5774 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u60 Z1401 60),(R (R Z7534 u24 24) u88 88),(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u113 Z2527 113),Z3458⟩,⟨⟨(R u76 Z594 76),Z6670,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1644,Z7766,Z1644,Z1644⟩,Z2775,Z3813⟩,⟨⟨(R u79 Z749 79),Z7112,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2050,(R u113 Z2958 113),(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5374 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R (R Z7403 u24 24) u88 88),Z1083,Z1083⟩,Z2351,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z334 79),Z5978,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,(R (R Z7552 u24 24) u88 88),Z1490,Z1490⟩,(R u113 Z2569 113),Z3579⟩,⟨⟨(R u76 Z613 76),Z6772,(R u76 Z613 76),(R u76 Z613 76)⟩,(R (R Z1812 u97 97) u100 100),(R u102 Z2796 102),Z3868⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2125,(R u127 Z3056 127),Z5147⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5509 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R (R Z7494 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u102 Z2389 102),Z3264⟩,⟨⟨(R u70 Z392 70),Z6326,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1515,Z7638,Z1515,Z1515⟩,(R u113 Z2634 113),Z3642⟩,⟨⟨(R u79 Z659 79),(R (R Z6803 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u102 (R u70 Z1957 70) 102),(R u127 Z2849 127),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z951,(R (R (R Z7211 u24 24) u82 82) u88 88),Z951,Z951⟩,(R u42 Z2147 42),(R u63 Z3127 63),Z5204⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5613 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1356,(R (R Z7516 u24 24) u88 88),Z1356,Z1356⟩,Z2479,(R u127 Z3300 127)⟩,⟨⟨Z459,Z6426,Z459,Z459⟩,⟨Z1550,Z7696,Z1550,Z1550⟩,(R (R Z2699 u100 100) u124 124),Z3737⟩,⟨⟨(R u70 Z714 70),Z7058,(R u70 Z714 70),(R u70 Z714 70)⟩,Z1978,Z2902,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨Z980,(R Z7270 u82 82),Z980,Z980⟩,Z2223,Z3196,(R (R Z5248 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5329 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,(R (R Z7318 u24 24) u88 88),Z1057,Z1057⟩,Z2326,Z3221⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z5779 u36 36) u100 100),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u76 Z1426 76),(R (R Z7539 u24 24) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3495⟩,⟨⟨(R u76 Z601 76),Z6738,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1655,Z7828,Z1655,Z1655⟩,(R Z2779 u38 38),Z3830⟩,⟨⟨(R u79 Z754 79),Z7131,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u102 Z2059 102),(R u60 (R u42 Z2977 42) 60),Z5084⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5381 u36 36) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1111,(R (R Z7407 u24 24) u88 88),Z1111,Z1111⟩,Z2358,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z343 79),Z6002,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,(R (R Z7556 u24 24) u88 88),Z1495,Z1495⟩,(R u113 Z2575 113),Z3614⟩,⟨⟨(R u76 Z617 76),Z6783,(R u76 Z617 76),(R u76 Z617 76)⟩,(R Z1817 u97 97),Z2806,Z3876⟩,⟨⟨(R u79 Z793 79),(R Z7190 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3063 127),(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),Z139,Z139⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z7503 u24 24) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3268 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z6354 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,Z7645,Z1529,Z1529⟩,Z2647,Z3661⟩,⟨⟨Z683,Z6847,Z683,Z683⟩,(R u102 Z1961 102),Z2859,(R (R Z4785 u26 26) u90 90)⟩,⟨⟨Z963,(R Z7227 u82 82),Z963,Z963⟩,(R u42 Z2151 42),(R u127 Z3152 127),(R (R Z5212 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5668 u36 36) u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1371,(R (R Z7520 u24 24) u88 88),Z1371,Z1371⟩,Z2497,Z3320⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6446,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7723,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2719 49),Z3758⟩,⟨⟨(R u15 Z726 15),(R (R Z7083 u24 24) u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2009,(R Z2909 u88 88),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z990,(R Z7282 u82 82),Z990,Z990⟩,Z2231,Z3200,(R (R Z5271 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5337 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z7368,Z1065,Z1065⟩,Z2340,Z3226⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z5785 u36 36) u100 100),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1452,(R (R Z7544 u24 24) u88 88),Z1452,Z1452⟩,(R u49 Z2545 49),Z3512⟩,⟨⟨(R u76 Z605 76),(R Z6752 u82 82),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7839,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u102 Z2787 102),Z3858⟩,⟨⟨(R u15 Z762 15),Z7152,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u102 Z2070 102),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5418 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),Z7423,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u42 Z2367 42),(R u127 Z3253 127)⟩,⟨⟨Z353,Z6118,Z353,Z353⟩,⟨Z1500,(R (R Z7560 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2598 49),Z3618⟩,⟨⟨(R u15 Z634 15),Z6789,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u102 Z1899 102),(R u63 Z2815 63),Z3882⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R u42 Z2139 42),(R u60 Z3087 60),Z5189⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1280,(R (R Z7508 u24 24) u88 88),Z1280,Z1280⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z6378 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,Z7672,Z1536,Z1536⟩,(R Z2670 u36 36),Z3689⟩,⟨⟨Z703,Z6867,Z703,Z703⟩,(R u102 (R u70 Z1965 70) 102),(R Z2884 u24 24),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R Z967 u81 81),(R Z7237 u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u42 Z2155 42),(R u127 Z3163 127),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5713 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,(R (R Z7524 u24 24) u88 88),Z1382,Z1382⟩,Z2503,Z3359⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6570,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7731,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2733 113),Z3762⟩,⟨⟨(R u15 Z732 15),(R (R Z7089 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2025,(R u113 Z2940 113),Z4890⟩,⟨⟨Z1006,(R (R Z7293 u24 24) u88 88),Z1006,Z1006⟩,Z2240,Z3208,(R (R Z5276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5353 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u81 81),(R (R Z7399 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2345,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z309 15),Z5870,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,(R (R Z7548 u24 24) u88 88),Z1480,Z1480⟩,(R u49 Z2549 49),Z3543⟩,⟨⟨(R u76 Z609 76),(R Z6757 u82 82),(R u76 Z609 76),(R u76 Z609 76)⟩,(R (R Z1789 u33 33) u36 36),Z2792,Z3862⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z7159,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R Z2081 u100 100),Z3018,Z5127⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5430 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z7459,Z1167,Z1167⟩,(R u102 Z2382 102),(R u127 Z3259 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z6238 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1508,(R (R Z7564 u24 24) u88 88),Z1508,Z1508⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨(R u79 Z648 79),(R (R Z6799 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u102 Z1953 102),(R u127 Z2840 127),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R Z941 u17 17),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u42 Z2143 42),(R u60 Z3095 60),(R (R Z5198 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7512 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2454,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z6390 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1546,Z7684,Z1546,Z1546⟩,(R Z2695 u124 124),Z3719⟩,⟨⟨(R u70 Z708 70),(R Z7047 u82 82),(R u70 Z708 70),(R u70 Z708 70)⟩,(R u102 (R u70 Z1969 70) 102),Z2891,(R (R Z4818 u26 26) u90 90)⟩,⟨⟨Z973,(R Z7254 u82 82),Z973,Z973⟩,Z2212,Z3175,(R (R Z5232 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z5763 u36 36) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1390,(R (R Z7528 u24 24) u88 88),Z1390,Z1390⟩,(R u49 Z2514 49),Z3399⟩,⟨⟨(R u79 Z555 79),Z6626,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),Z7758,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2750,Z3794⟩,⟨⟨(R u79 Z744 79),(R (R Z7093 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2030,(R u113 Z2952 113),Z4902⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z7305,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u60 (R u42 Z2245 42) 60),Z3213,Z5307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,(R (R Z7315 u24 24) u88 88),Z1051,Z1051⟩,Z2300,Z3218⟩,⟨⟨(R u70 Z285 70),(R (R Z5775 u36 36) u100 100),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u60 Z1403 60),(R (R Z7536 u24 24) u88 88),(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u113 Z2530 113),Z3488⟩,⟨⟨(R u76 Z595 76),Z6710,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1645,Z7768,Z1645,Z1645⟩,(R Z2776 u38 38),Z3817⟩,⟨⟨(R u79 Z750 79),Z7114,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z2053 u36 36) u38 38),Z2961,Z5068⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5376 u36 36) u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1085,(R (R Z7404 u24 24) u88 88),Z1085,Z1085⟩,Z2352,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z335 79),Z5990,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1491,(R (R Z7553 u24 24) u88 88),Z1491,Z1491⟩,(R u113 Z2570 113),Z3591⟩,⟨⟨(R u76 Z614 76),Z6777,(R u76 Z614 76),(R u76 Z614 76)⟩,(R (R Z1813 u97 97) u100 100),Z2797,Z3873⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7181 u82 82),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3057 127),(R (R Z5149 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R (R Z7498 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2390,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R u70 Z394 70),Z6334,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1516,Z7640,Z1516,Z1516⟩,(R u113 Z2635 113),Z3644⟩,⟨⟨(R u79 Z660 79),(R (R Z6804 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u102 Z1958 102),(R u127 Z2850 127),Z4776⟩,⟨⟨Z952,(R (R (R Z7212 u24 24) u82 82) u88 88),Z952,Z952⟩,(R u42 Z2148 42),(R u63 Z3128 63),Z5205⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5653 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,(R (R Z7517 u24 24) u88 88),Z1366,Z1366⟩,Z2491,(R Z3316 u124 124)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z6430,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1551 u90 90),Z7716,(R Z1551 u90 90),(R Z1551 u90 90)⟩,Z2700,Z3739⟩,⟨⟨(R u70 Z715 70),Z7062,(R u70 Z715 70),(R u70 Z715 70)⟩,Z2001,Z2906,(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z984,(R Z7275 u82 82),Z984,Z984⟩,Z2224,Z3197,(R (R Z5258 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z7319 u24 24) u88 88),Z1058,Z1058⟩,Z2327,Z3222⟩,⟨⟨(R u70 Z290 70),(R (R Z5780 u36 36) u100 100),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u76 Z1428 76),(R (R Z7541 u24 24) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2541,Z3496⟩,⟨⟨(R u76 Z602 76),Z6742,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1656 u88 88),Z7829,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2781,Z3831⟩,⟨⟨(R u79 Z757 79),Z7132,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u102 Z2060 102),(R u60 (R u42 Z2979 42) 60),Z5087⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5407,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1112 70),(R (R Z7408 u24 24) u88 88),(R u70 Z1112 70),(R u70 Z1112 70)⟩,(R u42 Z2360 42),(R u127 Z3250 127)⟩,⟨⟨(R u79 Z344 79),Z6022,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,(R (R Z7557 u24 24) u88 88),Z1496,Z1496⟩,(R Z2593 u82 82),Z3615⟩,⟨⟨Z618,Z6784,Z618,Z618⟩,Z1871,(R u63 Z2808 63),Z3878⟩,⟨⟨(R u79 Z794 79),(R Z7194 u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2135 u97 97),(R Z3068 u124 124),(R (R Z5154 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5531 u26 26) u90 90),Z141,Z141⟩,⟨Z1273,(R (R Z7505 u24 24) u88 88),Z1273,Z1273⟩,(R u63 (R u15 Z2417 15) 63),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z6358 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,Z7646,Z1530,Z1530⟩,(R u60 Z2652 60),Z3663⟩,⟨⟨(R Z695 u6 6),Z6854,(R Z695 u6 6),(R Z695 u6 6)⟩,(R u102 Z1962 102),Z2871,Z4788⟩,⟨⟨(R Z964 u81 81),(R Z7228 u82 82),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u42 Z2152 42),(R u127 Z3153 127),(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5709 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1375,(R (R Z7521 u24 24) u88 88),Z1375,Z1375⟩,Z2498,Z3351⟩,⟨⟨(R u15 Z531 15),Z6534,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7724,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2727 113),Z3759⟩,⟨⟨(R u15 Z727 15),(R (R Z7084 u24 24) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2013,(R Z2910 u88 88),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R Z992 u24 24),(R Z7286 u82 82),(R Z992 u24 24),(R Z992 u24 24)⟩,Z2236,Z3201,(R (R Z5272 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5339 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1070 u81 81),Z7380,(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2342,Z3227⟩,⟨⟨(R u70 Z294 70),(R (R Z5787 u36 36) u100 100),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1471,(R (R Z7545 u24 24) u88 88),Z1471,Z1471⟩,(R u49 Z2546 49),Z3536⟩,⟨⟨(R u76 Z606 76),(R Z6754 u82 82),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z7845,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,Z2788,Z3859⟩,⟨⟨(R u15 Z766 15),Z7154,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u102 Z2071 102),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5419 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z7430,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u102 Z2376 102),(R u127 Z3254 127)⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z6162,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1502,(R (R Z7561 u24 24) u88 88),Z1502,Z1502⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R u79 Z645 79),(R (R Z6794 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u102 Z1900 102),(R u63 Z2826 63),Z3884⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,(R u42 Z2140 42),(R u60 Z3091 60),(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z7509 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3273 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z6382 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1540,Z7674,Z1540,Z1540⟩,Z2680,Z3690⟩,⟨⟨Z704,Z6873,Z704,Z704⟩,(R u102 (R u70 Z1966 70) 102),(R Z2885 u24 24),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),(R Z7241 u82 82),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u42 Z2156 42),(R u127 Z3164 127),(R (R Z5227 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5714 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1387,(R (R Z7525 u24 24) u88 88),Z1387,Z1387⟩,Z2504,Z3392⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6574,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7753,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2739 113),Z3763⟩,⟨⟨(R u15 Z735 15),(R (R Z7090 u24 24) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2027,(R u113 Z2943 113),Z4894⟩,⟨⟨Z1016,Z7298,Z1016,Z1016⟩,Z2241,Z3209,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5363 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u81 81),(R (R Z7400 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2347,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),(R Z5962 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1481,(R (R Z7549 u24 24) u88 88),Z1481,Z1481⟩,(R u49 Z2550 49),Z3553⟩,⟨⟨(R u76 Z610 76),(R Z6760 u82 82),(R u76 Z610 76),(R u76 Z610 76)⟩,Z1808,(R u102 Z2793 102),Z3863⟩,⟨⟨(R u79 Z786 79),Z7162,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u42 Z2084 42),(R u63 (R u60 Z3024 60) 63),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5454 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z7466,Z1168,Z1168⟩,(R u102 Z2383 102),(R u127 Z3260 127)⟩,⟨⟨(R u70 Z380 70),(R (R Z6294 u24 24) u88 88),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1509,(R (R Z7565 u24 24) u88 88),Z1509,Z1509⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R u79 Z656 79),(R (R Z6800 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u102 (R u70 Z1954 70) 102),(R u127 Z2841 127),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨Z948,(R (R (R Z7208 u24 24) u82 82) u88 88),Z948,Z948⟩,(R u42 Z2144 42),(R u60 Z3096 60),Z5200⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1287 u81 81),(R (R Z7513 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2476,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z6394 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1547 u90 90),Z7690,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2696 u100 100),Z3722⟩,⟨⟨Z709,(R Z7048 u82 82),Z709,Z709⟩,(R u102 (R u70 Z1970 70) 102),Z2896,(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z974,(R Z7255 u82 82),Z974,Z974⟩,Z2217,Z3177,(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 Z281 70),(R (R Z5764 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1392,(R (R Z7529 u24 24) u88 88),Z1392,Z1392⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3418⟩,⟨⟨(R u79 Z556 79),Z6638,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z7759,Z1629,Z1629⟩,Z2753,Z3799⟩,⟨⟨(R u79 Z745 79),(R (R Z7094 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2038,(R u113 Z2953 113),Z5057⟩,⟨⟨(R Z1021 u88 88),(R (R Z7308 u24 24) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u60 Z2248 60),Z3214,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5327 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1052,(R (R Z7316 u24 24) u88 88),Z1052,Z1052⟩,Z2303,Z3219⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z5776 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u60 Z1412 60),(R (R Z7537 u24 24) u88 88),(R u60 Z1412 60),(R u60 Z1412 60)⟩,(R u113 Z2531 113),Z3489⟩,⟨⟨(R u76 Z599 76),(R Z6731 u82 82),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1653 u88 88),Z7819,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2777 u38 38),Z3826⟩,⟨⟨(R u79 Z751 79),Z7117,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2056 u36 36) u38 38),Z2965,Z5069⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5378 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1094,(R (R Z7405 u24 24) u88 88),Z1094,Z1094⟩,(R u42 Z2354 42),(R u63 Z3247 63)⟩,⟨⟨(R u79 Z340 79),Z5994,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1493,(R (R Z7554 u24 24) u88 88),Z1493,Z1493⟩,(R u113 Z2572 113),Z3596⟩,⟨⟨(R u76 Z615 76),(R (R Z6779 u24 24) u88 88),(R u76 Z615 76),(R u76 Z615 76)⟩,(R (R Z1814 u97 97) u100 100),(R u102 Z2799 102),Z3874⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z7186 u82 82),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3061 127),(R (R Z5151 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5520 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R (R Z7501 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u102 Z2394 102),(R u63 Z3266 63)⟩,⟨⟨(R Z404 u88 88),Z6342,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1520,Z7641,Z1520,Z1520⟩,(R u113 Z2636 113),Z3645⟩,⟨⟨Z669,(R (R Z6805 u24 24) u88 88),Z669,Z669⟩,(R u102 (R u70 Z1959 70) 102),(R u127 Z2852 127),Z4780⟩,⟨⟨Z960,(R (R (R Z7213 u24 24) u82 82) u88 88),Z960,Z960⟩,(R u42 Z2149 42),(R u63 Z3140 63),Z5207⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5662,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1369,(R (R Z7518 u24 24) u88 88),Z1369,Z1369⟩,Z2492,Z3317⟩,⟨⟨(R u76 Z486 76),Z6434,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1552 u90 90),Z7717,(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u49 Z2706 49),Z3741⟩,⟨⟨(R u70 Z717 70),Z7067,(R u70 Z717 70),(R u70 Z717 70)⟩,Z2002,(R Z2907 u88 88),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨Z985,(R Z7276 u82 82),Z985,Z985⟩,Z2229,Z3198,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5335 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z7356,Z1063,Z1063⟩,Z2328,Z3224⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z5782 u36 36) u100 100),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u76 Z1437 76),(R (R Z7542 u24 24) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u49 Z2542 49),Z3498⟩,⟨⟨(R u76 Z603 76),Z6747,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1657 u88 88),Z7833,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u102 Z2782 102),Z3832⟩,⟨⟨(R u15 Z760 15),Z7133,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2064,(R (R Z3012 u106 106) u124 124),(R (R Z5088 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5412,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1122 70),(R (R Z7409 u24 24) u88 88),(R u70 Z1122 70),(R u70 Z1122 70)⟩,(R u42 Z2361 42),(R u127 Z3251 127)⟩,⟨⟨(R u79 Z346 79),Z6110,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,(R (R Z7558 u24 24) u88 88),Z1497,Z1497⟩,Z2594,Z3616⟩,⟨⟨(R u15 Z621 15),Z6785,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1894 u33 33) u38 38),(R u63 Z2811 63),Z3879⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R Z7195 u82 82),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,(R u42 Z2137 42),(R u60 Z3085 60),(R (R Z5156 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1274,(R (R Z7506 u24 24) u88 88),Z1274,Z1274⟩,(R u63 (R u15 Z2420 15) 63),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z6362 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,Z7648,Z1534,Z1534⟩,(R u60 Z2658 60),Z3680⟩,⟨⟨(R Z697 u6 6),Z6861,(R Z697 u6 6),(R Z697 u6 6)⟩,(R u102 (R u70 Z1963 70) 102),(R Z2882 u24 24),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨(R Z965 u81 81),(R Z7234 u82 82),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u42 Z2153 42),(R u127 Z3154 127),(R (R Z5223 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5711 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,(R (R Z7522 u24 24) u88 88),Z1376,Z1376⟩,Z2501,Z3352⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6538,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7726,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2731 113),Z3760⟩,⟨⟨(R u15 Z728 15),(R (R Z7085 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2019,(R Z2911 u88 88),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z1004,(R Z7290 u82 82),Z1004,Z1004⟩,Z2237,Z3202,(R (R Z5273 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5341,Z35,Z35⟩,⟨(R Z1071 u81 81),Z7381,(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2343,Z3228⟩,⟨⟨Z300,Z5834,Z300,Z300⟩,⟨Z1478,(R (R Z7546 u24 24) u88 88),Z1478,Z1478⟩,(R u49 Z2547 49),Z3538⟩,⟨⟨(R u76 Z607 76),(R Z6755 u82 82),(R u76 Z607 76),(R u76 Z607 76)⟩,Z1765,Z2790,Z3860⟩,⟨⟨(R u15 Z767 15),Z7157,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u102 Z2072 102),(R (R Z3016 u90 90) u106 106),(R (R Z5114 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5420 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z7432,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2377,(R u127 Z3256 127)⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z6166,(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1503,(R (R Z7562 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u79 Z646 79),(R (R Z6795 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u102 Z1905 102),(R u127 Z2834 127),Z3885⟩,⟨⟨Z917,(R (R (R Z7205 u24 24) u82 82) u88 88),Z917,Z917⟩,(R u42 Z2141 42),(R u60 Z3092 60),Z5195⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7510 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z6384 u24 24) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1541,Z7677,Z1541,Z1541⟩,Z2686,Z3691⟩,⟨⟨(R u70 Z705 70),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u70 Z705 70),(R u70 Z705 70)⟩,(R u102 Z1967 102),Z2886,(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z970,(R Z7251 u82 82),Z970,Z970⟩,Z2189,(R u127 Z3165 127),(R (R Z5230 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z5716 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1388,(R (R Z7526 u24 24) u88 88),Z1388,Z1388⟩,Z2505,Z3395⟩,⟨⟨(R u79 Z550 79),Z6594,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7754,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2744 113),Z3764⟩,⟨⟨(R u79 Z742 79),(R (R Z7091 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2028,(R u113 Z2946 113),Z4897⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z7299,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2242,Z3210,Z5289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5369,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z7401 u24 24) u88 88),Z1076,Z1076⟩,Z2348,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z328 79),Z5970,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1482,(R (R Z7550 u24 24) u88 88),Z1482,Z1482⟩,(R u49 Z2551 49),Z3572⟩,⟨⟨(R u76 Z611 76),(R Z6763 u82 82),(R u76 Z611 76),(R u76 Z611 76)⟩,Z1809,Z2794,Z3864⟩,⟨⟨(R u79 Z787 79),Z7163,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2121,(R u63 (R u60 Z3025 60) 63),Z5137⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5465 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,Z7472,Z1171,Z1171⟩,Z2384,(R u127 Z3261 127)⟩,⟨⟨(R u70 Z383 70),Z6298,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1510,(R (R Z7566 u24 24) u88 88),Z1510,Z1510⟩,(R u113 Z2632 113),Z3639⟩,⟨⟨(R u79 Z657 79),(R (R Z6801 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u102 Z1955 102),(R u127 Z2846 127),Z4767⟩,⟨⟨Z949,(R (R (R Z7209 u24 24) u82 82) u88 88),Z949,Z949⟩,(R u42 Z2145 42),(R u60 Z3097 60),Z5202⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5598 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1341,(R (R Z7514 u24 24) u88 88),Z1341,Z1341⟩,Z2477,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z6398 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1548 u90 90),Z7692,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R (R Z2697 u100 100) u124 124),Z3733⟩,⟨⟨(R u70 Z711 70),(R Z7052 u82 82),(R u70 Z711 70),(R u70 Z711 70)⟩,(R u102 Z1971 102),Z2897,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨Z978,(R Z7256 u82 82),Z978,Z978⟩,Z2218,Z3194,(R (R Z5237 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z5765 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1393,(R (R Z7530 u24 24) u88 88),Z1393,Z1393⟩,(R u113 Z2525 113),Z3452⟩,⟨⟨(R u79 Z557 79),Z6650,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),Z7762,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2768,Z3810⟩,⟨⟨(R u79 Z747 79),Z7108,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2039,(R u113 Z2955 113),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z7309 u24 24) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u60 (R u42 Z2254 42) 60),Z3215,(R (R Z5313 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5328 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R (R Z7317 u24 24) u88 88),Z1053,Z1053⟩,Z2318,Z3220⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R Z5778 u36 36) u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1425,(R (R Z7538 u24 24) u88 88),Z1425,Z1425⟩,(R u113 Z2534 113),Z3491⟩,⟨⟨(R u76 Z600 76),(R (R Z6734 u24 24) u88 88),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1654 u88 88),Z7822,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2778 u38 38),Z3829⟩,⟨⟨(R u79 Z752 79),Z7121,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u102 Z2058 102),(R u60 (R u42 Z2968 42) 60),(R (R Z5078 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5379 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1110 70),(R (R Z7406 u24 24) u88 88),(R u70 Z1110 70),(R u70 Z1110 70)⟩,(R u42 Z2355 42),(R u127 Z3248 127)⟩,⟨⟨(R u79 Z341 79),Z5998,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,(R (R Z7555 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2573 113),Z3613⟩,⟨⟨(R u76 Z616 76),Z6781,(R u76 Z616 76),(R u76 Z616 76)⟩,(R (R Z1815 u97 97) u100 100),Z2801,Z3875⟩,⟨⟨(R u79 Z792 79),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3062 127),(R (R Z5152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5521 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R (R Z7502 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2397 u106 106),(R u63 Z3267 63)⟩,⟨⟨Z406,Z6346,Z406,Z406⟩,⟨Z1528,Z7642,Z1528,Z1528⟩,Z2645,Z3651⟩,⟨⟨Z671,Z6842,Z671,Z671⟩,(R u102 (R u70 Z1960 70) 102),Z2855,Z4781⟩,⟨⟨Z961,(R (R (R Z7214 u24 24) u82 82) u88 88),Z961,Z961⟩,(R u42 Z2150 42),(R u127 Z3151 127),(R (R Z5208 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5664 u36 36) u100 100),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1370,(R (R Z7519 u24 24) u88 88),Z1370,Z1370⟩,Z2493,Z3318⟩,⟨⟨(R u76 Z496 76),Z6442,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7718,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2707 49),Z3756⟩,⟨⟨Z720,(R (R Z7068 u24 24) u88 88),Z720,Z720⟩,Z2004,(R Z2908 u88 88),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z986,(R Z7277 u82 82),Z986,Z986⟩,Z2230,Z3199,(R (R Z5269 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5336 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,Z7361,Z1064,Z1064⟩,Z2339,Z3225⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z5783 u36 36) u100 100),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z7543 u24 24) u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u49 Z2544 49),Z3508⟩,⟨⟨(R u76 Z604 76),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1712,Z7836,Z1712,Z1712⟩,Z2783,Z3854⟩,⟨⟨(R u15 Z761 15),Z7136,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2066,(R (R Z3013 u90 90) u124 124),(R (R Z5103 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z5414,Z88,Z88⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z7410 u24 24) u88 88),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2364,(R u127 Z3252 127)⟩,⟨⟨Z349,(R (R Z6114 u24 24) u88 88),Z349,Z349⟩,⟨Z1499,(R (R Z7559 u24 24) u88 88),Z1499,Z1499⟩,(R u49 Z2597 49),Z3617⟩,⟨⟨(R u15 Z622 15),Z6786,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1896 u33 33) u38 38),(R u63 Z2814 63),Z3881⟩,⟨⟨(R Z887 u17 17),(R Z7200 u82 82),(R Z887 u17 17),(R Z887 u17 17)⟩,(R u42 Z2138 42),(R u60 Z3086 60),Z5171⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5541 u26 26) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1277,(R (R Z7507 u24 24) u88 88),Z1277,Z1277⟩,(R u63 (R u15 Z2421 15) 63),(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z6374 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,Z7651,Z1535,Z1535⟩,(R u60 Z2665 60),Z3686⟩,⟨⟨(R u70 Z702 70),Z6866,(R u70 Z702 70),(R u70 Z702 70)⟩,(R u102 Z1964 102),(R Z2883 u24 24),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R Z966 u81 81),(R Z7236 u82 82),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u42 Z2154 42),(R u127 Z3162 127),(R (R Z5224 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5712 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1381,(R (R Z7523 u24 24) u88 88),Z1381,Z1381⟩,Z2502,Z3357⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6542,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7729,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2732 113),Z3761⟩,⟨⟨(R u15 Z731 15),(R (R Z7088 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2024,(R u49 Z2932 49),Z4882⟩,⟨⟨Z1005,(R Z7292 u82 82),Z1005,Z1005⟩,Z2238,Z3203,(R (R Z5274 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5342 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u81 81),Z7387,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2344,Z3229⟩,⟨⟨(R u15 Z308 15),Z5836,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1479,(R (R Z7547 u24 24) u88 88),Z1479,Z1479⟩,(R u49 Z2548 49),Z3542⟩,⟨⟨(R u76 Z608 76),(R Z6756 u82 82),(R u76 Z608 76),(R u76 Z608 76)⟩,(R (R Z1788 u33 33) u36 36),(R u102 Z2791 102),Z3861⟩,⟨⟨(R u15 Z768 15),Z7158,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2076,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z5117 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z7437,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2378,(R u127 Z3257 127)⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1504,(R (R Z7563 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R u79 Z647 79),(R (R Z6796 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1923 u97 97),(R u127 Z2837 127),Z3886⟩,⟨⟨Z922,(R (R (R Z7206 u24 24) u82 82) u88 88),Z922,Z922⟩,(R u42 Z2142 42),(R u60 Z3094 60),Z5197⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7511 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3292 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z6386 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1542,Z7683,Z1542,Z1542⟩,(R (R Z2694 u100 100) u124 124),Z3696⟩,⟨⟨(R u70 Z706 70),(R Z7043 u82 82),(R u70 Z706 70),(R u70 Z706 70)⟩,(R u102 (R u70 Z1968 70) 102),Z2888,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z972,(R Z7252 u82 82),Z972,Z972⟩,Z2210,(R u127 Z3166 127),(R (R Z5231 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z5762 u36 36) u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1389,(R (R Z7527 u24 24) u88 88),Z1389,Z1389⟩,(R u49 Z2510 49),Z3397⟩,⟨⟨(R u79 Z551 79),Z6602,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,Z7755,Z1606,Z1606⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R u79 Z743 79),(R (R Z7092 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2029,(R u113 Z2947 113),Z4900⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z7300,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u42 Z2243 42),Z3212,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5370,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,(R (R Z7402 u24 24) u88 88),Z1081,Z1081⟩,(R u42 Z2349 42),(R u63 Z3237 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5974 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1483,(R (R Z7551 u24 24) u88 88),Z1483,Z1483⟩,(R u113 Z2568 113),Z3575⟩,⟨⟨(R u76 Z612 76),(R (R Z6765 u24 24) u88 88),(R u76 Z612 76),(R u76 Z612 76)⟩,Z1810,(R u102 Z2795 102),Z3866⟩,⟨⟨(R u79 Z788 79),Z7169,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2122,(R u63 Z3037 63),(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5469 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R Z7489 u24 24) u88 88),Z1174,Z1174⟩,(R u102 Z2388 102),(R u127 Z3263 127)⟩,⟨⟨(R u70 Z390 70),Z6318,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1514,Z7633,Z1514,Z1514⟩,(R u113 Z2633 113),Z3641⟩,⟨⟨(R u79 Z658 79),(R (R Z6802 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z1956 102),(R u127 Z2847 127),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z950,(R (R (R Z7210 u24 24) u82 82) u88 88),Z950,Z950⟩,(R u42 Z2146 42),Z3124,Z5203⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5609 u36 36) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1343,(R (R Z7515 u24 24) u88 88),Z1343,Z1343⟩,Z2478,(R u127 Z3299 127)⟩,⟨⟨Z455,Z6402,Z455,Z455⟩,⟨(R Z1549 u90 90),Z7693,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R (R Z2698 u100 100) u124 124),Z3735⟩,⟨⟨(R u70 Z712 70),(R (R Z7054 u24 24) u88 88),(R u70 Z712 70),(R u70 Z712 70)⟩,Z1977,Z2899,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z979,(R Z7263 u82 82),Z979,Z979⟩,Z2219,Z3195,Z5247⟩⟩,⟨⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z5767 u36 36) u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1394,(R (R Z7532 u24 24) u88 88),Z1394,Z1394⟩,(R u113 Z2526 113),Z3456⟩,⟨⟨(R u76 Z593 76),Z6666,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1631 u24 24),Z7765,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨(R u79 Z748 79),Z7111,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2040,(R u113 Z2956 113),Z5062⟩,⟨⟨Z1023,(R (R Z7310 u24 24) u88 88),Z1023,Z1023⟩,(R u76 Z2275 76),Z3216,Z5316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23362 ok23362)
