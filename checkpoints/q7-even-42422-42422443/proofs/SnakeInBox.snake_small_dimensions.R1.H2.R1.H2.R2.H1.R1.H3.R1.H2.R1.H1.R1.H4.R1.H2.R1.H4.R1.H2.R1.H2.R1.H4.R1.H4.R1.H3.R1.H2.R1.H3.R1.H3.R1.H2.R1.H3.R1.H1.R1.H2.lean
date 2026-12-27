import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861700624) (lf 882786895388934164) (lf 57349)) (node (lf 33538124898317) (lf 7896017190651223769104) (lf 134154512121936) (lf 33538124898317)) (node (lf 130306960629957) (lf 864790090139303988) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 16375341092) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 113260637044780) (lf 134153975185444) (lf 13624500363)) (node (lf 134702859460757) (lf 927827290380140572) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 864793388674187322) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658067577) (lf 115461539381328) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 927843788759089210) (lf 891806190077001770) (lf 12013756563)) (node (lf 33538661785629) (lf 1080949679992766492) (lf 33538661785629) (lf 33538661785629)) (node (lf 2097368) (lf 8043744296414825070664) (lf 2097368) (lf 2097368)) (node (lf 3391789) (lf 1062942977795899400) (lf 3391789) (lf 3391789))) (node (node (lf 121508719730837) (lf 117660831105108) (lf 8707746011679214305340) (lf 121508719730837)) (node (lf 1646665) (lf 981897974504865836) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 12818104328) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 1062926485121433612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 981874338628845584) (lf 134150351355924) (lf 1597575)) (node (lf 11745452175) (lf 7379562399781945344016) (lf 11745452175) (lf 11745452175)) (node (lf 113813011087502) (lf 7896125296833490157620) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872528070710259286072) (lf 882798991828877354) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 86321394720901) (lf 900815593925050414) (lf 882798990016725030) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 6862999529118679597084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 1116994970491748410) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 1062968266563772504) (lf 3227907) (lf 3227907))) (node (node (lf 12147925125) (lf 927847087293972544) (lf 1098986073163857970) (lf 12147925125)) (node (lf 516151) (lf 819754091852234796) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1080976068271833164) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 129749620293640) (lf 3440955) (lf 3440955))) (node (node (lf 516111) (lf 119857707188314) (lf 8707836083671761879100) (lf 516111)) (node (lf 14564270279) (lf 810743596075876398) (lf 14564270279) (lf 14564270279)) (node (lf 131957302051020) (lf 105012755988492) (lf 131957302051020) (lf 131957302051020)) (node (lf 3178845) (lf 8707664920497642422284) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630814725) (lf 900809546141335580) (lf 1062942977795899428) (lf 4630814725)) (node (lf 1466419) (lf 918813494458548240) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220432) (lf 8855401024664405458996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846250171) (lf 107764957872184) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 837768497676632116) (lf 1062957271447273510) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 8043708263219759530048) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408145) (lf 972854491231649800) (lf 3408145) (lf 3408145))) (node (node (lf 1228948) (lf 927851487487967304) (lf 972880879511109688) (lf 1228948)) (node (lf 581699) (lf 1080963973643681836) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 8855419053356566134862) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 972886377069330440) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 8043483056850111528976) (lf 990899676335702084) (lf 417827)) (node (lf 8043708269824413548682) (lf 7896107279136445759534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946257) (lf 1062926485121916940) (lf 62129856946257) (lf 62129856946257)) (node (lf 3441009) (lf 7969876222341210996748) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 95660598984739) (lf 972880879511109668) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 8855401004873196158992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 900819986669961270) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007711) (lf 107758515519556) (lf 1007711) (lf 1007711))) (node (node (lf 10035389081661512728588) (lf 918834390481076278) (lf 846770192461004842) (lf 10035389081661512728588)) (node (lf 35738222026805) (lf 900805693018800156) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718491165) (lf 7896125307828606435400) (lf 68725718491165) (lf 68725718491165)) (node (lf 3408159) (lf 111055640756232) (lf 3408159) (lf 3408159))) (node (node (lf 14698373275) (lf 981896882039767116) (lf 990902974870536248) (lf 14698373275)) (node (lf 918844288368394372) (lf 105561438289964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2040037) (lf 981902374833176662) (lf 2040037) (lf 2040037)) (node (lf 3342667) (lf 134155183292424) (lf 3342667) (lf 3342667))) (node (node (lf 32438747488267) (lf 79173159059472) (lf 1098993771087544390) (lf 32438747488267)) (node (lf 59928820162629) (lf 1116988373421981742) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846332147) (lf 1062930883168428052) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 8707836057283482812428) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 90119) (lf 837759150552727568) (lf 972858889278521364) (lf 90119)) (node (lf 59927477723173) (lf 810727106085814288) (lf 134155183292496) (lf 59927477723173)) (node (lf 1062970472097464516) (lf 9150449850652492824628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712130803) (lf 108864469516326) (lf 16712130803) (lf 16712130803))) (node (node (lf 24740957921293) (lf 119857706909740) (lf 129749620490276) (lf 24740957921293)) (node (lf 134152566751380) (lf 1080949679992438812) (lf 134152566751380) (lf 134152566751380)) (node (lf 972895731106496662) (lf 900822185693216826) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8658034753) (lf 129755190755408) (lf 8658034753) (lf 8658034753))) (node (node (lf 46731190509587) (lf 963877535123947578) (lf 134151827750954) (lf 46731190509587)) (node (lf 106115557187765) (lf 8855401011470265925660) (lf 106115557187765) (lf 106115557187765)) (node (lf 876647) (lf 8855419050058031251528) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 97861903990792) (lf 3506479) (lf 3506479))) (node (node (lf 990895282651873428) (lf 131954482479188) (lf 8707755018878469062716) (lf 990895282651873428)) (node (lf 48933703852103) (lf 131948912214060) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 107764957872136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 76971182964748) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 1116999919636250640) (lf 1099008061383475220) (lf 1335443)) (node (lf 1071961176664260750) (lf 8855301925681393827856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 927840484922605620) (lf 44535523156041) (lf 44535523156041)) (node (lf 17249018101) (lf 134153237774378) (lf 17249018101) (lf 17249018101))) (node (node (lf 702640716170477700) (lf 927837191689322542) (lf 103358120001574) (lf 702640716170477700)) (node (lf 135252682399894) (lf 7600869292068403839004) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885015) (lf 7896107289032050409536) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 134155184103516) (lf 3350935) (lf 3350935))) (node (node (lf 5838659591) (lf 963877535526600768) (lf 7969903264829696196658) (lf 5838659591)) (node (lf 1564855) (lf 918833285130780716) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 9150548943038434689100) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 103359462211592) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 131952335093872) (lf 1099008064067829820) (lf 1564827)) (node (lf 50033081294923) (lf 819750798014988334) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 105012756152332) (lf 7584211023) (lf 7584211023)) (node (lf 3342685) (lf 76971183112204) (lf 3342685) (lf 3342685)))) (node (node (node (lf 107762072780933) (lf 927848736091652124) (lf 134152364376100) (lf 107762072780933)) (node (lf 63225878470707) (lf 9150503874056812068880) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 9150566944242804670516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020102025499227553884) (lf 115461539381304) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745222795) (lf 927840490224205876) (lf 115454224498726) (lf 11745222795)) (node (lf 103916399648923) (lf 8855274910680699322396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820241050) (lf 1080969471202066496) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3522833) (lf 81367618715656) (lf 3522833) (lf 3522833))) (node (node (lf 1769620) (lf 981894683016511560) (lf 909834881834975288) (lf 1769620)) (node (lf 1630403) (lf 918836583665713196) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1117005965608026190) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 945866977925742600) (lf 3227975) (lf 3227975))) (node (node (lf 10773348927599370608674) (lf 783705503087034384) (lf 8707836088069808390212) (lf 10773348927599370608674)) (node (lf 1679437) (lf 918829987132964910) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242064) (lf 860280997248581652) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3539313) (lf 8707754992490189996044) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 98960543219756) (lf 891820483057057828) (lf 1138699)) (node (lf 33538930286643) (lf 9150566924451595370512) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076869) (lf 918834385179476022) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105595) (lf 972885278027612228) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 963877534855512118) (lf 1062942977796014122) (lf 1204243)) (node (lf 33539064504365) (lf 900805695703154716) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853149) (lf 918844283468480584) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 16374857736) (lf 3195173) (lf 3195173))) (node (node (lf 51131384569869) (lf 112161125793868) (lf 129749620490296) (lf 51131384569869)) (node (lf 1630279) (lf 963880277192015916) (lf 1630279) (lf 1630279)) (node (lf 1974473) (lf 1080983765658763354) (lf 1974473) (lf 1974473)) (node (lf 3457359) (lf 666609716033650700) (lf 3457359) (lf 3457359))) (node (node (lf 102816082649227) (lf 783705505637187600) (lf 1099008064738918470) (lf 102816082649227)) (node (lf 59928820162573) (lf 7527091336166825705524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 105014769303588) (lf 16577880243) (lf 16577880243)) (node (lf 3506557) (lf 1099008060846604300) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1098981673104015380) (lf 1106053)) (node (lf 11068532865973856059404) (lf 819734302656217104) (lf 1099008065544224850) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 900818887158333492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781975) (lf 118760074313766) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 136352529055788) (lf 990910671452045348) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 6862972507520915324956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 918836586887086138) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 16375341136) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 1080971125435793466) (lf 846774590507515954) (lf 10182836931262867980292)) (node (lf 864795044787683484) (lf 1116978477817331740) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892581) (lf 1080973870054113352) (lf 1892581) (lf 1892581)) (node (lf 3309875) (lf 103358120001544) (lf 3309875) (lf 3309875))) (node (node (lf 270359) (lf 13087244372) (lf 8707773033276978577468) (lf 270359)) (node (lf 44535120437257) (lf 1117010363385823276) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 12818448392) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211609) (lf 6936741460621285212172) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409359877) (lf 783715955829489692) (lf 5369020452) (lf 1409359877)) (node (lf 12953444497) (lf 7600959357463881646096) (lf 12953444497) (lf 12953444497)) (node (lf 44535523123217) (lf 9150512901047276126260) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153058410315284696) (lf 909832140035276850) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 918820095354028164) (lf 981880387217866798) (lf 882808885621522470) (lf 918820095354028164)) (node (lf 66524816023605) (lf 8855247889082935050268) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 900825486912454720) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 76968364179464) (lf 3293449) (lf 3293449))) (node (node (lf 1237127) (lf 1080971125838446656) (lf 134152364621874) (lf 1237127)) (node (lf 11806492703664705601592) (lf 1080962874132037676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 981897974504915022) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 891820483057057800) (lf 3473729) (lf 3473729))) (node (node (lf 104463940632718) (lf 702640709660016656) (lf 1098987173883461700) (lf 104463940632718)) (node (lf 99740291233316286277107722) (lf 7600896323561772761134) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 891817738975625228) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 7231970430594467725324) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617434119) (lf 981874339434151964) (lf 5369167908) (lf 2617434119)) (node (lf 92487031319405306755432466) (lf 8855364976076177129488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 1116991671956865076) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020088513050138345532) (lf 16375341112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 13892968591) (lf 1080962877555081268) (lf 16375218214) (lf 13892968591)) (node (lf 102816351084699) (lf 7527136358968959959068) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294605) (lf 8855401031261475225664) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 134150350864392) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 109962102538312) (lf 1062957271447273528) (lf 6107389979)) (node (lf 46734412161093) (lf 102262903357484) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 117656066375764) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 118753162035208) (lf 3375433) (lf 3375433))) (node (node (lf 30239724199943) (lf 900799095143497744) (lf 1099008064604700740) (lf 30239724199943)) (node (lf 44535388921869) (lf 981880382318870574) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974511) (lf 882810540257738772) (lf 1974511) (lf 1974511)) (node (lf 3424633) (lf 8117477196528920117260) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 102265520603180) (lf 1062957271447273508) (lf 9597722763)) (node (lf 29140480991253) (lf 1116971880747565072) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672429731908) (lf 981884780365381686) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056439) (lf 134153573490756) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 1116992774085738550) (lf 7748479281151949111338) (lf 5570224147)) (node (lf 68723570860077) (lf 9150503880653881835548) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 8855365006862502707272) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 5369020424) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663780156267462668) (lf 963883583041880142) (lf 134154914824248) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 109959484866604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 12818571320) (lf 7315742795) (lf 7315742795)) (node (lf 3293521) (lf 801717702841630732) (lf 3293521) (lf 3293521))) (node (node (lf 837765199679471754) (lf 783705508321542160) (lf 1062960569982255178) (lf 837765199679471754)) (node (lf 59929625468941) (lf 7084387492795500675124) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905641320629) (lf 107764957872164) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408255) (lf 134150350995476) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 79170474893328) (lf 891794095449096212) (lf 1597573)) (node (lf 61026049810471) (lf 7379535378184181071888) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 9150485879449511854132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2039929) (lf 16375341094) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098436) (lf 819750800632234030) (lf 134156257165348) (lf 81000834017453136398098436)) (node (lf 30239992635415) (lf 8855220867485170778140) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 8043744288718243676218) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 134154512121919) (lf 3162371) (lf 3162371))) (node (node (lf 12147925139) (lf 900825489529700416) (lf 8707709977384637136946) (lf 12147925139)) (node (lf 103916332548252) (lf 900815587817930796) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876131) (lf 8043708269816829296716) (lf 1876131) (lf 1876131)) (node (lf 3277113) (lf 5369167880) (lf 3277113) (lf 3277113))) (node (node (lf 221199) (lf 117660831416406) (lf 134153035710524) (lf 221199)) (node (lf 12101460473106039095304) (lf 1117024657037197356) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 110016824868412175078228012) (lf 129755190755336) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440987) (lf 8707628891700623392780) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 882798990016725028) (lf 2483134469)) (node (lf 1974465) (lf 8855337954478412857360) (lf 1974465) (lf 1974465)) (node (lf 62127843418129) (lf 1080962874132299828) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255135803) (lf 990896933328093234) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1116999921649516590) (lf 1062952873400696870) (lf 3154255887)) (node (lf 33539064487979) (lf 7379517370382741323804) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 9150503900445091135552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 846753699786227720) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 107215269625920) (lf 1099008063396741170) (lf 12282159239)) (node (lf 17248559293) (lf 864791188308672556) (lf 17248559293) (lf 17248559293)) (node (lf 2007269) (lf 8043744299713359953998) (lf 2007269) (lf 2007269)) (node (lf 3178821) (lf 1062957271447273480) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 7084252365015470014480) (lf 8707773037675025088580) (lf 1335331)) (node (lf 113813212455051) (lf 837765196524503086) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 945860934504169484) (lf 16040911023) (lf 16040911023)) (node (lf 3342701) (lf 8707709956493916209164) (lf 3342701) (lf 3342701)))) (node (node (node (lf 108861718642823) (lf 1116982328255512604) (lf 882808885621522468) (lf 108861718642823)) (node (lf 102816485367955) (lf 981863889644453904) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 7379562420672666271798) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056879) (lf 134153237921852) (lf 1056879) (lf 1056879))) (node (node (lf 18143082815497) (lf 837769597188259894) (lf 801734195918815274) (lf 18143082815497)) (node (lf 9224227824150620029082) (lf 9150449837458353291292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1080969472007602240) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473693) (lf 3758391304) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 112161125466188) (lf 1062958370958917688) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 105558753935404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040039) (lf 1117024657037197396) (lf 2040039) (lf 2040039)) (node (lf 3195211) (lf 972892974139195400) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912192639614982) (lf 963849490866208784) (lf 945864778902536262) (lf 10847144912192639614982)) (node (lf 59929625469003) (lf 963865986091106350) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 945860935041040404) (lf 1990771) (lf 1990771)) (node (lf 3539321) (lf 990868890010124300) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11476787339) (lf 109962102112300) (lf 1062958370958917668) (lf 11476787339)) (node (lf 33538661720085) (lf 837755296490553372) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 8043744286519220420662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023615) (lf 134153706922054) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 882798990822244394) (lf 12013707411)) (node (lf 68723839311925) (lf 8043708243428550230044) (lf 68723839311925) (lf 68723839311925)) (node (lf 17181671640) (lf 981894675970031688) (lf 17181671640) (lf 17181671640)) (node (lf 3326247) (lf 846770192460890120) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 1080977173353726030) (lf 7305793462074738245692) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 1080976068271767596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 16376127583) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 891789696731217932) (lf 3277139) (lf 3277139))) (node (node (lf 8633913991695749628042) (lf 7379508356586416799760) (lf 8707854105766852788298) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 837768495059386420) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355885498548) (lf 115461539381284) (lf 136355885498548) (lf 136355885498548)) (node (lf 3539327) (lf 6936741465019331723284) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 891794094777892884) (lf 90117)) (node (lf 59927477723179) (lf 8043591143241168617488) (lf 1062968266563715152) (lf 59927477723179)) (node (lf 121509793800333) (lf 7896071253637961613364) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 105014769303590) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 10939433004) (lf 115454224498724) (lf 7453250302387237781643)) (node (lf 103366241173652) (lf 85767544471580) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804250415315) (lf 8855301948771138011194) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658067569) (lf 115455096930384) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 927848738104918074) (lf 8707755008982864412714) (lf 14161240211)) (node (lf 68723570810925) (lf 1116978477548601372) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 8855401035659521736776) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 134151827439624) (lf 3359023) (lf 3359023))) (node (node (lf 121508719730829) (lf 119857706909780) (lf 1098986073834946620) (lf 121508719730829)) (node (lf 44535120453701) (lf 1080977167783411756) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 105014769303560) (lf 16846250187) (lf 16846250187)) (node (lf 3490133) (lf 134149814124556) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 981891930814890000) (lf 1098993767732101140) (lf 1204363)) (node (lf 16040452267) (lf 7527136352371890192400) (lf 16040452267) (lf 16040452267)) (node (lf 130855776895118) (lf 8855355988668131672116) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130805) (lf 105014769614890) (lf 16712130805) (lf 16712130805))) (node (node (lf 112709673787525) (lf 900827139535339566) (lf 1062942977795899430) (lf 112709673787525)) (node (lf 104465887019158) (lf 7084360458003596869660) (lf 104465887019158) (lf 104465887019158)) (node (lf 1777879) (lf 7527172407557188288576) (lf 1777879) (lf 1777879)) (node (lf 3285391) (lf 134154914824255) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 927848738507571264) (lf 891810588123512882) (lf 99516339626117)) (node (lf 516143) (lf 837768490630152236) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1117004865827668044) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 16375021576) (lf 3473723) (lf 3473723))) (node (node (lf 86441664369572614215221262) (lf 119859854671962) (lf 1098997068951388220) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 9150395804158429397038) (lf 14564270277) (lf 14564270277)) (node (lf 130307833233612) (lf 105012756004876) (lf 130307833233612) (lf 130307833233612)) (node (lf 3195229) (lf 1098976175008923660) (lf 3195229) (lf 3195229)))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 134151827439652) (lf 10000375941)) (node (lf 32439284441139) (lf 7896125277042280857616) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 9150548929844295155764) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 111063492804664) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 900827139937992756) (lf 134153572483110) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 7379535384781250838556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 927847084676726848) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440913) (lf 1062926485121237000) (lf 3440913) (lf 3440913))) (node (node (lf 14496743572) (lf 109964249694280) (lf 990895278289027128) (lf 14496743572)) (node (lf 614467) (lf 1116992771199516716) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 981897976786665550) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 1062958370958917640) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 8855139796094808195088) (lf 1062957271447371844) (lf 1400995)) (node (lf 8634004080183119200394) (lf 8855337970971087274030) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242064) (lf 134149814607884) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3457393) (lf 8117450174931155845132) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989884648439812) (lf 95668450738220) (lf 990895278289027108) (lf 1188989884648439812)) (node (lf 8929061900174174208146) (lf 9150548910053085855760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 8855337975369133785142) (lf 51132995625029) (lf 51132995625029)) (node (lf 974959) (lf 945863686705791044) (lf 974959) (lf 974959))) (node (node (lf 10035389081661512728584) (lf 918841538581725238) (lf 882798990016839722) (lf 10035389081661512728584)) (node (lf 35738222026797) (lf 8043681221830785957916) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839352759550854397980) (lf 8043699260418551283784) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3473695) (lf 5369004040) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 1062960569982206008) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 918844280247222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876169) (lf 9150666042126304673878) (lf 1876169) (lf 1876169)) (node (lf 3490125) (lf 134156257165320) (lf 3490125) (lf 3490125))) (node (node (lf 58827831894059) (lf 6641611572038928285712) (lf 8707836089169320017990) (lf 58827831894059)) (node (lf 44535388872717) (lf 6863008549512073887796) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 134153237594132) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 1098997065730162700) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 1062930883168108564) (lf 155655)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 134156257165392) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 864790092823658548) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 111063492804646) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143965709) (lf 119859854393388) (lf 16375218212) (lf 42333143965709)) (node (lf 1098981675319574676) (lf 1116978477548273692) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108004270019068054) (lf 8855337977568157040698) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8657969217) (lf 129749620613200) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139004465157) (lf 981886984287633466) (lf 8707836073776157229098) (lf 29139004465157)) (node (lf 106115557187741) (lf 8855419025868775440412) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 9150566955237920948296) (lf 942183) (lf 942183)) (node (lf 3522863) (lf 972875381952888840) (lf 3522863) (lf 3522863))) (node (node (lf 990895282651873420) (lf 136347495596067) (lf 1098987173346590780) (lf 990895282651873420)) (node (lf 44535120453641) (lf 136347495596076) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 107758515421192) (lf 1941613) (lf 1941613)) (node (lf 3473751) (lf 972854491231862796) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 89619862355984) (lf 93461307244580) (lf 1597587)) (node (lf 1581231) (lf 9150449830861283524624) (lf 1581231) (lf 1581231)) (node (lf 62127843434573) (lf 7896134304032744914996) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956283609) (lf 860290894866645042) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7526974222789667537028) (lf 95668451049518) (lf 107756703383590) (lf 7526974222789667537028)) (node (lf 35737953558581) (lf 810733700471226396) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885001) (lf 8043681241621995257920) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 134155183317084) (lf 3178761) (lf 3178761))) (node (node (lf 5838921751) (lf 981890282822516800) (lf 1098989371698790450) (lf 5838921751)) (node (lf 1564847) (lf 927840484519739436) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 963882478765523020) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 990895278289027080) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 131954482577520) (lf 891820483728162884) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 7084387489496965791790) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 860290892316508172) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 972854491232010252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 89620667334684) (lf 103358120001572) (lf 1105927)) (node (lf 92484965266054652776169490) (lf 918813497142902800) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102157552558725185994768402) (lf 981883683135504436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020102025499227553852) (lf 120959097602104) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892706443) (lf 98966985932852) (lf 118753162035238) (lf 13892706443)) (node (lf 138001394393267) (lf 9150422815860589019164) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126020867820175514) (lf 1116998268757901376) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178773) (lf 882786895388639240) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080973872671359048) (lf 107757508788280) (lf 1269787)) (node (lf 1663171) (lf 102260219002924) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 981902372551442516) (lf 1958119) (lf 1958119)) (node (lf 3260743) (lf 972888576092618760) (lf 3260743) (lf 3260743))) (node (node (lf 10773348923200854310916) (lf 810727101253910544) (lf 1098997069488259140) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 9150503890549486485550) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723024) (lf 860285395295158292) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3252619) (lf 1098987170125365260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885787659) (lf 107214463729708) (lf 107757508788260) (lf 2885787659)) (node (lf 31339638579237) (lf 981863891926204432) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 7896125297933001785398) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105591) (lf 990899676537126980) (lf 2105591) (lf 2105591))) (node (node (lf 1543675923) (lf 981884785264377910) (lf 134151827554346) (lf 1543675923)) (node (lf 33539064504349) (lf 918820091528314908) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733389981) (lf 927851480038883400) (lf 121510733389981) (lf 121510733389981)) (node (lf 3227941) (lf 3758407688) (lf 3227941) (lf 3227941))) (node (node (lf 85835946946058649289785356) (lf 112163273277516) (lf 16375218232) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 981894675969933356) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040009) (lf 1117024657305698416) (lf 2040009) (lf 2040009)) (node (lf 3490127) (lf 1098959682334261260) (lf 3490127) (lf 3490127))) (node (node (lf 129205167055019) (lf 7895990169053459496976) (lf 945866977925791818) (lf 129205167055019)) (node (lf 59929625468997) (lf 819754093865517108) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 105015306240036) (lf 16846315731) (lf 16846315731)) (node (lf 3539325) (lf 81367618846740) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 918823943845543952) (lf 882786896194338836) (lf 1138821)) (node (lf 11068532865973856010252) (lf 9150404794865009737744) (lf 1098999269853724760) (lf 11068532865973856010252)) (node (lf 1695823) (lf 7896107282434980642868) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 120959097602086) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 10939760684) (lf 1062968266563715108) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 7379481341585722294300) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 981886979388637242) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105585) (lf 972892981051457618) (lf 2105585) (lf 2105585))) (node (node (lf 10182981059645083369476) (lf 1116994973108994106) (lf 972875381952938034) (lf 10182981059645083369476)) (node (lf 105565801365684) (lf 810743593928343596) (lf 105565801365684) (lf 105565801365684)) (node (lf 1925349) (lf 1117002667073142856) (lf 1925349) (lf 1925349)) (node (lf 3326259) (lf 107756703383560) (lf 3326259) (lf 3326259))) (node (node (lf 270351) (lf 981902379597906006) (lf 972880879511273532) (lf 270351)) (node (lf 48933166948361) (lf 117656066375724) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 6375997448) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277145) (lf 7231889365801174908940) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 810737553593761820) (lf 129749620146212) (lf 2483101701)) (node (lf 16174817455) (lf 900799095949033488) (lf 16174817455) (lf 16174817455)) (node (lf 62127843434513) (lf 927840487606960180) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 105015306485810) (lf 2056315) (lf 2056315))) (node (node (lf 918820095555379332) (lf 981891932828155950) (lf 103359462211622) (lf 918820095555379332)) (node (lf 1405158271937331252) (lf 9150395794262824747036) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 51133398278219) (lf 918839882737614912) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 765688905285599240) (lf 3326217) (lf 3326217))) (node (node (lf 1499287) (lf 1116998271643877440) (lf 1098993769745367090) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 1116991671687872556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 1080977167783460942) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 909834881834975240) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 6420169578360718196752) (lf 909834882237677636) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 837765193840148526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 909832137485139980) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 7453331359479384997900) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 981891931620196380) (lf 118753161838628) (lf 4765048839)) (node (lf 102816619602099) (lf 9150512881256066826256) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 7084387493895012302902) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 14020102025498287898684) (lf 882810542942093372) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7600842263877932630150) (lf 1116991674574110772) (lf 134154512121894) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 9150548936441364922432) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227927) (lf 2550431752) (lf 3227927) (lf 3227927))) (node (node (lf 10537361555) (lf 109964250021960) (lf 134153572483128) (lf 10537361555)) (node (lf 55531042086981) (lf 900825483422728236) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 1080983764853276756) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 120952453726216) (lf 3424585) (lf 3424585))) (node (node (lf 56628540203047) (lf 918813493921415184) (lf 909835981749305414) (lf 56628540203047)) (node (lf 51132458688581) (lf 1080959575597416494) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952557) (lf 909832138022010900) (lf 17248952557) (lf 17248952557)) (node (lf 3449251) (lf 8707773006888699510796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 102259078152236) (lf 134153572483108) (lf 10403029131)) (node (lf 33538930286629) (lf 783712100156801052) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200349672429731860) (lf 1080963973643927606) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056431) (lf 134153572704324) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 100066497888310) (lf 7969840210036866383914) (lf 5570453523)) (node (lf 68723570860061) (lf 918820094212669468) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 9150512912042392404040) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 118753161691144) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 981897979403911246) (lf 1062970465587003448) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 927853678659469356) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 107764958093380) (lf 7315742763) (lf 7315742763)) (node (lf 3342673) (lf 76969572335628) (lf 3342673) (lf 3342673))) (node (node (lf 1053944579064422562) (lf 6715425569931664982032) (lf 134153975234634) (lf 1053944579064422562)) (node (lf 100344827939109294114947084) (lf 7527109350565335220276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641205941) (lf 111063492804644) (lf 136905641205941) (lf 136905641205941)) (node (lf 3441023) (lf 81367618863124) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 107212048072720) (lf 1098987170662236180) (lf 1138823)) (node (lf 11142328850567594852390) (lf 7527109330774125920272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929432590) (lf 900818889842688052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1693423836756623448) (lf 860285396771553322) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 86321394720907) (lf 837765199141748782) (lf 801734195516096550) (lf 86321394720907)) (node (lf 65424633258023) (lf 9150368772665060474908) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937160) (lf 963872583160873018) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3187075) (lf 134154513014866) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 900827140743299136) (lf 1098981675117281330) (lf 99516339626131)) (node (lf 105565801316508) (lf 95663149137964) (lf 105565801316508) (lf 105565801316508)) (node (lf 1925351) (lf 8855365009061525962828) (lf 1925351) (lf 1925351)) (node (lf 3309881) (lf 115454224302088) (lf 3309881) (lf 3309881))) (node (node (lf 778267) (lf 1080983768276009050) (lf 8117513251714218213436) (lf 778267)) (node (lf 12101460473106039078920) (lf 131949717749804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1080994218402152652) (lf 16376127496) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3473755) (lf 1098971776962347020) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 891806189405683748) (lf 4630618117)) (node (lf 1974417) (lf 9150485859658302554128) (lf 1974417) (lf 1974417)) (node (lf 62127843385361) (lf 1116991671688134708) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315739) (lf 1062954527366152242) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 95668451377198) (lf 134153035546662) (lf 5301739535)) (node (lf 32439015923739) (lf 7527091322972686172188) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 918839885421969472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 882782497342062600) (lf 3293453) (lf 3293453))) (node (node (lf 14429642887) (lf 918844286085726280) (lf 882808885621522488) (lf 14429642887)) (node (lf 140750441922748) (lf 900819985864507436) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876165) (lf 8855401038958056620110) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 134153572483080) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 7379400270195359711248) (lf 1098989372906750020) (lf 303139)) (node (lf 120410282221707) (lf 7379562416274619760686) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 972882532268441612) (lf 16040714415) (lf 16040714415)) (node (lf 3285391) (lf 1098981672567144460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 1116999920441557020) (lf 891816085010481188) (lf 40133315338247)) (node (lf 133603213615283) (lf 1080943082922999824) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 864791189650931766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 909834889686761540) (lf 1056863) (lf 1056863))) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 6936777505910978658346) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 864776898684125212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 1116998269026631744) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490077) (lf 103358119837704) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 112163272949836) (lf 134153706717240) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 981890277923356716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892553) (lf 131949717749844) (lf 1892553) (lf 1892553)) (node (lf 3244363) (lf 134154512121864) (lf 3244363) (lf 3244363))) (node (node (lf 1400875) (lf 981863889644126224) (lf 972886377069412422) (lf 1400875)) (node (lf 51132458688525) (lf 9150566940944269787182) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 972882532805312532) (lf 7986896947) (lf 7986896947)) (node (lf 3187075) (lf 1062926485121794060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624270987) (lf 109964249595948) (lf 134153706717220) (lf 13624270987)) (node (lf 103915996995733) (lf 864776894657429532) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 1116992771468492854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958079) (lf 111057050402890) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 900827140340645946) (lf 7969876238833885413418) (lf 14161191059)) (node (lf 35738221912093) (lf 927827293467426844) (lf 35738221912093) (lf 35738221912093)) (node (lf 1802456) (lf 1080973869248577608) (lf 1802456) (lf 1802456)) (node (lf 3162411) (lf 882798990016725000) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186381) (lf 1117005970372755534) (lf 7453367414664683094076) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 1117004865827602476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 105012755791880) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 76971182948364) (lf 3293523) (lf 3293523))) (node (node (lf 33538124898341) (lf 7527082309176361648144) (lf 1098999268914200650) (lf 33538124898341)) (node (lf 130306960629963) (lf 7379562419573154644020) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117027414004498612) (lf 120959097602084) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 95668450910254) (lf 1098971777499217940) (lf 95668450910254) (lf 95668450910254)))))) (node (node (node (node (node (lf 155653) (lf 810737552788455440) (lf 909808493555810324) (lf 155653)) (node (lf 59926403964941) (lf 8855247882485865283600) (lf 134154914824272) (lf 59926403964941)) (node (lf 130305886822541) (lf 8043645206227906461748) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 105015977410598) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 5637693484) (lf 118753162035236) (lf 1155085)) (node (lf 134153036538034) (lf 963856087935975452) (lf 134153036538034) (lf 134153036538034)) (node (lf 119311441649815) (lf 864793391358541882) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067521) (lf 118753631862864) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161436819) (lf 102265520816186) (lf 972870983906623530) (lf 14161436819)) (node (lf 68723570810909) (lf 85770229153820) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 9150548940839411433544) (lf 942181) (lf 942181)) (node (lf 3408175) (lf 882803388063301640) (lf 3408175) (lf 3408175))) (node (node (lf 846763051944411276) (lf 119859854393428) (lf 891816085681651772) (lf 846763051944411276)) (node (lf 48933166964805) (lf 113258019799084) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 12818251784) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 846753699786440716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 1080953530431176720) (lf 1098997066267033620) (lf 1335435)) (node (lf 16040452239) (lf 7600923328666862616592) (lf 16040452239) (lf 16040452239)) (node (lf 130855776862350) (lf 9150503893848021368884) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905775554777) (lf 93464864358442) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 112710479126669) (lf 918829992434565166) (lf 97861903990822) (lf 112710479126669)) (node (lf 135252682399922) (lf 7379508363183486566428) (lf 135252682399922) (lf 135252682399922)) (node (lf 136903762043081) (lf 7600959383852160712768) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293443) (lf 134154914881624) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 105564055699520) (lf 7969885250431186681906) (lf 810733704834072708)) (node (lf 1581247) (lf 864790088797028396) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 112158508220492) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 882808885621522440) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 1117024659922944112) (lf 8707854098070271393852) (lf 1269911)) (node (lf 118760746303684) (lf 810743598760230958) (lf 118760746303684) (lf 118760746303684)) (node (lf 131957302001868) (lf 860280996711710732) (lf 131957302001868) (lf 131957302001868)) (node (lf 3244381) (lf 846753699786588172) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221601413) (lf 918823944650850332) (lf 97860293378084) (lf 13221601413)) (node (lf 32439150206995) (lf 8043699229632225706000) (lf 32439150206995) (lf 32439150206995)) (node (lf 50033618231379) (lf 963869284625989684) (lf 50033618231379) (lf 50033618231379)) (node (lf 1130536563082215610) (lf 12818448440) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 11745239183) (lf 918833290969448500) (lf 108857020432422) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 7527109337371195686940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820241098) (lf 963875879145603136) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3457297) (lf 134149813927944) (lf 3457297) (lf 3457297))) (node (node (lf 14496743572) (lf 963880284506996808) (lf 1062952873400696888) (lf 14496743572)) (node (lf 680003) (lf 864793387331960876) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9150666037728258162766) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 134153706717192) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 9150287701274697891856) (lf 134153572581444) (lf 1466531)) (node (lf 8634058123378647646346) (lf 9150485876150976970798) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 105013292859412) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3482023) (lf 8707745985290935238668) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226438) (lf 95662008287276) (lf 1062952873400696868) (lf 1188989885118226438)) (node (lf 8929061901273685835922) (lf 963849493416689680) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 9150485880549023481910) (lf 51132995624981) (lf 51132995624981)) (node (lf 974943) (lf 945863680263340100) (lf 974943) (lf 974943))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 93463857528874) (lf 9731956877)) (node (lf 35738222026781) (lf 8855337961075482624028) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788972978204) (lf 8855355999663247949896) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3490079) (lf 118753161674760) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 1117004868713644108) (lf 118753162035256) (lf 1286173)) (node (lf 1026930679425286276) (lf 927851479636181036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081609) (lf 1080981566635507798) (lf 16712081609) (lf 16712081609)) (node (lf 3359055) (lf 666609714423037964) (lf 3359055) (lf 3359055))) (node (node (lf 90068884478223274941366282) (lf 6862972500923845558288) (lf 1098997069622476870) (lf 90068884478223274941366282)) (node (lf 59929625501773) (lf 7084369478396991160372) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443662515) (lf 134150351478804) (lf 16443662515) (lf 16443662515)) (node (lf 3441021) (lf 8707854071681992327180) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 134150351159316) (lf 155659)) (node (lf 59927477723149) (lf 7379517363785671557136) (lf 1098997070427783250) (lf 59927477723149)) (node (lf 1062970472097464460) (lf 7527172400960118521908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880279) (lf 12818448422) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217707533) (lf 131952334995500) (lf 972892974139195428) (lf 42334217707533)) (node (lf 134153036538004) (lf 85770228826140) (lf 134153036538004) (lf 134153036538004)) (node (lf 1108004270018969750) (lf 9150485882748046737466) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249018097) (lf 16375218239) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190509573) (lf 981891933633462330) (lf 1098999266766716970) (lf 46731190509573)) (node (lf 103916399665309) (lf 9150666010240467468316) (lf 103916399665309) (lf 103916399665309)) (node (lf 942187) (lf 981894678251782216) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 1062947375842476040) (lf 3162419) (lf 3162419))) (node (node (lf 990895282651824268) (lf 136352529055828) (lf 7969903270327254335548) (lf 990895282651824268)) (node (lf 48933166964745) (lf 8322187308) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 108864469516296) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 1062926485121449996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 107212048400400) (lf 103358119854116) (lf 7158066364012550996100)) (node (lf 1433745) (lf 864770301614358544) (lf 1433745) (lf 1433745)) (node (lf 44535523155985) (lf 8043708256622689763380) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114393) (lf 882810542271004722) (lf 16712114393) (lf 16712114393))) (node (node (lf 918813498284261508) (lf 107214061338670) (lf 118753161838630) (lf 918813498284261508)) (node (lf 66524279136309) (lf 7896017197248293535772) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777865) (lf 8855337980866691924032) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 134156257165407) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 981891934036115520) (lf 972875381953134642) (lf 10256777044238822162438)) (node (lf 1581121) (lf 98961684070444) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 9150666036628746534988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 1062952873400696840) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 136350381604984) (lf 7969885260326791331908) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 7379535394676855488558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 882810539720867852) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 1062926485121597452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 107212853379100) (lf 107756703383588) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 927820693713305616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020455122562727954) (lf 9150666023434607001652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227422780) (lf 129755190755384) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745222791) (lf 963877534721294388) (lf 120952453726246) (lf 11745222791)) (node (lf 103916399583387) (lf 837755300919853084) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020317460381850) (lf 105561438453824) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277077) (lf 891794094777597960) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 1080973874818842696) (lf 972885277557686328) (lf 3959660571)) (node (lf 1728707) (lf 963872580610506796) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 1080981565829988436) (lf 2023655) (lf 2023655)) (node (lf 3293511) (lf 134153975185416) (lf 3293511) (lf 3293511))) (node (node (lf 10773348927598900822020) (lf 837748699420786704) (lf 8707854102468317904964) (lf 10773348927598900822020)) (node (lf 51132727140427) (lf 927837186387722286) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657395039200706640) (lf 105013293023252) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3375481) (lf 909804095912099852) (lf 3375481) (lf 3375481)))) (node (node (node (lf 5033271307) (lf 100066497314860) (lf 945863679390810148) (lf 5033271307)) (node (lf 31339638579221) (lf 9150666003643397701648) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 8855355989767643299894) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105583) (lf 1062957277017636932) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 981891933365026870) (lf 7231970447087142141994) (lf 3422724115)) (node (lf 68723570860085) (lf 7896125283639350624284) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832738461) (lf 7896134315027861192776) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 107756703236104) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280084) (lf 113255335444515) (lf 134154512121912) (lf 85837127663781805736280084)) (node (lf 98530627489893313900199942) (lf 1080973869248479276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 105012756471820) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3178833) (lf 76968364376076) (lf 3178833) (lf 3178833))) (node (node (lf 129204361715851) (lf 8855220860888101011472) (lf 972888576092667978) (lf 129204361715851)) (node (lf 51132458639373) (lf 8855256909476329340980) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 12818251812) (lf 16846315699) (lf 16846315699)) (node (lf 3359103) (lf 882786895388770324) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 927831143100301328) (lf 8707745989688981749780) (lf 1204357)) (node (lf 1433647) (lf 819734305340571664) (lf 1099008065946878040) (lf 1433647)) (node (lf 44535523139655) (lf 8043681235024925491252) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577650871) (lf 129755190755366) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017453136398098442) (lf 13087244332) (lf 134154914824228) (lf 81000834017453136398098442)) (node (lf 31339772698647) (lf 7527055294175667142684) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1080966172667183162) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952513) (lf 990907379560972370) (lf 17248952513) (lf 17248952513))) (node (node (lf 83418980840616371454885892) (lf 102265521143866) (lf 1062947375842525234) (lf 83418980840616371454885892)) (node (lf 864795044787683484) (lf 819750793317302316) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990885) (lf 927853679062138956) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 108856349229064) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 1080981571400237142) (lf 990895278289190972) (lf 778273)) (node (lf 48933703852041) (lf 1080983764853276716) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792233005) (lf 115461539381256) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 7305676342096147333132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 878300893853155356) (lf 93462246801444) (lf 4630585349)) (node (lf 16174669969) (lf 7896107262643771342864) (lf 16174669969) (lf 16174669969)) (node (lf 62127843418185) (lf 963869282075836468) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389615707) (lf 97862910869554) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 972880879511109670) (lf 1171471)) (node (lf 1405189058262908980) (lf 810733703155580956) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 51133398212635) (lf 7896125303430559924288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 801717702841434120) (lf 3178765) (lf 3178765))) (node (node (lf 1761431) (lf 1116999922857476160) (lf 1098997068280299570) (lf 1761431)) (node (lf 11806492703664705601568) (lf 98964368425004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 1117005965339295822) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 107757508788232) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 6641530507245635469328) (lf 7748542345840383574084) (lf 4362346525)) (node (lf 120410416455883) (lf 8043618181331607306286) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 105012756348940) (lf 16040943791) (lf 16040943791)) (node (lf 3178861) (lf 846753701128798220) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 1080953531236483100) (lf 129749620293668) (lf 13355835527)) (node (lf 100617462112403) (lf 927820696397660176) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 837769591886659638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056891) (lf 103360469008444) (lf 1056891) (lf 1056891))) (node (node (lf 1187857) (lf 1116999922052169780) (lf 134155183292454) (lf 1187857)) (node (lf 7010609527555859234970) (lf 864776895999770652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 8855419045659984740416) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375389) (lf 93461307228168) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 927853684363739212) (lf 108857020432440) (lf 10537361547)) (node (lf 46734412128261) (lf 918839882200645676) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712081639) (lf 1117012562409111636) (lf 16712081639) (lf 16712081639)) (node (lf 3457353) (lf 129749620490248) (lf 3457353) (lf 3457353))) (node (node (lf 10846928735012479320070) (lf 927820693310373904) (lf 7969903275824812474438) (lf 10846928735012479320070)) (node (lf 59928551710789) (lf 1116988373153251374) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974509) (lf 105013293219860) (lf 1974509) (lf 1974509)) (node (lf 3473785) (lf 1098989369148653580) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11476770955) (lf 105564055535660) (lf 108857020432420) (lf 11476770955)) (node (lf 33538930286613) (lf 810733698323677212) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544200349672429617172) (lf 1116992771199762486) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056383) (lf 108864469598278) (lf 2056383) (lf 2056383))) (node (node (lf 10134659219) (lf 107214598537270) (lf 8117414162626811232298) (lf 10134659219)) (node (lf 35738221977645) (lf 927827290783072284) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 927851482723237960) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 129749620146184) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 134155183292472) (lf 86322065875085)) (node (lf 113812943986823) (lf 112155823800364) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 115461539487826) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 846753699786424332) (lf 3162451) (lf 3162451))) (node (node (lf 1053937981793255562) (lf 6862999522521609830416) (lf 1098993771355979850) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 837768492375031860) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355885498596) (lf 12818448420) (lf 136355885498596) (lf 136355885498596)) (node (lf 3473791) (lf 134150351011860) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 963859940119330832) (lf 1098989369685524500) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9150422809263519252496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 7600977391653600460852) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756623416) (lf 105014769418282) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 112709673787531) (lf 864786796906020910) (lf 93462246801446) (lf 112709673787531)) (node (lf 65424633258007) (lf 783712105391308828) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248486510676) (lf 9150666026733141884986) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3195139) (lf 134154512228434) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 918839888039215168) (lf 882803388868755506) (lf 10537312389)) (node (lf 532543) (lf 1116988373152940076) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 963882476215369804) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 118753161838600) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 1080983770423492698) (lf 8707809062073997606972) (lf 188431)) (node (lf 119310502125765) (lf 136347764326444) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957302051044) (lf 16375341064) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490139) (lf 6936777489418304241676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 864780749122306076) (lf 93463857414180) (lf 2483200005)) (node (lf 16174817425) (lf 900799098633388048) (lf 16174817425) (lf 16174817425)) (node (lf 12396716465226540220488) (lf 98964368687156) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846315707) (lf 134153237839922) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 107214061666350) (lf 107757508788262) (lf 3154239499)) (node (lf 67623924949035) (lf 819740899725983772) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 927847081992372288) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 891789696731021320) (lf 3326221) (lf 3326221))) (node (node (lf 14429905047) (lf 918844288233209928) (lf 103359462211640) (lf 14429905047)) (node (lf 1597507) (lf 918834384642424876) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 9150548944137946316878) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 909835981346619400) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 7526974222785304559632) (lf 945863679390908484) (lf 319523)) (node (lf 120410416439435) (lf 864786791604420654) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 990896930777956364) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375473) (lf 7453367388276404027404) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188959098322862084) (lf 89620667662364) (lf 909830483788398628) (lf 1188959098322862084)) (node (lf 6863008549520194945170) (lf 1116971880478834704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076883) (lf 864791192335286326) (lf 51133264076883) (lf 51133264076883)) (node (lf 1007735) (lf 909834883244310596) (lf 1007735) (lf 1007735))) (node (node (lf 44532435656713) (lf 878307492667850806) (lf 8707664936990316838954) (lf 44532435656713)) (node (lf 9224227823600260169882) (lf 7527172387765978988572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 7600977402648716738632) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522845) (lf 107756703219720) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 963882483530252364) (lf 111056043720760) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 1080969471201902636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081637) (lf 136347764326484) (lf 16712081637) (lf 16712081637)) (node (lf 3260747) (lf 1062968266563715080) (lf 3260747) (lf 3260747))) (node (node (lf 32438747504683) (lf 1080943082922672144) (lf 1062958370958999622) (lf 32438747504683)) (node (lf 59928551710733) (lf 9150666020136072118318) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 990896931314827284) (lf 7718199347) (lf 7718199347)) (node (lf 3219847) (lf 134149814485004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 112161125400620) (lf 945866977925742628) (lf 11476885643)) (node (lf 134702859460787) (lf 900805692213264412) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215052822) (lf 7379562422871689527354) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058960071049406) (lf 1062960569982378058) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12013723795) (lf 918836589504331834) (lf 8707746001783609655338) (lf 12013723795)) (node (lf 68723839311917) (lf 963856087936303132) (lf 68723839311917) (lf 68723839311917)) (node (lf 17181671640) (lf 1117002666804412488) (lf 17181671640) (lf 17181671640)) (node (lf 3309867) (lf 93463857414152) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 113260637421646) (lf 882808886426894396) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 112158508154924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 105013292728328) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 945832893064970252) (lf 3342675) (lf 3342675))) (node (node (lf 24741897609229) (lf 7600869285471334072336) (lf 1099008065007353930) (lf 24741897609229)) (node (lf 121509793849485) (lf 7527136372163099492404) (lf 121509793849485) (lf 121509793849485)) (node (lf 134706416615604) (lf 129755190755364) (lf 134706416615604) (lf 134706416615604)) (node (lf 131952334995523) (lf 8707664924895688933396) (lf 131952334995523) (lf 131952334995523)))))) (node (node (node (node (node (lf 286725) (lf 819744752043212816) (lf 81369229623316) (lf 286725)) (node (lf 33538124849165) (lf 9150395787665754980368) (lf 1062970465587003472) (lf 33538124849165)) (node (lf 130306960629901) (lf 8855301945472603127860) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986667575) (lf 107764957872166) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 13086916652) (lf 120952453726244) (lf 15944059559941)) (node (lf 1098981675319574676) (lf 981870486713892892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 7527172404258653405242) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034801) (lf 120952655151184) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 107214866645050) (lf 1062942977796210730) (lf 1220629)) (node (lf 68723570745373) (lf 8043744272225569259548) (lf 68723570745373) (lf 68723570745373)) (node (lf 827459) (lf 963880279742267464) (lf 827459) (lf 827459)) (node (lf 3457327) (lf 909824986230177800) (lf 3457327) (lf 3457327))) (node (node (lf 990878240020267148) (lf 131952334995540) (lf 7969885255928744820796) (lf 990878240020267148)) (node (lf 40136939708425) (lf 119852807913516) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 105015977410568) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 891789696731234316) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 1116982327450206224) (lf 1098999265290321940) (lf 1597579)) (node (lf 131403384971407) (lf 864770298930003984) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071970524325265550) (lf 918833288352202804) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130777) (lf 945860936517435434) (lf 16712130777) (lf 16712130777))) (node (node (lf 112710479093893) (lf 918841538044854318) (lf 134152364376102) (lf 112710479093893)) (node (lf 1107989974220161174) (lf 7527082315773431414812) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384969) (lf 900825484228100160) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 1062970465587028060) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 107215269298240) (lf 1098987172675502130) (lf 1237015)) (node (lf 1564859) (lf 900818886352863276) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 8855401037858544992332) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 891816085010481160) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1098999267974676540) (lf 1269903)) (node (lf 1663051) (lf 819750795330633774) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 860285394758287372) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 882782497342423052) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221666949) (lf 927831143905607708) (lf 1062947375842476068) (lf 13221666949)) (node (lf 32439284424723) (lf 8855355968876922372112) (lf 32439284424723) (lf 32439284424723)) (node (lf 47834460741651) (lf 8855419039062914973748) (lf 47834460741651) (lf 47834460741651)) (node (lf 68726792364093) (lf 6375997496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892722831) (lf 918841538447507508) (lf 1062958370958917670) (lf 13892722831)) (node (lf 103916399648939) (lf 837755298235498524) (lf 103916399648939) (lf 103916399648939)) (node (lf 990912328639266970) (lf 981890277923520576) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490065) (lf 81366276538376) (lf 3490065) (lf 3490065))) (node (node (lf 1769622) (lf 981894680869027912) (lf 134153035546680) (lf 1769622)) (node (lf 1614019) (lf 900822184887795756) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1080977168588996686) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 111056043720712) (lf 3211591) (lf 3211591))) (node (node (lf 10773132750418740527108) (lf 702640715028725776) (lf 1098993770953326660) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 900815591307804718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171728) (lf 105013292875796) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3506545) (lf 1098986070613721100) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188989885118226436) (lf 98966985670700) (lf 134153035546660) (lf 1188989885118226436)) (node (lf 1482805) (lf 8855419019271705673744) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 900819989354315830) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138689183988937637950) (lf 972885284470063172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731948684) (lf 107214598209590) (lf 972870983906426922) (lf 9731948684)) (node (lf 68723839311931) (lf 9150485866255372320796) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853197) (lf 9150503904843137646664) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 129749620129800) (lf 3178789) (lf 3178789))) (node (node (lf 51129237020685) (lf 1117004870861127756) (lf 120952453726264) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 109956800512044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040049) (lf 9150666044325327929434) (lf 2040049) (lf 2040049)) (node (lf 3440975) (lf 7231790286609372577804) (lf 3440975) (lf 3440975))) (node (node (lf 90068884532266470469812234) (lf 7379481334988652527632) (lf 1098999268645765190) (lf 90068884532266470469812234)) (node (lf 51132727140365) (lf 7379517383576880857140) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577880275) (lf 12818104356) (lf 16577880275) (lf 16577880275)) (node (lf 3473789) (lf 1098999264753451020) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545336029200) (lf 8707709960891962720276) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 7527091316375616405520) (lf 1098999269451071570) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 7600959377255090946100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 115461539381286) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217805837) (lf 136350381572140) (lf 134154512121892) (lf 42334217805837)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 900822188377571386) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105593) (lf 16376127568) (lf 2105593) (lf 2105593))) (node (node (lf 46732801187861) (lf 1080966176089964602) (lf 1099008062859870250) (lf 46732801187861)) (node (lf 106115557138589) (lf 1080949680798302236) (lf 106115557138589) (lf 106115557138589)) (node (lf 106994141370981130044981282) (lf 9150666034429723279432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 134152364376072) (lf 3195187) (lf 3195187))) (node (node (lf 270363) (lf 10939760724) (lf 8117477222917199183932) (lf 270363)) (node (lf 48933703852101) (lf 1080981565829988396) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930605) (lf 111063492804616) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178841) (lf 765688906225369100) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 89620667007004) (lf 108856349081636) (lf 872488965)) (node (lf 1974447) (lf 7527172381168909221904) (lf 1974447) (lf 1974447)) (node (lf 62127843434569) (lf 8855364995867386429492) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018073) (lf 882803389875388466) (lf 17249018073) (lf 17249018073))) (node (node (lf 918820095555379338) (lf 963877534318641198) (lf 16375021606) (lf 918820095555379338)) (node (lf 66524816023607) (lf 8043591149838238384156) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040025) (lf 9150485886046581620800) (lf 2040025) (lf 2040025)) (node (lf 3227913) (lf 76968229961736) (lf 3227913) (lf 3227913))) (node (node (lf 1237139) (lf 1080969474624847936) (lf 1062947375842721842) (lf 1237139)) (node (lf 11806208975238779568160) (lf 963869282075574316) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 963883575726997582) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 134153035546632) (lf 3440961) (lf 3440961))) (node (node (lf 1564815) (lf 136352529088632) (lf 8707755023276515573828) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 7527109347266800336942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 882782499154460684) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 134149814288396) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 963877533110681628) (lf 108856349229092) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 7896134284241535614992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 1080962874937835572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672121417788) (lf 16376127544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706439) (lf 981883685752750132) (lf 129749620490278) (lf 13892706439)) (node (lf 138001394393259) (lf 7379562406379015110684) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 8043744292016778559552) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 81369229328392) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 1117002671837872200) (lf 990899676335603768) (lf 6107144219)) (node (lf 1613893) (lf 1116994970222805036) (lf 1613893) (lf 1613893)) (node (lf 1892551) (lf 1117010363385823316) (lf 1892551) (lf 1892551)) (node (lf 3342663) (lf 115454224498696) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414894044026257412) (lf 864770297587662864) (lf 1098999268511547460) (lf 88255274414894044026257412)) (node (lf 59928820162635) (lf 963865983540953134) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194349) (lf 860290892853379092) (lf 16175194349) (lf 16175194349)) (node (lf 3408249) (lf 7969903243938975268876) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5033517067) (lf 100060054863916) (lf 972885277557686308) (lf 5033517067)) (node (lf 33538661834789) (lf 1080943083728535568) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 7896134305132256542774) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105535) (lf 1062957271447494724) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 1080963977066709046) (lf 846770193803214890) (lf 5570207763)) (node (lf 33539064438813) (lf 8855355975473992138780) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510666272924) (lf 8043708267617806041160) (lf 121510666272924) (lf 121510666272924)) (node (lf 3309861) (lf 111055640772616) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 113262784577614) (lf 1062968266563715128) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 1117002666804314156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 105015306608690) (lf 1925227) (lf 1925227)) (node (lf 3211601) (lf 765688905285795852) (lf 3211601) (lf 3211601))) (node (node (lf 129205167022219) (lf 9150368766067990708240) (lf 990902974870585418) (lf 129205167022219)) (node (lf 59928551661581) (lf 819754096549871668) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 105015977410596) (lf 16309182643) (lf 16309182643)) (node (lf 3383707) (lf 972858889278357524) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 89619862028304) (lf 1098986071150592020) (lf 1335429)) (node (lf 25841409253391) (lf 7084387473004291375120) (lf 1099008066215313500) (lf 25841409253391)) (node (lf 61028197556295) (lf 8855337974269622157364) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 16376127526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136196747268) (lf 810743601377476654) (lf 134155183292452) (lf 81000834017453136196747268)) (node (lf 65424767508519) (lf 783712102706954268) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882121) (lf 102262903570490) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105537) (lf 1062964968028889170) (lf 2105537) (lf 2105537))) (node (node (lf 10537312403) (lf 107214866972730) (lf 134152364425266) (lf 10537312403)) (node (lf 105565801365660) (lf 837765192095219756) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876163) (lf 7896134317226884448332) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 111055640920072) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 1117010368419266646) (lf 1062952873400860732) (lf 221207)) (node (lf 99135164195684672269221896) (lf 119855089664044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016382146554406048989228) (lf 118753631862792) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 765688907835981836) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 846770192460890148) (lf 1409392645)) (node (lf 1581201) (lf 8043681215233716191248) (lf 1581201) (lf 1581201)) (node (lf 44535388905489) (lf 981883680853753908) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389615675) (lf 972882534818578482) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 1116988376039227438) (lf 990895278289027110) (lf 1140973575)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 8855355995265201438784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 76969572139016) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 105564056027200) (lf 1098999267303587890) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 837769590141796396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941733) (lf 113258019848270) (lf 1941733) (lf 1941733)) (node (lf 3547567) (lf 972885277557686280) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 6862891436130552741904) (lf 8117477227315245695044) (lf 4362346513)) (node (lf 129206509478091) (lf 8855274920576303972398) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 76972189941772) (lf 16040911055) (lf 16040911055)) (node (lf 3244397) (lf 8117414146134136815628) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 1080971123422527516) (lf 16375021604) (lf 13355901063)) (node (lf 133602945179827) (lf 963849490866536464) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 837769594571014198) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056887) (lf 990895278490615868) (lf 1056887) (lf 1056887))) (node (node (lf 44531361898509) (lf 98966986260532) (lf 134156257165350) (lf 44531361898509)) (node (lf 9224227824150620029098) (lf 8855301932278463594524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 9150666030031676768320) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391773) (lf 97859890610184) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 927853686511222860) (lf 972886377069330488) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 927847081589604396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974503) (lf 119855089664084) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 16375218184) (lf 3162443) (lf 3162443))) (node (node (lf 10847144907794593103878) (lf 79170474704912) (lf 1098989373040967750) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 95665833803822) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 81370236452884) (lf 2105585) (lf 2105585)) (node (lf 3506553) (lf 972854491232206860) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624254603) (lf 107215269134380) (lf 972886377069330468) (lf 13624254603)) (node (lf 31339638464533) (lf 819740897712635932) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 100063880314934) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023663) (lf 108858027147334) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 8707709972986590625834) (lf 10403094675)) (node (lf 35738221977629) (lf 7896134290838605381660) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248788697) (lf 963880277192114248) (lf 17248788697) (lf 17248788697)) (node (lf 3309863) (lf 93462246801416) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186389) (lf 1080977171206242382) (lf 134156257165368) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 963882476215304236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 129755190755423) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 882782497342259212) (lf 3227987) (lf 3227987))) (node (node (lf 1053944578863022218) (lf 7084360451406527102992) (lf 1098997069890912330) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 9150422829054728552500) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117027414004498612) (lf 6375997476) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3506559) (lf 765693304271880212) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 963877532305375248) (lf 1062930883168305172) (lf 1335431)) (node (lf 11142328850567594819598) (lf 837748703850086416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 918833285667848244) (lf 130855776895174) (lf 130855776895174)) (node (lf 13872528070710259286072) (lf 882810541734133802) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 112710479093899) (lf 878307492130979886) (lf 846770192460890150) (lf 112710479093899)) (node (lf 65424633159703) (lf 6715425576528734748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 1080966173472718906) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 990910678095855704) (lf 3219847) (lf 3219847))) (node (node (lf 12147990677) (lf 918841539252813888) (lf 8707746006181656166450) (lf 12147990677)) (node (lf 516155) (lf 95665833492524) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 981896874993287244) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 120952453529608) (lf 3391803) (lf 3391803))) (node (node (lf 778263) (lf 1117012567442522202) (lf 1098993770416455740) (lf 778263)) (node (lf 13490512069) (lf 7084360467899201519662) (lf 13490512069) (lf 13490512069)) (node (lf 1080994218402152652) (lf 860268902083624972) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3539291) (lf 801717704855011340) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 972870983906312228) (lf 4630683653)) (node (lf 131954281660560) (lf 7600977371862391160848) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396576851988690042896) (lf 8043744285419708792884) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16846250203) (lf 105015977410616) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 878301994975412276) (lf 972885277557686310) (lf 5301985295)) (node (lf 94902964506261946789871642) (lf 819740902410338332) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 7896134310629814681664) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375377) (lf 76971182751752) (lf 3375377) (lf 3375377))) (node (node (lf 14563860629) (lf 927851485340483656) (lf 945859281344233528) (lf 14563860629)) (node (lf 565315) (lf 100061195714604) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 963883578277150798) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 108857020432392) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 702640712344371216) (lf 972885277557784644) (lf 352291)) (node (lf 8634058124478226456770) (lf 900815588623450158) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 1062954524816015372) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 882782498147827724) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 107212853706780) (lf 103359462211620) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 79173159387152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369477) (lf 7527172402059630149686) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007727) (lf 107764957970500) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 900827140072210486) (lf 1098976177022189610) (lf 10035172900632860393480)) (node (lf 1548349) (lf 7600959364060951412764) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 918844280784126024) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359007) (lf 108856349065224) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 981896879892283468) (lf 972888576092618808) (lf 14698111115)) (node (lf 1026932878649893058) (lf 1116998268757737516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1974501) (lf 9150566962934502342742) (lf 1974501) (lf 1974501)) (node (lf 3293515) (lf 134154914824200) (lf 3293515) (lf 3293515))) (node (node (lf 32438613270539) (lf 1116971880478507024) (lf 134153706799174) (lf 32438613270539)) (node (lf 51132727140421) (lf 1080959576402952238) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 1062954525352886292) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 1098993767195230220) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624369291) (lf 112163272884268) (lf 972888576092618788) (lf 13624369291)) (node (lf 134702322573461) (lf 918820090991181852) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 7527136375461634375738) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105473) (lf 134153975357514) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 918841538850160698) (lf 1098986072626987050) (lf 14161207443)) (node (lf 68723839311901) (lf 981870486714220572) (lf 68723839311901) (lf 68723839311901)) (node (lf 2097372) (lf 109959484964936) (lf 2097372) (lf 2097372)) (node (lf 3375405) (lf 972870983906312200) (lf 3375405) (lf 3375405))) (node (node (lf 121506572181645) (lf 113262784905294) (lf 7969876248729490063420) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 113255335444524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 12818087944) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 972854491231846412) (lf 3391829) (lf 3391829))) (node (node (lf 59926403964965) (lf 810727103401459728) (lf 1062964968028782672) (lf 59926403964965)) (node (lf 130305886871693) (lf 7600923348458071916596) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355885383860) (lf 16376127524) (lf 136355885383860) (lf 136355885383860)) (node (lf 734172510832263184) (lf 1098976175545794580) (lf 734172510832263184) (lf 734172510832263184)))))))
set_option maxRecDepth 524288 in
private def p31660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafe18f82be85830c7c16042c3863e0b0a25cc4f1097111e6279847888f713cc23d447f89e611fa23ec4f308f9106e27a841a875b0d0c1d643b186860ec21d5c343075511361a2844ca643070c9904747868e1d1a1b3c34706cd4c161a69304a57f14ec95f52a986964aa2959c5ef25654a661a59298a4e314cc9385265838a4992946c31f25194a8e1a592a286e30d041b85289868e4a2292ec34724b94cb629d80f684530cac11441f1838607c20fac1c303e907ce0e181f2a4330d2c90c4363868e0d8a1afc34706bd0f1e1a583c687830d2c1e043bf86960efa152c32905490aa619482a888a70d3422942dd864e0b7216bc32705ad0b5619382d483ef070c0fb425d838a0972130c1c504c1116e1a6845a88ab0d3422a437d86920df2151c32905450a9e19482a684cb0714132425f838a097a131c1c504c507e60e181f886ff0d241bf437b86920dea1bbc34906ed0de61a4837887870d2c1e143c586960f1222cc34d08b10cee192833aa45316c491452f983864be2943c1c5250d4cae0239238a65314e42fb52bd849e4af408a46e18dc2068a993c17703614c962698c3a8f1b1eb43c647178fa61c5a991c64318914c86110807903e91d1e29f8746a63f12b40a340cd819a0324016435b867e0d6a98ec3290c1604cc1534457869a115a98dc1b505ca4c660a6816c8dbb1cdc36e531782a218e422284b8a62b0ca409982a28fa31f4c3e8531387aa0fbc7ea5311a02e472c23091c6a5bb409c8e78467241d434e19f803f02264b741ad44578bde115a861cff521a6119c861530fa022467c2339182a61b12b40a24457820a115a985c04324b50d9e022836685b30c9c16c5309834a0502983c4ad09f94c1607d8458a0db41b4231845d20dd41b6846846920d9093e0e0824ea6070d3407d8456a6030d3422b46b18f561ac297fc3490742153c1bd52fda36246ec20a91c48f6702e410f45db8a8e176c14d850f03b21aa43d942db864e0b6a97dc15703154be62c3808103ed4bde340864ca5eb16e42da852c86af0cfc1ab52f3837e01ac0f352f18d261402977ca2f15ba02245b145d3840a174a965cc4d18924b2c62851b787ce0f8c1e891b6a5db1a0c32652e9826a122a3afc3430aea1d7c97452eb80764b9a974c1bf00de079a973c53106b9174e1f785310ae60cfc0df806b0076079c2e9835c8e831eac3a052e5834a051a971d26302251b3e3d586cea5c3175c2e8867ca5bf14f42fb52dd8e861b4639486d0a5b719a496cc4ed09fd4b5e28d851d0c894b56087816ca5a70c9434b833aa5a31a5c27f52cf8f8a1f0c2e552cd8b560c8c05c821ca5971a0c31a858d09ae193c2e492c98fc21f8c3df52c78b56163c2e452c58d0a0cca961c33f07c214c41ac52c180d649da95fc53720e14af638686caa5771a5c280470d8fb61c3295cc0c701cd4ade839853323a14ad6905853123894ace082845a85430c8415052b1806a0d6402fc05f255f1ab439d52ad806a0d62955d1bf07de3f5a954c077078111462288d30a54f1cac381c7ef0e054a960d780e68daf1f8c36b524b826a051a059c5cb24961d92057c0af002602ca951c07707854a6e95091c3253646ca950d2a107ae0f547ed52a1a3e20fbc7e6529f8332038294ec14f09754a6e1ee83d51f7d494e0689252a53301dc1e24ebf9e6a3d541f78ebea52f4a5c8e183ed1fb54a5e1f583f11f7d4a567ec920707de4702949c537252315ec2cf528f808603d4016528d8c72054416045af864e19042d7867ca5170c9c321867ca513011c1b152878bde041413043718a92014c1b8528583964a0e03092818dd21ab63ee86aca4ff010c0be8124a4fb14e48b8527b809e018a93cc6fb0dd549de01783e901b6024a93ac69b0e7149ce1e59164a4e306ec01c820b039d49be2b88596a4db15cc1028596a4d702a4934c17503611ede39e86fb8f961eda2e9c5d30df51a9e3a086a724cf1bbc0e547578eae174e3ed873886cb009c009836486cf100c1b345cf8ba6173c33e52658bda190c13152638dda1b363dd86cca4c31d5c3ed86b4a4bf188c314867ca4bb01141b1525b80ea02a292cc6270c5e19f292ac34b24a9495e2b883d90b3149562c38081078503de1a383a306c903d607b80f50361494e2dd842286c30d1c1b05227838a09fc91352518266050237cd22f03611aa635486f8a49f1bdc3a6c7ab0e99493633385cb0fda492e3f787bca4931f6c3ab4745868e0d9a34dc69b0e8948e61a39238a48f1f6c37d524580460492921c69f0eb1001e00380030ae607923bcc13503611a8e35187788e8f10041b3469f8d3e1d1a920c75b0f961dda91fc34706c91d7e1d7875f0df948f634185ca8deb1f7437a523b8a7214ec83952398a820d9a91bc033005e3dea91ac0f902491d7e353875ea4671a1c30f46f38fb61bca362c0fb024916963e286c48b43169428985a0a46304e409b802ca45f04c4097802ca45b02e4071522b8b2a02341f95229876a108a0d0c1a1033218dc161864f0bff1c743f787de866b0c7419a40df8112037a2fcc5ff0a2a17e2913c0f90bca0982912c133028d45ee1f7917aa443069c0c541cb8376072a90fd21f2442419c135911aa43f487c13482732091488e337866902ae0b62910d147243f415c1379116a433011490c521d8086049290dc33f08da0d5a90cc3f906cd) (ReplayFast.packedGroup 6 0x4e9e17993a68f93052c0a787c8a78f178c98145a58b4a1b4a9e2c7bd0b914f0e34282fd266d4f06306867ca77f0ea49dec5ad08314eee31e82d9277317a433e53b78b5a08729dac03b012d4ece32082daa76302e42d587f8a75f0534172816ea6c70bfc9b153ad817203829d5c67704514ea60a693a78c6e0b0a9d1c69309fd4e7e2be81f28df30d448d943f387e608ec37c538b8d0a4df237cca0707e64e2c16f86930df230240db84ff099e13b42748c51184a31243428635166616549bec33526ef193c9b5c7bb0e594cde0db808d26794bae08e936a91a7077416146f984720fce9c588d511a6313499b8c2507e610e42158a071862031c95c92e702f6026c050866f0df14b2e3c4847c8f93132c62443f3989a4ddc604868b25d6281c99b8c2527160b7c628858d273e4df496585c902b21f1c3b184ff0cd2132c3e48c3b074e021426d83f2a743128c925537d989a4bac9be8a06a73f4bac5039337184a4e2c62682df09d24b2c9bec5ab045a2e8a975d337184a313416f8c510d0616349bb8c09036e4baa9bbcc4d2746314299bd38b189a13b499b84fb26fa281c05284ad25724dda9bed38b09da4cdc27f869718123144334867f189a0b7c21981b718624d043968c3b0f762ccc189858f26fa312431a84d30c9d4cde9c584ed18a24cdc50380a525a230243e4c22d174613ec62682df16661f843e387c90ed61cd49a08193095a4ae42518c1918624ccc621533798a231349c582df266e06dc9d08c08a66f31346288683271613b416f8b330b1e4e7c60483132682055c39687310f761f0c2e493370cbe3124992864ea73f31349c582df06164e7a9a6c15926994e9639892c18f864b029d1d38b05be4e861858b33273f2fdc9a2822b17454e760449392a73701141b0539983324cf29cbc1cd272b1bc43a153938172077407092cd0e061afa9c8c1ab02814e3e31c83a9097548c691882a8a71b02fc20d538b95663144599831b046e08ac11c8a07174631340d98089017216ac341858f0ff24e2621d92bb095a30629c3c64309994e161b58607025611f29c1c0b926794e0602180aaa67b0cd499e80e0a6ff1e5436a537d876a058426546e18dae1b829bdc64f26f31b743f55377983210bc6185375810a082c0fe840d25f2441a9b9c20b1f2d4dc60a8863905854dbe0b7929701c14db60a884baa6d7045c0165369874e0ed43ce8c48a6cf06ac0a1536582660aa294fd29f02dd4d8e3428334a6c3133c2738c490c6a19329afc54f083d4d760ac84caa6b716a420c5359834e039a9abc14f09b24d5631a84baa5d70cd439687310f761f0c2e4865f25d6193a9a9cc4326a3133c2748c49187618d4222864f096e4d3e39487e8a69b0ed4265534b841649c49a4d2790b314cde628868316660c4c2c786430b92132c2d49336a68f0ed492953458c6e1f842d581dd258f1ef4381871d258e08720d0c6370c9e06843ef8703043919661da85cd82c2190c26545c78b9a19642e35343836a4d063458334a67f193c32f85c8a67b1b1c399533b829e05ba99cc0c724514cde1da8c30a66b01dc05853338b520dac20d53318e6a1f2298bc4ad0a014bae26d8c3aa5cf060c27f52c783320b0a962c14f0c6a111425c52c18b52172a958c4df18754ab62d6821ea53b038c36485caa52f169436c52958d461cfa942c635097149ae964864ea45b06ac0a346df801e1b7a90dc1a30f5d1fe607085c90d931b243e447f786e612323cec6350f391fd608285ef04c51fce008801d02491fc6021926a8bb706f42ed47ef867e4ac23f1c03325091f8634192c68fbb4a5c94a40df8366037a3edc4f1262d1f4e1f792ea8ebf01bc3af47b386461eca3e5c31d25891f1619f92e68f5b0cfc95647ab840a4b023cec4f12539092e0e0824a838f06ec0e34337863a0cda10ec3230439079e0df81e683cb06fc0f243b386860eca39bc1b7245907660de81d883af06f40eb41d5837a075210fc323043d0ebe1a183ae84370c8c10d41cd837607320e4c1bb0391073e0dd81ce84a30704128424d83820932199c31d06650cc618e8330865f0c741974359867e0d621b6c03f24350d7619f835c86830d041b6436f86820dba224c3450891113e1a2844e88970d1422544bb89e212ea20cc4f5083112de27884b68e6b1cdc39a47278e6e1c9a385c7370e151b2639b86c883471eb40d147838f5a1e0a36dc7ad0db51d8e3d687628ed71eb43b547298f5a1e72363c7ad0d8d1bc639486f08d7b1ca435e46b38e521aca389c7290e25003e3d5800e8ee31eac3b846bb8f561aea3bdc7ab0ef51f0e3e287c28ed31f143b447558f8a1d52383c7c50e0d1e063e987808f131f4c3c447538fa61d4a3ddc7e30fc11e5e3f187968eff1f8c3bf471f8fc61c7a380c7e30e011b8e3f786e28d4b1fbc35247958fde1e523c2c7ef0f091d963f787648e3b1fbc38e47158fde1c523d3c7bb0f4d1e4e3dd87928e331eec38c47a58f961e923adc7cb0eb51ae63e586b88f231f743c8476f8fba1dba287c7db0a1d1a663ed86988eeb1f6c3ba46678fea199a3f6c7f90ccd1ec63f886668f5f1fdc33346e58fe6199a371c7ed0ccd143e3d7850e8dbf1ec428741a38dca068a369c6e303451a9636f81a2825b1b4c096400f8d4a003a350c6a1001d1a7634e800e8d331a64007532f808e1d12162c31f0589)) (q (ReplayFast.packedGroup 6 0x50862a7837ca83f06b40a3541da5c60732a0dce150416368aa0cd23f008e0502a0bc5e32609505617c87caa8270c7c31b86e2a8230b9c095860704860aac15087cb0e2a1caaa07c68b267b06dc99e540d8e6a1fb29dcc5ed2771502e31b864ea81300f40e354078c06125c30d54058b5610ec2e553bd817e4ef2a01c07b00e2102aa00c06327ff4a040e653fd82c2190c26453fb8d1e18c29fcc0c1018600b29fbc68f09f94fd60a693f38c6e0b029d4c30703ba4ea29f8c71f0f614fbe29a835a91ab0bcc46a53ed8b52171236cc7c30db14a3e03a81c3251d4fae2c78652a7d304f424753e78c06187a9f2c10301fe06c29efc157061a06129eec63509a64bb29edc32702ae06c29e7c4e909fd4f2e0ab82da94a7294c9e58d0f086633ca9e5c43108763512529ca6d14a610bc51d53c9814a030c07353c583ee08a29b4c1f50b664da29ddc5bb01a210929b8c2e303ba4dc29d7d25301a216ec97c8228a6f7099c628921ea6a70b0c19a93518e3e1cb29a6c0750afa07d2953d2a70439284e1558a12a64717942fd52d5829e135496a52db8c72281a965c1b30d06022c9e552b38dc64f1294fc1b30d8e1b6c94f45a58b4a0382958c04d03b14a2e0d582a6a4cb16140fb519b8c6a193a8cacb3302d9463e13192650bde13227dbc2432519314607c825c989b04f42464c49826a12320d0c1dd0341131e1a6834b098d281e0ee92cd140e0b0a1ddc1dd2599057e1dd815f099530261da8c089887043c8134c3b8d0606cc2c78c3181121fe2612d2cb0ecd3066095860724353026334866d0996069c2114bf7a6f205ba599c6db0e49281e38f870491ab053431b937b02dd1f2602180a88d7b069c26546598d7a1d0a1f9c00f0df908c659993a304622ccc27f8c510d2e1f22118cc4d166619641f988d5140e08c46188c3b257202946128c510b42163426d91a484632ccc118842f18322e8e25684fa91ab2ccc32c823107e6235421c843b0866309460c8c3125b613fc27d8c510cfe1a5c24f8c09188630ec0db83350e661ca49a68c490c6a1114269919b09721f6c959814b05b22fda599d18f140e46545998ba318a12cce628918f140e19647db8c25232a08f46048685166616549458c31018e16c421183a70d264d4428084a318854a2e1188429183213a49788c49093e0ea49a95195a31e281c628919516660bf49e451959f6e30946268c510b1a17e41f985a12351463e11893cf1f6f13b432c4ba3847a1f22559c32727751f2660482fd166519661f98ab3232a30247db84ff0d26313462882ff0cb23094270858d0b42469232ccab3232a30247db87c909fe314417f8693189a19fc0da92b1045a2ccc5d1858f26fa2acc8ca8c09036a3edc27f8c5126c61cac381866907e618dc31a8bf7189219640b08c3105b602fc0ed93b69f6f133c3e48ab3232a30240da8c5105fe1a149b187330db63edc612918f189a4c8c04293d5275e052c0a78bf718924e2494553698b0e108a945c327046230642148c310d26031c2d88501036210949458057090a4d862a9837ca6472acc8ca8c0905fe0fcc5998595011e17547dc518f9f6e30945599195181206d462893630e5a1c0434282ff099e1f2411883f308561634618937d0c6618dc31a8bf71892058416d81db257202141088b329f6f2acc8ca8c09036a314417f93da8f93281c8ca8c0915660fcc62882ff26c21f24612808b09c202bc7db47c9940e4d843e493a318991f269b08ab3232a30240da93630e661b6c3948231086630c48c7808525620bfc0da936902de4ebc0a787c926462fda8c7cab3256208c42198c3107924d845599195181206d49b1872b0e061ccc394868505fe0fcc9b48fb724a6463c20680891746162c966937d0c6e1d7a9b0cab3232a30240da93630e5a1eec34282ff04624d849e7cc25087210dc6268c1927131a4c98b5195846e281c9ee938904611d8e25692ba84631d8c1189195014a30949ef8c0916660fcc62882fd279d46563b19195047631328cacc5127be302459982fd04620fcc2df858f232e46542d053e3826605129f0c15909d2062a9efc2370ec508c65598c5104623094628876307e62ccc18393cf8b2a465c9a3c23b0b4108c61188ab307e62ccc18393ce84632acc11883f3036a4b4c6044231899e2acc3b184e7189218d4599830727b63024118823d17464d1c62653dba6c61a1439687bb26c14d1e2c7868324d749ac3f047639666281c1f98c5127b630240db868505fa4f7c0429383267a2e8c05d8c3124a61d8c27f8693189a163c8cb922b87fe16823b1cc5127b6302450381b716660bf434293df010a4cf405d8c3127062e8c92983a7066a1ccc3b19347099e13b49158c24a7bf2ccc62893db18120bf4503934707e63ed4046919518494f6e628934716661a5c27f84ed184a17e42ca920b047216829a3cc511666281c559808907e64d1c1838c091f6a02bc9ed93dd847231329edc3f31666281c04483071f6a4d1c604858f232e1a5c9ecc40709fd4f5e27693a2a64b111425b519587e613b40c592fb02b22fdc62482e7264a46529eac33502de4f4e36d8732a7a302ec0705347940e06cc9b187330db61b1c17f93ad01c24a7c5d180bb09c213646188c25268e31229e7d2b123294f369ca835aa79716349d853a7829a4e9a9e4c2371811054e0a981550059) (ReplayFast.packedGroup 6 0x1b3439f835d0b4637d42bd83cb1be51cf66e28def287e37a46fe8573040635f401f8327064a0d743a1873d0da21bec08a859905fe32061798c809c8b0f2405846cb8d321b2a6fdd4651bf53656193832904be17946ff4d7d87c237d2367c6f303ad141e287944f064e0ca46f88dff0bca099412f827f01d237e46e28467007e14c42828507080a06f419383290bca097c1338da11bfa383c6f481130d961dd422684b10e8e37cc0378699009a35fa287d44f0482143c29785350a6636b47318e111ce239b4133827d04fe17947078e531ba2387c01e947103f6502437786cf022611846ea8e668a1f513c2878e5f008235f46ca8db91b3e03bc2338e449b2b39246ca4e459c8a5072724ce491d363a4c1e483270652099c12e9493802a008c0564e93a89e3a4ca38804128393a6e020944f1d260d743a186f11d35523e2b985969d37010472281cc9d2711b42338e930c5a3a6a724d44f1c92119c74d85391c9f17942fa4e49808251c472281cd0dde1b3c3a0811506ba05941e480ae9c8b0c9c194826704ee097c2f28e4e9b370d743db85969b2b37346ca8de31b9e09cc19383290bca09946e7948b1bbe0824011801506560c94a1f823f015a37242df83c90ae607226cac3270652378c2f2827d04bd35f672f850f1b2a378ca278dd90bca35f429c845f1baa376a6cac4051c8a035472f8041289e09dc0e686ef0d62523c7248d9b08ce36526cdc4050082035413b81cd0dde1ac4a4787410d9e366c1ae547181d251c26cdc3c904ee0104a278327065236546cd80ef0bca04541328165002a524601180b09c93101402080d504ee073437786b1291e35ea722ce5f0a1e0354a278dcd080a39246c28467009a017c1c88e449bab18b42fa4d7d81aa10146be8dd5291b01341c8805e9cbf143c1208dad1ba2523472f80d50482523401e8405039a1bbc3588d89291f013402e548d84ce384272fd48b1cda00f4202832b064a50fc11f8e1f1b1216fc0ff8573009a073472f81c90dde3854358843700b9522e19583250baa08fa747c47d06d21092287c329244e3a3c73841d383a6078c2874e8f86520c9c62882670082073437786b1244e522c6cd83911d1d522e1949227080a366ca44c04d00c51d1e1ff87469c1f0c9c195857d1c1d521e10581caa90b12cc1d85483a4f2165a704c5971c121ee2a40cdad03fa387aa3fc033039551f6a3e8035005e36b2a3ecd89007635ea6d9cda51c0e36ca921d243075d51ee35d9438a8f3178c9805477839a4e541ac4e75870e0e4473a54738c5a15b2a38c0ef064e0ca4a2782650bca3a6aa35c06b00da387c7038e5a80bf00d402f835a9c0b00d47025437851a50dc142544581e61a62a1ec53d0bea148c2cd543b8a22146c2cf5437864e0ca4a14c0f904c9506e01a927aa79b17d429185a2a4af14f42fa4e17897a114a70ac03d2801384e9e681cc9c230c9c1948e71287638b2707c07503f138366e381ca9c1701ac0494e098de2072a703c3270656161c04081f89c0b1d0c35980629c0715d41d74de78d321b9c0e64dc7a502018a6d1d2810395360627a80bf0345003e00786ee8e8f15ec94c4405a8d6371c7028e07080a011c3a28e050a76381a202cde7288a0f247028e070e8e385420283f71b46382c6c08da31c06379ca148267038d3606701806d1c1a1bbc35d809301b63602701cde7283607f470147478792381470387471c26379ca1482671c1e368c1fc8e0b1c123844a0d81ff1c05384629981cf24f2495a704c7471c2651ac6e38e092851383ea1b8de70a661d1c709946b1b8e50a4133820b24e21bac37d85991c13191ca3b4e058e8e384c70283df1c1938166f380410a6a1d1c709946b1b8e50a4133947108d2118c7088e0f1c2e0a042f18e05284a50f470481cf0dde1d041ac83871b0151c66f380410a6a50a41339467a72e0d723a3cde72852099ca338e0d28e6381c29a8041039e1bbc3a0874728e151de70282811c2d1d1ea398e070e8e3834a358dc707c60f2c6d18e0b008605fc99a54738e8e51aca378dc68393165c3dc86f103911d1e706946728d6371c6f3942904ce0f24a398e07008e1d1c1fa84031c2a382c6d18533286e00e4938806d28eb1b9c37786eb24921aec37d83af012610cc2cb547387923834a338de72852099c29a8041039e1bbc3a0947186b20e446c053d3a7a605b2a37c53b265d025e37786bb012d51b625e9298a8d7041ca20546980de15d41d84c9785ca0bfc64b54679bce0c9c192943d2836381470181fd1b4651960c18316a8c717542d0546183060c9c1928316a8bf15041b3545d85e62d12a2dc4050e8951660838140a837379ca1f939f2835515e1d1835ea8ab178c2fa54538746514629d835ea89f0c9c194944d820a17bc132544b8a760e8c92e54498a76511e0228744a88b00cc6c0532d808e4cb2a1bc573286e380aa1ac1c7286a024aa21c40506c550f66f3820903f650f2a20c1ad028150fe193832b285d50f670a8e03273f0c9c195939e862305f4188543b8bca097aa1cc06b012d50de193832b0ade15c40fc80811c1550d635c86eaa86705fc90e54318bc617f2550caa315420b9c55a542f80ea07c2a0cc1ad28320e8c0a3542d807a5072931d2630399506629d81ad283150ae1958325047d50a6a0f8e17284f18b42fc542589024c0aa11c4810742))) (q (q (ReplayFast.packedGroup 6 0x39660c0831a9c9b1004725c53f265d39261eb835c9c870d749ca850c9c7f02042c383c69c7717941314e39803602a26ffc0411bfd38de05f93b69c670f6c0b38aec9c63126c3c8873a9c5702fc2d692a69c531a2c2d481b7086637ec19b4e278c724fc47db4e1d809a1fba70dc68b066137ee967873081f703ec22a4df989c210e404581b30d060bfc9cc93d49be71a1431a937c9b3714c46cd41d780a6075a6efc06d07b652126eec1fd1e01376e036857128e937662a7837a9b7f148c0fb4dbd8d76499a3bdc2c725f11c463bd87109b770b1c0fb4db989564bc26d9c5d50afa167a6d8c6110a5936ae2c383c49b530fa406d80989b4f01b41ee80929b4b05642664d7b858e098a5fac06d0ae22fd2629c573040a4bca5fac3dd075d19d609a84888a8718549f4450d8082073a285c03900663aea265c27f2645093602194910249079e6d381e704d636a20f3c1e71b5609346de82810a6a010420284cb1b66142c6dc85e30a1a11a46dd94251b5236c4148854900a607340ec86f50dd11436193832917d62fd41238d7a8a17118c0798d7a899736f433a81a9074e132ca0b8db908c6314a126c281064e0c940c0831483cf37cc0208535039e1b9c923870d03ce36940e18db324921bcc2028da905220934127850d0a1617642ee81d91b7200241a6930509620ec41e483d51b7e14f42be92570a5a15542cd424d83861014006800b01e607646dc85090a860d342f19305096214e41d8852d07aa15f46df41e7880a0ae46fd81e68497178c25e930483cf0934125850d001a079a6eac5350082073262ac6890a1f0ccc6f6861e83a7044c0c48327064a143c0e98e2d1b5a374401e827101da31547338dd31ce2375437381cd0a6639b431685d529160c5c052943c9bab1014379870d049e142c0ec804d1b11374e0c48dcd9c5a10146cfc2911c81315624881ad0289074e287811303121014020853503a6369c6cf827101da31546d44dcba6c61a943954d7b880a0c9c194832b17d62fd46e68ba098ab0a440e686e70de61c34127850b03b201346bd41d383a63154237846308d2378c6ec8dcb1bb531560e98c5508ce11b4a308ea91d2a3a7c6e5c5391b93178c6ea4c55a8c23772366c1b527a9074ea1f81d31b9250fc7148e1a83a7074c71e81d318aa1b3429a80411c4d31563668dcb1ba631540ff8ddf07fe379e2ea929298ab3154202832706562d2c58d82471b9b07846f34dcb8a6a010419383251b960d741e994651bb9372e29a8041272d1b361388de283a7074c3668dcb080a31541488dcc8d9b14d40208405064e0c946fc827101da3154148831702ca060c08a8e4b0d9a0f4c39f835c9bcf14d4020833f037a07446f34c55864e0ca41958c55174e077459f4df98a6a0104193832506260c5c13381831c720f4ca3341d383a638c46e9827101da14d40208327064a38720e9c1d31bf2377c71d8e298a6a01041388e27839a03b49714e1d862e05946fed2630229074e29a804103fe074c6e58dcf0dce1bbc3ba874106ba0f241f58ddd030613bc25884bd1bb21136079844c9b9f14d402081ca83a707fc29a8041067e373c6fe8e1d04e2073c0e986e69c3b14d40208e3907d637fe353835c9bfb0c9c19281830629373e0ff85350082099c0e786e70dde1dd43a0835d07920f841f58dcf080a0ca471c8e4b05222cfa6e7c18309de12c425e8e8101de38cc226c5dd0899143e08981890a1e394c6e78e2b05063964020853504e207343768719080a17e430c82b51c7d36566c087ae849314f42fe41d3880a06f4193832906562fac5fa8ba10492074a287c113031206a46ca8da7030a09bc14184050a1e37ee1488da89be707ec1048da5273e36fa6cac113031236541418df303f637ea6f9c1891c5a09bc193943f1be6387a15ac291056937eea1f8e1e9b2b0a0c6ca4df98a7a0ffc2bd85a29b2b0c9c6ca8df91b9609bc5fa82b91bf537e6193832504f22fd460082e3165936566ca8dcb1c7a11b4a138e369b2b10141938329064a09bc6fc8dfb08ce37f41488d949bfb37fc29a8041064e0c946fe8e4d041215c41ea81cf0dd61bec2cc8b231c1f0b9c5924dff9c1e38a4713853d286137f670e8e071c8537eea1f8dc89bf309bc19381fb1be70ae45914ded8e6a1f62089c1891be2044c6f64def87fa51b26f5c6891bd3187c3ec8735066d3716344833698af0bfc5a84c53896630da3e2c3eb0f89044e6d0811318a60c9c1928c571b8a11bc6fd4c57864e0c940be831698a737ac2028291064e0ca41928def287e37a415c8c5318ae0bf459b4d9597c62f941718b209afb144c39ec5230be9143e1938329064a2f8c5f282e5153d09a629c85f4822737ac20282911b42044c28285311bfa37fc287826d04d23712287ce0f1bd20c9c192850f057237bc1898317050205946e280ed007e4af2287c32706523152089cdeb1b42044c6e2850f04d30c9c192826704d20c446f7450f9b8a10141488dff064e0ca41928beb18b63154140811f1bde0b9455e41139bd6101414880ed007e09b4287811321a61b3439f835d1bea0ca421b8a108a1f1cf46fa45078a16093a0c4c3270652513c28785071be236846fc8d9504ce37fc13f85e504fa3714132947108ce005401181891bea02a439ec40501aa52346bf41898e7a14f46e2803f035205940c48115080e) (ReplayFast.packedGroup 6 0x485aac8c0c70841563e0618058a37f00cc94181c68007059c0014f379e6e3d448df838723b5563629d953aab1715441bb558999b22b5c1798c82ab0f25ec4a7842912cd561648d89230852247aac1c2e105ee0be45664c6585623192669c6890d16343a654cca919a6125c24a8ca6ab0314c43f7557f8afe0f0aabec07300e206c2abdc045015155e6008801301a555de02a837aaa17180c1b5950b08f955d62c081f4aae701f40d84cd3995e124c6654ca999a632a424c8cc4aaaf48bcaab802caae305d4058556f8022006c058556d8386071449594e711ed541e2ca9506aad717fca05556980360dea9bcc63509b2053c9bc5567869a4ff44d155658b0207caab1c42b075247c2a8dc08f2a3555862c78591184d557e2178435183955762fc9214a9930c3412d94c8aab712bc97855598ed61ccaa48d49129f20e2ca465557823205023e5c1b505fe1f2c6f6861eaaab052c16e55538d025512aa8c4290df1553e27a938f0c7254fa9bcc16d26f24bdaaa6c5f7243d552ea09872aaa43137ca90554989561402aa3c1c505495516a09863705e6550e3ef864caa8313cc96286352a7f1e5c3d8553d89be46569fa82f3029a4652a9dc54b0ad916ce2db85b2aa73096c16c553795120bfc5cd461f8d02187aa61d19129864602a9ac019004e02c2a99c30514f54fee2f893faaa63058418b552f911e2244296552d855e025212bc2570549309621880bb184954ae0ac8186aa530b9c31b864caa4f034c0d8552580f207d2612c12b1849548e31a814f2a4319349bc816c984b0dac3038c24aa0f1a04a83551f8e3a4ea2a8ec2c703e5389e2788e26aa370c04340859509c205c49bc8652aa331b1c3925517811629f2a8ac1812921544e24f92f0aa2304ac23d4e278642389aa48d491211553e6a7c8ee8aa1f0c241328288984b309420d517f85f645faa86c1a5054d1a7603086ad0d395236a46907aaa17067420d53ffa7fe01721aec04106b947768ee8f54aa13318c65682af1a1d541e26d8652827b04f415455058fa2186a367c6cf0dcd53f65028431185d1ee602094fc800f1ed43dc92470de2001c0e551dda3860e1c8ee41d78a92075aa81c11f0f91455621d842f13a944068a58f19070e455277ed0f922020e1c77e42c982020b22a80c1b505fe1f2aa7fc7970e5953f635394b89b7b00e46de8e0a800700e46de8002a9f7053c5fb919aa3c7478c7ae8f43070a3ce28f1d1e3235e0e348e451e3870e0e4c8f154f99da209c478754f7858e0a220b9c10f02e305c40c78172a9eb0b1c18b4a0b94160ab44fb4c739ab233241578c72a9e7413476c839120a135ee13e8d7aa9e334842c78d24a9df163c65d54ed8b1e164467454eba9d653b41ca838f1db953b683583931dc553ae7729085072241baa74cee707224222a73c16105b953969578066a47714e491d83911dd1536677194d920d5121602b848506f90b261648262a9c71aac0304e39802238e2a69d4d316860aac5af504fa09a413c76c474d87aa1eb237bc6f70e9a0dc2a70c3dd0831537e039817b0161537613e82a69893128c62454db9dd20e1c83d54d9870e41d202fc04f00bd1e1623e87850ea1413e1c3904ea9af00c476e54d5859a07daa69c2ad05622ce2a68cb350b1a2ca2a67c36b08f9533607c8260a997060c0574099804602a204ac6050c41000e04c8003012953260ab82d8a5470ff495154c78fa21f02a62d4c505f20b845a854c5968a0bb45b04fb39f660f547d854c387ae3ee2365c17f049904563658114a98347448fe83d71fd152fe07e82609b4700cc6d153a588764e920e4c5330391376e1e78dda83cf06240f34da9805e36a270ac2771c294fae34193eaa59710e4965534585e24d129c1c1b72705310e26f8c42a937152ca4d54878072521aa21c03d288552f629e859c9c9300ec7244d81864636029dfc0bf277d4e3e0a8938ea66710bc99952c589aa4b12a5cc535297152be10294aea9770bec9a1450b8082142a9fac2f327e94d8e0da93628fa70cfc3e954b980820d62a5bd4b729722454172885ca9730b9c17f883aa96f23dc49b82f3107952d60e281c329670c4c18d94b182ae0b72721c53508de390aa57c06b0ae60792a56c4bd078952ae07a8124989b185462654a98a96153433e42b584d60ad2a53c6050541529627493a2a947056426454a184ee3ba2a4fc51f0a2e15b28d6c05706f13cde79b8391071646b279bcf4107063cdaa4ec1a5030d526e2bb85370a5952662758458a92f01540d85495818606c2a48d02104e244c2a46d12704e2406a6d1cda300b9079e0f38daca9174ee41315485818e06c22d9c5b30a5930262738c0909fd51d62c786830b9151c605d84330b52106aa36c69709f9519e03f84c30789390e0208e42a8cb01d40fb4dfd807a37f2a2dc17d2615513e29e8e9ea88709dc0e6541d858e0c62a04c03124f550060be87c8a7d30e0491f53d5807a03bca0e53b78de61aaa709c0411c254e6603a81f4a72f1acc3a7537d80660134a0053238a7e0114a2152e3808a48fa967c04d1c0b38143d652bd84c20b72953c23b0b39499e02687e2a4c7105474050d38bca09fc12446598cb20d62754c0f904c53a7e2be859c9d3700e40e54e958072073a286c5350a193a4e30d87d10dc93a06029854906dd399e022853f28b5397e350875b17e9)) (q (ReplayFast.packedGroup 6 0x46e2b2ec04d2cbe035406d8dc32cba598c1e483df2cc202bab31c5351c0959860bf8eaaacbf14d4b2e804d2be21fbc13383c907c60f7c6e186cb1d5559761c883951ce64cb4752565b8bba093a1d8c5710761596601780609b570fdc949460b8652182c33e455d810236aa2aac55d0aaa14b2b2bc017004a02b2a8bc08d2a2d49961679264acab110c25c54578802515a2f3c5eb0bce19f22ffc5ff0585594e3408637274e17fc32656518bc2177c33e564f836e1a249f3d3e7066d59360d98307011205bab25c63509a61922b24c1b705fa0cd2618c1b318614ab605f92acac8f14dc2b6564588761a2c39b86c9280915f62be9464a53b1a449a952618b5210cc2e447f7836e02ec34585a908664a721b9c3730fee06ac2124da79b4e49845fa56438c164d929d7d3af047d59061b993ba80cf198c2e54065804a0f12000c06700020192b1fc68f095613e2b1ec0452c7714ec91f563986ee562cb1bc5530cf9568ea54856ca2b7568c8ad54fd892e542a3f8c68f095e13f20c5c18b04561fc29e2d3c5293a27e421789fca93b10ec2198c0ea78b53f460b47f189da13fc336962503161fc49eb9629293a12b425184af06564f5c08b813f023a58ac06693db03620554016805904524f1497c9252a93b06340c3949d02ae56841895635a7560a9a9e4c05506f1103e2d5962c83171fc427693d72c664b6496886692c6a103c9e4935901ce062c0c380c1296a4baab1ac11f26b2061ab19c4ed27ae4b4411f5631836e0cd2a63c5ab298e501ab17c1b70d164e9419a562d8d0e172a207c34b068e149428b859d081d1fc627692d10fe1542e2d486870b961f043e387892a151fc6b1284ad095e029404f80a727ae08fc3f8949f028258ac91747f18656045c09f87f12c56527c066562b8a4214642b6550b8ed6542a39ec53d0e7a1672b14c34b068e149428b859d0811589e28e856cac4b13b427d5623ac462fec17e8c1aac470bd41818cb090f7180c24b94ce90f321e443d802cac43144428d859cac3f10cca0754c7a98e172a9e2d58b06ee46b41bc851b00aa4f6c9e2561d86ee0df402a84229c1f2c8c7078b34ac3706cc183808929f50d860238360ac33160c1df5353861e0cea0c9c2e303ba1a2c2d59617043a064c0cc9352ac2f1c14381871f0e560b0c0c79340ac2b12bcb09c68f0a014f5629a846727a9379e1fb8de6ac2330e460089ff1c5230a2b07c1bb009a003e00781c6abc70ea42d486830b1a135c31a85c30f8e1ca43b584bb0833066420c554985ce2c3aa64c58b2bc54e362d6938ca90f14cca43529b8d1e552212bc60f04ad185631e94c8827b185409e4f91a5363e441f083e9079e3ef2b05d60b2c1b58341f083e91f4d58367d483ef2295582e8b4915107c63eb2b04c20b2069575e1e79148ab3300e4a1a4fb99ede3ee299ad03d2b323f6c0fe9088a3730ff499a4f759eea082c10290389eeb3e4c0ff8f76932b26544ce844513113dbe7b78f749fa72d54aeb8a7e9f233e441e883e323713e467e283cb1fa53dbe106820304123dba7bad6011eea07fc7c85601841658022dec07d05a204040b1454b8a9616f2b03d31108da117c8114fcd87a63f32a3bc535008251daafbd5f71fe1581600b8744ab3340f48835373ab32573281ed03d03fe4dca81ecf7b040a40f2b01d0551f5a07f48745601840a083481b4eb39d6608141058ed4ab934d04accd3312b91380e0378e028dfb566437e4f5b88c63d6aaffd22f02814a0694081c6abfb117c847502f809a013c8174dfd88ce37f2afdd15308ce45b236fc053037a01bc36f55f99da23cec2338f5aabef119c84755f587c25602af9c73924920ec26d1c04d1b45576e17295da9d673acc0ff8eae9bbb3b0c6ee8ee6abe30134941c03325060732af7d07121fa07ec8c055eda45e051aaf5c45f1eb553963d6803529c946860fd91a0abd3474490a845f2421579e1be8057028d3e1e027804d1f0d431e027804d218d04162f78104a86b01ac0fe94349d9700f476555e58a660732af1c531256d578677b81ff1db1413687181ff2099577e027804d21895776aee8acf16a60bbc63e4dfb8d1637ec9a14efd9dfa47740ff94d898c7343c1578c62abbb577417d82e5168d577653e82e31585576e0a686ccabb306d4acf4fb99f7243dc0fe9064abaf0b9417d8b48abab0bbc63f55d3a7ca1152ae8c017004a02c2ae7c5351c3957363458336ab9714d43dc55c98d16172210dc1dd0435571e14882bea1df43b477c839121dd5716a6385c4ab871f0c2e255c18d161712adfc68b0b8a56f699893409b7b07f46de55bb8356039aadcc60308f156de29b859eab6b0d241a383a4ab6718d40a784d9097156c633695af89461402ad6c9b7145956ae0d281ab010648baa53d4a7032e0b02ad4c2ed18fd285e516830513ed076602981d8936f26dc4dc82f3142d55aeab593a685d70bac1768adaa6bb13a49ae5379860a4de24dbc2e705fe26daa0ac681036e0ac4a0a93e79bda4f9aad3c4a30289569660582ad18b904160828458ab473c8c1c3915294274714505d1df070e3d5a4f9c9f3141628aa4f9ca1305620abc4f94a13942608c2ad0c11f0281567e30282af18a95676ace82f905fe26d2acec9c705ee2822acdc6890d0e28a20e4c5730391566635d8092ab2f148429385bcab2b1a2419955938b1a) (ReplayFast.packedGroup 6 0xdb42f2866b0cc213c40ca865b09e619ec6b08ccf1abe13ec2678a610e262c1e15782a518f1298627884f305be0bfc1738b0724463262389c64d26d6565233dc1a906da178c33592e88acb1454b13424f835219a4336836d0bc615941da824f294613240d384250a2a1a3c349869709f617e494884910e2639ac251867a8e270e74991467b8cca13cc6958d2915da32d4a24825718d5093e0d484f7049d159620f8e9d0845093e12781a906da133c2f185150a4619b40cd865b09e61a4c34b8c0909d2166c33d841f084a031c389856519a2349c5848e7914c1159633081950cb613cc2b28aed196a0bfc19a936b25d915961b684f3087216342b28a568e2729946b284391a5519ee0d4836d0d1e17e42f1852b0a5219bc33686691d3a108c26183bd036248bc09081488acb3aac7508e97265611846f0424f83520db42f1866b09ee4ba20d4d5af049e13c42798d4b181234740d48d4d086a4c5c67b41a9ab5e093c27981a90476295a0d4c36d0b6214e4279824f2b5e13c46a593cf15fa302468e84ff01aa022c6e185650bc2178c2ef9651035235b42668db928be19ec6bb45658a7215942fa467ba79a0db2127c36d1a0a186475685f50bbe178c2f085d91c9e17e413384f109e619ec33e84051aea35bc079844f0efa1c4c6b8824ea8930abc3e5467ba62e16c433d836d1a0a186475685f50bc2568aa04c7451f214e1e3f58ddf8e6a0cd26b9c5390bf9341698b95af06da13cc6ef8c0926463414b0a8d2906a210d46b993871ac5341627996151a09377ead784f109e6377a9c3c5b126ed37061f18dc09d4f146429585f49cd74e1c7354d77a70e35dc33e84c11cd739ac1f08ea69aef35cc1f08d76a70f0f7c1f28e6ea6ef594413453238a820d7a6b8c2911ae14a562f192e89d5b14e41b64eab9cde3a8422f84691d2e12f47534e7d86da14f42a08e699cd239f41e58e6e9d4b0e7c1af4e69879e0f8472e43738cda19ac1b94d978cda107a6c5cd8b1cd20e446cb4d8b872a0e3c6c54e9d834e10742664e7fa6ee0cca032c0650a5939e617f808b0d99123e20f84210cee06ac24746bd883e108433986bc9bb7376c9384e7382c24e1a31fc5d12a7518ee31d863f0a5939462d884229c3313cc27a8435274634ea700d6212c8d37be06384249bcb011c91f4ddfac2a357a6e1ccf7086e295a6d8c54f06ed369e24084bd295a148c2294d9d8f4e138a1d9c4f509e201bc2ba83b29af318346d84ce389ca1ea45cbc6f1290d1dce5c28c09172d1dbe03b80ac8eb3099ca3b469f893e4aea281c4f509e21d621d5c01d26010db66d3836d0d3e379427884f3075639cc01f83e307be0f841e58dc31d563ab473f857b1bde3a74077846708961a8c39f835b0a6a38021d5c36d07921a7c6f2853b2892370c1f483e707563ab47558e9d28ae0eb4752443d8d360d021d6c4f308c2126c72287750f1d0eae1b683c907d20f441f38ead1cfe3aac2bd94ad00261d121b6cd9d1ca20db47398da70d3e379427a84f100620eb421e843f0b7e036c6e18e0104ee1dbc3b087730d5a1ba4a2195e50a063ab41d58dab1cfd1dce0188063009a38621d6c7730d661db4924869f1bca00c41b68e731b4e13d427894090002018c73c80db00120e7c6e183ad27360fe473f476f8de21acc01882772bca50247568e79073e4c8a39dc07100ee108a297c4f509e215c41d544838d661dca1b6c69f1bca369c1b68ea50906369c27a84f3074239e46ce804f06821a6c39c94b91c01120e34f8de5007e369c39d8ea5090614bc1ac87430de23804a218e508e77369c34f8de506db13cc2368e3106d9120e34f8de51b4e377c74e803f09063aac23783570e721a6c27992951cf2120467b44838d3e37946d38ddf1d3a35e427a84f109e6120c39c873b0d361dbc21e85bf19c64a5473c848109ce340294ac4f306e23862671c4f109e6338c67084bf09ee1284ad1475980da0eb2241c69f1bca369c6ef8e9d007e35e427a84f125860d64756850309060fec2038e7f1b860eac3ac876f087e036c6ce448389e213cc6718ce1097e13dc25084830b9e568a6efc03f08ce0d5c94a8e449b4f369c73983911b39369e1c0869f1bca13d46ce838b072a00c473c8ea50a76153c91f8011008a0df46e18e010902036c74e8ddf1c8a1194a288eab08020fd47568e7f0416369a6efc69f1bca14ec91f8e01008a370c3be87770de21d6ca438e5128a23ab4a21840107ee140c7558ddf1cfd4fa60b384e29c8b13c427980ef08951a7eb2e8e73008e14ec9f4965d1ce63914b2f8e7f2cda1db427a843f0d3e3ab4b2e8e731cce367406d8dc28d3f5974739853b2cbe39fc722804709ea13c4279857107561d6434f96732cd248fab39d65d1ce659ae29d966aacdb13d4278924907560eb42b8806d1d5a399c6e1566b808e4fa2b2fd65d1ce6011cb368e4d07ea3ab41b0966b1c021ba4a43965f1b8559c629d8744acdb59b427d566f894634e2b36d65d265a39cab35c3812cba39cc27a84f30d3e59a61cf8d9d1cf2599e02783409c97011c29f83f70e8939167258e451cfd392eb2e8e73079e0f347254e45acce39146e15667acba39cc1f483e71c973ab47268eaa9c8b0f24b2e8e7300ee39140bf8eab07ca392c7564e45acba39cc0238e44acbb38046ce965d1c315996021965eacc31774227565f82fe)))) (q (q (q (ReplayFast.packedGroup 6 0x24e461d88769d2f0bcca054e798b7639e273ec8f90c6a39cc4964e7986920d2c06884269ce318b499444c782b2131a268c4db09a2268a737c2f1110d39b62d8841e9cd74f5cb1448e791ce150c4c04e698c6a4b1434087952a85398ea7b828c9cb745ac84582732331395e839915304ee405a729c4a32575393e8e28e41a042119c9004e2d85ce502a2bcc07f078d15de2bb85790cf91a9e29a86a69c3f09cc8d14e1985f6271a564d5891c322b2417f8c9e9c330b94aa44e1387aa4572353c0410d4e0d6a708c86f1fc537c60c081249bc30f8c01d83588e2301b404942518e2209426edc03f06b1374e8b283e122dd37466e883cb07ae3f5a6e8d1ed07c63f3a6e6c5351c25370e0638e509b8310acaf14db988864ba2439c87320e536be25e81049b5b545c4e84da18102161c0fa44598bce11626cfd39724f5362e15b83169b13178c6bbc4bd08b135d66ba827104f2446a6bad01104de3ffa310c4950c4135c630184970c4135be18286529adb0534179816e9acb1364a7d46918d220cea550c5130a4617f2175caa12b060bac5604bf997f2302c1718b349ac3100c9974d5fa4720a2a69fc243222134f69dc82649a7710ccae44d3981ea049409f932680cf1a1c39787310fa21f0c03386209a57069416c4d298d0a053c26c86cc9a4f02ecb0f4d198c7a54e268bc4cf25a1198617686609a0b07c4677c0792ae533b60d9939c8d3314cc34c4cd1abf64032635cc6b1fd23f1c1f08fdc999f247c48e802c997f10bca854c9987920d1c2028f9098f30f9c1f28fc498df03ccb2d4c6b98a20f8c1f7920a98a347441f491c497ef15ec1e24be38ab2158429641e783ce36825a2c5270a32168a59ccf8103f63e6259bc1c51d4e0a12527c3e1149d2c8e1068f7295f32be45be82e716912be617e82e3192121ce8908271202d21be22f8fde90d34aac1f483e11f811a6601c820b1bb519be2c885951ab5111e8c39193082a4632202c5250a2e166a1d8c51b0a2615b2188c1c30451095612a82a2857312b40a441d19eea43f483881fd1f8906f662992470dce521a0c4cdf1088e19bc1d8818928d600e40e88dd11c2210141948271057206f459041d19be2062401c946b0cde0ec42238405064e0ca46288e2d057206f46378b20837b06f4123824303a221a400742b986520cac58982431629062633783b1088e0c9c1928dad0312074ca1f8e2d1c3e0ae41888e528cdf19bc5fb8c791ca636b4a3084fe8763111c4398e2d076236b40e9943f10de387a1d8c2671be200e40e3946b064a0ca45918b3906562c544398e2d04ce111c6f883270dce1bac92486fb0d3203b46e88b371c3e4be49cf81f31cb639b42b78af90a662fd49a583b10b2e38dc17386352c2d2cde4398e2d088e21be15c8c6b1ca51a666f8803928d60ca4591886f04ce1a642024b239b9a21ce4398dd104fe39c2439c329064e513473183451be2062401c946b04ce10140778699ac1e3622223cdf1080a06f4193832906562cdc2238dd103a600f4a358c79162e21cc0e88b2304ce071c373869901da03bc716944d1cc52c8e22381d318f237446f88327164609c47084447966e37c4193832917c6111c6288b2318de38b2223cdf1193200e4a358405166e0cac1938be3162e07441928b4510e606f433783290cf2099c0e386e70d32390414882af1c5a2d3ca26827f0c62398c5a584a9088e2d3264ccdd3166d2f8e2028c790312367c7164b37864e0ca459b8c790312074c5f18e2c98f337c4042820b29024e7c7364be386520c9c59b8bf71ca631ac19483271be22f8c637c26b1c8131ae1408e7097ef37c410481fb1cda4e7c70f4b078a66520ca434af9864e4be4a1f8e5b07ba36b2530cb3d16aa0abc5bd4a4f869e1f741f183df1fc916662b985988f9b06fc03586988f7314dc2ea859c8f2f3ffc23391328e2b0fe402280aa8d9f14d41c987b88ccb1b3c0e54661855a090c30286370d0219843e6861c8cc31c5438e94a68cb7192c32f85c48caf134c3ed45df8cae1954222847b09720db63cb878683530cac2dc867c832b13cc27884f50352177c0ca966e84af0c3c96941958bbe128c0ca84e70bbe06a41b6961525a213cc27a8cbf1a5e12443328d3d031613fc2fc8d3f15ee19ac17f944909be31bc72b813329b906560ca85df095a128c0d484f509e633b470c8d16832b177c1b6862d0bbe13a4251836d09e6196c0ca84f50cc206a42ef84ad264633b457b8d17086a10dc5838d3b149e17d412b823d197d177e2ef8a6106da150427884f5035213cc69c85012c2619ac94a85f494c34aec0d4866109ea13c40cd81950cb613cc6c585df1a72330467784fb1a86584ca898d3114c213b457c82ff2a42041c09a930c94c306a41b684f509e23464a1e8e69079206a41df92a90af629822efc36d0a72177a583c36d0a7a144c0d48e7d254629822efcb09257606a41b6866109ea065432d84f3160e177c65f825715ed2c2627484fa84af34fc69784df05fe58542fc8d3d04ae1c4c1578c6e8bbf0db42ef9294960f0db4b0985f494c329846e08e6e94c30fa41f08dae8cf704d40a2450fa70e192a127cbf70c9906a60d4836d2c2a3ab42fa41a983520db42f2824f0d1e1a5c33d8491094619ac33284f1032a196c2798d61199e357c530850f09e613c45838cce8cf706a434b868f049e) (ReplayFast.packedGroup 6 0x180c4c6d53f0fb5239e3db8349069a239a4bdc3490696169c2d4841f1091259e2d4954e929f1114a8848e78c061814473485b86920d34301860522d920a62c5808508151ede3db882912ce4e8c273899f1fae216c4cb48b98706408242dc7b7131a14a428b85f5123625ec3498349069a111498b894f06d64782414c7b7131a216c414899f1f9e446a414c7b725e20f2448d897b131a0d1c1a5834d075246cc8da9587088a20a2448c08b1f7d216e1a89389129d1ede3db89ae9053127c4cb47b78f6e259c4d385290a2e0d241a5858d0bea1014414959112f610ac90548298a52145c2fa87b7080a259c4d3858d105210e490547b7a4460f2442d89af11220c1c94885c911720c8c91189af09ce267c31a84f1232a0f2442d84cf134e1edc4c683491122163c8cd87e90fbe1ca437192c50c0231244cb5291a44626bc273899f0c6a0f2442d84cf134e0bfc0da88910b1e4e2a911d6290a52145c2fa8967134e26344d7840509b6564a8f6c687298d21de1a4834d0c0621da8edc30b126922fe1a4834d0c06181445f451f8a2e147c11c856ca3ab1814474519f847a1be220cc76b0e5210ac1d4841926a946563418681134d264e27984f11325464e9d19628a2370f2428b8525068e0d2c2d1911aa31b0bcc98c48e586920d34472854312e121de302887690730d241a686030c0a20e28c3c2d722ff19a419d4d958b5a36521abcdff06ad45b64c9854311d934ee2d48d3aa2bb0bfc694512989224aea892d15308be45b2848c5a7083d41be34585ca9bff1244ada8dff2122124c24b906ea123250c24a9615129d32661a58c989bff12446ff8981092256d44a284992c2a265a6cbcd97262d42368cf845f2305216e42d84ed12cd41fe17e8886a0ef4b4c37c506fac2a2632836d3d32c613d4682b90eb03fa3eba7a5c9091ce6264a73ec1b5029e05b2735c6350d0a1932708c23d2a4d38260d991949bff0d241a686749be34d449fa4dd18b3a102a466c0890d9922fe45f8543119934ae7088fc098df082c7d5493985020c6a37ac2910dea31ba387c5c911591bd638786f503b124d60ab82d48a1b09cc286493189e613c4227492d9236166a494c5351bfd230e73984ee9147374c8a64811806614cc7044357868e0d2479b83490696230c13388a3125a0d5ca3b881123aa0f2c8ed48118a6a51dc1e4802700320d2c027928301aa24a21abc8a311860d2c1ab907f079642121abc34b20fe56d4496881106ad248e12982a5054619c46954357ab6a009c292834d211a42441ab84b303ee0adc4a44811927a0d241a5908520ee2044849804f082a56044a092531236248a496c267125a51dc772492d86963d2c1e58f5090230d2483b834b20fe101c8428f7f082a036c4a09591102124a60568dd09247035447dd2bb047d228e46183472b6a00ac01080270a4a006449185c90df2228c43c81f521f6077447d892786124b4a491d5b500560084013801910f20d1cada81492396047c140917f1085230e46183471252472a461c8c31252425246fc17d0151230eada8923124e4894294802b06920984461912524f60d2c89486b30e8652e41e5912c918714a4461851704e2237c2fe902491bf237c4618243129209bc015801906960d3449491a323ee48342598df1242524a629485170bf9249e7728f1d069a3d64ada88c30a5200ac1a4826b1e1609841318543056e25144a484451285248e01a80411dc91d36298874c8f6f16ac2d4897b1cf222e22cbc531040a165c3db87ac923f19c4334863091f312cca3441d98a9207621abc34706960d34846906f20fe4244772906d207e12cc01a835700de15d4af948dd868e0d348e5889fa04a119c906487791ea150c4cc483f86920d2cac846f98df224e2406c4912c0d1e762d18f908f370bc40d0471f89da39aa37cc71f107e3f3c496818b123e249c3cd891b12460ea49c486f88f371c7c41f818b124e247c7e7892d06920d2c1a68931080a1634ab18923091e5644494880d088a10e48ff471f9cfa172444f83230f36585449a88dd0d021e7447c915d0f621c7c9d48876a2bb13c427a892d1812248a47cc8f912523f5e09a8fd691f3585449a86810f3a172444f832311ba0d341a588f91ce624b4aa089269cfb0d2c1a686371cf91e762e4889f06920d2c2d385ad083e248a3cdd15d080a1e6caad89348f374574202891b12461e6c1a6834b1ce623e42e4889f0b5a13d448f84e111ba554a3cdc92d123e13840b285c9113e0ea43ce879b0ed24efc215893109de4e8a8aec91f02ca0d1c1a5911baa6a3e4248dc349069639b237cc91f068e0d2c48d95850df1172611685c89fcb0d241a684f309ea25c425186749faf0d241a684a3091125261a5834d11f639cc4a44f818b1e502a7bac3d523dd172611585c8907320e42a1884e9d5b022c6b648dd86920d34302860311ba150c4944ea184a60a122e4c22f0b91370608795208b93203473c8923126210cc750891f0b92246c7ba8351124d1726750891f1cf2248c49885a9101a10cc7c08dc11fae1f1c75685c89faf10cc05d86c70ed603849ad808b07523f5c41f4dc1836620fc49c8dc11faf24b47e7c4e9098d3e06343856b12693dd648f89310a2e14941a388770b3e16448e14ead8b2221da750cea110193aae25695b49d4339e449189310b5210cc05d818b107e)) (q (ReplayFast.packedGroup 6 0x268c64c81f912fe564405641f986960ea421591f2833f26441a6834b0042241c739898511ce0f243db8027068e00643408355133e067c0fc83530df208f412b80ad1f210d4e1a6834b0042241c739898511ce1edc3408355133e067c0fc891b12de0d4c40d842d01764f0c4434353863a246c4b7834d069639cc4c284d70c6a13c411a88ad0b5a1b8c3ef907f233507e642683c9068e0d2c2028c99030607e444382fd2302465c1e5919083f3262426b863509e20d241a585c9115a0c8c2d587af08324acc4b784392b22206a0cfc5290a2e17d41a6834b0042241c739898509ae0d4a010c19f098a07e41aa84c5033e07e401088e70f6e1a044268fcf130a135c1e484d10a92177c28b8525068e168c44382f12301177e1e485170a4a0d1c1a581830f39152628b8525068e168c8e644d1909a3f3c4c284d70c6e13449b687950fbe39bc8cd44d1909a3f3c4c284f10c6e0c7c1e583a912de39e448d88ad131216ac95943558b2a221a1a9c3c90a2e14941a3834b0f610cf6a60931323760f747e342578a2e14942d141f98f6e067c26285df22363f3c15b802b0a52099426d85170bea009c292833d068e0d241a5834d0f02134412b85c903f21fb48fd920f239e479c89b910d21aa1774079835306aa15242ba86de8fdb0f2428b8525068e0d2c3ce802b068e0d340c19433261e0bb4178886a8f03136c3408637068e0d241a5834d0c06181442d88e902a21fb497e848f11c9095e7e784d104ae1be2268c4db0d0237fca9487e50fa2187c15788ed1fae134447445df9052177c1a4834d0a8613140cf84db0f6e1a0431b80210a52145c2fa831f1f9e213c27987810dc6169c1a383490696107c4bd884910ae4bf41a88569108520a62ef87b700423f3c41c45df851e13140cf84db0f6e0f2434086370a52145c2fa83470696177c301885b02a21fb48dd83a911ca471448d83cf080a47423f6c34b0fda4d543ca87df23e60f8432447ed8792145c29283a907aa0f2c472892d2415177e262819f09b60f2429485170bea14941a3834b0bbe1ec68fd91cf07aa168c90b45df86920d342a1819f0f6e13141e485290a2e17d46ff834709de177c64c818302fe237498784f705ce0cec37c45df9326136c3408637063e246c2ef89750f021b8c2d688b30b9208d41738823085a02ec99b888a8f031a0431b87df2a52193437c865785be4b4a2efc4db0d020c7c2688971271e553c2d68795115e1f7ca9485c889a3136c31b834706960d342228657238e47d43ca83d50fbe1922262c7b7033e1a046ff8349069a13147e784d112b625842ef854312ba180c32b85ffaa0a1e622efc4d112b6067c2628fcf12c21edc6ff88e30c0a06fc28fcfd712b9134638f84c5833e131437c82e7004214a428b85f509a237fc1a383492346462c8c184ad1e5e0e1c42144d19b16131634b93170a3d063e0c785fe837f253c1b68656833f008442f819f031625aa0cfc349069a067c2a1899909e6008442f81bf0f6e21dc4c8831f0696131426889a30fb61ca44d389ab0d0e177c3d7909112fd1346010885f069a067c1a58da50ce24d92262c4cf098e13420cfc02110be26447e784c512d61344010885f1f9e268c3db831f132206fc47a819f12fe13144b583a910ee37fc1a3834b271e1e643c4894f1332177c4d595132aa2254a2efc31f0d0e259a262c0210316217a0cfc4f110ee37fc1a4834b069a39e448d88bd1356067c34387af0f1a253c2478998837f0d2c1a686330c7236944d1419f8b5a16ac4bf891b135500863db887f033e26440df814d02ca0adc0158027098a1ec434386891356172437c891b2746139c0b189a30f020c946ff8021004e177c0938e10898b0d2c1a686330c72268c27384c48f631edc18f887f033e26440df887706920d2c1a687b112fe39e448d8c09117a26ac2478993134616ac4c689988f631edc43f819f132206fc43b814d0fda26ac9d184e713461ec445e85c9046a0b9441688cd11291ec627a831f0b5a1ebc39487b08fdb13d43db831f10fe067c4c881bf10ee16a43d787292326139c4d187b18fb61e067eb8998837f0d2c1a684cf09aa06fc4d1419f86960d340cf84cf09b2137c4c281bf898a19a427f419f837e1edc6ff819f12de1e040da81b30df2206c7eb8697262e08f44c08943197e26223c0c19f1fca06fc4b788e705e61edc340887f0f0222b42e48ddf05e61edc34086370fd619323c0c2f30c6e053418f8347069616b43f687b10dba1eec0b788291d2d067e0df88e70f6e1a0431b887f029a0c7c73c883f123622b440d8989036602e42d58781033e55123c0c34906960d34604848f083e264c2d3921a8d3b13d46ca4475815237420dfc5290a2e17d443f81bf068e0bcc1a6930f02ca0adc23a832d062d11d60b28517004e14941a3801906961be411c859d046e02a420541bf8a52145c2fa814d10fe18dc3db868105e6594c32687df0e3a4fd43f486db0fca1e046ff81650056006408381252a4211d4239817104ce06cc079803b00d606fc1e4833d069250d4774907b070e013c34e487f90fe18dc4cf896a90ff229c43f49a79fae26641a3834912364e244bf895308520d441b591aa914f229c27084dd1321229e4b584df12b521fe3db899f12d61a04179864d0fbe1fac38e873526c6172445393a910fd267e0b2911a932f) (ReplayFast.packedGroup 6 0x2264148900c8813058420445df879206d417283350e561c7439986db029a035445d8637274e177c366938b26360814a57806b006e1bf22efc8bb09be22aa2e4c5b50451155632986550ca115260ee85ab258e17122a1c0192bfd14a62dd957e8a4b14d41c895f08a3f0b6416a85178b0a4e62268c6250c5619f2263c17f091f01dc9c04389a622203444f43859e6e0e24247838f070a3cfa262c0190c7a19042aa4389891e3cc41c48f34891f0e341ca83932355105e234845d238d10260e281c30c860b721abc1b50366202a1a6c34d05f20bdc582434d987a0bfc555434ba74a57321a4d05322de07fc87343478706523211ed5e11e4108d6303894e80330064257835683f33acc6ee419f863a053c6e540ad81721b84b26402b86160cea013c25305450086158964e803300641a6834b0042245c73989a303f23f5c4cc8445046a067c1a480ad06d6476200cc019033e14a428b85f509a23f5c01340198f6e08d427a86810c6a14a428b85f5033e07e42698e8d0056592c3ef84d1047a105c37186050c0600642638fd711d100ae1a583470056133c2c581f909a61024247402b898a006629485170bea067c3db8e8d047a08d426884170d0213d47eb80270c6a193400c87df0dc6180c8ea4027846a0084013836b0159009e1a5834d1e95006629485170bea067c3db8e8d047a08d426884170d0213d432687df0dc63f5c0fc819f0a52145c2fa802700421edc01580190c02180c152890912ba094c0c588bf024a20e4087902089a30d248ef44c585be41dc7eb82ff03f208d40cf85290a2e17d41a38349069a134426244c785be07e411a819f0a52145c2fa834706920d342a184c725a61be417f84d1a38a477c90080ad08ce22e41b5811f109d131e16f9077098b009c17c82ff118e1c7c41a44b384a64c52258c2530549123e013802106960d3447f8e7312c10d4e222825788f6065c9424235846a0e0412b891b293d095e0fc819f0a52145c2fa802106960d344818e7306a6480211acfd7015b07e40cf85290a2e17d4010834d1d5602b490041f9833e00843db834b069a239c48389911ce61a044c284f10c6a07e411a896f1cf2246c45689890b56493211ac2351d56250a11ac235033e0d2c1a4825723a60e1c7a34257833e1edc4c88681069a0d2c01089071ce6261431a81f909e2239c29485170bea37fc1a491df082e3a4a11ac19f068e0d248d58eab12860dac7eb898083f30c74191870e833f067c4c8802712b60d241a5871f109a3aac4a181f912de246cac889890876206a0fcc1951d56250c1a6834b0042241c73989850c6a1edc34088e7085e10c44c4881b046a22b419185ad0dc61cac9b1919e833f14a428b85f5004207e40cf825707063f5c75580ac84af00846ff834923ca3f5c2568f45072202b20cfc7b7091e1a040fc83490a52145c2fa834d23c20e0c0cf84151d3237fc906825700420d2c7eb84ad129225044218945083e180c2d39540891f07e41a485290a2e17d41a691e10706067c20a895306920d2c6cb897e86ab19b498b425783f2067c29485170bea0d241a5834d04ae4e8c27f866d083e0d5420a91e108c6479a1aac0272c52255a12bc25709da0d521d4c38307223d121aac1f90a52145c2fa802712c20d54222851e86ab009c6ff8349069a48348f084f707064c5c49e4257804e00841a5834d04ad07e6013802106960d340fc835504ae0d540fc85290a2e17d4013834706920d2c1a692fd238e0ea422284b112ae123c4ae44b183f213b41aa440587163cea1d4c02709da25821aac1f9033e14a428b85f5004e0d1c1a4834b069a131c8e792fd238e12cc4b08975123658a20fcc19f0a52145c2fa81f906aa0ea41a3834d239e471c259885309be559a1d4c5290a2e17d40108347122e243426991ce86ab14a428b85f500420d1c1a4834b069a39cc35e92fd120507e6013802106960d340fc88c311fd07e629485170bea0d1c1a691c71bfe0d1c29485170bea472c1a5834925fa00842738fd706aa11144ba883f1236208c4ca843b03f10d566ff834723960d2c1a492fd12e220fc48d881f132a10ec2568944833f14a428b85f5068e0d2c0cf91ba84af13ac73988fe833f14a428b85f5004237fc1a4834b069a47d48eb91f707063f5c25680ad928a11144a4402780420d2c1a68027015a246c0cf84b11ce6240c21493891291067e0cf8027015a14a428b85f527460f241a5834d09de0d541d483e323ea095c7ea43a9868e0d2c8dd4355879202b429485170bea14941a383cb079e168c8e8435392ea11147eb897084af119c0bf901c815b02b42948517069617d48f9423d869647ca056c027033e00842948517068e02b425885f525e247141a881f9895a2522056c027033e0f2429485170bea02b49d18347069a13bc0bf8e4e815b0d1c0568fdc804f0d341a58021004e244473983c90a52145c1a381f9132a17d4202921124020f848e341f9804e08f40fc8978847b009c1a6834b00422444739899d033e37fc2948517075208f44ca82570bea47da12bc3a9068e0d2c24f9551129908f61a6834b079214a428b8347236a47ac2fa840507c247f20fcc34906960d3424740ad87ae4712013c3c90a52145c1a3834b0bea1014013858d23fa47441e5920a804f14a428b85f507920084013801906920d2c1a689171ce6))) (q (q (ReplayFast.packedGroup 6 0x1b7c436888910d6102443846bd90c621c4969889303be21d40e286bd10ce217c435931d10d921ae1558d3e90c707140e1893483bf21d40e281c303be0bfc16a8157105d0a6e14d86e290bf14ac0e2851904ce553242dc1c52639215e0ca8e5483bf077c43a48538c061b8a427c4df120921363b593bc909319441e14843807650e241fc4d3109520e60e281c305ae0b54338950c906b427c81681ff217120c6433888f0cc221c2416c83b011220222edd657168a1eda0f1c1e30bb520a65a28fb89047071498a481f838a049c14c881b854621b2406c491028d0af615e82990536486a401c6852c911feeae093311c351fb60e281c32961077e173887080cb019411681de8fb71f6c42a89a91a52266a3edc68b0fb621744d0814f0d991f6e2c7882f1a5222221a5c1b70d160d2a3dbc1c303f10a9e0db95cc83bf077c0c582a688eb21d449b82f111ed0a9e1538025002e02a2153c7b7038a11d433481c300ca19b411481a705ba1a3c34b867f03be08bc15387db296e1c3c75385190a4e070c2ce8fb91102223421991988fb713b491047b783be062c0e284750cd2070c032866d0452069c16e8697062d1c3e412880b0ffe20ac40b88092686137c9b5952888eb01940ef931708e91be64c1884b110624944c780891a51194627383c68c0f10c421d897688eb0a9c96c822f0a320094293801709fe139c91f83c70a320094293801708e913f604483071a51077e03281df045e13f2275c527004a0f0c28c84ea8bbf06dc69d44fd845a0a9c27e459f85ce58c227ec5270a32167cb2b8025078613ae00b9408862310ac21c881483bf0194116806503be595c1178813054e255449d84310a32149c0e1859f266a21f20efc81300ca077c188822f12c50c46422896900ca0a9c4aa84330b5202ec61d887c83bf204c153895503be13a44af896912b208bc4b185a908661a0c43e858f28ea1efc3dd964a83bf077c9d18962854f03442dd831083bf07140e181df054e04ccb1a42a7838a06ac153866b260d077e4aa85a909ea204c0e281c311c2077c11481a7095a13f49fb946d0cfe19a44b48965123a0b7430281b7055e0cdcaa588fc83bf19b498341bf86da1f6a08ac607037d019637c88bb09d657440b285df030605f400b94df0ca2218c38788a5116a164429385190b3e1fec0e281b903864b9c33494b505ba099c44d80651eaa481c844912f220e433c80f804d09b600cc0ef80ed0229019600c84eb0df257442ef86510e1e08fc973866d0cd2060c27d80e5116a229429580290a32149c290842b086a22a44508423093e01943d8d30129451be632884eb0e1e08fc45a88a50df210ac95c88a88df3218c275870f0a4e14642cf86f88e3f2d1499a470f89d61c3c11d96568e1f1c3c2758b448e1f13ac45288630a32070c00b938911420d8c0e8835111551be60e1933489d71edc38785df0ca21be4458840909d60c4c08f952a8df322ec37c84d311551be645d8651113a1be438f87b710c637cc2c787b08f6f22ec2ef865110620c5c2048651113a1be445893630e5a1eec36f470f8e3e177c32887b70e1e102418b47b7814a200c38f88bb0e1e1c7c37c88630ca222749eb8c09116a22a42c78d3a8e3f194444e81b5031620c2387c8bb1162194444e80850df2218c387858f116a4f5c69488308e1f194444e8685010a1be46b288310dfb02949eb823e8bbf177c28c8527254e194411f85d50bbf1be4431865103863ee42ef870f0dfa08fa387c5df0df21c3c83281c310c63ee405288a50b221c7a2efc1c30df2218c7dc8085004a005c41880a92ba2177c45d479d847602a22efc6f90ca222743428d290bbd1c3e37c81c310c63ee401280170f3a02a43ce86f90386218c7dc96570e1e1ec69eb88b48f3b1c3c38fc23b11691c3e37c88630e1e07fc0e18fb90ca216fc11f91970e3e0294452843511424a6c75391a88e3f19442df823f113a1a2c43181ff010a1be441895d1036a22ec6b285df916210242ef889a8e1f1be40e1886321ee1c7c0e186f910c63ee40128017116a08ec05486fda7ae595a37cc8630ca2227417e88ba8d7b071435e46e18a5614642fe46df89b239aa35ec11f050519460e28651262a2262328c6e10ca2226c36f86f9112e1c3c45d883110c618dc0a6823710061bf436d87e90d7a1e06341858f0c951bf6b2684cf0fe11be636f86910ca2226c12181c50a4e218c11c8237116a1be482494bd0e3e411a37cc8b510c6146429386f904ee1e042ce86fc8f03218c38fc58f11751bf60e2802503863ff486e81fd28023e8237cc1c50a4e070c88b90d9297a07fc88a46df8ca2226c29581c5038622dc36f889704860ab488b90d9208a4b7c37c91148dbf1c3c4188651113622ec31b88b7047222d434386e10a32149c431859d0b1e192c3ef871d27ea1b7c819829120a91b7e37088b7047222d43438651113622ec31b88630b1e192c3ef871d0a32149c2ce870f0dbe1bf2387c1c5023e0c3c14146df90c6194444d8025002e20c49fa93a7052207f436f8f8c8dfb3a9c8bb46f983fe218a370c2df0ca2226c0e286e1112e0a1445d82f310624a7475346e18ca2226c17688ba8dbf08dc05446bd847222d2329c6831f0119460e281c30ca20c248c34651912e07140e191db106214ac0148519002e22ac2fe8125021e07147ff8ff5262a) (ReplayFast.packedGroup 6 0x238e26c961a91c3022c94f48dd81124cf246dd4531f2106169848184918f033c01648c3813602842f548bf829e4a14a7f95008b9f0fdc2bd853f0a9e0e7c1b1801100260df41e288b50c76173c6d548bd8a7601141fc839f06c522ee0208dc71ba922e67ae91c90722480a45bd0cb1de60e4485f47cf8a42153c02c802c89af01ccab84419a7fa4a8c73941bb89ae16a420c400f8376003a37bc6f703b100c601880628aa31544b1b477fa49e075a25bc77f0f9d06fe0df823486db56e41b684b6803300645f1463b803218ea45ac0191af1054e00c81529167006491848b1803257b2457c0192b5522b600c95568b6700642d948ab8032526a454c01927f1229e00c92ea914b006494748a180324bd22f5c019245d00b600c802c8a5b0064296437386e64c5a2e1c5c30cc6186a176c2ed1f6d116e2f584bf08b5227e0e2931511b52276411886c912f031c16f806503ba2364479830d08120c2441b88eb112e236a44cc89911dd226e09281489133163c4794897836a13648ae82051be5167e342859e8dbf0bfc36f48958d0a38b2447c5ab20dd222e3438d70800f07fc0034887a96a031a43fc4ad244921de09881468e2b01dc38a42558a763a9209bc13704a921ae20394ca909f01d49324839832a375a41ac1951cc120b60ca8d929053065474347eb832a38d23edc1951c8d1e760ca8e248e0f06546fb46fd832a36da366c1951d15194e0ca8e7a8c9f06547414593832a3a42292c1951ced136e0ca8e84819b006410a8065019911d626c9522865f1a14a9440078a66001a16bc60927f50a6e344952c843315a449d421782a24b6a0efc439011a16443fc419380ca063e10a823e818f063c06384cf0432085c0ef80652746064c0ee884f1075064e28c852703be16740c78219065e085c96981c321ee163c4878855125e4e9c9a89362831f149c3dc819300ca077c14d81dd065e070c5a28fb921ee063cb2b429b818e086410b829b11fa136c482429b8a32149c0c993d70b39064e0ef806525a60cbc10a81c30dfa3ee2063c219042e077c06381930536163c2ca890f27ae23f214dc1df0432064c063832f038a070c00b829b168a3ee48329119217246940bf9657201e03547968271232e14944608d5f23010a6e063832f0a4e13b43dc91a48327031c19781df00ca149c0e181dd21ea064c3dc90f68327070c197806503be077481b81c521b6059410b852b00523dbc2c9817f1ff203b4138818f2cae100ca4c90ed1bfa43c20c7c1c303be085c2ca8f6f0b1e029411d8962818f0864197821703be4b4c03280250386005c063883d1076077431b819310aa063c3ce8f6e831f18dc3428e2d031e4e2a063c29b04320cbc10b81df25a601940e1847511ee07740a693a921ea1c94391871d0db61c1c3ef964d0ca6202c49780c705ad11d614d832f042e077c03281c326c61cac39687030e3a1c049d484750c9e3dbc0ff95d109ce418a327c21726c61cb43dd832f0aa9031e19781df0386005c0638dc3245246e441444758536086419781df00ca146429381c321ea38dc480847521ee08442ce8b45267220b223ac219042e077c01281c3002e163c7b7890f015246e46e1429ba5a6077c10b832f04320a6c032883d10a220ec31a81dd26e205440c987250e461c7442a87290e0e1cac25d8e370d7a0e9c6e1884685370864197821703be4b4c03281c3053624ac485868503ba55acaed820b206d0a6e10c832f042e077c96980650c6a053c14d88f703ba4ea439287230e3a1b6c39487070fbe593425d865310160e9c4978dc305af38dc490429b829e0cbc10b81df03861a140da82d70d990866197821703be07140e1840905aa20e40ab8219053623ac41b81b509b234a416bd6011be50a6e0e281c305ae19a414d81c503860b540ab8475010a20d410c82170d0a052c16b863308120cbc366864f04761f6a327c6850c9e1fac39a961506620abc42c447588ea20d60ef8219042e1a140e281c305aa0b5c334863302ae0cbc012801701521af47b7872d0f76193c14dc4cf09fd08660e281c305aa052c0ab883908120cbc10b81df25a601941918025002e24ac46d883d09e2136410c880b01520d5c04480ad1f0a0a647ce4219a5a607140e182d502ae20f410b840912561364278883911b60b5c319832f03be11d44358835065e085c0ef92d30386086487b858f047624ba10cd2d300ca0cbc10b81df0646071410c823b125e1a0c2c7864f22320a6c3ef486b838a070c16a81572ba20b5c33493d888eb0cbc0ef85190a4e070c9538fb8865f085c0ef92d3038a070c17e830708ea24d441e421783be4b4c0e281c3126e085c17182fb122a24d442e421783be01949698937038a070c43581dd122a102416a883902ae26840a588f310ba13c40da887711ae0aac10b8733065d21de0e281c300ca077c43581dd122a0b541428b370c5a4b92435c1c50386427c86d90e105224c54479486391b2216c489485f8c6618d431b956c842f019419181c503860aac88890a921c20a6410b81a2853f1cac3818733064602e40db87b3053e068a35ec6852c624d8c3ff41e38582078c16141dfa5a6071443a88930d0a077c35e882f036a4d8c39687bb10be219c14181070dbe222420488710c6e0534a90888290bf4b4c43a889303be1af441793630e5a1eec0e2885f263a)) (q (ReplayFast.packedGroup 6 0x226a0dcc0c7061606e20c7c4d9117d042e13386e081ef1a3c20f8501095612841be40d3821603dc0128065042a007c06982450432063c18a82ec867b07147f88fff04d6403218ac31527120cf4216843112750cf64aa8437127d0c569c48267018e14ac0e2801f0a32148400b837b062a10c44908325257634e491f85fd068e21ca18ac01f0a420dec13380c70a56071428c80250a4e005c48c893f064a4b4495d84e71a7217f41e3948d082a071480e912b04e24202176c60712961d8c497429d83664de210cc24501ee063c08581b7043225dc303894b085a258c0c58855018e0b7c4c3810f1746139c4d4899b0d0a11d210cc29d27ae03dc0858519004a149c00b83c32cae2d143a28f9112aa10c410c429d865a091413388fe848b03dc0c7810b018e0a7412288d1119210b446293d70635091614e8193053a03dc08580c705da0c3418a897d126e2454449842d036e09144b4867f25b10c5603280f7062a248448088810b3e1cac38e9371294a25ca18ac0f7021600a400f8025002e10b434992d9199e23f443e81b70d0a0912176c29d018e0b7c176883d10ba1a1435e872d062e1eec425840910a218d4269864c85db03dc08582ed12fa10c49c4895085db03dc085829d05da10c406382df062a102419e87330d7a03dc0858431053a4e2448c433d8366031c16f86db067a21d4495808909b24cea19ec905011245749c48946862b0c5c06342ed85da03da188c1b309c23ab2176c0c7062e1024440884712fa248427e8972853b03dc0c7810b053a08e44bb429d886208e434b9317129503de07b818f0472209207bc29d031e209428c80250a4e005c34992d90a0203dc1e18813168a595c7c8429d901620ac40a80c705be01943ff835710020c5c20486bd10421cac26c915d11ea37ca122c0c705be01940ee8e2b0669063e0858311031e2054409842f101e20ac40b8245053a062c3ff429d901616fc34180c705be05949b1870f0e5a10243dd93dd1041091606382df25a24aec26784ed09ce12ac24f88170ffe20844138e691039063e21d843312aa24fc4be8683031e1d8c490418f92fa031c16f96310e5a1eec0c58ba3108e139c36f89728217063c08582450b7e009406385190a4e0a74185830f0b3a239c1e19657112a0cf4275806512d24d1447e429d90ba1a0c06382df00ca20bc9a2858f0fc220ec3df84090f76214441f919a831f019408585bf031d09160858245053a20244008065268a20aa14ec245021606cc14e808911d10a7608582451102224c34184f510e218dc0a681b300ca02e42d58323038a4b0439186d30cce4fd4093829d1035091612288930216091441581b300ca02e420480c705be02249d6940f0d821b5c49b89a10612235c96a898e848b1024085824505da019408585ab017230ec0b280c710ce0c2448242ed82161a0c20482b700ca16ac06382df048a02e40d98c3b03c2053c14fc6351b82220a122c683018e0b7c0328821100218d426c858f24d507864388409111106e6449883110d9042e0128065042a007c069871f096a565c4bb89a9104a21540d980650b5a13d406382df021606e44cd8409121e18dc0a6888d0112234ca8c93ac8373209442a81b300ca02e406382df0646053c31a84d9037224bc34286bd033e1cac09386e30c020a7c15488ee8373031c16f806506122234487808911a64a7c392410b9352209442a81b309ea019405c87fd064614ac01480250a4e234418a83250d2e23744878637029a042c04589630372266c0b18645036219f4093860103461a74392868105da269430588ee83730c9446889a9018e14ac28c801709ce51b42fe89871a72310a085c14d036613d403280b9018e0b7c19181b901c2169435f86c10e061c743b286d71c6e4ab49fa93bd1ada05ac0f08051048a1364270810b0d421d6ca3448dd83660194204899b111a053c26c80892c9a4a5c9d643159352215406382df062a24bc20486850d7a266c44bc72d0c6a1364426c7bb0c9912d638f8239096a20043ff8357101620ac06382df004a070c00b80a9062e1024410863509b240f49c544b58e3e240c0638025002e08e405483170812241442688dd038640f425a897d108e1a14471484d80ca02e441e8937125606cc044814f09b2038494b964c896b070c81e80c705be01940db88dd112e053c42e86bd1be61ccc25a884c91bb019405c80c705be2684428868511b9225e0db80650b5a13d406382df0646241c42e86850d7a18d4399872b1b021c0c37181271c6e180414f82a9112d241e0db80650172031c16f8323038a070c04488dd22ba3e5c2d28f9f1f121a2414c89ad10b6225a482c0c7062e102403280b9064622244178893110221d42788635029e06cc9b185ad0d0a067c39581270dc6180414f82a910d9240e11c88ff8636031a47bc239063523ae06381c52a2a4e8a19ec6e1168a0cf443e48958a32581238fc1c311d6595c38f889491eb1c0c1028e36912b23ac2938025078623d4400887d110221d44498065018e0b7c34293832c621ccc396876b0f764efc9de888907ba0f6c204889510e123d6b2b80c70a32005c185830f168a1b8447a887d0e8a0cf247ac239104a23b603281c312c6243c4d48595011a07747cc48eb80ca0854b1948e980ca4eb49c986c7122a1f1c3f048e78d2e4b62472c057292d) (q (ReplayFast.packedGroup 6 0xa5e01181f6852b0a440ec429383fe1662122c54f06fd090e23b83708433375429a939506b906e605d85a90b1e1fe20d0c7e90e521f943c4835283273fa40fe910e82a317cc2f8852c81a70ff4a65401f803e034c415410b8dce5792069c01f0216235c00f80c701a606dc0d98937061e2172069c01f00ca085406380d3122a10241868309047e268442e814f1126022449b80c705be064c39986db02a1064e06382df2c621a242b389ac82a305bc26a86f881a7007c44980c701a605340a8885d13420c3ca52819281a701940ee80b9038606843ce8065064607140d1812701a60a8c47940d38386034c14982992139068603281dd018e0b7c38487250337087432f88d281a7031c16f8065064607140e182bf21361c940d1829521b1007e00f80d300ca085411f80d3104a20042c7868300ca16ac0858805018e0b7c18488091a2e0682069c23901a6204cb2b81b881a708e4405868501a6031c16f93d718121ffc35e88971041007e0cd810b01a6031c16f8065003e08e410c830f0616234443388c1042e302446742198472066c08580d3018e019468b82190612090c341888d10aa243c0d9808927522ccc6b64243848a3024121424580ca02e406382df064613c431a8245111a20bc43885ab0366053c14f928d052e1c0c352881f0f650a5e06382df052d0a7e06382df0e3a0a5e3ef92ec848b019412288e3029e163cb26890f2a3e1b52122c0c705be019442a82171075090e06382df00ca266c48588890b56163c0d04219818e2344433831910661a0c2c7840911c6233a00fc01f0325078608f8148803f066c06980c705be009400b93d7181202a400f8875105e22240dec1b70d0a225c19a40f7909a1cb200fcc0927ae16c406382df003e14840de885f107a24ac0d98089029e1364b2686d50f2a4d5c1d380f712661a0412741bd818e0c5c16f81c5038606dc34283350e5a1eec0de885103c22334326814b0c660b720f0c0c705be137c37c41bd836e1a1406382df066a1ccc39486930b6207140e18635037a0b7433881e11be6238c41f41e1836e031c16f81c50386162c81e85670ad21edc15280db22ba21644208837072a567a0dec14b034e13fc21184cf074e12ea0cdd657037a066c0c981b9968a031c28c80250a4e005c2b483631f220f1420494a5062d066e11c8b452cae042c0638065038606e4965843903364cd41878866837b042c06382df00ca231443e81bd04720c2418781b911fa211431b814d140d06f60328215047e15a40e19657168a21f499a8519002e0d8c49d81d10722176a0dcc10b11a21464293859b00ca0854063888d2cae08fc18488ec8337042c063819310660c24032882f268a20ea085c19b038a042c11c85670372227c158931511e106e614782ad053d042e0dc81bd2cae042c7d741bd837a4f5c0cd41b983c206f40cd810b018e07149d188eb030206e20f0c085037a066c1338239043207840cd93d716890866334888683c3066c012852703164e8c274850110260f1446d41bd8336099c48141b981b653e20cdc1b90336042c06381c503260ce40de802b222e415c0f08271062a0cf20f0c1c50386445c7a8886d048621c20dec025002e02a4085819b048a099c06385190a4e167418c82b720ae45dc0de8fae83730a3c0cd81b90216019429581c50a32149c29081c310b654bc12282a50546077433881a505ba218a0cdc1b90a56071428c85270a42070c0cd828f263a0a941518671034a0b7443183572a5d066e0dc810b00ca078410c819b05da223210cc0650a561464293852105da54ba0cdc56b03c20adc10c819b052d0d5e085806505db07741ab429784ce031c28c8527063216741768892833701942d58683052e1ef438192cd03ba21b4121819a852f1a0c03285ab0052007c0128017280a17142c78878833718dc06382df00ca1c0c38e87b305820a5c0cd9412853f23c4155893283c30f1c0328219018e0b7c10a823f111a21c40f0830b105e224c0d9814f0d060a7a1e3c5190a4e0f1c2ce82ed85da062cb2b43c78a320094293801701521674176c10b06ae0bb40fe8347840a4262176c10b038a0f1c7d141b983720ab4158889f113a031c19c810b00ca146401285270386005c1ab81dd1046226446c82ed015216746ee85270f7206e4156889d02160d5c10c81c5068e0f1c82481ff22710f1e085826d04d63fc418a8f8286af07140e190df04d6410a1a3c1c3010a036c99a4315818e009400b88de8373042c18a821900ca08540e2911720ae09c411f8267038a06e498a80c705be2234436882f0d0e090c0d981e108ea224a0dcc619038a4c540dc43158216031c0e280250386005c88b90571ea209c4054817d201909160e190ea8433031c16f8065064607140e188250b5608644138687048a20842788315100e0a9415186010ce2069416e88090c72054440093f111a50c561228821104a0864413868700ca16ac08580c705be085401281c3002e0ab43028e27101208fc400830b01523d42122c219104e1024404810b038a4c5440382ad0486445a10cc10b04ce00a400b8219095e247c0a481250292031c29580290302492c3d8421990420864257824485db019410a802b047d091642d88070216031c16f891f0fda15ac404880f1f6e1c843c4924b102e207424982348433099c0148017095e) (ReplayFast.packedGroup 6 0x21c62348870903b472c40e9016927b251449e46518ca2102a424c08110911af635e916a90ab0f348f78fd907ae47021e6c3cd10a920ce2328833238d25164a283df07ca45424a3cccd060a2b52389c6810e2522ceaa388b2901f203c1558c648df32fa437c8bfc928b45a48a583eb22cd250e8e791e7070e3d824a0c3d522c124fe8a2913d07c244ea49ed173229e0f848b3493b820206c2454c0c7115124de011815d257919866068ce7190e33a43308c5e92671a1473f428b83a60a2a497c5230b0a225c33e46218c061882482caa517f60bfc60d4855920a46dc42a492d96a62dbc1588b2692572dbc5a982af1675249609a84a9028d1846308867c92431edc4878913966a244c592491da98a383a487c90f2a662d8248dc07f078112de04d80a1005911c625b847092335944994491795160bfc5ce491585ca315a489c2ff14e924465b882ff14f9243e17c82f7151924363018689066237b4310490b8b5a0b2498a4643871641a20adc15302b5185e9fe84570c8516be28d85230c2e16ba484c551107d241e5b88b5314fa45745b54905a38246dc7e1490386022a8c17e8ab485c70b8c17d8ac489af115c1c443e789ae1fe20f3c1e703a50f361f383cd07be3ef226bc4d726b1020e041815302ba0c5a480c327036107ee0fd8ee691ff010ca5548fd80664ffa425c17d10960c6a47cc057026a0dfa46cc8d92065237646e81ff0412427a0fdc1fb1e0123d6870904b03fe451216ec3170636094c16e48f391e63b541018eda91e707fc1048ef891e3099c2fc484b84f6212a100cfb916720804103904091df3f6c8448207232d056e0ad831691db3dec1048fb491d7144428e85f490eb21d445848e98722573a0fdc1fb1e59235e1c888d691bf237c1c8839521f5237e77d838f1dfd15d68d0910a80df15d403748dda056080c816406f80de1054921926291b743a40fd914491b3428c0fd90b891af0134afa48d3a1f241ac0ff91c291a33ce41c591ae919f22347dc48958b0a07ca446c88d112a2b041788ada9193161433e48c59d6e3b641058f209183081c7d648bf8412082c7d248b9a0a23ea41059168915b3ecc1ee917a913f3b941058ec0913b580c44e82052c1122767b981ff1f1d226e8b78c6f20a5226609a861691130b3c44483270aa22224166800c8163568405842eb911a0baa44bc54d0c2d225617182fd1599224e57c8c7f05e232ea446c2fb060e0bbc642488983e607c428d9568910f221c65882f118f9221e17e82e3191d0a2eb2893b905150c0617a830106062b6a35ec6bd20410a9630982a4910701f4a6a48818822139c71f487980fa07da43ac043029121ce051809d0a85209629a94c9213118f616e863d104921c640e902680bf523443994f900be5234439838729f121b609088ac89af010c26b458b8b1e162a318c6770cda18c2320c63d0c820062433c80b1e41218e193867d106316bc418485fa9d241c242ec8b910ba3ce41c78f5490bb0e4c1ca91c290b718f416e4859a2a23c841c3915890ab0f2c7e845778aee1672167c585059d214607e86448c87190ca7340b1aafa02c2167c2cf03e521362f3930090970b7418b48478772108a422c487083a06c2420c089156120fe472837c907b1814a24483b8c2619f241bc8e506f120ce2378476906318f42964611a7821844296482b8d02238a413ca2714ba0abc50848258c8214b2411cfcb1f8e0e1c76248158a362052410c4671fbd207e9f29300903b11b423591ce8c27184c307852c90370854032832b03d20b342f581b0902f07dc29182648b07160c33e48158a46185a409c67d05ba4ee430b47b78f6e204c79383831e49204e1c5839122f11ec63d88fb0901f31641568cae901745441c89168901306ac2d28140900f16d4450861503ed201689e8f11072244ea243c057090d200677b90e50722438a3ffc08f011a26ea3fec089159d1fe609f81b08fdb49547c8451f80ea147c0f840a980e602a23e6c7ed0f991c8e3fc8723159d1fe617e82fb15d11f863f082fd05f62c123f6c2fd1c311f86666830715a900c635980308f9b26e41838a2c8b4714f42d147b7a30a3ca41c3917c8f630e4475c4765a0ba105482d4723860e32c2390c0f900591c7e0a78635049d1c462a094308e1f283451d82af14411c26a698b21164a1be615782308dc30c6ca7a82888da709dc84a46bd84ee422a04bc097038d1ad6323920a8d4314cc814469d80721c42333cca5086632b2326ce0b0f9a1ad2322d3b904c117f62fe86451f9207f4881464583fe082c7ca460ba19e42cc32390cc8c134224843864720bd181e1388277222517f67bc9079040a40ea0adc15d02b600b22fdc6310c120982243c48726c10f1603f83c48bb722a407345ad865204cc0d8421b8b56086a2d2c119024203322cfcf2f01b646622cdcd7520cd162e0a78683060e13648cd934f2509148616387f48a33137c97b44fd89be1552275c1352b4d0d7629a835c8977033411444b5827a115a255d269295512969e385e3094a17ea250c3d311f111de813902308c6405a204c3c716da2d8c2c68b70878f53b467285951a210ebe0a68637049d0036472837a800b0034002809286e314241d743578bca35ea1a9c40327350cf62ad852c862b00cc9f792af05310bb610583ef2b950afe22f829f87261a9a14cc0332911)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214411784550b2f23dc96982d5243e1c24118888d0f6e2f9a22ac075125e07d20c7c18f27ae4e249d085d50b7e115440285f90fe65084440915b0b2d2206205888127763682402c18f08aa175420583c927124e842df8267100a0b7c488889d0472321c5b38b6916a624345b749118242368497c85a510352016133818f27ae0f249c485d50b7e4b4c45f87e1190e2d4c4888b068fc3175459144558baa102c2eb84ff09ce4e249d085d10b7e4c249c89441135a10949bb95d31c7e334444e8b390b2d063e9eb85d70a024e249d0823b1c72508422a9251031d115604283c9027e31f452182670312044c6c28e7528ed063e9d085d709fe139c11d93d7013211549c485d128824ddc6688c430c8a23dc969921f165a063c3f088049887175c2e8828d05124ee462182649673219c40085731671123e11d85bf091e321c5b14c91901e2f9c11849fd9b6a37d474489fd1c45321e40094f30392219a640c80904512ce6b0594f310ce254459c4c7f901e303262ccb3718b12f9e5f382af17f52ca65948b7b05622d5263ec099243931e60ff880098df09a41464099802a0262632c64304122346468838307223d0a321cc650c863b72632c38307223b7a62cc1f903a217f401a927b0d661d0ca5c834697c7029c04f85ea948b04fc521d57d0f91286e8b58faf22ee454c79190af01b6235a3ffc7ff25dd25ae1be883f0036058a443c88716a62d1c1738b708e471c8c4b54a0f937e296426c8a5e8fff1ffc6d641159496290450d8a0f148604545224adb9b3235fc5a28d82942f2f8c7ab493d87c647fc233901e90e3142c56d4863836e567a314cf230726454a069c5570abe0f24349823b0ba208bcb058945127a123c43880af01a6368449f862910c64ddc146891c930b219ca79820b142e3e9a22cd37708b20a346688985228d315e1c18ecc9887225c16592e098330744a3b834685d70bac48e43d9a5320f624c3d30119a11ff63fe8a2091e7108c4c380cf06f9143e342850e83f723cc0fd4be387063d1259bcb3726692d162b98ada942f0e4475b477f8efe3a024bed59d142e26e2482c97d12092ce675b8fa71f1e00d42b98d9a966f07441c881f8966701ec0d84b23881625061178da087b32c8c1ec83eb12812c8e8a8917307a6458a2cbd17721d6454c79185971f5d218e11d801f10c619c49e548f5a29651dc82848c1a09a4542314c8c10c5223d2583d04b28ee44ea1ecd14f07b24522055d57d0155063e0c78c1095f344948b84adb8a66520c0e74acd9e1e09ac7744ac7850a50a4146448f8792123cb05817f1279123e4a2848f2c1525164a291512bae452a560d14d2b96414a527c3610291264614085f8811f2644047808d137d264657580891481263e334884a902b02ec9e14695932245c2243c0471161109e2438426846708cc4c7869500560b3c0f99565102928464d68424941b05f406388c2940f099c18d49fd8ae625424d7c339059e19f22bfc52d112e15fa4d6c54f107d07b60f68228933324bc0f9498982fa02ba154c13d06ee46b42a982a891df16ec4774575931215d410481ff21e526264cc909291df034411448db83d623ba1a3cf83068e410a314c203041240d2311c5390c4618a42bb44b5896a5132460c8db20a922fe45f8989118241524d5d4ef196d26a60d38228934f03f413249a582c623924d1c2d102c52686023963a917f262445f8b22933f398ca3248e38b1e1a0c471499d8e621f0c4ca46078c0e40224cdc2232ae9266681f820320c126562c785c693270c0c2c787812592171a4c8ce1f2129263e34a833a931b03f413149899f4a412c1059144930f16cc20f4981ab5232ea170c2e105f232424a3c34d128e30024bec98119620c1456748718312074c1f183ef1d112076438881c8b1711142c545158a4614524b1c97d12c63204666498185f20bdc574497793020df20c7cc1518362fec6098aa5088a063a440c88108151f763ee8a4f12ed25f664b896292ef31e48e683e91f852156afb9072879b0f3442a897d12ed23be06685c891db23bc476820b041a417a100cf6f040126166598d2505f2307a4c1c7e1171a2d6417f8a8293034b5c2a8497f8aba494a4bec3ed1f9925ee047821092cf1a046b2493bac9a4dfc9aa483382f606c207ec0fd127511de96e883308ed240634785f884bf52b42918d768203040407e890104bd160e4b394b88aff15fc2c14979897a11524bbcfbf07b646ca4bac975087210ac4fe4975940a10b46174973981a557c6114971860e0bec605496992d236824b7c65f271525ae4888b5290770ca441d44d18b0a13424b4d3bb24a9259e93a8e80902b205433e46518ca210424b2c4632419258e5638b0505ce2b5228ac5150b3925861c6927a8043125401041a189a606820cfc1b5033d165e1f78596921f5584a6843018602243a428c1ad10a1103e21d840e852714cc149495f8d0e501a424c42f29f9161e2c3884892bb04ccad0495b80824fba263c3fd098d0dce24f8372815b06cc056495989e630624abc1b320d9067e278819e8b2f15cc2cb48cd85f623324aac4d51cd1254e3408d6e92a3082c583494f85e6594a16ed53105b925368a6927322bd252e8b28fab07a2457a13cc2792019252648b8b5e8fdb0f243f6486990d247247f083e3240525164a283e11c2525168b183cb22d1) (ReplayFast.packedGroup 6 0x29742198d5893fb09cc8a949f384ea3aa490f48078386201a0dcc6830371190e32194d8936f4dec13a481d89222072174c2e9298907b618592fa819303240f642278b02089a390c1c50e41020e00d808283c719740f142bd863e0af24d4c6810c35204e193881292b306cc9b740ad864602b2497c581125d201e40395748e3f136438f44ab808612aa0dcc43303710c861908958908b0c94a5546798cf22112306c60d2609211e42385ed86ea231a1bfc84706fd025e01c809685eb266c33e42e985ea0ba41818c8484bb03e4a6685ed04b90b8e1718fd2934b022c4eb4297852e19f24bfc97f11dd1dc642a87712bf1089e1139524878b0f145998bf685cf415cae5915284f3309c5fe82e717e509d613c89a520ce09d47f84279a28e09e482b49a584ee09cc808499981b60b924bbcabd16060abc56a46118c223d822cdc59b04612596457814692835774564843b05cb56b44db8a1f05ca271a490c9a927651fee33187fa923313bc27d4911883e19b427f490d9ace11146b1459f8b3e3eea484c8e10e6516de21184210b6e0df20c3c2c9030d234652d842f1499233e4dd8ae508662b7a0dfca1f14ca28540df8a6a885310d4214843714a1231e065842491230c9c12e4847805a032c4234837a90a20da440c03300b921c60c4887107060e446c64871831239d46c8485fa306462c1c38f2e8907036c6de40018002120c21f47e18c061f82428c32927724a2c21141e783ce00b2426c035007e3b1a41dc48108ad161e97486790b0d20866568d1105fe2b92065c0cb118d205607e8d3c8287050c402c17903611fb660b89f9087230323f0c6872b8a48ca3dac43914651ec65138a5f05fe26fa19fc33f068a46f23b8d37d218516be2d791a68bdb17b49e546f9960210ec4df46cb947a34442198cf48c7728f421c8d108c2710cc66145e7a0ce572c8c1457fa12e15fc83945978bce4c0a20bc4170b2d18467ad8f3a882f105c4b291ca8b5f468c23491828b0f04d4245866b0b0d165e90991cf08be483a2c3c6710cee18422bfc463211d133692781d8878b15ec1e2410182020982169c8a702810a5e2c282d3052e34f222cc63b0999034e2b380d2853b116414e82b1055631d22bccb67194e337c5198cff102a33aa2a6d5a519b5123e22a8f6a88b30a7462d82ad199511564108fc6835f069c0d789088883328c67382b118190b8e17195d515a10cae4bb801b003a269216ecab9055e2b9a14ec23118020abc5f5407980f21fe2006c8e503620034065802c851710dc1a888908467317c65182af19cd079e2f58058831f184c9b240d3831e175c27f81e701a61b2c9c493a10baa08ec2fc8a1b046608e46358b29166e0722119c5d5031e175c27f81e701a61b2c2fc8a1b27124e8411c8e5904663e444b4855d0986381c4d64233a712175c0698239031e13fc0f386cb274217542e8823b165207242ab89412c3a23b463287b68393328c66f8a2f19ce33840108c0c81a708cc2eb81e70ba2510448c93a127124c244d692510baa034c50d81c918d63162069c23324a2175c2e881e702822144097944112324e849c49309135a063c27f85d5047602bc0c193cf25a6487c118828b01a607244f98be7086e3bf2145c23105ba1162119c5d127424e24a20829d0bae13fc2c38141025e213492881e710a2246498489ad031e175414587ed143608bc4cc8e7309de08cc63f94910df10b765fe82af17d10a2e2eb85d1125e08bc9cc41e7a742175c28084ff0882047c11d85d1031e0a2c13393890baa007c27781e7065608e42af85570c761154635848f166e29844e98b5514fe2df416e82ff2332167c3d8448f96c61ffc0e894771f05115644e848e8657046408f813f0bae174411c822f1b420cac0f98d05062e148ca1b432b864e213473941e784ce08ec140937704d24b4c1958329064e06240f3852303e6233c3ff848f14c20d4447b44418bae1744a209251028204bc9bb8c42851713fc04280af0306047c1458c6e853b4c249c88a10831f175c27f84e727ae0f249c493a10baa08ec22a8597020e063c2fc87f32842220462c829d04720c6c490429d94fa2dc45b58b2713a20a745b741c984721c220c7c597020e11542eb84ff09ce4f5c1e484cf27124e842ea85d10476007c2df826702321f840c78329262a4d94129824104f619c42a6896b0402157c41d856f03921104a6c887123b91106321887111a1072653e8b71168e38244e8418f8ba24e8422a85970fc2099c2eb84ff09ce1754205818f27ae0f249c4823b003e16fc11c855f0aae15fc13d8281062e0adc2d7863d0af2104c4028b370f6a110488481c92415110628581c70dde1dc4220885f039247441c88f6290bf217c7c980db1df5217e1c88f028f6b2cdc42f94c9208615cca4787b5248e4bcc7bd8f7707223aba47bcb3f17160abc5ac4805983224aa2bfc2670476007c2df8201125620149bb857f27720a12402c18928fa27f41c88ada8b2f11540c793d70bae4e249d085d50ba24c24a209251028226b49bb812f1102310c428859688ab4f5c1e485d709fe14049c493a10baa08ec2df80851c720ff4a108455027e31f45218267064a0c9c0c481131baa0c5c29a94770dd61edc73a86fb111a36649378d8e88ab4e842eb823b27ae02649c48e392842063c2e89309288249440a093771886)) (q (ReplayFast.packedGroup 6 0x47c02f81ad047602c406380a5013612dcac7941f0742028a052c0b1018e00040508117023e017c0d6832706520c9411d80d501360214052943f096e012cac785a104aa18bc08989b711fa361c0fd891c8163017c050800102fa4a92051c62d03110286a20805e81374a9402fc001082e028402f811f0145017e0008417013602840a4805f018e150a02fc001082e060c0bd80a50162514404d80a1047603549c881410a861de40988527038a14acb1594212b6e207c3168477051218bc02f40b1882e000405880c702fa0ae2058c001082e026c05280a111860b4c2a180b1018612aa20ccc39187a163460f4417800208ec06a8419023e047408b95bb25724d642ed8147082e525497f81c30a564cb473885172c5615dc20887dd09ae17f443e4517ab764c7a26bc1c317d51066add81408147045c0514417830222a440240a3941a12ac93f88a880030004a0f80a287cf0f9c84a40a389ae145c4d084d70a2e000411d8877028e48b4925812f026656ec59c8043046e147c0e292270e42028c03b85b72c26115c2b283b104ca56dc20c887109de105a28fc0010a3e584c11d85518aca09a228fc001028e08dc09795bb243a21dc91688a525ca0a1428f891f1095147e0008147046e04bcadd921d10ee492c59c8133245a08ecb1585651c0221b4051881f00ee16dc4388af92bd224aca8485910465145e000814889af00040a395bb0ac6135c1b384fa89af00040a395bb0ab605240218877074a23e426b85170e41135e000855b028e0e9447c922d2b76052447f823710ee135c14080c710da145e39d866d0a01135e00081472b7648b40a488ff10ee22949728285131e1402259c65d0c3912a620883be894f135c144443f893220f21f3d5fd20e509362a8837c80bf017c46541898aca4ca2080d1d11ec60e1c8f440e58c86284c8ad8acd04d60e4489040c192aa2e52000c0c10002039425484a70311039600080c1045a4e6428d943f01ca040409f807526d2229425683772b1d040611b81010182000403a899b287e08b428b925882030304000824d02020a0c14685e5045a4e6428985f482030934060800126124944072822d2732147c2918100849b0304000831b045a50bc9cc8d7d1cc5062611d83b1045a4e62000c0c101ca0214248823b01aa128c25684af02b61594b1583b1046e189c021813f260612cc3dc82690e460624317875f04ce04641f3957d079221b43e7824d0096563c1bb87ef0826302421f8001120e1db40fd924904f60a8c42c857f10e60ff48218e031dc112ce24880c101ca128c25684af02b608ec11b8627027e58ac2b2826903121d7c259957d2b1e21b2259c0c1047612b42578565046e09a4072815b0922128c31381890ebe04646d894210a9e55bc604896b096618423afc327062e50da308c4ad094636c406094212ade30241e4823b095e153c2b6804b08261244072815b046e189c2b282690312046413383b10f7218bc981808501aa25ac42282b70c2215fc1fe8771130e48ec47e8f030ebe3d324c3c267247621ce47e81ff1e051dc63178f63072223f48384611847603543b88b3318e618442c7880f999a31dc1578d5c8c23184495f83911dcd184647e82191e7115fe2bf86108ee32e345ac8b8722ba2a0a313c23b076258ac2b2808503a649440a08873103e04bcadb862704d21c8c31788590ee2203c4c34859994e318457095d919f9189e11d83b12c5621ccadb808503a64c244d68141025e1594928881f01aa190c5fb826704d218bc3138c4310b257e2621c8f710ce31cc21a859123b9219e6348d23055e32ca313c867130e189c60ccb8d16ea16345c44bf78636240c3db457f91fa15fa5f4cca718c20abc67e4be79a2632c41578c6691a72cec5a98b6f14fa20f45b8487197ce329c6308cfd055e251242cd0c3009a23f2422c62f10b2422c6ea86ef0d6222047ab4189808623fc42287f303125084438424d90b25394a3b8ee28313021447f824d06520c9c0c4811307920c6c4db947690b3234c8358f351b4642f2412d50f051918be41292b68c4f31e442c415b874658f2073d10903fe422a062c5411bc9030611d80e7018a12b425780c107625492060c4ad2b764e840ad84af01ce030c0608141257208ec99685652c560ec44368e710f7208ec06a865107863e4458385fd17d115de29b86270c5e15da5f5cbeb08221f7443e4bf38a463aa25f5cc6b17d307e40e8882529c92f9e66f8d151a4234744248d2296f7083476d47ef8fde51dc9418f388fdf3b9c3f79070902f148c1e1407d80fa03f41688816921701f41688dbf131917a61008b0686774c549b2866b0bd2242c19d4b3f870e4062481c30112052ce6a1083848147027405185ea9667219c11e83912099244e79c81ff1df5240e4818912964707cc28d84848bfb07e40e883870bf9246e261891a915b08a4477958a906f22b4a61415ba6b24a9441b405980b2056a4d1c3290b5a03f44d14917922e0bf417d8b10934701f44d1497b8b2a25ea583cb7716f62d8c5bc884916e526060ff8f9a85c30b844c04adb83fe43b2564c3e11d8525c606d8000920725c4481482b999633345138cc710562b52499c2fd1265224617e938a8c8b22443224a61829a0c822f6c08916210076008801d0bd9270626989c0943709141d245a5835616940a24a119a6a) (ReplayFast.packedGroup 6 0xf24824913107ee0fe40014031802e3ffc018912b00a6448429d94510e8a0e8c0098015226a11ac230913704be44ca029d0a7009a41247ff913107221e5c2379663226e0f841f184bd22721d1c7d14031a14e01348249131006244841c883cb2cc500c6853804d1ffe44c4a2882550702449c93180310e9d005e7ff9131214e4124029801722563c3c026852b224214ec1cf836324ba3e8c06d83d100ba082c0fe91391b66437a1b1c39f0a7644ac1b192e31f450d8e1e4853b214e0134824913101b6017410581fd2272437c2ea8e9e802f3c3c00b83c900a63ffc89890490a56448429d839f073a0fdc001c3f51f4644e489b80db0a66082c001401780a644c485390491c7a3c3c026852b224214ec1cf839d06c63e8c00b80db0b9e44e4299820b0fc60e542bf452ba14e01348248fff226214d41c88e15222d017601e869d0d6e1ab402e4053a24e41247ff852b0baa44e429990a700a644c482491171e1e0e2c70a452ba24e41247ff9131214e14ac89091171e1e09dc1c5829926fa1aac299869b2272498c6d5912a8a5741247ff803d226214d41c1835b0e861bc4295457fa8a644d2295d443222d149e1c88de088f3000408b809888e7000452244718d7649da213c001047d101e4358407268d0e761fc925c873718b41344399883e108c1ce9366872f1a2430e436d809a054a0c3c1872926098a0c3c1870319066685081ff2181001e003829281af066406b816e865306ac21342c5934a2dd20e2c1c51a55058e1848162846b0ac430e414b8cce288206ec73b1506052c544938914fa1a4c06e8499046a2a0429382c514fe4bc427f84a309ce2a14543860306d6111423c878b0eaa0e62162ca8302962a249c48a7d06a20f2411a8a810a4e0374a288f34846b052c544938914fa00044d882c514fe10dc162823514fd0b16541814b15124bc42518a850c061a4c27f84cf271229f424c8c09150e2a3422286810c36095e3eb878d0e52095a11aca8302962a2497884a3150a180c9c48a7d0932176c06e8a8302962a249c48a7d046a0d4497884a3150a00044d881b70e6e038c539819d27760da43c28396846b0d4436187530735052e54180dd000226c42c28235065229fc1b68a7b2c2a2a2c2388a7d06a21264033839b0fee591415882af0ea21d4c5408a7314ea29dc38e87c101a216b4114962d02964c540ed865f0482094c1628a7886db14ac39d868715061a5c1948a7f046a03742e587c10ea60db498b8a7c86db0d4424c839a86530ca4b0a8a8b0d0e11ca194c32914f62a0c32f85a90b562a045398c092776494cb0a92bb25a2394c5438369074e2a2c24884cf150a11141b6447395060ca453d876314fa08d406e80011362172c3e087c70ea61ca43b59615151612641cc83690afe2a0405d933308e62a122bfca830b0a4b44729841f151a133c2bf44738ea61f441cc861b06d21804624432988e229f400089b1046a2a0c06e85852c2a2a2c24c80670fee59141578a8114e629dc60480d10452268c98a4235950600044d8843b14fa1d8c53d81b70e410376308832915122a0c06e847114fa58545458a8d12be1f543e1823514fe16342e3423592be1f5c3c1878d093211cc11a8a770c4f4d9433584fe846b08d49c28a8718122a02239c4e708e62a1c083823524a229da239c4cf09ce189c239447195064e84542887f14ee11c494d8a8a88e312543b18001136211c453d476784f64c52033c067054d0ca654180dd06522a323afc36101a50ca69d083290e775854545432995064e2453e8a85092608e453d8685000226c4301941514ea0ca4540836b045e29cc9c695050ecd0ca6541938914fa2a142498693000226c42c2882f25e213fc1948a7708e30abcb2743298652494408c81210196231c3fc8e5109864c54129832a81bb00044d880dd2c2a2a2c3908a890d264e2497884ff14fa124425184cf0722149c21b8a85150229fc11c8c0914f62a1c344844508e2501a390d615151600044d8843b086629f4540876306e629ec5428603092a37ac157887f14ed19be18c827b24a1189e2228a868a5716ac2954585ac2a2a2c1aa8a7d0b0a125c308d3a1150916162c28a890b622a0411d89b106aa29f42d3867727422a1461286108b0b1614b0a8a8b06aa29f42d386772c5a1f1c3b580011362189c4249471150a0da4624458586aa29f42938a810b622a2421d85848a4f10c421785268cb34dcc39986c70ed653840704627950216ec53983230b622a24343866d0b4e19dc98b95b114fa2a1424b962d09e6180c3e0924d0fa2222c9b28a7705360ab453d8a75124e29e431b8a8c8c234d9453b45db847229ea2bfc57f1509161600089b08aff0e9c1da8a870c6a4c92295c22b14e5149e544823b13610bd693282f48a3f00ec32c93b48a2f37c49b144ddab7a223a085c6f302150fae1f58f7489af4534a3b9052890f121c0a444b7a6024c0c07f814482a700cc7064079838617ac25b402d823a045c0e1802d02a601e225bc1f703ea03349ed44ab94760224573441799ca28bc2198cdc864f33ac2198a3285a733ec6538ceb0bbe28ca0e2c86f1f8d02964d58595014906b62c281f483130d448e24113922e336c1838ad88187422c905820b1fb902c633794f0814b164466c40a1951213745c4409baa6e2d7202fd45d16c1000600080a1022e))) (q (q (ReplayFast.packedGroup 6 0xc1497b46d99ab6354c26c814f0db6192eb268b888a2b136431a85150c960bfc07b448b831600044df8a4d14be30245078a59029e18d436c8a5706e6128c729813514661404325866b0e66122c39496548db3000452d89e90b560c8c52f961514ba1a040c589bf032a180c37286e30fa21cac36c8a330ec61cde9b18a268db3000452d961512be2972325d3630a2912ce48084fe858b12cc325408f811e0b1406e4599a76e07621a1c34300da397a262c53326f9074ea0c81d2895314d401d81cb0dde1d043e982ed07de1bac37d86bb0dce491c6de84c51085074e0e984a8898b06cc1f7926d295e314c421859909be1a0c8c686d9280912a695284a883a7021426281d28407080caf74721890225e40118da68e271c4c1c88b3e8e27315c76746c587221eb2361ca0f138e135453542038406082456d4203a072080c82c46a1aaca0c9233eceaf16f63b9a194cda11a0a2254ab283290cf91a362d5821e89671954259466780f6032c1e1463984fa38ea005d42d001623f2308c001015d0e761e483458002532a012c025073907061a281c08a9716042a54473898a11ca1f5c3e107d5183e183897a8b6b131445243298cee0ca2064c5b501910af6262926885770aec15e45b38b6623ca300c60f10a1173e1f7893c864b0c944d7459babd63d7a2c2c4c514850b862a7961c84f30b8413c44cd899a3a022bec439085a33c2154c2a9189915ce31a87128ae333bc0fa43df808e1b121e5c3e107be0f2c8fc433d8ac60cf2290c6870d06344a230c68308c1058e18781628913122c244855306f5039e073920a8a2b332421d8a26894307fc875440793f2022455243ffa0a224a48a543dd996e34b41578c6c862b3fc425083dd204a0ffc8148515202e101c7688ff5201a1acc026874311760c543a6826b0712207480e8daf000512861ee90250a2a405c1c98ed0880f148476894891fe90f7681083ff2052145480b859b0a424b0c39c869b080e40741ee83a12036498c7fa43dd9bc6145480b90210b360ffc81484a11fe20bb47b581ff1ff601d44cd82092022213c92c83e128ee0f741d8900d0ae25192290c515202e01047f844a187fe40a428a901720420f842cd85ce880f0ffc8148515202e40841f0859b1fe2572c80683ff2052145480b83e10b363fc4a3b81ff0b090ffe28a90172042166c7f88ed1201a1484a5c94770e72099c13a826b2492000c1ff8f6b002e3fd21ffc515202e0f7420390270b420ffc80e85730b9a0b1c7fd84a1020a408a2b9c515202e15f43fa8ffb0942408a290c3dd0792168228aced10ae60e7c80d804f074640941c0900d1fe200cc4b086ab0d5a1a6c374851520521a84af2815304ce09d413581ff00063fec2908ff50486408a28ac5150ae740840a4800128a20f247688de3201a4e44984963b008a3dac06d9615094616b44d6901b009e0e2c2b9870f203a17ee1fa92d08bb72c24954457380da00bc06d836f29c50f761ee80d28ae309ac163800287bb176c7b585731ff6175481485bf045e368480e83dd0ae225447f845db8ae63fec117807503ea144c2b492e28ae740842ea90290ae63b442df85db1ed63fc40ff8811079215a49cd45db8baa40a42b98ed10b7e0fa410288111fe1173eae58ff08b370e44768458584ea09ac7fd877b000515de13580028a2b3b441c085d520423fc47fa82990d561acc34d87430a2a405ca5c83c907964a4c80e4515870236ac1cf901d24c6406a1b8c537287615b21b7d2490d36013c20a837106dd0a8e47793c9115907060e09444827304e415141e58ae601a40f244c5898a0004a1544c58ad2268406944a981a650aa178c62d0aa10ba61188bef055e302a16ac5372c4215dc2b641ed85d22fe448e82f105fa2fc2041c083095e0522041c1ed095e04742bf84c5023e000400f922d244a492c16a8617061605f404185670c8215ac2c288ef126e26842918515095107b6257811d0afe131403a81e903da16160008567047d15fe000801f1161131608f8117095e055c000801f03021a44b2184c505aa109c08e8001003e07a445842d582ae097416a44c58d1a131416c92270bf5089e20f8227084115e600089d68a97088c2a54287850e166a2a4c549041608247c24549a172081c7c64039807207f4705452b84ce507413a44c78b1e1a1c17886370a9111862d5858f0f350e7629688a101910c7e18f84d50c7213c44cb43638d160c741578605281a0a9a12fca3319be33ac216857884ab32c46558967159d02ae011801303d212ea048c001027e02aa029c27727a900c629c9472800700040018031224d005e1f180db11d1000e8538f0f009a4124019800322620e2c00b91210a76014c03086ab0d5a1a6c37492632256392c90c9139290e3e8a029c017224214ec78791310716412401990a701b63e8ca4486ab0d36498c90c912a802f3c3c898838b214e013482480030a6a005a018d0a71e1e01348248003226200c489085350722005e00b8e048063000c29d839f1bc9005e89883df07960f8c89b912b098e3e8a001cf0f2262429c824804d00620f2400191210722598a001c0310792429c02690491ffe44c4001912b002e44dc20184011f4644e406d820b00b9005e7ff8031000644ac1e490a7009a412400b803d226211ac89a815b1f46036c036816701221adc35688808007) (ReplayFast.packedGroup 6 0xd0e0e99650866f074cb1c432b83a652aa193c1d30ef10c860e994a8863b074c9dc42bf83a6497a07ac1d301e906c60e981b085071a4c134c4e709fd09665198b6701122b820e1cd531ab633248ae8b00835344ec8a0904b1e220afc89f4151855e2ae2053c27f246901e60008075063a540c134831d02a2000403c8075029255ec06984ad0aa101e6134831d02a235f4a328075014e01e41868259050505460e98075038617cc0a88be30106047c403814509a207da0a8d64300024c2c0a4862b0c4a074c0a88581119105460e985f30be201d40e181f502a222840d48297109e0a0a18ec0010bf22a84a328083261618b40a44269800201d40e180af10ea18b413485f90a461854a324305809e381217bc46f06290b861188b2716622cac4248b2e854302ec618425184a22db2137cb4701122b0a128c08915c908d60099244844f020c189405f911a017a10fc1b70b5202ec32c82a680bf037448a805e840b19c441841a3913e3d720cfc001144505b621d842f147d04b632e861a81ef074c31140f184de3a52077c3eb23e20f4c90340eba776368411340df87f21dba06bc0d701be419c10591a881bf081c106909881af3e0c7f482091f7502fe0e98570815b02b405f8be505fe2fba05fc30505ee3172056cab7153e0be455f4087a6c61cb43dd86de80a30144699843b19d5014621980ea803b0004b0a801d2746133c2738051010e02b46668d5d14be355c34480be815b0074117808700a200749d184e7099e4bc4251849127120004b0a80ad14b22f446a58cc719f2355405c86030d0a4d8c39787330f121b1c5c388cd01be065c1c5847c815b021c028801d2746133c0c58983015a1a1407740ad8002585400e938925e2128c9d184cf00a2021c0c5898301ae053c0ca8bbd16b202b40938141265a034a077c63501ee4d8a06bc63501e2065452e89e914ae275c51386810c0606d49b1915d27161ccc39582050e521c0c37193571c6e169c1d38a4d05c239b2043c051003a4e8c97884a309224e243498001003e58540c589bf15aa2b8421881b715ea16c45818afd0c062b544c1855701a6157c62a83f50b6618044bb4051847200760c5800100a2021c00e92d10ec6133c27380d701de10ec2188d5b1aa634cc0a79253074e24ec5c440ef8002062c00e876301ae4b44273808719fe107c67d40d78df22b8200ec08700a258540c58001003a2c0c5808ad50df22c143408433036e2b8457a8ba3262e590460484cf0cd62bf457f860301ae0cdc9b2897681af2c1431a8ad5063a065439586e30b82260c9c5401d810e00746668d5b0d1610ec2198cff1a6e2e8c60484cf1aae02fe0a788cd1719007600e80bf26c6332205fc087003a4d8c05f88e316b102fe00e808701de10ec219812d18124d8c663401d810e06cc0288001003e58540ca872f0e661cac3c487170fa21b6c05f80ef08761a0c219812d2776302492985bb06d233e46638d5507722e8c2569641003a0c7417f84cf1a96035c3018235186e21b49f18c71055e04ac15086a508fe177422680f3029a0942096c0011a620c9c094c4e7174503be0438d5309ce30245d18d3301d710c467d40bf8e5a1eec39987290db6053c26c93552b660e9c92980bf0dbe332205fc44309b206cc000843b08660c9c4b68cbd095a4c5c17f8e7d0cd645746f980d7006e03bc974819f068604a46974087ac2a062c00089bf14ba297c0758a59025a1d8c3d88087017d04b600080eb14b2297cb0a8a5d0d02062c4df80511466234492983a726ae1e643cf87d10e6a02fc729940714ad02fe0008a5f017e26fa075c00114b6139c6048ba311a20c9a05fc0010e6d021e26c86350e5a1eec97b4051831600041e48087137e297c52d881913d2122c2d58413085e02fc19387631746289c3d884cf09ce06d49b18a590e661cac0cf915d1be61b6c381858f1cfa087410f803701d601443264087ac2a062c0ca83c906561d8c5d184cf09ce021c5818b0115aa2a5c5828aff0b5618d41b1887f1579021e07893170cd619fcb0a81950366021c6668d5b17ae35746ab8433025a4d0c19b8963128e0abc2588c76825b34dc1b98d51029e02e40d98733034604ac43f8c76810f06cc07893170cd219ac33f9615032a021c6a98cc717a235542199363017216ac698872f0e560dcc38b87d10e06352c966860303b608d4a098c37192612c463882af02560a8435282412aa9021e07893170cfe053c0438bd3199202e417f8957033e041c093930c81e30c741918bbc810f10cc31a81b3262e19ac33f9615032a021c5ea8bcd177a0dcc17f93631be62f3c39585c110a5021e31a814f036602e42d5808712c6251c17f84b1197a316c1b983211989021e05c814f036603c469a898b19960dcc9a1915d1be6255c0cf8d4f0e66021c07581290e520d0c9aa40f18b5602e431a814f036612b407886d50e5605b49b18107197a0dcc9f18cc50642316a078c5ab017218d438187950d4a1b8c96687b326aa12e430186051c060144078875b02590cae0c58001065633fc5708cfb064e302420fccf911c62d9a195d6150316000421d84310df22f4c6998d5b1ab20c8c60486811aa6053c26c851506561e7c36e864a8657074cb0a8d591ca6353430186971ab6354c26c8635029e1a040ca9355074e1b643f487af0b4e107c19589271872)) (q (ReplayFast.packedGroup 6 0x191c0b48ce2828713d45fa8b970ec1047e0f986a107d6146c29181331131045e4878b311846165462740cd9e423c641f48eb6812f3c4cae58ed880db536c839404980da0f441b7402da8a60522006c117005a003425684af0aa21594928814500924f7c9c885f3051101260a2800d022e12bc25685650946047c0169251112e062c1d895b728a2154406681650002007c0aa814126124e440c294bf0092150c04b88af0842152c0a1822b0649025e034855d077e109433989370cc2208c32180e50bfa025a0aac145022e003425684af03160ec4adb94510aa231aa0a2c02d2612062c08f8117001a12b425783b1253203340168145030612bc25685650946494444b83b12b6e51442a8800127220a3413a92d30842050c4ba89451922062414e41458316047c08b800d095a12bc1d892990aca128c229802d2b6e51442a880cd00024b4427f8477122219b411f825f2722188c8ee82290d7a267c20c411f8316003408b80cd005a128c00084e902b24f3ca9592d10cd24d742648077292608fc98093bb102d04769dd823e822f00340c58115a8a6034a066c00d095a128c26c9309005b003425684a3095e12440c58001023e04fc08e83610bf200b40bc817502ae05540bb815925a613fc0a2866b04f222cc2cf8114805b062c00684ad06c2047408b811f094612bc000801f08fe032c06684e9030205fc27b92d3091206ac0f488a7005a01ec9e581a903c23e420f4c4890bf2006c1e080d303d23e440e48a1310be456c1b4923b04e625ca0f4c0d30b4106ae00680cd02fe045c08e8001003e11fc065818b095a0d8425784a3023e060496984e92c3206ac0f0c5d506e106ae2fc80011f220724080915b1046217c1068b28835309e43db81c8828b1f741e283cc819b00040068117023a11fc06692d1274608fa0a1c5f90002072426c8a1322b64d940b683dc81070a9caac9470801b13ec0a4811d022e020c2d880cd000200349c488fa81070524041818109f5020e0a4811d031659c4000800d271204cc0a492d3047e050c00f811d0bd604c40d5811f031616841c0814504ba24d490f81ed11de06a4042817f0b5e020a0d4c149023e4b4c099818b001a0e0400093890b42050c0d58131003e04742f5856b047e051412e893503da04d49f0820101f61c240d441458b6a02040f481ed106e035c2f34143828a0522041cc3d18020ca417e8b2c80ab431c031400d89f613a40418135001a0152041c18b02860d840418443028d051608f89010a01050e0a28083ac2a020c245814309d2133c00081e1244a0cb46488333092a341c51a8c131a0206dc17c8572866708c46858a3b1a260be40db868506664dac735408382860cb427484cf031633dc041922517d20f1a041c143000228cc0db8cff0106590c6448c6128220784608448b891605221e3c00119fe28cc67c8b67036e18d497883c71265122e245811f02860cb491296150a2d122e0a2817909b2062c0a28361070905160c59451088605120a1c1430291110e0988b388287110c0a1818b023e05fc0bc8361249648942459613070a145e2fc8c9122e1122e0a381310916034ca1d8b3910d2328a221c1430885122623e8378828705240c092d280ab123433a860d0cf5003609a8001003e05140a18117023a05e402a80cb001a122428e93048887492cb0a8ca8855306cc38f412d933a200a043d615025a15a4043412d884e1d8c043cbd70552128c5e78bbf025a2f345ea8087109208e45e94087800227a45df8bbd025a2f3405d8431010e2f249e18b1a810f00044f4812d179a2efc0c58a9708862ef417f962f17a60a0c043444383162a5c15484a3179e00044f4812d179a02ec5df843117aa1a5c4248bd3050613fc58d8bd1099e0224183814f12b10aa609682a917a90d2e23e8dd885532f345df800125764bc45de834b17a621241578bcf05522e9a096cbbf17aa00044f4812d0922125c5e792f117a61a1c21d8517177a13ec28084cf0cd62f5c97484430c562f242c68df90b8e2a5c3df84e90f762f4431a86488c5713b46048a9717a24d8ca7f95b28a2f44a4096c12d17a608e45eb8bd30a2e51440694517977a2f4c9eb8c09152e021e0438bd0825b2efc28b8bbd17aa00044f4843b0d0e18ac5d08b1b17ae26543e089930fa204b2315c697000227a49a992d3152e0c2458d81b317ae2ecc04488e30b1e2f4446a8c0909c22f2228bc00113d22efc21d8bd500ca019c15882af17422e9c09993a12b42494454b81210232032c2d6862b027209041298bb30a2e2f5a315c12100ca0464065886d00fe16da312c5332692072a2dcc5b9047d101e203862484e3415c18a8271000518964fc8bfb182e349c60742c1829a0b02311c3810c4516e62dc82288c470144468434b977a2f4c5e6834b13d1180606e81b50366273a194c9ff187230046938c2883a7074c19445f383a6269a16ac1d305a902460e980908be3074c67742f583a60bd2126c1d3049900b60e9802c80fb074c03e45b383a6242a0a1c1d302850f160e983c4852f074c14b459783a6165a2d8c1d3100916060e988148ae3074c9bb400d83a6003228ac1d3131913660e989ac81fb074c07e44d183a620ca25cc1d3125d122e0e9883e88ff074c3fc447d83a6239220fc1d324b10fae0e98d0487a7074c69e43b983a6522a1b4c1d32b45) (ReplayFast.packedGroup 6 0x814409415989721b842968ab303e500de99a86e111d900b62af856925c60564248932d047217442eb822f006e157c2b385d50aae08ec00f840d076e3684296802d063a0a94144816904ea06341008b210462240c4e58863164905a611d801f06260814a59416785120c6c481827504020a1c59080dd166a20f45924159a65a04541fa93911ca1055613b831482230fbc49440fd82220ee4011814301f9051646e88d880a747fc8449169203e014c8e14143844207c208ecdef0239019610a8065114104461119564802b00541b140ff802a0aea079c015249903c600a8e9281db0054a0940e9802a1eba01bc56928a100b629c83430a59005600a802d01d2056c41a402d805a136c1a780370742164c29c854f0c5a034c2b640e989b600b6383882d005a03a4236839301e503a641a802d002a164c279945f0a820114414846b01d20e0424d878f0e8a399c90c924907921b342978652805b20e40768001003e00540218491005a17ac406402d802a164c03880730b5a0c9c91393c709f6517c0c58e65005a38ba01bc0370a4903b624880ed1072164c2f1924b260503b60768707008203c432740f389e638c44ad40f189e6117c24d84f109e61e3c3c987750e7e1124282835a806f20b401b883502aa1d3c3598387283500de01b80e98b2615049718014806f0e0400a80450b26150441681e11cce48e490c87490d9a0f240f48652805b49040f64029801a1fca00ac593005220e400a87eb0bca09fc6b940158dfa00dc366811101d200dc3668593005220e401680150dfa092c32781ed0d461cfc3e9845f0c5a136a074c593005220e407487eb0bca09fc99440e98dfa00dc366802d0b2603c407480f30c9e362408840f18dfa00dc366802d0b2600a441c899110ae083400a85310e0e03c437381110eea03fc125864e81ff13c42799660806f00dc07f864e81db0e4c4164037805200b407680c70b2614f441c85e3282e515425f803681ff00a407688570b2620e486987eb002a1bf427884f301e61774227877d0de21f6c38382070a1903b62c988392c2a2642016c029107200541a7859309e213cc0ba802d0d9a03b40a18857050203fc383864f06ba1ce43ba84490bb209220a1c0ed105200541a781750dfa13c40b481ab09c503fe2f180fe81db00b43668829005220e400a859308c6193c2f180ed01ff0a0412440ed90ae20a437e8169002a118c327846909b600a441c85930bc65094292834f02ea062438380150dfa13d42798535040e52e428f8739001210f2016c829002a0d3c0ba802910721bf42c9802d08d2118c26d864f0bc639c43838281028a215a016c015069e20a40ba802910721bf42c987d30e7e1e9c12e8857050200b432785e3260617e425193f6805b005437e87d30e721dd42c984f109e6112c22680e90fd618e41ab82b70ba61e72014c6fd002a00ec27880ed0d9a0fbc014882908de05fc3e240298b2600b432780150a7200a42368dc909b500a62c98539005a193c37e801501da1b341f785310bc613d427881790ca6362470b84bd005203fc2288d1f076e22d4296839b0a9e1232076c593005a193c2f180150dfa13cc0a180ed24ae194c30c862d07ae140c26d875d08da06120a1c5930a7a00b432786fd002a0d3c0ba882902ce050ca2a40ed87f615eca5680231b1100b637e80150b26119c72287770d461d6c3d2873f0fa61b34016815907ae194c2bd85a2805b13c41e485030ca60fec9f48828802b164c41a8541002a0e0437e80ed06be164c06283c907ea20e44148167005a050e2c984f109e6186431684db08d6138c24e87910f4500b62c9854109e200b42718465028500b62c985410f421dd40168143a8aa193a076c01507021bf407681118ca6050c38340ed81da175436640ed8b261b34053d4bd01ee0ec201bc8ab057d00b62328e44802b029c37e8593106a20e400a802d1052059c01b93230dfa20a40b3803709ea13cc0768af7093e13ea076c6fd1052059c27983731c662bb432983f10d9a4e8c6d54037806e20a42c9854109ea13ccb1f94550c9e119457a837315f900de27a84f115be3024571402d805a0f241fa84010ca61b3428187610de20be200ac593107200dc276923928a6005426d83ad0c9e19eca3c403784be099c0b286fd107200dc2c98829031a09f418687070fd603b413c829d032a06a43b086d10221065637e81950d9a10349ba927125f21bbca3d879c853b13d4279829d0d9a082c5b98b6306e62dda14ed3a30b4109e61ed83f10ca6379c366425f82ca1bf441c859304f2136c14e882904be0e8c991425f8792097c3d087a924921bc40d486cd05f3521c383425f8b2613c4271846504bd0a76276945284f320e42c983ad04bd029e37e8593014e20d41cf80c4814f149441a859326560f2402384f1265a136c41681e10e961d2435187a70eb606a428186cd0ca60fd4414825d10ae0a0413c816507be029c32787eb08ba113213cc59309e2138c22e825f8e22193a12ec4f102d2191c27241ed8bba03cc49841e98eb614ba0f0c4f509e6599a0c5c07700ea062a0d5c7a70e7e05620bec17d08e506a61e483f70a06194a0c5ce21076639720c4c387105906163c9849c82ff1cfc0b38d9c82f30f5c28187571c9105d637e882907da20d20acc35d0e0d055627a84f3009e0e1c1a0414589e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2db2095c76316da58545cc865717124e845c78493024e00044ee860312aa2e546048b83299e02ec1b587870f161eec3b485190cbe106a093cb89000227749d08b8f024e065c0958b412c862e641dc8b5d0d2e4b4c16f895504d22e521dcc68109be0bfca2c8956876f138447043b3811a02245bc431d863a422a1d8c0b1183105d60ba93ba875b4d8ca7f935683231e34363847b033a064407043a98ad626821b8c59b1e750ba60fc8e0503a10aae174854d05560ac463d436f913a15dc1a34369805a109a0f8c29103e10d9e2bb917080930e2c024421f8856087a077c3cb01dd0d96098814086c710dc2be42a58d160a920d5c54f03550566020815880fb069c03e435b834e16ca1abc57722a5019e21d8066850f0a1c31d4091808602421a9c0bb1a6509c618d831705960a22136c315000609b413843499f5e15dc7c1434392de57220cac65f0329061e7548186840f4cac0a4416782ce19f410582071e590d061b2926483b342f40ec91aa81e318dc30180f086670e0459c4329866a4d041524327996e10ec5114325836a06dc4da4321980a302cad98aa2863b15dc8b541e983d2142c76e802f1eed0616381871d03090c4e67f8ca715c2457467c4303829208f479082091e220be6000945a859b06dc0a1407fa80601fc0d8422d895a003448c416d882e05b468d8431148d07f6344868716b9050e34293871cd50446b1d8b3881ef082c08840df8a9e0b3206ac54f04bd02ae07b873c811b022c04680dc80df008c055826280c314dc12f405d8bf20c5200bcf1d002e0184b1e8061002e414c8a6853522ca0e4403790ad00ba45bc45183490412235c0a184d680bb00b48a691650722005c915915f129a38743d680d50e721a6c924926300ba455c20b8dd92c4a38e2037d14d22ca0e4400b806f22de1754915894d158101be8a6916507220f845604061802e414c11f916f0a660e04856806122be01bc45e80df07f203544b4834924cd01be11f8381229a01bc1a48dd3158101be8a6806122be08fc6d0822d1ba608fc8b78381002e414c56084d7041201ba030d0ad047e45bc1c0801720a601848a683d51582573c26b83490412050e06a806f84ce4504a2d81430c0d0186856804d002e414c11f916f0a660e04019839f22ca455c1e7926300de1d3c87386a90d661bc403a81d700c251fc10a80d5041250bc124957b0616450202ed15f0826494c70182f8802f42b401681fd20a63eac93e916501b6005c8a6805d1b5645bc299800907d2120c1c0838b21ce455c6d0854f045a097c4e983f527ed01767d5905322ca005c8a680db009a07f48af894b0d3a017435b80350d5a59641c080c522e107f68298fab24fa226c0fe85d51d3e439a17cd34d21cd0bd688088f4859b0e84242417782ee06c201fc041109900f601f803d29ad0b1628d851304bd045608a8a12857f4b5c19042bb883e0c8412f42a58d121a146b5429d801a0372143c437086a29ba13fc1ff168909f6105800884f309eca6641138226252211fc0012576175429b8e9f0b3a48b42e4823e84ef283c36184df1381097e016856c84bb58f429d83671745092e68c93b306790926016823e81bf011406f409da2aa10c45c14071813a01d403885b88477053c6a142278a7656349af856c841b190420f42058132496c25d41f18de61c3428392b083df3da480983ef203d063e2058f9102fd00e61c68242806b401c01a900100723d940ad814880733b2406d803920163fac299820b1b463fca01cc1ef0baa036c01a90011b5640141e885d51fd614ec7f9804d2cb21abc35c8039031d07be2ea839507164024801854f03560c520c7ce9f1fed00d61a78feb006a3b22053c54f006101e6000801f0a22146c0c74031805a00c201ac315005a00d4a278204806b3fcc80081f11fee400401a80790ad6029c80581ff03dd01e639e8078840b3fcc800807903e33d9400b900680f33fac8059001008207bc0ff80791fed07be7f58dcf0dde1d040f78391200d07be298835903de0c541e48541288e3d941f4900683df40041f0900682870b1ca3280750a46050c28a41ed844e0c6a0f4c03b006a010475741e183c2055479141e19db252847634115875204520d5c3a10061002606d85331d361f8c377800908e106a602f890302ba346429681ef2765066e44987b6830b05340ee819a82ff0614568817f27422bb40d4849515d506a69d08aed035205fc3448001137a06dc9f341a98352061456841a982fe0abc55d81a915ba06ac577875f24a106ae00089bd087603740968af2830b05fc30c823915e21d8c0c241a9855e21fc55d41958b1e22420c6c683031a1f44162861d0fce198cae1418d8d061f043f2865a831751d41818189a5924faa0c2c18515ba2bbc3438001045626f454a840f0f821f444458aed027a2aec8948094830b2bbc56e8001045626f454a840f0f821ef43e88703259a061456281dd01b90616969868706122a9c1568abb280e04f4576417fac2a2bc20bcc457027a4a1a0bad2530546020417a92f9059a19e20b4cb271836163c60b41679d863abc1048eb8805b4bc401680d282b300cc7654115a38a10148d8402d8ace17442eb811525b215c49969251094600b411d822f0abe15a49d1923f2af20d4c2eb85d104724cb424885670baa155c00f930902b2059c2c0823b003e) (ReplayFast.packedGroup 6 0x10b49e8405996460faa02ad4530a0101261118296807306940d38058805f251403b960a801300240188149018a034cb0a85508013000400f80310a720e0411e800d0ad608b41cf932b008e4b9491684cb07920b6498580ab05d64f1c2fc85f504ce0a0408c8d1903ce01a404092bb05ca00240b3888d11da092410a802f0072131401991890486467201cd05b0eca1dfa017c5490091002601c80091f12431486790a51de240c4864802f24e2013c0e086e68013002477a8ed31dde1a6475840098002012401981c70dde1ac4031805500123e1a024d02d13323db201cc039019a0bc414c8049005e3dcc7be86f51ee10126026806304861aac7be804920f90a66019928105310bc6026800105e213148df80db1f910bc67bc899920b5033604b80cd05e23d0c76f8f3d0d323af2178c2910dea133420a8f48819b3b5c7868eb50d323c1a01cc0391e323d3c78486f51e7d00e691b80cd0d561ab434d86e9038e420c01c907485cb000400b82f106060d541729085098a480a1aacfe1098a3dfa172c00101b625c4172844686073c2c7ac86f51e810bc685a8ef31f16266486542eb8062492a16cc03109f608f411680472656000400f945f07ea22bc98f422d847a08b42b585f905024b4a135c00d0635081e3028206845b08f400689390a7208f42b584cb077e15ac478823d0ad608b4055838104d617e4018823d0ad6156c0068001003e14e408c81211afa51542c3931f116204c416c84ef262e19b41bf83a485b34c7c098803125ca156c000801f0a7211641de8a1a84d73cac85b91a5098a418a116c03125ca003429c826b023204841aa80011afa00c400f853928aa161c916931f116204c450d8423108e0ef4116426b8bee0bac2f082d8847b00c40a44207872e37b46e241d98f7a48f20d5d02f1c09042e6568433144102ce05d85a901664d6a01ec03d1fd900c62568030819b577c03140a3a3863cd483590bd223a00cc148826b0216076204bc0ab1e42025c05181ab0a724aecb1280010292585400f8047132223ac2bf81a91e21025e06680ab035608f400b82071db23c4c04b892909264e845bb40cd81563c6479080cd07ca0f8478f945f1e2508f676c8303118906ae01680ab1e4206ac78a82f106ca0e041d18f131e320f847758ed9012e160c11e8413082a495478b436585e200b40d580ab1e424c8c7898f151e320e0c20442f1805a0bc40558f210746028e76c80a31d6e082c1e4809707020d92051cf13079202ac0518ed904320ee4053c267284d028e0558f130792028c00b8ed906063c641c7809681473c4c0558f210a6200b41e48539035618b478a80a307023c640538f1f07fa3c5c20a83c1006a376c39c869b1d023baa1e0c3c913223b6404b82091e21029e1c083c908c611bc78d8035094a099c1e040a3805a3c4c1e480a304ce3c6405383c1a8ee3b621dcc30312510d960558f131d6e3c8478c80a705da3b62053c38f0706005c0538f14839f49e40e741bb83761f1c93041c38fe60d92058d615001a2c0404d8d5b060e3564340800114b602240d981c319920ee4115808701724eb435f86c1030a1eec64a892718721c7c6a98353099e139c058895286a751b42e684a31b42185a0e1cd5b001a2c040008a5b013602240d9832d1006070c39986c707821384047801d18120d4c07043c19ab6000452d809b10061cb43dd8733001a2c041838089253e007405885548773000452d801d0ec6023c21b8cfa8737158403243638caa197c2e54313896a11da12cc36302d908de12c831281ab14ec1cf80d480db0554036408fac2a0e6c047823719be21fc2568867002d023e000802d09224aec6908b751a4a00340a484fb02fe023c26783b8873708dc3b18cde846f00b4690823719660004520843b16ea04b46924237873608dc520439b805a348421d822b010e02e42d5800d02fe2dd461d8d24871b12848bb4031806214741cd40ab805a02aa121c38d1b3e090a150c00d26150146028802d18e501460288001104e23dc006897729761cc43e182a110ce00744ca880e854352ec39887c30b2210e42e3405199961a1c47b85bf0002209c407858f078e00341e28977078201441508cbc878f16a465e83c591ee203c2c78001104e00344bb83c1130620ac5f48c090876219c4ca83b70f8d0f0640789770002209c47b808905724e2463983b9077f133c5d143b9820e260c0b886db0fd24faa1d9ccaf05fe2b9a1d5c14f09aa23345b84351ab3210ec5a2428ba2aa026a134c4df075d065e370828c825712041d59422824f42348d140c1868e082c4c040af84ce27ca030c54f00c1028607c800d0249027675d8ac91d7d026e9d08b8f000227745c480a1001a585406e8b99173602bc0608b6d013a30245ca895505be4b4c04d40c1815e2e6cb0a8b99001a03745c493a1171e1d8c5d1809b09ce0302057cb89014258545cc93a1171e125400680dd000227745bc83b3015e168421b8b6d095a3f8c4348541265e0ae2050c29d000227740938b7902ca02840958697262e00044ee812716f2059405783b317124e845c78b6d06a2124c0cb8a4f1f81065e5b68127000227745bc8165015e2e24a29828a82572e6c0b28b5d013624249b1412797362e249d08b8f024e04ac5ae93630e5e1ccc3c48729258a2e542738c090fe22e8c5c18b9910f6)) (q (ReplayFast.packedGroup 6 0x113600087cc815300040544019803e0062225c0012925112600093ae888f0004acd4443800255e221ec00114a510b600089e4884b00044ff4423800227d2210c0011411107e00089f6883700044fc44198002280220bc00113c1105600089ca881300044e744078002277a202c0011439100600089cc87fb000450f43fb800228621fcc01f0a590fde00089b287eb00044e443f38002278a1f8c00113e10fb60008a5487cf00044ea43e5800229421efc00114490f760008a3287b7000451043d7800228f21eac00113a10f460008a30879f00044f343cd8002298a1e5c00114990f1e00089be878b000452f43c1800229621dfc001144d0ee60008a288767000452443ab800228121cbc00113b50e3e0008a3a871b00044f54383800227ba1bfc00113b10d9600089fa86ab00044da4353800228521a3c00114e10d0600089b8866f00044e1433580022712197c00114d90c460008a6e860700044f642f1800228aa175c00113a50b960008a6485bb000451642d98002292a15ac00114d50ace0008a66856300045014293800229a200fc001003d073e0ff81cf05250a3e0da832884d30e3482b41af803a02c404784350f6906b62f8936901d606b40d742618b1e067601680208327002479740c1868e03040c940b5816a067474742558c06125462a425199ce28bc6708cdf092a593a119c00d051d022e130826c804358541198137001a2b941198cad011633940da8d0f0d120944083802109ce344441084751a1100861288021182e08cc0068ae50162344441084df22ea0a048a14251801a2b941198cad1a1e02c42758254804308cc65680011472343c05880212742340a119cd0f04d2305c11580b1001a2b940878001147209440d98b6d25a60b7c1968d11063208cc38f951b1a123394273835284d300345728001147209440d992d305be0cb405889271a2208cc1348c8a854300044e342998012419a14bc3f90e2a512c2ed428380020a8207ec2c701f9057e273815e845f00247ee41db8a760e8c1a0923f083e004c117408b81160bec04d408b8506334c0008a3901164e0c99e8bc30176076c67842839a1e0cb40a893a1016209566818603092a1f2c68841db865a009c68781b51b8a1cb438088ef03b6026c3078d1080c7022c03142338a4208cc3408caf0472343a119ccb1047234420efc6370a3104de1b480278216077c09b813326ca19dc01380130be212ea013d3650cee04cc013822f1901077e0068905125a042c09e800d0386077c98a93650cee0004016823304aa0a5c11480b505320ac41418cf2853328846568acf194a10cc2d48c3b19610a5e085931506b608842d64283856228ec68784ab1a4d095606888ef06b616b2119c00d000200b49dd8406845f0b140fb41df86fa154c9b2415182160004006872302a20ac451d8d1315ce06dc9b187330db6077c67382970465077e0068ae7003a077c96a8d0a82a30004085822f0462054451d422f82160034391822f003a0954344800d05322ba414183ab1a190a0e000828318121b2a14cc01d001a000414c84cf09be134c9d18ae31812233a14cc689036e0cd439687bb0e5e1f4497b865d26ca19ac28084910c3509560068001147a26ec4fc82ff26c6137c0da872d02861eec51b832f09ce286427f866b096108be000822f145e003400089bb147a4d8c39687bb05fe28cca8389d0845f003412a822f052f133c313425582fe10e40168ae4845f003439181b70d12003400083350e661b6c3ff822e8467022c117c171020e49420a8c1b7001a344c1d98ae70d0a0cd439687bb02a2339c0ef86df1a15077e00082831812294a0a8cd130d0a06dc00683b3066a1ccc36d8ae702660c440138c8c8217042c5f3800d05ba054426f805082a32f9c0858151005a318a0a8c10b001a0b749b1872d0f760bfc9f5892a8217077c5dd822f17ce000438785bf001a2b3c0a88439021608cc6528c091956238c5a9415180021c3c5f3800d051e2b3c657892b0e4605442c781b904aa3294604823309c223843f484fd00a108be1178cac83bf077c0168cac83bf00345a98acf00021c3c14785ab195e1a1c05c815103be08cc5f381b911c632946048caa82a31ff40448150851f06cc0db8ace84bf2814420809a849300241364243a45a108a11ec34f04590846055846305ee4804a12811484130d3c00492b483fb076c10841c58d1607f45af4103866e1224081845a838357a40e2820b07cd054e03a80c780021f22027c22d01560e8c02780ab024a08b406381530382182410486470c123d4c299864707020db486641c18ad63ca4063815303820e042fc82670c12131430541c183824662063cde70a7e031c0238e670baa3a7c4b24153a32e07042a081530ad617d20a9c1c1240e480c2f191ff08ba003495d8982809f08b409280ab009e00241cf91de809f393402780092415013e02780091ead013e29d8d61009e393400488ed0702422c2998152845b268405541c7801a11ca0e0c6b524110696441933482cf14ec12f4125800602aa069c4e709f5033623c927e80074cb4066828104f60974902853b22d63d5c8688003211648dc14880d30c3203548ef859912c1034e15a871b0d6237941c09488819b00349968047024a48b407a40c587921842055c0092389020603583f3295d01a614782b280c7) (ReplayFast.packedGroup 6 0xb4181424d805a2eda123c02d189d09160168a98848700b46b34211805a2c3a104c02d161907a60168d2c839300b461141bf805a33620d6c02d1ad106960168c9e831f00b45ef4175805a35aa0b6c02d056505760168c4682b300b4585413b805a118c016816c82332e742f68346821716241fc40e390360c5a065c155213102de05b80e2817f04ec0ac409781360a2c5b2843307a9024613380a107c501ee04b8f22809704cc014814080770fbc117402fab960224a7240298ebe003c9d0800d2c2a00a40a39225047e4aec27d813106c20ccc08589050392582c1a2893e8053585400793a106c20244014802f25a212cca3187dd00920722017c00f005202441b0813f09ee00bc01d9615274217e4a318c6b00920724969817500d606b40604049a842045201dc4f7001e00a404883612c2a4e84116803b009213042fc824d1416518c2fc92b518d63d5c18291de80930034277403b812208b4209800f00520d84b0a93a10b6e069c117803b0bf2518c95a92a1241647cc5fa92490e720d6426c8114805f003c014809106c258549d0802107a20de4116802f254208242fc8f5723be0454182402fac2a246c23f807b058a0f0a007c02f02ba13dc048813f095e0464090836104ce4e8400682c528c600c401681bf0aca3e440c79301011e08440f4862f0092069421380bf124e090c06585b70096003c0358b3705d101ae04d8b6308760baa007c62f020e4424117833f266a422c6de806b001e2d245be8b3d0366091ca9e424380424cd458341a59012494c0d88021034a2c1a024d2d30aca225c1b4828524a601242f4421182ba00bc257946306c2024408c8121058a06fc7c8802d006200343b392d31d420b8c8cc8277004105760178031095e04fc08c81210c4e0b149d0802d0aca4b441b48809036208441428ac700fa057415181e68423220c0cfc2a3003d03a61089208805f13ec090857f2c2a003443b922506c24e8495d833309de042c0749463005d03a6074946f074a58541c280a5026e0942074c5010cda1a3c074819f047e0dd427d81490486023c261841d077a12f4b3285ad08e211bc2fc81c10e122be20cfc50110ee0df40cf851d0a221a3c04788eb06be12dc1c4419f90ee0df428e851101d2140434786692512023c47593031d3a16dc1de84710666110457c4165899e13ea074c0e9235a051a074c24502624c7a052c02d014a00340bf40a5996e32ec0528ca3064e585465c93a1196a257c3ea87c3132a2d52052d61519724e8465a808f092a518c0b2819f095a2d5430880a501123f8205dc4a309f102d60068aa3016a107c0168c07181610cc05d85a901d10686256920481d330ec59240e1880608ba05ac00d18022a8c5ff802d016a09645fd8c07083e0dcc60196150462180c343843917fa3024602849509aa111498b84ad1202302c190863503421ca43248ea30b8203a205ad61517fe10a405a93a1180502d65fd8231085e2fec24b8603001a2a8c0168c07016a2c944ca8c0a816b1f1c36387c10f12107c0d985bb016a03840448b24885f08c40168c07083e2e7c20787c10fa24e844af8c0288532ffc118802d180e12b4214823f2406302c2c78b2488530dcc601849518010ff60168ad685e710e411740638366018a0efc2f303bd05461968150838b16fc0e24091801a02421fdc52b04d90ebe17983ae83530b7c0d443ed83fe12a20c2c2ef03090f8e5668f2284df09bc1fd40679836313c210806718150c4622b885484b3107c21d8c0682db05b418884311a8d05b621d842f07d900860b6842904b200821e8c23f095a0b562ea82d4820702ac720810302290b5616a823e878b1a1c2e2436786ce42521e0c5770c520d9a1a9c8ef06d10b9636981551fdd0b662ea8e00853700343084277a4a6109a11cc46d16dd05662688452813b056404e83e91e71086e1e383c5077e0eb41e041bfa8ce11d423f4159813a0f8c75f403f82b206fc3ec8353007e0d1c10d83d7095a005c25683c524961254172421b85ba0a6c24c83c4837f0d4c01f834705be1cd40ac82dd2b2a06d400682a082b31a5c1a9803f068e003411c831104560fc42d584172576124425684a3078a0f5c17288490fc20fb40ac859106120b646048277037d05661a383d705ca21241f683f10b5612443f083c5082e0a8421085f9021e415c18a81ff027e26840d68800807f0d1c30282af05ba00fc11c83110fb244a41a386870c3500fe156842106120ff418782a1029a08e4188841705be00fc11583f0807f1c9c38581dd2b8e086a01ec03f02b200f212cc25902da10ac1e8414b886e10d41d540018002052a0d7c001035d09460008250852f000414b4485800216e212fc001278900e6000825e803f007c01c432780020c9a214c001085109660008258846f000411b41e7803e079a145c00105150c960008324890300044c4447b80022502106c01f0419081600082048497007c12541a9803e06a223cc0010c0111d600f8666867b007c19e416d800205b2238c01f10d9061e000818685a70004169446f803e121a236c001095506fe00081be88d70004508446980025842231c0010d95032e00f80ca88bf00043f6428780020a1a04cc001013111760008584839300040e44277800209da22dc01f0c791166000897c88a7000471c4451800225d2227c0012801))) (q (q (ReplayFast.packedGroup 6 0x55c015866905b64e643488d7d00cd01ce05680c702a601cc8bf82da815b002403340798bf2019e13a828d0029018e21c868309c20c1c1db87c70fd24cfa01cc6830b2206ea00ac039002a02d496892bb2c2a08c415882470d0202c403181c909ce05742568e53033a095c1814063802a02d4158869702964c5c0ce4039801a0f4400a80b52576585411884ad1ca601e401c8aad06ea47b41b2403980c60f4400a80b52576585496885f904621a5c03c8067048e394c9058303013600e408b83070186038419081c7020501e6b0a85f902d2482a033c015016a08ac9d0961500f208c4033858f162647b45974079859606cc00a80b52c2a08c41158b35174a022420786c92759019e1e896150bf2482a031c015016a585411882cb016230f45558687036608ac59680870b1e02249d8401585e6003403382cb036e01e400a8247060602c41ba837309be0bfc9b1835902861ccc0ae86c700c604a40e4401580f2186403382cb002a311421483731c5230ca00ac079001a019c165832d034206f40bf8aad17460dcc26784e715522abc43f85a90c6a0b3400a80ac837b068415882ff26c61cb439887bb0f86087c0de808e843f4d8c39687bb0e661ca417f8067095a4c5c5d1866b09ce087c9ee95b31b7230d210fd3630e621f0c39687bb05fe0ac461b81bd86c614620d0c00d00ce0b2c6fc81a1155a0dcc55441a1801a019c165821f055e21fc54f4079801a019c03c824701620dd424a883d10fe0d8203cc00d00ce0b2c19682b100f20a9c39787330fa21b6c0d081bd15560d346fc84ad011e08fc98b8ba30cda133c273929f186e02141d68e7d074e041c1de8399081506f630184950c3d06861658079054e1cbc3e886890c4230f203cc61900f2019c196887f00a101e630c82b10bf2019c24a81a080cf0bcc03c82b1037a0b2c09680670c324e8417041bd80ce01e409d8c3310924e846224067865a003448181bd00f20ac4165813b001a2ad430c81b7065a13746fd8ba50b4e034461e849900ce0aac2d6822906b64c520dec0790d160b2c158825f2c621cbc39887d10f8606f4b16812d0cc62cb424c861a837b097c03c82cb001a2a946fc8c0d181206f460a425f865a00344814079ac2a08c40ce8247001a0dd417f82d900f24e84181804b0642097c1ac837706d617e48ef4321801a0dd41238c0902ba255405842d9848e00341ba823106c210fc05842cb88420b2c006835509be1092165c2cb07564b4c19082b1084208ac1f985ab082a0b642c7947506161efc1a183548757195c16543438f7613f421242cb86420ac421080b5082a163c17e82cb06850d961158a8e864b4a7c3e342b185620bceb0a823085631a1c1798421075610641b283250836097c60482b1084a095e24b860309a6111412b9406864b12b4192836585e60eac20c842106ca518c0a5858d083612b42128619092a55721d5c2f307720d940a583ab06e6106a1dcc4a3064b0bcc21084252c4a4aec1aa8459016a137c19284fb09ce050c15842f3887610e434383bf07ae0bcc606813b182630243018c15077202d495d88e709222a9460885ff25890bce21382f30845109e211800d07ae30241df86190bf200745d18427189630fc5578603092a4d8c39787d11351109e0db86870c32109c6228603092a37a4214c32d10fe0aaa213c4cf095a0b3417f8aad088a125490680fb05710f5e1df8433087252746198c1d18560f5c27684e7155230b4614895505fe108e3b180b487af2e8ca4e43bf886610e41df949d1866307434f849f016a589455483d701a630b21ebd3630e5a1eec17f86350a3230a21dfc43b08720dcc6068c09182a0ee472980b4877310ec09d832d001a24140de8aa485e75854118800d0d1610cc21d8439184e0ee460e817f06e64d8c610872f0fa2023c30184950c350b66211934508290b2e006832483c7123c2e78c50811b0234179410b833a01ac21c83d481db02c465e8433077d027e0f180ec80eb0824044825880e3026c2bc843316fd01961b48075013e01c418b831b08b60b2c12d806502150b5625682d8850f0c142c782a084c3098409d406780ce08c210bc149024215fa09dd61501fa04dc09d96151a2504ee07e8cb107ae003457481b319fe4e846838603092a37aa07ec00d15d20f5c0ce8b7104564b4c5e382df01fa249c647821719da343409d8287181233a207ec3d725a600345748b7101121a5c16a8c1b2c2a33fc2fc810f062a033406080fd06910b7610a8368812f06fc30982dc805b00b404b4067805a019a0a5c02d029501ae016806a800300b400041af805a06ba147c02d051d107e016848484bf00b412f4039805a00e2058c02d01610ec601683b0851700b4145409b805a026a194c02d06510a9601682a4880700b423d4071805a01c2113c02d044d05a60168168823b00b408e4117805a045a170c02d05c10086016802085a700b416943f9805a24321f2c02d0ac90f0e016846a877b00b423443b9805a117a143c02d050d0eae0168450874b00b42244389805a111a1bec02d2b190de6016843c86eb00b45584361805a2fb21afc02d19390d660168c2e867f00b46a04337805a3512197c02d07c90c9e01683b8864300b41d54305805a0cda181c02d18810ba60168cd685c700b464142b3805a335213bc02d17b90966016832e84a3) (ReplayFast.packedGroup 6 0x12403a838125a601f40568061274200a4209822d07920f9405780bf141650842a795e708fa03a40688352809301d41c080c727420122063c0ad019e04c49698381001a018420181b102c2002409185bd018d034626185bc818f0e0403e8353005902fe1e4838107a208b4205908b1b9e054c37391092492380c8f940af801a06bc4a3896307fe248c02840ad80ea4e8400483811b620452030c009070202b403a92d300fa048c9d087b703260e0401483c9001a36c4a1084d900c2302400880cf0b7a18bc19590ef04ce46641c890b10532368c0198391087609fc8c0407d80020da203ad66b015901be09286bc80db0f447aa4063a3c2119c8d840458116030201cc3d1018100ae232816a80470f4476e820b1e71006e00d83fd05fa084200dc2fb00c5000602283d100120304022801b0056009430c82c5134208ac01c800107a253ac1c2885d0202031c105822f00a212640d183911f81006e01580250c320b1400483e50072000406182c703ee004c00d802304ca04f408840458056009430c82c50012011417c9465058e030a022c039004a1864036804527360df4b12820480db23bc01c800100da08a40d3834b070901b6477802b0072000411283851bb202fc151402b87a2002406b8001007201b40048067005609741c2406d80120f442ba81fb072a039a01cc03900da01bc00481c7051901be0368039004a18640be8009058a267c01c806f0012114c0ad800111de4bfc08a406f807201b4186817d004a18641f2800912ba4e4403a406d8072056c0e38009004a186416283e5002a00041e880c300ce0b2403788ef069601b4134403987a200240608039002a00240128619058a0f94000822100fa01bc13683e3265a015c1c8831c80df088c163806f03ed01f600a80af243e040c033403987a200e4100822101a2002409183d10402009430c82c500fa094c09e887909b101f6004807c81a30f4401c820104420024091828d01a2040e168847e81a308ac0048039051a4cb41e8820100024be47c8840b033501f6091828d00fa11fa01cc03907a200240604039804a18641628221110611fc0128619058a00241f280010186398c0fb801300460994063963b02350006115810300020bf409d400182060344000819d02761c8c0898cab2c4a328c4bf80391949044e5848722820704ec130819d004a1864013818c81a309840128619004e06741ed813b05fa0632000c0250c32009c24880d100020674012826102760bf4081400187a2000408940d1804a186401383d101a2044e130916881a30344477819d27760e9408983db0872029409d8c091956238c56780df27b5044e24880250c32009c1e8800902260b7c033802b117d044e012819d04c2040e34383310e5e1f443fd923280c70c1c0df4025ac2a009202bc35720e500ae110805702a5009608c802500560024996806680570094006802b06d20c6c404800902ce2684370841e804b040c00681130056018c0124123850a487c00a4063a742050422e81290326018c1c8812282530da418d8809024206c4071819e82470f444764119828e040e08c8149026a04c40158369004a5084081823d0665046e0048114823304d4098802b06d20464a108102823304fc09a8131001a00ac01283d10092056c0048036809300240244113805600340894057857a015c2da4117866e163c6a44103a7760de2080c3d1130a22e2063c13d0546508400d8dbb027101d62f980c280c70f4414c8fb104164602015c22b004a4b4c16f800d0056018c12c827700ea08240d980c7086e0de496881e91812133c0588243029e05bc36a87952b664e841fc40c784b206cc05c92d305be4eb435f86c1030a1b5c1af8927002a02c426f81728177249c00a4063804a00340158063086a10ec9688e5307660cd41e684e7003a162c1494063804a003401586970176005449384ff018e4d1456580630809031e1c18063153502ee012800d0056163c34b83d104ce031ca3680bb284e070c0659421265a0402063c4cf0206018c0638a9a82070e0c063c5ab0315018e2c7868300c606cc04488e327622f6c2738bca805705d408c83470876031c039822e804b067409d80252c2a1a5c081802b191a08ac5e28d1708c1040eb0a838f027609840ce8ae70472018c0d988e30372339c6858c0919e5009609d8261033a040c16f8025071e32bc11983290bbe04b43968cf302a201ec06d870103fa0d4a012c1ed124a009400680090186158416f836904c20f440cb831704e223bc12d82d3073600641068589094e48640604025801209841e88f63075215842ac868f124a00241b4813b04c206741e884af0c620b5c2cb80252bd2113c65383dd1fd2036c0964103801209841e8806723520da409d872305fa221cb118caf0c2a048c08d88db003103862bb91768197032c8bb40c797c22c446508ced068d030e144826d002901e6045801500f2060c0ad807304da1fd423b80c311ce518c1d880ca8187056c03c8183011601cc00a826d0fea11dc0bd80c30896518c0c3808f231e148c1ec40c380f20ce496c407981161a4403c40b5a8ee244ca3b937d0331022e0068473257501ceb0a80730612022c185809924fd022e0398309002a0c2c04c80b524a20ae41f2808a816b01cc18485f880e701cc0ab802b0cd20b6c14180730456)) (q (ReplayFast.packedGroup 6 0x30249fa83970af21c743ef93dc80770e0401680aa80170ae400581e102aa0f4406591531f5e082c1f7803b0d9e02fa01dc3ef041603dc03a883b19a1007604e8ebe801705241e8800b003a51dc6e680870fb9008e13e80aa803b0f44011800b003a042c05540238002009406781d0803b0f4400583c90c5e02ac205877b1e76007413e8fc6803b3f1424190fc801700740058314803b014c00a400b8076002c00e87dd0046390c2f7812b128500ee005801d007a18bc0e686ef0e8200ec389883b00c608640f783910139014e03e800100b22cda01dc62f00a601b41f0803a80db0d7408a883b1c8257e4293845480a718bc0478f9100da0e448ee872100a501b604e806c811f3d8c362920a80170054005807d0002074402cc30900b2046a011c477011d002e005801d01561f74035400b803a00540558021014a002c7b3901507d201aa005c015003a02ac01080a5012a008c0058096814b01f40008b3706120164075400b8c5e021c21b800a812f01ac0554023815600f475d809d0d32008c79983510ef63bea04acf39071602548d7401d88220f2401e862f039a1bbc3a0801d06ba102c6d780639c8257e4293848e803b02ac2738105062a3cec1c5801d00c6025606f8140810f3e446d781e281070e9473188ee810307ac4904065816210ec10d405d8c22022c021844f015201dc032405b8c5e18441e4806702a605140fd92cf040501561158006806f15e45ac808316fd001e1b48763006e001c2488087093212549258bc0800f00dc1b48007124e0054b0a805501360fd458c843b001a037404385f9021e45ac02e82ad005e489458a405586d2001c49383d1002a01ccb0a800d25a617e406082c707f600bc1b34037ac2a009458e401b8c6e4bb2003d6150036001c04d8037163e219443083f5163a195c00686830c6e03740a68763010e2c6424c81df09be548421d87e9014a253c127810d02121b1c040805b016d001e006800700574b4c3379314800f006c95d8491095a009402a809707e2063c5d48a9d178e128c0448605029a0bbc21d8bd9010e00ac39287c70fae171c1b180950b220b041618291000e40c2015c1b30db64a7c0158190812f12b431b84a3010e02cc04b8244816700940a681df09be1f943f487d10db65934128838d12be0f3a052c3f516321f9c3e187e50fa210ec2e1409787ee037432b8781095a1f9c54987c30876265200dc01b001a2a4200dc42d049a2ee400d8bab1bf22ebc17f81b3012e2ed42738c0917462ec4b178bac8037006c3b18bac8037006c5dc824d085a10ec58b865701120c944ca401b80362ee204bc0d5010d02361878014806b005c017803480e300bc91240558d0e1a040c7404f802a1a540178066806f0fd40d9829c8037137c0434003801a01541d1800328de0522001c04f00aa0e7c1d192bb06d24eec2b58009047e006c12e8037000623b200dd2bb047e0e04038808d00360a1c226833505420f1c182818d242a47a486b82af092a1bda00dd2bb011a06dc00d843315f60bf42c795bf0cbe143a00dc1b72576006c0b282110286034c0ac408d95a60ff4219834080e34aec11f8071012e03b418384df011a022405288e30866163c66084e7242d02960d9809709be0ba434082a9075e0acc17184e70b9a0a5c7f3408d85e20e241ef832703120292038c2fb051e1cb43dd808d016601c419783cb0b1e13f2059c28f0e661b6c27d84cf09ce0ad40598e7c80e30bec14787310f860a9405280b109be01c2052c58f27d901c6147872d0f7606d412c80b125ee0354319807102d9023617d828f0e661b6c044808d086602c405284df02e202ce08382b8814b0a9427d84cf09ce23340a781ac811b0224152808d09f6133c273823b1199023617d828f0e621f0c39687bb036a0a948ae808d022e0f0c19b85c509be0652046c01d05f6137c97b93eb0c660cfc038c15f08dd013e02a839f07464aec1b493bb0136039400680dd08f20234027843300e22e145ab80d501a1013e02a83a325760e7c1b493bb01ca003404680dd0ad6156c11f853b069e097405280b3170a013c0a440b3813607142d480b30b960e9c3df840d0f76139c6fd8b6116b24f745ad40a5835211ba046c0dd01361844046809b014a2dcc5be84330b520bfc6fd40e580aa0e7c1d192bb06d24eec1f3800d013616a495d8409082e037423c82ff1bf610ac175857901aa034c1cb40d585fe137c0a140d181a62e02067c619058a547202ac9a100aa0522016c07d005a02443bd8352818f163409d40bf85ca005a02ac0311342019cb0a853b0c7e0354061815b00aa005405f86bd0072514401682270bf6047202ad61502ce00c44d080670a7618fc06180bf19020da434b892725a2015427382be817f0b1c0ed40af845a4eec01640ad80fa00b2037c06f1cb502461c0807d06d2494c1454047aaee1074205402f805e00343f984ad27425082017c091005e011c08d4091805e011c0068235015a12b40e38107015e037425783d503660f2400a8b6f0122002459d8075026e08ac19d8b7108864de46048b6a815f0f4400080250c32002416281f5018102465b78009055a01d2017c4af095a4cb4006832b014202b41e481c7002a002416280910692015c99082d506de18bc06e80e5005e06aa056c4ad005101d68ad82e680c30024024c123001a) (q (ReplayFast.packedGroup 6 0x3d40d886511106058c1a9401780023d5a008c0110006142c0138267001218bc0e686e70de6000400e8017004201ac07581f8802f000403d800b1de23cfc14a8f088023000c285802704ce002431781cd0dce1bcc0088001079251dc0048a168023000403d800b1dda3c1414a8f30800b4c1407d892507c900061e8800900020f2414d800318d6000600880350066009c133800b0002000c00481230c5e00340be82f9039a114c04586e70dde0d4c3798741000a47446ec8381297100060088033004e099c0018001001218bc0e686ef0e824744a5c801110b9001601382670016478ca3b80168003000c008802704ce00c4000947723a10006001802300160044018862f0066009c13381cd0dce1bbc3a0802d0d76048c1d080df000a004c0008b3706120faa002c0311016482c1c880db223e430400281f0805b00b47e2402380060044019802704ce002c018862f039a1b9c37786f30e82005ca5c86c523b9005e8a8911f235e0a548604011801200441e48003006a002c091848118d500460138267002e51dc0018035001600240918011042a008c10581ff1f8e0be487f4023801600cc01382672bca1b9ca3b8123248e008c7e382f9089e079487f40118016048c16f802704ce51dc01995e50dde1aec003836901160c247e3820b04fa00440278041013607cc2d5856f043a189438181d8802f00dc00180350086153c1c0800b0012048c01e8017001a114c17c88ef06f5005e1c0803d000208ac10a8033004e099caf286ef0d761b9c379800b0076014c0558393002e22dc02c912c80a7016c6d4403d8016048c1c08033004e099caf286ef0d76041c1b4808b06720c2401e81d31111010e0018385006f00dc01a800b0062048c0be8042806f0e0401b83c9005300a401a4037806a000c01b802704ce51dc0058031024605f47e38023804e099c0114037801600c409182df006a0e0402982150456000401b822100ae037c0bb80dd00b6018c01890d080c7026c24885330066013433285090a8e15143128dfb247a1f0425787d113522d7a02dc09b07020244145806b08760e9c1da841708120eb41cb405780a608541c08035000600cc01382672bca1bbc3a086e70de614cc02d83870d8a009c133800b218a577c17a80572245016e00080ae80b3013402bc29103a9014e01380310016048c1c0836906720c2401b82cf2aca07cc28982ba806f002c01880370245008ea3b8022809f010487f40438006002c02180530742583402782ed04fa028a029c0c70339013e0018033004e099caf286ef0e8208bc9618fc68087009c133947700463f1a020c033004e099caf286ef0d76004419186eb0df61b9c37992470a66314ca1c926d039e566431b814d0b5648f434180d90f7a03cc381871d0d1a4fcc07f8547256100f601d803d01560e4c1f69104807b1eac46f403b845e0e441ca8fc0806f00d40be80270502000c0838037015608bc1f69108806f00cc01382672bca1bbc35d83911f8e1eac87f403580160024061402d8d8a08ba013c015005a00bc11f80350116000c0134035802a002c1358009243d009e0048026805b002c124402780160d2407083c105da015a009c4ad00f9004605c80bd0125002e001801100260f44004800b01ae019c02180a08023004c004800b0022019a009c00b0012009c0098001070200b41e8800d00b500b61e880d6804f002c004828d01f2004c115802d0242003423c803b006a00f4013803704b6236c19e40378012002c009822b005a0a34006803b01f200d401e944d006e014402f8126804f2dbc0138b53040e2cea01ec00b00c100d60048631006a1a3c1e9403b802608ac0058009051a00b424884af009212b400688d2806f513457c86a722a500d612d8081003100b6009800b00120a3407c825310124d94b218121026619dc25d9225024211fc2f8887903ce0e84162401380164b4c1b44011802a0044020802f047e18bc02781cb0dde004c139807b215e18a41b640138d62064c1c99489217500464fe91828017002c0168011002609e43b183e48027002c13d80708023002c13d80a1002600ec066850b02f20024016802f047e041c008836906a6085401a81c100a2227201ac015047e18bca6981cb013601ec01a8af90dce00dc14f86f303ae42aa01dc27b058e2fcc0fb4011807604f4005827b014200440178353143500ee016800b04f600bc1f28ea9058e0da491693ab26c900b6005827b005e590c07c80090c621a3c322400b829200c40a483d1001600b401d803d00e6014c2568025001a1864308809907ca0f243ac826280a7002c35395cb073a0c4a01ec4ad033a01f435395cb07aa0bdc1e48439068a482201dce57002a002c016862f010a0b7c055803b00e608ac187942f0c221d8c1e4813b016a067434183d501ba2d1c0d992d10c6e0534267824e807700ec25680ac8077020c1b4402d8076002c0168073007a014c03c831880a7099c18780c5043100f625a95f90722393a016c381005a00f435e8014807b099c1c0800b007600b401e8219022a20ec727403d86d20f241a280ef00ee1dec2948c808077002c72b8015070218bc01e81cd00761bb403e8001004a003438c832d0612186404c942f07ca209403488c08077395c005801505be090401d8309061e184406e809b015610ec1458401082e) (ReplayFast.packedGroup 5 0x24aec0008005000600bc00692d3005a01cc05383fb0071001600092bb095a000c00083d1005e4b4c00680a701ba0fec01680cb002e0adc03983150042043c2e981af00dd000e00092bb00020154969808d05be02ecb0a8007095a0094251802b000603f401f80b9000a069410881dd0112061437f8026800b10ec20787bd0e060eec8f68c9a80070004b0a805525a602ec02b84a3000e0f4404680090016000c05880450009002e0009615095a0b1401a8003004a0f4496982df0b56163c1e284c70f7e1c040118085166e09ba003c0012c2a12b4003800f009605041f2812f0012013a003c001094612b402a809b0b564b4c04680dd017658541e48007173a03f45a88b8d17261a1c424831f0ee5001e000800b094612b402a809b0b56124419180bb2c2a1a0c001800905aa18bc0038407080203c41bf40078002585405d92d305be015404680dd0012000c04d85ab017206cc009804d000e00549678010802b026c20787c10f7a1efc3e887bb002a077c4af8b4c802b1c7404d86830b562d2c442814d013d001e00092d3011a037405d961516de01240034013813616ac3d987050e061eec3de8013169e006c5c540138136103c5a381df16cd002e004801c800f026c3418b4f17222d0c31b8a60800300040068301140e00240054001801a000416e8009008e052497280150052010c00c8013067a007c0198317000e216a009d3a125ca0034001805b070a004a00cc03b0031007e000800d25ca002c02f8059006e00f419e401380fa0172000c03100260b7402084ad095e128c006805d00920004014847f00c2001c029801e800300c40018141000a037c02880008093494498a80330091017623c813716a62dbc5b38b690e46095200dc4df0035016e9d084d8805f099c0174015842e0052003c0e3000d003e007801480b3092c00a4057842a047a029c2a3000d013e4128014808f001c2d280148087032400340018002413a020c0071012005201ecd19002900ee16b8014806f07ac0034035842a07ca019c27b002900b613383188053048400a40278002083a011c001042500860008f82803b000477440178002410a008c00120e5002e0009066800b000418880c280030f44000800b000a00242b181230186003402e40058002002c004812301860be40458353015a005a000c3d1000600040048f3b000a0e040018001004e099c00e9476800b00a4008800b0012030c09180030002009c208840b03020e9c273800500424aec00b837100ca08da010c0030822139c205854f008e037c257807f058a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31660 : (runProg 6 (evenMask 217) (s31660,get4 s31660 0) p31660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h48 h58 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u86 86),(R Z7108 u92 92),(R u1 Z3 1)⟩,⟨Z1084,Z4820,(R (R Z7822 u58 58) u104 104),Z1084⟩,⟨Z1967,(R Z5535 u106 106),Z1967,Z1967⟩,⟨Z3018,(R (R Z6231 u58 58) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R Z4282 u86 86),(R (R Z7271 u58 58) u82 82),(R u65 Z239 65)⟩,⟨Z1333,(R Z5080 u86 86),Z1333,Z1333⟩,⟨Z2217,(R Z5656 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3265 63),(R Z6630 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4482,(R Z7454 u104 104),(R u65 Z449 65)⟩,⟨Z1517,(R Z5175 u106 106),Z1517,Z1517⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z5774,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨Z3528,(R Z6791 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z716,(R Z4652 u106 106),Z7695,Z716⟩,⟨Z1818,(R Z5392 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R (R Z5966 u68 68) u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3710,(R Z6915 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R (R Z7157 u58 58) u104 104),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),Z4849,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5553,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3096 u52 52),Z6311,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z284,Z4330,(R Z7297 u83 83),Z284⟩,⟨Z1364,Z5103,Z1364,Z1364⟩,⟨(R u112 Z2274 112),(R Z5707 u126 126),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3321,Z6683,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z499 76),Z4522,(R Z7596 u58 58),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5799 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3593,(R (R Z6827 u68 68) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z738 15),(R Z4706 u126 126),Z7725,(R u15 Z738 15)⟩,⟨(R u116 Z1852 116),(R Z5424 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6034 u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3742,Z6969,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,(R Z7200 u82 82),(R u1 Z45 1)⟩,⟨Z1235,(R Z4869 u106 106),Z1235,Z1235⟩,⟨(R Z2054 u48 48),Z5574,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 Z3165 127),(R Z6454 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4374,(R Z7360 u83 83),(R u79 Z328 79)⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨Z2329,Z5727,Z2329,Z2329⟩,⟨Z3393,(R Z6726 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),Z4560,(R Z7638 u92 92),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z5829,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3639,(R Z6851 u68 68),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4763,(R Z7750 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z5467,Z1919,Z1919⟩,⟨Z2862,Z6095,Z2862,Z2862⟩,⟨Z3828,Z6996,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4253 u86 86),(R Z7243 u82 82),(R Z164 u20 20)⟩,⟨Z1285,Z4891,Z1285,Z1285⟩,⟨Z2140,(R Z5610 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3239 63),(R Z6543 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4434,(R Z7423 u92 92),(R Z377 u24 24)⟩,⟨Z1501,(R Z5150 u106 106),Z1501,Z1501⟩,⟨Z2368,Z5755,Z2368,Z2368⟩,⟨Z3462,(R (R Z6756 u68 68) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z660 79),Z4604,(R Z7663 u92 92),(R u79 Z660 79)⟩,⟨(R Z1760 u106 106),(R (R Z5372 u86 86) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z5856 u126 126),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3670,(R (R Z6880 u58 58) u68 68),Z3670,Z3670⟩⟩,⟨⟨Z1037,(R (R Z4798 u86 86) u126 126),(R Z7786 u58 58),Z1037⟩,⟨Z1936,(R Z5508 u126 126),Z1936,Z1936⟩,⟨(R u113 Z2943 113),Z6163,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3874,Z7029,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R Z7113 u92 92),(R u1 Z8 1)⟩,⟨Z1094,(R Z4825 u126 126),(R (R Z7829 u58 58) u104 104),Z1094⟩,⟨(R Z1971 u104 104),Z5540,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3045 127),(R Z6258 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z261,(R Z4294 u86 86),(R (R Z7276 u82 82) u104 104),Z261⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5085 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2237 u111 111),(R Z5665 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3271 63),(R Z6646 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z466,Z4492,(R (R Z7473 u58 58) u104 104),Z466⟩,⟨Z1527,Z5180,Z1527,Z1527⟩,⟨(R u49 Z2514 49),Z5780,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3542,(R (R Z6811 u68 68) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R Z720 u80 80),(R Z4664 u106 106),Z7703,(R Z720 u80 80)⟩,⟨Z1823,(R (R Z5400 u86 86) u106 106),Z1823,Z1823⟩,⟨Z2750,(R Z5990 u68 68),Z2750,Z2750⟩,⟨Z3719,(R (R Z6925 u83 83) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,(R Z7172 u58 58),(R u65 Z31 65)⟩,⟨(R Z1181 u83 83),Z4856,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2031,(R Z5559 u106 106),Z2031,Z2031⟩,⟨(R u116 Z3108 116),(R Z6346 u58 58),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4338,(R (R Z7332 u83 83) u92 92),(R Z294 u86 86)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5107,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u76 Z2278 76),Z5711,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3328,(R Z6698 u58 58),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z530 15),Z4532,Z7607,(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5331 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z5805,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,(R (R Z6832 u68 68) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R Z4726 u126 126),(R Z7732 u58 58),(R u79 Z749 79)⟩,⟨Z1873,(R Z5442 u126 126),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z6054 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3749,(R (R Z6975 u92 92) u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4160,(R (R Z7226 u58 58) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1248,Z4874,Z1248,Z1248⟩,⟨Z2104,Z5579,Z2104,Z2104⟩,⟨(R Z3198 u58 58),(R Z6470 u92 92),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),Z4390,(R (R Z7377 u83 83) u104 104),(R u79 Z340 79)⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨(R Z2344 u111 111),(R Z5735 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3399,(R (R Z6736 u68 68) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),Z4572,(R Z7644 u92 92),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5354 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5837 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3645,(R Z6857 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R Z886 u20 20),(R Z4784 u86 86),Z7761,(R Z886 u20 20)⟩,⟨Z1924,(R Z5474 u106 106),Z1924,Z1924⟩,⟨(R Z2883 u24 24),Z6110,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3832,Z7007,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,(R Z4259 u86 86),(R Z7248 u82 82),Z194⟩,⟨Z1289,Z4896,Z1289,Z1289⟩,⟨Z2147,(R Z5618 u106 106),Z2147,Z2147⟩,⟨(R u127 Z3248 127),Z6551,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,Z4448,(R Z7432 u92 92),Z406⟩,⟨Z1505,(R Z5156 u126 126),Z1505,Z1505⟩,⟨(R u112 Z2378 112),(R Z5760 u126 126),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3489,(R (R (R Z6763 u58 58) u68 68) u82 82),Z3489,Z3489⟩⟩,⟨⟨Z691,(R Z4618 u126 126),(R (R Z7671 u92 92) u104 104),Z691⟩,⟨Z1765,(R Z5376 u86 86),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z5867 u126 126),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3684,(R Z6894 u104 104),Z3684,Z3684⟩⟩,⟨⟨Z1063,(R Z4806 u106 106),(R Z7796 u58 58),Z1063⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨(R u113 Z2953 113),(R Z6174 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3878,(R Z7036 u58 58),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R Z7127 u58 58),(R u65 Z19 65)⟩,⟨(R Z1100 u24 24),(R Z4831 u106 106),(R Z7842 u58 58),(R Z1100 u24 24)⟩,⟨(R Z1976 u104 104),(R Z5544 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6274 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z269,(R Z4308 u86 86),(R Z7283 u82 82),Z269⟩,⟨Z1343,Z5090,Z1343,Z1343⟩,⟨Z2242,(R Z5679 u126 126),Z2242,Z2242⟩,⟨(R u127 Z3297 127),(R (R Z6651 u58 58) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4504,(R Z7567 u92 92),(R Z480 u12 12)⟩,⟨(R Z1547 u86 86),(R Z5192 u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2525 113),(R Z5787 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3560,(R (R Z6818 u68 68) u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4672 u106 106) u126 126),Z7710,(R u15 Z727 15)⟩,⟨Z1831,(R Z5406 u86 86),Z1831,Z1831⟩,⟨Z2769,(R (R Z6002 u68 68) u104 104),Z2769,Z2769⟩,⟨Z3726,Z6935,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R (R (R Z7181 u82 82) u83 83) u104 104),(R u1 Z37 1)⟩,⟨(R u88 Z1216 88),Z4860,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2037,Z5564,Z2037,Z2037⟩,⟨(R Z3120 u92 92),Z6418,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z298 u86 86),Z4350,(R Z7343 u83 83),(R Z298 u86 86)⟩,⟨Z1407,Z5112,Z1407,Z1407⟩,⟨Z2295,(R Z5716 u126 126),Z2295,Z2295⟩,⟨Z3357,(R (R Z6715 u68 68) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4544,(R (R Z7617 u58 58) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1628 u24 24),(R Z5337 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5818 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3617,(R Z6839 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4752 u86 86),(R Z7740 u58 58),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1896,Z5446,Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6066,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,Z6982,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4170,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u1 Z102 1)⟩,⟨Z1260,Z4880,Z1260,Z1260⟩,⟨Z2122,(R Z5586 u126 126),Z2122,Z2122⟩,⟨(R Z3202 u58 58),(R (R Z6491 u58 58) u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z346 79),Z4410,(R (R (R Z7382 u58 58) u83 83) u104 104),(R u79 Z346 79)⟩,⟨Z1490,Z5139,Z1490,Z1490⟩,⟨Z2353,Z5740,Z2353,Z2353⟩,⟨Z3420,(R (R Z6747 u58 58) u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R Z4586 u126 126),(R Z7650 u92 92),(R u15 Z634 15)⟩,⟨Z1723,(R (R Z5362 u86 86) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2632 113),(R (R Z5842 u106 106) u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3652,(R (R Z6864 u68 68) u104 104),Z3652,Z3652⟩⟩,⟨⟨Z934,(R Z4789 u86 86),(R Z7768 u58 58),Z934⟩,⟨Z1928,(R Z5489 u106 106),Z1928,Z1928⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6130,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3860,Z7012,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4266 u86 86),(R Z7255 u82 82),(R u65 Z221 65)⟩,⟨Z1296,(R Z4903 u126 126),Z1296,Z1296⟩,⟨(R Z2157 u58 58),(R Z5633 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3253 127),(R Z6566 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4462,Z7438,(R u1 Z421 1)⟩,⟨Z1509,Z5163,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5765,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,(R (R (R Z6772 u68 68) u83 83) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z696,Z4628,(R (R Z7681 u58 58) u92 92),Z696⟩,⟨Z1789,(R (R Z5381 u86 86) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2706 49),(R Z5907 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3694,(R Z6904 u82 82),Z3694,Z3694⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4812 u126 126),(R Z7801 u104 104),(R Z1070 u86 86)⟩,⟨Z1944,Z5521,Z1944,Z1944⟩,⟨Z2995,(R Z6194 u82 82),Z2995,Z2995⟩,⟨Z3882,(R (R Z7052 u58 58) u82 82),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u106 106),(R Z7138 u104 104),(R u65 Z23 65)⟩,⟨Z1142,Z4839,Z1142,Z1142⟩,⟨Z2001,Z5549,Z2001,Z2001⟩,⟨Z3071,(R (R Z6291 u58 58) u83 83),Z3071,Z3071⟩⟩,⟨⟨Z273,Z4318,(R (R Z7292 u58 58) u82 82),Z273⟩,⟨Z1355,Z5099,Z1355,Z1355⟩,⟨Z2256,Z5693,Z2256,Z2256⟩,⟨Z3317,(R Z6669 u58 58),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z488 76),Z4514,Z7586,(R u76 Z488 76)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5317 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2529 113),Z5791,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3585,(R (R (R Z6822 u68 68) u92 92) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z732 15),(R Z4692 u126 126),(R (R Z7717 u58 58) u104 104),(R u15 Z732 15)⟩,⟨(R Z1843 u52 52),(R Z5415 u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2778,(R Z6022 u68 68),Z2778,Z2778⟩,⟨Z3737,Z6944,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R Z7192 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4865,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2046,(R Z5569 u106 106),Z2046,Z2046⟩,⟨(R u63 Z3140 63),Z6434,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4364,(R Z7351 u83 83),(R u15 Z308 15)⟩,⟨Z1452,Z5117,Z1452,Z1452⟩,⟨Z2318,Z5723,Z2318,Z2318⟩,⟨Z3375,(R Z6720 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z555 79),(R Z4552 u126 126),(R Z7632 u58 58),(R u79 Z555 79)⟩,⟨(R u88 Z1647 88),(R Z5341 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5823,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3632,(R Z6846 u68 68),Z3632,Z3632⟩⟩,⟨⟨Z811,Z4757,Z7746,Z811⟩,⟨Z1901,(R Z5453 u126 126),Z1901,Z1901⟩,⟨(R u127 Z2850 127),Z6078,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3817,Z6990,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4182,(R Z7238 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨Z1267,(R Z4884 u106 106),Z1267,Z1267⟩,⟨(R Z2134 u106 106),Z5598,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3234 63),(R Z6530 u58 58),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z364,Z4422,(R Z7411 u92 92),Z364⟩,⟨Z1496,Z5146,Z1496,Z1496⟩,⟨Z2358,(R Z5751 u126 126),Z2358,Z2358⟩,⟨Z3455,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),(R Z4594 u106 106),(R Z7658 u92 92),(R u79 Z648 79)⟩,⟨Z1735,(R (R Z5366 u86 86) u106 106),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z5850 u106 106),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3663,(R Z6869 u68 68),Z3663,Z3663⟩⟩,⟨⟨(R Z941 u20 20),(R Z4793 u86 86),(R Z7776 u104 104),(R Z941 u20 20)⟩,⟨Z1932,(R Z5498 u126 126),Z1932,Z1932⟩,⟨Z2912,Z6146,Z2912,Z2912⟩,⟨Z3864,(R Z7018 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4274 u86 86),(R Z7263 u82 82),(R u65 Z232 65)⟩,⟨Z1305,(R Z5076 u86 86),Z1305,Z1305⟩,⟨Z2210,Z5638,Z2210,Z2210⟩,⟨(R u127 Z3259 127),(R Z6599 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R Z7446 u104 104),(R u65 Z440 65)⟩,⟨Z1513,Z5167,Z1513,Z1513⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z5769 u106 106),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3506,(R Z6782 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z704,Z4640,Z7688,Z704⟩,⟨Z1813,(R Z5387 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2731 113),(R Z5951 u58 58),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,(R Z6908 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1075,Z4816,Z7813,Z1075⟩,⟨Z1957,(R Z5531 u126 126),Z1957,Z1957⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6210 u82 82),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,⟨Z3886,Z7071,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R Z7109 u92 92),(R u1 Z4 1)⟩,⟨Z1085,Z4821,(R Z7825 u104 104),Z1085⟩,⟨Z1968,Z5536,Z1968,Z1968⟩,⟨(R u63 Z3024 63),(R Z6234 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R (R Z4286 u86 86) u106 106),(R (R Z7272 u82 82) u104 104),Z244⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5081 u86 86) u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2218,Z5660,Z2218,Z2218⟩,⟨(R u63 Z3266 63),(R Z6631 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4484,Z7459,(R u65 Z450 65)⟩,⟨Z1518,(R Z5176 u106 106),Z1518,Z1518⟩,⟨(R u49 Z2510 49),Z5776,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3536,(R (R Z6792 u58 58) u68 68),Z3536,Z3536⟩⟩,⟨⟨Z717,(R Z4654 u106 106),(R Z7696 u58 58),Z717⟩,⟨Z1819,(R Z5394 u86 86),Z1819,Z1819⟩,⟨(R u113 Z2743 113),(R Z5970 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3713,(R (R Z6916 u58 58) u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,(R Z7162 u58 58),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),Z4850,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5556,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u116 Z3099 116),(R Z6322 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z286,Z4332,(R Z7305 u83 83),Z286⟩,⟨(R (R Z1388 u83 83) u92 92),Z5104,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5708,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3324,(R Z6685 u58 58),Z3324,Z3324⟩⟩,⟨⟨Z502,Z4524,(R Z7598 u104 104),Z502⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5800 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3594,(R (R (R Z6828 u58 58) u68 68) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z741 15),(R Z4708 u126 126),(R Z7726 u58 58),(R u15 Z741 15)⟩,⟨(R u116 Z1858 116),Z5429,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6038 u83 83),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3743,(R Z6970 u58 58),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R (R Z7201 u58 58) u82 82),(R u65 Z66 65)⟩,⟨Z1236,Z4870,Z1236,Z1236⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z6462 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4384,(R (R Z7361 u58 58) u83 83),(R u79 Z331 79)⟩,⟨Z1471,Z5128,Z1471,Z1471⟩,⟨Z2330,(R Z5731 u126 126),Z2330,Z2330⟩,⟨Z3394,(R Z6729 u68 68),Z3394,Z3394⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z4564 u106 106),(R Z7639 u92 92),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z5831 u126 126),Z2594,Z2594⟩,⟨Z3641,(R Z6854 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4765,(R Z7752 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z5470,Z1920,Z1920⟩,⟨(R Z2880 u52 52),(R Z6099 u58 58),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3829,Z6997,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4254 u86 86),(R Z7244 u82 82),(R (R Z165 u12 12) u20 20)⟩,⟨Z1286,Z4892,Z1286,Z1286⟩,⟨Z2141,Z5614,Z2141,Z2141⟩,⟨(R u63 Z3241 63),Z6546,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4436,(R Z7424 u92 92),(R Z378 u24 24)⟩,⟨Z1502,Z5152,Z1502,Z1502⟩,⟨(R Z2370 u48 48),Z5756,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3464,(R (R (R Z6757 u68 68) u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z669,Z4610,(R Z7665 u92 92),Z669⟩,⟨Z1761,(R Z5373 u86 86),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2689 84) 116),Z5860,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3677,(R (R Z6883 u58 58) u68 68),Z3677,Z3677⟩⟩,⟨⟨Z1038,Z4799,Z7789,Z1038⟩,⟨Z1937,Z5509,Z1937,Z1937⟩,⟨(R u113 Z2946 113),(R Z6166 u58 58),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3875,(R Z7030 u58 58),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R Z7116 u92 92),(R u1 Z9 1)⟩,⟨Z1095,Z4827,(R (R Z7832 u58 58) u104 104),Z1095⟩,⟨(R Z1973 u104 104),(R Z5541 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6262 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z262,(R Z4296 u86 86),(R (R (R Z7277 u58 58) u82 82) u104 104),Z262⟩,⟨(R Z1339 u82 82),(R Z5086 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2238 u111 111),Z5669,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3273 63),(R Z6647 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z476,Z4494,Z7481,Z476⟩,⟨Z1529,Z5184,Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z5781,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3543,(R Z6813 u68 68),Z3543,Z3543⟩⟩,⟨⟨(R Z721 u80 80),(R Z4665 u106 106),(R Z7704 u58 58),(R Z721 u80 80)⟩,⟨Z1825,(R (R Z5401 u86 86) u106 106),Z1825,Z1825⟩,⟨Z2753,(R Z5991 u68 68),Z2753,Z2753⟩,⟨Z3721,(R Z6927 u83 83),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u126 126),(R (R Z7173 u82 82) u83 83),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4857,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2033,Z5560,Z2033,Z2033⟩,⟨Z3109,Z6406,Z3109,Z3109⟩⟩,⟨⟨Z295,(R Z4342 u106 106),(R (R Z7333 u83 83) u92 92),Z295⟩,⟨Z1395,(R Z5108 u106 106),Z1395,Z1395⟩,⟨(R u112 Z2285 112),Z5712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,(R Z6699 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z531 15),Z4534,(R Z7611 u58 58),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5332 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z5806 u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,(R Z6835 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R Z4728 u126 126),(R Z7734 u104 104),(R u79 Z751 79)⟩,⟨Z1892,Z5443,Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6058,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R Z6977 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u106 106),(R (R Z7227 u82 82) u92 92),Z88⟩,⟨Z1256,(R Z4875 u126 126),Z1256,Z1256⟩,⟨Z2105,(R Z5580 u126 126),Z2105,Z2105⟩,⟨(R Z3199 u58 58),(R Z6478 u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4394 u106 106),(R (R Z7378 u83 83) u104 104),(R u79 Z341 79)⟩,⟨Z1480,Z5136,Z1480,Z1480⟩,⟨(R Z2345 u111 111),(R Z5736 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3412,(R Z6738 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z618,Z4578,(R (R Z7645 u92 92) u104 104),Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5838 u106 106),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3647,(R Z6858 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R Z887 u20 20),(R Z4785 u86 86),(R Z7762 u58 58),(R Z887 u20 20)⟩,⟨Z1925,Z5479,Z1925,Z1925⟩,⟨(R (R Z2884 u24 24) u52 52),Z6118,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3854,(R Z7008 u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4260 u86 86),(R (R Z7250 u82 82) u104 104),(R u1 Z200 1)⟩,⟨Z1290,(R Z4897 u126 126),Z1290,Z1290⟩,⟨Z2149,Z5619,Z2149,Z2149⟩,⟨(R u127 Z3249 127),Z6555,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R (R Z7433 u58 58) u92 92),(R u1 Z408 1)⟩,⟨Z1506,(R Z5158 u106 106),Z1506,Z1506⟩,⟨Z2383,(R Z5761 u106 106),Z2383,Z2383⟩,⟨Z3491,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z692,(R Z4620 u126 126),(R (R (R Z7672 u58 58) u92 92) u104 104),Z692⟩,⟨Z1770,(R Z5377 u86 86),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z5872 u126 126),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3686,(R Z6900 u58 58),Z3686,Z3686⟩⟩,⟨⟨Z1064,Z4807,(R Z7797 u104 104),Z1064⟩,⟨Z1941,(R Z5514 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R Z6182 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3879,(R (R Z7041 u82 82) u92 92),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4014,(R Z7130 u104 104),(R u65 Z20 65)⟩,⟨(R Z1102 u24 24),Z4836,(R Z7845 u58 58),(R Z1102 u24 24)⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨(R u127 Z3062 127),(R Z6278 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z270,(R (R Z4310 u86 86) u126 126),(R Z7285 u82 82),Z270⟩,⟨Z1344,Z5092,Z1344,Z1344⟩,⟨Z2244,(R Z5688 u106 106),Z2244,Z2244⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6654,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4506,(R Z7573 u92 92),(R Z483 u12 12)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5313 u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2526 113),(R Z5788 u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3561,(R (R Z6819 u68 68) u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R Z7713 u104 104),(R u15 Z728 15)⟩,⟨Z1833,(R (R Z5407 u86 86) u126 126),Z1833,Z1833⟩,⟨Z2771,(R (R Z6003 u68 68) u104 104),Z2771,Z2771⟩,⟨Z3729,Z6936,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4134,(R (R Z7186 u82 82) u83 83),(R u1 Z38 1)⟩,⟨(R u88 Z1217 88),(R Z4861 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2040,(R Z5565 u126 126),Z2040,Z2040⟩,⟨Z3124,(R Z6422 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z299 u86 86),Z4352,(R (R Z7346 u83 83) u104 104),(R Z299 u86 86)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5113,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2300,(R Z5718 u106 106),Z2300,Z2300⟩,⟨Z3359,(R Z6716 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4546,(R Z7622 u58 58),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,(R Z5338 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R Z5820 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,(R Z6840 u68 68),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),Z4753,(R Z7741 u104 104),(R u15 Z760 15)⟩,⟨Z1897,(R Z5447 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6070,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,Z6984,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R (R Z7233 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z1262,Z4881,Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z5587,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3203 u58 58),Z6494,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z349,Z4414,(R (R Z7387 u58 58) u83 83),Z349⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨Z2354,Z5741,Z2354,Z2354⟩,⟨Z3425,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z645 79),(R Z4588 u126 126),(R (R Z7651 u58 58) u92 92),(R u79 Z645 79)⟩,⟨Z1729,(R Z5363 u86 86),Z1729,Z1729⟩,⟨(R u113 Z2634 113),(R Z5844 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3654,(R (R Z6865 u68 68) u104 104),Z3654,Z3654⟩⟩,⟨⟨Z935,(R Z4790 u86 86),(R Z7769 u104 104),Z935⟩,⟨Z1929,(R Z5491 u106 106),Z1929,Z1929⟩,⟨(R u116 Z2896 116),Z6138,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3861,Z7014,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4267 u86 86),(R (R Z7256 u58 58) u82 82),(R u65 Z225 65)⟩,⟨Z1299,(R Z5073 u86 86),Z1299,Z1299⟩,⟨(R Z2159 u58 58),(R Z5635 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3254 127),(R Z6567 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4466 u126 126),Z7439,(R u1 Z426 1)⟩,⟨Z1510,(R Z5164 u126 126),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5766,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R (R Z6774 u68 68) u83 83),Z3498,Z3498⟩⟩,⟨⟨Z697,Z4630,(R Z7683 u92 92),Z697⟩,⟨Z1796,(R Z5382 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z5915,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3696,(R (R Z6905 u82 82) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z1071 u86 86),Z4813,(R (R Z7802 u58 58) u104 104),(R Z1071 u86 86)⟩,⟨Z1948,Z5523,Z1948,Z1948⟩,⟨Z3006,(R Z6202 u82 82),Z3006,Z3006⟩,⟨Z3883,(R (R Z7056 u83 83) u92 92),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u106 106),(R Z7144 u58 58),(R u65 Z24 65)⟩,⟨(R Z1151 u24 24),Z4840,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2002,(R Z5550 u126 126),Z2002,Z2002⟩,⟨(R (R Z3092 u52 52) u58 58),Z6298,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨Z275,Z4322,(R Z7294 u83 83),Z275⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5697 u126 126),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3318,(R Z6670 u58 58),Z3318,Z3318⟩⟩,⟨⟨Z491,Z4516,(R Z7587 u58 58),Z491⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5320 u86 86) u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2530 113),Z5793,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3586,(R (R Z6823 u68 68) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z734 15),Z4698,Z7719,(R u15 Z734 15)⟩,⟨(R Z1844 u52 52),(R (R Z5416 u86 86) u126 126),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2800 u126 126),(R (R Z6026 u58 58) u68 68),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3738,(R Z6945 u58 58),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,(R Z7193 u82 82),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4866,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2049,(R Z5570 u106 106),Z2049,Z2049⟩,⟨(R u127 Z3162 127),Z6442,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4366 u126 126),(R (R Z7352 u58 58) u83 83),(R u15 Z309 15)⟩,⟨Z1464,Z5118,Z1464,Z1464⟩,⟨Z2319,(R Z5724 u126 126),Z2319,Z2319⟩,⟨Z3378,(R Z6721 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z556 79),Z4554,(R Z7633 u92 92),(R u79 Z556 79)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5342 u86 86),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5825,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3633,(R (R Z6847 u58 58) u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4758,(R Z7747 u58 58),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z5454,Z1906,Z1906⟩,⟨(R u127 Z2852 127),Z6082,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3823,(R Z6991 u58 58),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z148,Z4184,(R Z7239 u82 82),Z148⟩,⟨Z1268,(R Z4886 u106 106),Z1268,Z1268⟩,⟨Z2135,(R Z5601 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3235 63),Z6538,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z366,Z4426,Z7412,Z366⟩,⟨Z1497,(R Z5147 u126 126),Z1497,Z1497⟩,⟨Z2365,(R Z5752 u126 126),Z2365,Z2365⟩,⟨Z3456,(R (R Z6753 u68 68) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R Z4596 u106 106),(R (R Z7659 u58 58) u92 92),(R u79 Z656 79)⟩,⟨Z1736,(R Z5368 u86 86),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z5851 u106 106) u126 126),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3665,(R (R Z6873 u58 58) u68 68),Z3665,Z3665⟩⟩,⟨⟨Z1023,(R Z4794 u86 86),(R Z7777 u104 104),Z1023⟩,⟨Z1933,Z5501,Z1933,Z1933⟩,⟨(R u49 Z2927 49),Z6150,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3866,(R Z7020 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4276 u86 86),(R (R Z7264 u58 58) u82 82),(R u65 Z233 65)⟩,⟨Z1320,(R Z5077 u86 86),Z1320,Z1320⟩,⟨Z2212,(R Z5652 u126 126),Z2212,Z2212⟩,⟨(R u127 Z3261 127),(R Z6603 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4476,Z7448,(R u65 Z441 65)⟩,⟨Z1514,(R Z5171 u126 126),Z1514,Z1514⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z5771 u106 106),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨Z3517,(R Z6783 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z705,Z4644,Z7689,Z705⟩,⟨Z1814,(R Z5388 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2732 113),(R Z5954 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3704,(R (R Z6910 u82 82) u104 104),Z3704,Z3704⟩⟩,⟨⟨Z1081,Z4817,(R Z7814 u58 58),Z1081⟩,⟨Z1958,Z5532,Z1958,Z1958⟩,⟨(R Z3015 u106 106),(R Z6218 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3915,(R Z7081 u58 58),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R Z7110 u92 92),(R u1 Z5 1)⟩,⟨Z1086,Z4823,(R (R Z7826 u58 58) u104 104),Z1086⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u63 Z3025 63),(R Z6250 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R (R Z4287 u86 86) u106 106),(R (R Z7273 u82 82) u104 104),Z247⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5082 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2224,(R Z5662 u126 126),Z2224,Z2224⟩,⟨(R u63 Z3268 63),(R Z6635 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4486 u106 106),(R Z7469 u104 104),(R u65 Z452 65)⟩,⟨Z1519,(R (R Z5177 u106 106) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2511 49),Z5777,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3538,(R Z6808 u68 68),Z3538,Z3538⟩⟩,⟨⟨(R Z718 u80 80),(R Z4656 u106 106),(R Z7698 u104 104),(R Z718 u80 80)⟩,⟨Z1820,(R (R Z5396 u86 86) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2744 113),(R (R Z5982 u68 68) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z6921 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R Z7166 u58 58),(R u65 Z29 65)⟩,⟨(R u88 Z1165 88),Z4851,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5557,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3100,(R Z6323 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z288,Z4334,(R (R Z7325 u83 83) u104 104),Z288⟩,⟨(R (R Z1389 u83 83) u92 92),Z5105,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2276,Z5709,Z2276,Z2276⟩,⟨Z3325,(R Z6687 u58 58),Z3325,Z3325⟩⟩,⟨⟨(R Z510 u106 106),(R Z4526 u106 106),Z7600,(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5329 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z5801 u106 106) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,(R Z6829 u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),Z4722,Z7728,(R u79 Z747 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5430 u126 126),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6042,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3745,(R Z6971 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4154,(R (R Z7215 u82 82) u92 92),(R u65 Z68 65)⟩,⟨Z1241,Z4871,Z1241,Z1241⟩,⟨Z2084,(R Z5576 u126 126),Z2084,Z2084⟩,⟨(R Z3175 u126 126),(R (R Z6466 u92 92) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z4386,(R (R Z7363 u83 83) u104 104),(R u79 Z334 79)⟩,⟨Z1473,Z5129,Z1473,Z1473⟩,⟨(R Z2342 u111 111),(R Z5732 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3395,(R (R Z6730 u58 58) u68 68),Z3395,Z3395⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4568,(R Z7641 u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2607 49),Z5835,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3642,(R (R Z6855 u58 58) u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4766,(R (R Z7753 u58 58) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5471,Z1922,Z1922⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6102 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3830,Z6999,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4255 u86 86),(R Z7246 u82 82),(R (R Z166 u12 12) u20 20)⟩,⟨Z1287,(R Z4893 u126 126),Z1287,Z1287⟩,⟨Z2143,Z5615,Z2143,Z2143⟩,⟨(R u63 Z3242 63),Z6547,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4440,(R (R Z7427 u92 92) u104 104),(R u88 Z382 88)⟩,⟨Z1503,Z5154,Z1503,Z1503⟩,⟨(R Z2372 u48 48),Z5758,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3465,(R (R Z6759 u68 68) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z671,Z4614,(R (R Z7668 u92 92) u104 104),Z671⟩,⟨(R Z1762 u106 106),(R Z5374 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2690 116),(R Z5861 u126 126),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3680,(R Z6889 u92 92),Z3680,Z3680⟩⟩,⟨⟨Z1046,Z4801,(R Z7790 u58 58),Z1046⟩,⟨Z1938,Z5510,Z1938,Z1938⟩,⟨(R u113 Z2947 113),(R Z6167 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3876,Z7032,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R (R Z7117 u58 58) u92 92),(R u1 Z12 1)⟩,⟨Z1096,Z4828,(R Z7836 u58 58),Z1096⟩,⟨(R Z1974 u104 104),Z5542,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3056 127),(R (R Z6266 u83 83) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z263,(R Z4302 u86 86),(R Z7278 u82 82),Z263⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5087 u86 86) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2240 u111 111),Z5670,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3295 127),(R (R Z6649 u58 58) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z477,Z4496,(R Z7485 u58 58),Z477⟩,⟨Z1532,Z5190,Z1532,Z1532⟩,⟨(R u49 Z2518 49),(R Z5782 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,(R Z6816 u68 68),Z3553,Z3553⟩⟩,⟨⟨(R Z723 u80 80),(R Z4668 u106 106),Z7707,(R Z723 u80 80)⟩,⟨Z1827,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1827,Z1827⟩,⟨Z2767,(R Z5994 u68 68),Z2767,Z2767⟩,⟨Z3722,(R Z6930 u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4048 u126 126),(R (R Z7177 u82 82) u83 83),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4858 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2034,Z5561,Z2034,Z2034⟩,⟨(R u116 Z3111 116),Z6410,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4344 u106 106),(R (R Z7338 u83 83) u92 92),(R Z296 u86 86)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨(R u112 (R u76 Z2286 76) 112),Z5714,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,⟨Z3352,(R Z6711 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R Z536 u12 12),Z4536,(R Z7613 u104 104),(R Z536 u12 12)⟩,⟨Z1606,(R (R Z5333 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z5814,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,(R Z6837 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),(R Z4730 u126 126),Z7736,(R u79 Z752 79)⟩,⟨Z1893,Z5444,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6062,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,(R Z6980 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4164 u106 106),(R (R Z7228 u82 82) u92 92),(R u1 Z91 1)⟩,⟨Z1257,(R Z4876 u106 106),Z1257,Z1257⟩,⟨Z2108,Z5584,Z2108,Z2108⟩,⟨(R Z3200 u58 58),(R Z6486 u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4400,(R (R Z7379 u83 83) u104 104),(R u79 Z343 79)⟩,⟨Z1481,(R Z5137 u126 126),Z1481,Z1481⟩,⟨(R Z2347 u111 111),(R (R Z5737 u106 106) u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3417,(R Z6739 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),Z4580,(R Z7647 u92 92),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5357 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5840 u106 106),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3649,(R (R Z6862 u58 58) u68 68),Z3649,Z3649⟩⟩,⟨⟨(R Z888 u20 20),(R Z4787 u86 86),Z7764,(R Z888 u20 20)⟩,⟨Z1926,(R Z5481 u106 106),Z1926,Z1926⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6122 u92 92),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3858,(R Z7009 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4262 u86 86),(R Z7251 u82 82),(R u1 Z201 1)⟩,⟨Z1291,Z4901,Z1291,Z1291⟩,⟨Z2151,Z5622,Z2151,Z2151⟩,⟨(R u127 Z3250 127),Z6562,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4452,Z7434,(R u1 Z414 1)⟩,⟨Z1507,Z5159,Z1507,Z1507⟩,⟨(R u112 Z2389 112),Z5762,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,(R (R Z6769 u68 68) u83 83),Z3493,Z3493⟩⟩,⟨⟨Z694,(R Z4621 u106 106),(R (R Z7677 u58 58) u92 92),Z694⟩,⟨Z1787,(R Z5379 u86 86),Z1787,Z1787⟩,⟨(R u116 Z2694 116),Z5879,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3689,(R (R Z6901 u82 82) u83 83),Z3689,Z3689⟩⟩,⟨⟨Z1065,Z4810,(R Z7798 u104 104),Z1065⟩,⟨Z1942,Z5518,Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3880,(R Z7043 u82 82),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,Z7135,(R u65 Z21 65)⟩,⟨Z1129,(R Z4837 u126 126),(R Z7848 u58 58),Z1129⟩,⟨Z1978,Z5546,Z1978,Z1978⟩,⟨(R u127 Z3063 127),(R Z6286 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z271,(R (R Z4312 u86 86) u126 126),(R (R Z7286 u58 58) u82 82),Z271⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨Z2245,(R Z5690 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3299 127),Z6658,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z484,(R Z4510 u126 126),(R Z7576 u92 92),Z484⟩,⟨(R Z1549 u126 126),(R Z5314 u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u113 Z2527 113),(R Z5789 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R (R Z6820 u68 68) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R Z7714 u104 104),(R u15 Z730 15)⟩,⟨Z1836,(R Z5409 u86 86),Z1836,Z1836⟩,⟨Z2773,(R Z6006 u68 68),Z2773,Z2773⟩,⟨Z3733,Z6937,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4136,(R (R Z7190 u82 82) u92 92),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),Z4862,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2042,(R Z5566 u106 106),Z2042,Z2042⟩,⟨(R u63 Z3127 63),(R Z6423 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,Z4358,(R Z7348 u83 83),Z300⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5114 u126 126),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2304,Z5719,Z2304,Z2304⟩,⟨Z3372,(R Z6718 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4548,(R Z7626 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),(R (R Z5339 u86 86) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z5821 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,(R (R Z6841 u68 68) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),Z4754,Z7742,(R u15 Z761 15)⟩,⟨Z1899,Z5449,Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z6074 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3810,(R Z6985 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4178,(R (R Z7236 u82 82) u92 92),(R u65 Z127 65)⟩,⟨Z1264,(R Z4882 u126 126),Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z5591 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6507 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z353,Z4416,(R (R Z7394 u58 58) u83 83),Z353⟩,⟨Z1494,(R Z5141 u106 106),Z1494,Z1494⟩,⟨Z2355,Z5744,Z2355,Z2355⟩,⟨Z3451,(R (R Z6749 u68 68) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),Z4590,(R (R Z7653 u92 92) u104 104),(R u79 Z646 79)⟩,⟨Z1730,(R Z5364 u86 86),Z1730,Z1730⟩,⟨(R u116 Z2678 116),(R Z5845 u106 106),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3656,(R (R Z6867 u68 68) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z938 u20 20),(R Z4791 u86 86),Z7771,(R Z938 u20 20)⟩,⟨Z1930,(R Z5492 u106 106),Z1930,Z1930⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6142 u104 104),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3862,(R Z7015 u58 58),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4270 u86 86),(R (R Z7258 u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1300,(R Z5074 u86 86),Z1300,Z1300⟩,⟨(R Z2162 u58 58),(R Z5636 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3256 127),(R Z6574 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4468 u126 126),Z7440,(R u65 Z434 65)⟩,⟨Z1511,(R Z5165 u106 106),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5767 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,(R (R Z6777 u68 68) u83 83),Z3500,Z3500⟩⟩,⟨⟨Z702,Z4632,(R (R Z7684 u58 58) u92 92),Z702⟩,⟨Z1798,(R (R Z5383 u86 86) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z5931,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R Z6906 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R Z1072 u86 86),Z4814,(R Z7807 u58 58),(R Z1072 u86 86)⟩,⟨Z1955,(R Z5525 u106 106),Z1955,Z1955⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6206 u82 82) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3884,(R (R Z7067 u58 58) u83 83),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R Z7151 u58 58),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z4847,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z5551,Z2016,Z2016⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z6302 u92 92),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z277,Z4326,(R (R Z7295 u83 83) u92 92),Z277⟩,⟨Z1357,(R Z5101 u126 126),Z1357,Z1357⟩,⟨(R (R Z2265 u12 12) u48 48),Z5705,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3319,(R Z6671 u58 58),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z496 76),Z4518,(R Z7590 u104 104),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5796 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,(R (R Z6824 u68 68) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),Z4700,Z7721,(R u15 Z735 15)⟩,⟨Z1846,(R (R Z5417 u86 86) u126 126),Z1846,Z1846⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6027 u58 58) u68 68),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3739,Z6960,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R (R Z7195 u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u88 Z1228 88),(R Z4867 u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2051 u48 48),(R (R Z5571 u106 106) u126 126),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3163 127),(R Z6446 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4368 u126 126),(R (R Z7355 u83 83) u104 104),(R u15 Z314 15)⟩,⟨Z1465,(R Z5120 u106 106),Z1465,Z1465⟩,⟨Z2326,(R Z5725 u106 106),Z2326,Z2326⟩,⟨Z3380,(R Z6722 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z557 79),Z4556,(R (R Z7636 u92 92) u104 104),(R u79 Z557 79)⟩,⟨Z1659,(R Z5343 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z5826,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3635,(R Z6848 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4759,(R Z7748 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5457 u106 106),Z1912,Z1912⟩,⟨Z2855,Z6086,Z2855,Z2855⟩,⟨Z3826,Z6993,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4186 u126 126),(R Z7240 u82 82),(R (R Z162 u12 12) u20 20)⟩,⟨Z1282,(R Z4887 u106 106),Z1282,Z1282⟩,⟨Z2137,(R Z5607 u126 126),Z2137,Z2137⟩,⟨(R u63 Z3237 63),Z6539,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z371,Z4428,Z7421,Z371⟩,⟨Z1499,Z5148,Z1499,Z1499⟩,⟨Z2366,Z5753,Z2366,Z2366⟩,⟨Z3458,(R (R Z6754 u68 68) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),Z4600,(R (R Z7660 u92 92) u104 104),(R u79 Z658 79)⟩,⟨Z1737,(R Z5370 u86 86),Z1737,Z1737⟩,⟨(R u116 Z2684 116),(R (R Z5852 u106 106) u126 126),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3666,(R Z6876 u68 68),Z3666,Z3666⟩⟩,⟨⟨Z1025,(R Z4796 u86 86),(R Z7780 u104 104),Z1025⟩,⟨Z1934,Z5506,Z1934,Z1934⟩,⟨(R u49 Z2932 49),Z6154,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3868,(R (R Z7021 u58 58) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4278 u86 86),(R Z7266 u82 82),(R u65 Z237 65)⟩,⟨Z1321,(R Z5078 u86 86),Z1321,Z1321⟩,⟨Z2214,Z5653,Z2214,Z2214⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6623,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4478,Z7451,(R u65 Z446 65)⟩,⟨Z1515,(R Z5172 u106 106),Z1515,Z1515⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z5772 u106 106),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3524,(R (R Z6786 u68 68) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z714,(R Z4646 u126 126),(R Z7690 u104 104),Z714⟩,⟨Z1815,(R (R Z5389 u86 86) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2733 113),(R Z5958 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,(R Z6911 u82 82),Z3706,Z3706⟩⟩,⟨⟨Z1082,Z4818,(R Z7817 u58 58),Z1082⟩,⟨Z1959,Z5533,Z1959,Z1959⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6226 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,⟨Z3963,Z7105,Z3963,Z3963⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R (R Z7111 u92 92) u104 104),(R u1 Z6 1)⟩,⟨Z1093,Z4824,(R Z7828 u104 104),Z1093⟩,⟨Z1970,Z5539,Z1970,Z1970⟩,⟨(R u63 Z3037 63),(R Z6254 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,(R (R Z4288 u86 86) u106 106),(R (R Z7274 u82 82) u104 104),Z258⟩,⟨(R Z1337 u92 92),(R Z5083 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2235,Z5663,Z2235,Z2235⟩,⟨(R u63 Z3269 63),(R Z6639 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,(R Z4488 u106 106),(R Z7472 u104 104),Z459⟩,⟨Z1520,Z5178,Z1520,Z1520⟩,⟨(R u49 Z2512 49),(R Z5778 u126 126),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3540,(R Z6810 u68 68),Z3540,Z3540⟩⟩,⟨⟨(R Z719 u80 80),(R Z4662 u106 106),Z7700,(R Z719 u80 80)⟩,⟨Z1822,(R (R Z5398 u86 86) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R Z5986 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R Z6923 u83 83),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R Z7169 u58 58),(R u65 Z30 65)⟩,⟨Z1171,(R Z4852 u106 106),Z1171,Z1171⟩,⟨(R Z2029 u111 111),(R Z5558 u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u116 Z3105 116),Z6326,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z291,Z4336,(R (R Z7331 u58 58) u83 83),Z291⟩,⟨(R Z1390 u92 92),Z5106,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2277 76),(R Z5710 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3326,Z6695,Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z4528 u106 106),(R Z7604 u58 58),Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5330 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z5804,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3596,(R Z6830 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R Z7729 u58 58),(R u79 Z748 79)⟩,⟨Z1871,(R Z5436 u106 106),Z1871,Z1871⟩,⟨Z2806,Z6050,Z2806,Z2806⟩,⟨Z3746,(R Z6972 u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R Z7225 u82 82),(R u65 Z70 65)⟩,⟨Z1247,Z4873,Z1247,Z1247⟩,⟨Z2087,Z5578,Z2087,Z2087⟩,⟨Z3197,(R (R Z6467 u92 92) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z335 79),Z4388,(R Z7368 u83 83),(R u79 Z335 79)⟩,⟨Z1478,(R Z5131 u106 106),Z1478,Z1478⟩,⟨(R Z2343 u111 111),(R Z5733 u106 106),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3397,(R (R Z6731 u68 68) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),Z4570,(R (R Z7642 u58 58) u92 92),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5353 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5836 u126 126),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3644,(R (R Z6856 u68 68) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z885 u20 20),(R Z4767 u126 126),(R Z7758 u58 58),(R Z885 u20 20)⟩,⟨Z1923,(R Z5472 u126 126),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6106 u83 83),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3831,(R Z7000 u58 58),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4258 u86 86),(R (R Z7247 u58 58) u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨Z1288,Z4895,Z1288,Z1288⟩,⟨Z2145,(R Z5616 u126 126),Z2145,Z2145⟩,⟨(R u63 Z3247 63),Z6550,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4444 u106 106),(R Z7429 u92 92),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1504,Z5155,Z1504,Z1504⟩,⟨(R u112 Z2376 112),Z5759,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3488,(R (R Z6762 u68 68) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z689,Z4616,(R (R Z7669 u92 92) u104 104),Z689⟩,⟨(R Z1763 u106 106),(R (R Z5375 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z5866,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3683,Z6891,Z3683,Z3683⟩⟩,⟨⟨Z1048,Z4803,(R Z7793 u58 58),Z1048⟩,⟨Z1939,Z5511,Z1939,Z1939⟩,⟨(R u113 Z2952 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3877,(R Z7033 u58 58),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,Z7126,(R u1 Z18 1)⟩,⟨(R Z1097 u24 24),Z4829,(R Z7839 u58 58),(R Z1097 u24 24)⟩,⟨Z1975,Z5543,Z1975,Z1975⟩,⟨(R u127 Z3057 127),(R Z6270 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z267,(R Z4306 u86 86),(R (R Z7282 u58 58) u82 82),Z267⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨(R Z2241 u111 111),(R Z5671 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6650 u58 58) u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z478,Z4502,(R Z7488 u58 58),Z478⟩,⟨Z1538,(R Z5191 u126 126),Z1538,Z1538⟩,⟨(R u49 Z2524 49),Z5786,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,(R (R Z6817 u58 58) u68 68),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4670 u106 106) u126 126),Z7708,(R u15 Z726 15)⟩,⟨Z1829,(R Z5405 u86 86),Z1829,Z1829⟩,⟨Z2768,(R Z5998 u68 68),Z2768,Z2768⟩,⟨Z3725,(R Z6934 u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4126 u86 86),(R (R Z7179 u82 82) u83 83),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4859,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2036,Z5563,Z2036,Z2036⟩,⟨(R u116 Z3114 116),Z6411,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z297 u86 86),Z4348,(R (R (R Z7342 u58 58) u83 83) u92 92),(R Z297 u86 86)⟩,⟨Z1401,Z5110,Z1401,Z1401⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5715,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3353,(R (R Z6714 u68 68) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4542,(R Z7616 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1627 u24 24),(R Z5334 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R Z5817 u106 106),Z2541,Z2541⟩,⟨Z3616,(R (R Z6838 u58 58) u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z754 79),(R Z4732 u126 126),Z7739,(R u79 Z754 79)⟩,⟨Z1894,Z5445,Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6063,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R (R Z6981 u58 58) u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R (R Z7229 u82 82) u92 92),(R u1 Z92 1)⟩,⟨Z1259,Z4877,Z1259,Z1259⟩,⟨Z2109,(R Z5585 u126 126),Z2109,Z2109⟩,⟨Z3201,(R (R Z6490 u58 58) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z344 79),Z4402,(R (R Z7381 u83 83) u104 104),(R u79 Z344 79)⟩,⟨Z1482,Z5138,Z1482,Z1482⟩,⟨Z2348,Z5738,Z2348,Z2348⟩,⟨Z3418,(R (R Z6741 u68 68) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),Z4584,(R Z7648 u92 92),(R u15 Z622 15)⟩,⟨Z1712,(R Z5361 u86 86),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5841 u106 106),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3651,(R (R Z6863 u68 68) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z889,(R Z4788 u86 86),(R Z7765 u58 58),Z889⟩,⟨Z1927,(R Z5488 u106 106),Z1927,Z1927⟩,⟨(R u116 Z2886 116),Z6126,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3859,Z7011,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4263 u86 86),(R Z7252 u82 82),(R u1 Z213 1)⟩,⟨Z1293,(R Z4902 u126 126),Z1293,Z1293⟩,⟨Z2154,Z5626,Z2154,Z2154⟩,⟨(R u127 Z3252 127),Z6563,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4458,(R Z7437 u104 104),(R u1 Z415 1)⟩,⟨Z1508,Z5162,Z1508,Z1508⟩,⟨(R (R Z2399 u106 106) u126 126),Z5763,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3495,(R (R Z6771 u68 68) u83 83),Z3495,Z3495⟩⟩,⟨⟨Z695,(R Z4624 u106 106),(R Z7680 u92 92),Z695⟩,⟨Z1788,(R Z5380 u86 86),Z1788,Z1788⟩,⟨Z2700,Z5903,Z2700,Z2700⟩,⟨Z3690,(R Z6902 u82 82),Z3690,Z3690⟩⟩,⟨⟨Z1069,Z4811,(R Z7799 u104 104),Z1069⟩,⟨Z1943,(R Z5520 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2958 113),(R Z6190 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3881,(R Z7048 u82 82),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u106 106),(R Z7136 u58 58),(R u65 Z22 65)⟩,⟨Z1141,Z4838,(R Z7851 u58 58),Z1141⟩,⟨Z1989,Z5548,Z1989,Z1989⟩,⟨Z3068,(R (R Z6290 u58 58) u83 83),Z3068,Z3068⟩⟩,⟨⟨Z272,Z4314,(R (R Z7289 u58 58) u82 82),Z272⟩,⟨Z1350,(R Z5095 u106 106),Z1350,Z1350⟩,⟨Z2250,(R (R Z5692 u106 106) u126 126),Z2250,Z2250⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6667,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4512 u126 126),(R (R Z7577 u58 58) u92 92),(R u76 Z486 76)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5315 u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2528 113),Z5790,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,(R (R Z6821 u68 68) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R Z7716 u104 104),(R u15 Z731 15)⟩,⟨Z1840,(R (R Z5411 u86 86) u126 126),Z1840,Z1840⟩,⟨Z2776,(R Z6011 u68 68),Z2776,Z2776⟩,⟨Z3735,(R Z6939 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R Z7191 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4863,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2043,(R Z5567 u106 106),Z2043,Z2043⟩,⟨(R u63 Z3128 63),Z6430,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4362,(R Z7349 u83 83),(R u15 Z305 15)⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2316,Z5722,Z2316,Z2316⟩,⟨Z3373,(R (R Z6719 u68 68) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z550 79),(R Z4550 u126 126),(R Z7629 u58 58),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R Z5340 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z5822 u106 106) u126 126),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3620,(R Z6843 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z766 15),Z4756,Z7744,(R u15 Z766 15)⟩,⟨Z1900,Z5451,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6075 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3813,Z6988,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R (R (R Z7237 u58 58) u82 82) u92 92),(R u65 Z129 65)⟩,⟨Z1265,(R Z4883 u106 106),Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z5597 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3233 63),Z6519,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z357,(R Z4418 u126 126),(R (R Z7397 u58 58) u83 83),Z357⟩,⟨Z1495,Z5145,Z1495,Z1495⟩,⟨Z2356,Z5750,Z2356,Z2356⟩,⟨Z3452,(R (R Z6751 u68 68) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),Z4592,(R Z7655 u92 92),(R u79 Z647 79)⟩,⟨Z1734,(R Z5365 u86 86),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z5846 u106 106) u126 126),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3661,(R (R (R Z6868 u58 58) u68 68) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4792 u86 86) u106 106),(R Z7775 u58 58),(R Z940 u20 20)⟩,⟨Z1931,(R (R Z5493 u106 106) u126 126),Z1931,Z1931⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6143 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3863,(R Z7017 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4272 u86 86),(R Z7260 u82 82),(R u65 Z227 65)⟩,⟨Z1302,(R Z5075 u86 86),Z1302,Z1302⟩,⟨Z2191,(R (R Z5637 u106 106) u126 126),Z2191,Z2191⟩,⟨(R u127 Z3257 127),(R Z6575 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,Z7442,(R u65 Z437 65)⟩,⟨Z1512,Z5166,Z1512,Z1512⟩,⟨(R u112 Z2492 112),(R Z5768 u106 106),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3505,(R (R Z6781 u68 68) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z703,Z4638,(R (R Z7687 u58 58) u92 92),Z703⟩,⟨Z1812,(R Z5384 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2727 113),Z5947,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3701,(R Z6907 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R Z1074 u86 86),Z4815,(R Z7811 u58 58),(R Z1074 u86 86)⟩,⟨Z1956,Z5530,Z1956,Z1956⟩,⟨(R Z3013 u126 126),(R (R Z6207 u82 82) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩,⟨Z3885,(R Z7070 u92 92),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R Z7156 u104 104),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R Z4848 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5552 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3094 u58 58),Z6310,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z282,Z4328,(R Z7296 u83 83),Z282⟩,⟨Z1361,Z5102,Z1361,Z1361⟩,⟨(R u112 Z2273 112),(R Z5706 u126 126),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,Z6674,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z497 76),Z4520,Z7595,(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5326 u86 86) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5797 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,(R (R Z6825 u68 68) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z737 15),Z4704,(R Z7722 u58 58),(R u15 Z737 15)⟩,⟨(R u116 Z1847 116),Z5420,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2802 u86 86),Z6030,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3741,(R Z6964 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R Z7197 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4868,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2052 u48 48),Z5572,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3164 127),(R Z6450 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4372,(R Z7357 u83 83),(R u15 Z320 15)⟩,⟨Z1468,(R Z5126 u126 126),Z1468,Z1468⟩,⟨Z2327,Z5726,Z2327,Z2327⟩,⟨Z3392,(R (R Z6724 u68 68) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z595 76),Z4558,(R Z7637 u92 92),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5345 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5827 u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3637,(R (R Z6849 u68 68) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4761 u106 106),(R Z7749 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5466 u106 106),Z1918,Z1918⟩,⟨Z2859,Z6094,Z2859,Z2859⟩,⟨Z3827,(R Z6994 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4188 u126 126),(R (R Z7241 u82 82) u104 104),(R Z163 u12 12)⟩,⟨Z1283,(R (R Z4888 u106 106) u126 126),Z1283,Z1283⟩,⟨Z2138,Z5608,Z2138,Z2138⟩,⟨(R u63 Z3238 63),(R Z6542 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4432,(R Z7422 u58 58),(R Z374 u24 24)⟩,⟨Z1500,Z5149,Z1500,Z1500⟩,⟨Z2367,(R Z5754 u106 106),Z2367,Z2367⟩,⟨Z3460,(R (R Z6755 u68 68) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),Z4602,(R Z7662 u92 92),(R u79 Z659 79)⟩,⟨(R Z1759 u106 106),(R Z5371 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z5855,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3668,(R (R Z6877 u58 58) u68 68),Z3668,Z3668⟩⟩,⟨⟨Z1031,(R Z4797 u86 86),(R (R Z7781 u58 58) u104 104),Z1031⟩,⟨Z1935,(R Z5507 u126 126),Z1935,Z1935⟩,⟨(R u113 Z2940 113),Z6162,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3873,(R Z7026 u58 58),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4280 u86 86),(R Z7267 u82 82),(R u65 Z238 65)⟩,⟨Z1324,(R Z5079 u86 86),Z1324,Z1324⟩,⟨Z2215,Z5654,Z2215,Z2215⟩,⟨Z3264,(R Z6627 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),Z4480,(R Z7452 u58 58),(R u65 Z447 65)⟩,⟨Z1516,(R Z5173 u106 106),Z1516,Z1516⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R (R Z5773 u106 106) u126 126),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨Z3527,(R Z6788 u68 68),Z3527,Z3527⟩⟩,⟨⟨Z715,(R Z4648 u126 126),Z7692,Z715⟩,⟨Z1817,(R (R Z5390 u86 86) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3708,(R Z6912 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1083,(R Z4819 u106 106),(R Z7821 u104 104),Z1083⟩,⟨Z1960,Z5534,Z1960,Z1960⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z6230 u58 58) u82 82),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,⟨Z3978,(R Z7106 u58 58),Z3978,Z3978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31660 ok31660)
