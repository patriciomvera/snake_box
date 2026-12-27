import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s19919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981897974504865808) (lf 57349) (lf 57349)) (node (lf 67623924949035) (lf 122608700391436) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742795) (lf 7305793456577180106802) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 3422773267) (lf 918820090991198236) (lf 3422773267) (lf 3422773267)) (node (lf 99739700883462732043010058) (lf 12818677820) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 909834884116725828) (lf 2039929) (lf 2039929)) (lf 107212584452112)) (node (node (lf 6107127819) (lf 136347495432238) (lf 6107127819) (lf 6107127819)) (node (lf 1531287651155066900) (lf 882803388063301640) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 2105567) (lf 138546786975779)) (node (node (lf 352291) (lf 1135007169977516086) (lf 352291) (lf 352291)) (node (lf 123709890977997) (lf 14496464908) (lf 123709890977997) (lf 123709890977997)) (lf 3195179) (lf 981902379597906006))) (node (node (node (lf 1409359877) (lf 981868287690653720) (lf 1409359877) (lf 1409359877)) (node (lf 68723570810909) (lf 1004410478975811604) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584211023) (lf 909834881834975288) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 1946361877) (lf 7527091322972686172188) (lf 1946361877) (lf 1946361877)) (node (lf 51132458639373) (lf 118760544133190) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389615723) (lf 118760544305222) (lf 8389615723) (lf 8389615723)) (lf 107212584681496)) (node (node (lf 85837127663781805736280084) (lf 138546787516462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136904298930391) (lf 81367887151116) (lf 136904298930391) (lf 136904298930391)) (lf 8657969249) (lf 13087146036)) (node (node (lf 92487031319405306755432466) (lf 1008918473160097856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 794719) (lf 882786895388966932) (lf 794719) (lf 794719)) (lf 3391803) (lf 83565970915344))) (node (node (node (lf 5033271307) (lf 7527091320773662916632) (lf 5033271307) (lf 5033271307)) (node (lf 581699) (lf 12818743334) (lf 581699) (lf 581699)) (node (lf 8255332403) (lf 14496464952) (lf 8255332403) (lf 8255332403)) (lf 3449251)) (node (node (lf 5838921751) (lf 9298077833243826683932) (lf 5838921751) (lf 5838921751)) (node (lf 13893197967) (lf 115455701016658) (lf 13893197967) (lf 13893197967)) (node (lf 16846119099) (lf 990907374527807570) (lf 16846119099) (lf 16846119099)) (lf 878301993364799516)) (node (node (lf 221199) (lf 113254932676660) (lf 221199) (lf 221199)) (node (lf 104575551798932480008470554) (lf 882803388063301644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3383707) (lf 107214866481210)) (node (node (lf 64325524299797) (lf 1135019264605814860) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101304993) (lf 118757188861972) (lf 15101304993) (lf 15101304993)) (lf 3342661) (lf 918820090991050768))) (node (node (node (lf 3154239499) (lf 7600977376260437671960) (lf 3154239499) (lf 3154239499)) (node (lf 12027664488512300269574) (lf 12818284600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389566517) (lf 115456506216508) (lf 8389566517) (lf 8389566517)) (lf 3441023)) (node (node (lf 10330428900450345598984) (lf 918834384642424878) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 981902380672499858) (lf 122610311331932) (lf 981902380672499858) (lf 981902380672499858)) (lf 140754468946140) (lf 107214597963822)) (node (node (lf 1826959) (lf 117655261069364) (lf 1826959) (lf 1826959)) (node (lf 6241869901) (lf 909834881834975244) (lf 6241869901) (lf 6241869901)) (lf 3424537) (lf 13087146048)) (node (node (lf 35737953558581) (lf 12818677768) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 120954064437286) (lf 7852630117) (lf 7852630117)) (lf 3539279) (lf 4295393296)))) (node (node (node (node (lf 90119) (lf 702645109048705048) (lf 90119) (lf 90119)) (node (lf 137451705688242) (lf 122609640030220) (lf 137451705688242) (lf 137451705688242)) (node (lf 16040943819) (lf 882803390747803698) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 10403094675) (lf 1116978477548290076) (lf 10403094675) (lf 10403094675)) (node (lf 113813212455051) (lf 1004418178778546244) (lf 113813212455051) (lf 113813212455051)) (node (lf 13872528070710259515448) (lf 945863680867319876) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214597963792)) (node (node (lf 12550643867) (lf 1008918473160097838) (lf 12550643867) (lf 12550643867)) (node (lf 12618104422856248672326) (lf 108856349229064) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056415) (lf 4295393315)) (node (node (lf 10994736874783047434250) (lf 9298276005921082507318) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733389981) (lf 81367887298580) (lf 121510733389981) (lf 121510733389981)) (lf 3359023) (lf 1135024766928781398))) (node (node (node (lf 1543577607) (lf 1134990677302951960) (lf 1543577607) (lf 1543577607)) (node (lf 516155) (lf 1004423673115541524) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 107759387836472) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 85772108734610) (lf 837755300114546716) (lf 85772108734610) (lf 85772108734610)) (node (lf 13758980293) (lf 108858899685446) (lf 13758980293) (lf 13758980293)) (node (lf 8255332411) (lf 8117513259410799607882) (lf 8255332411) (lf 8255332411)) (lf 918817891967852568)) (node (node (lf 121506572230805) (lf 918834384642424884) (lf 121506572230805) (lf 121506572230805)) (node (lf 136903762043033) (lf 81371108376588) (lf 136903762043033) (lf 136903762043033)) (lf 17249050849) (lf 138546787147828)) (node (node (lf 133053122240658) (lf 1117005965339246656) (lf 133053122240658) (lf 133053122240658)) (node (lf 1843423) (lf 81371645575188) (lf 1843423) (lf 1843423)) (lf 3350935) (lf 83567178874896))) (node (node (node (lf 15944059559947) (lf 9297978751853001097240) (lf 15944059559947) (lf 15944059559947)) (node (lf 1630403) (lf 107764957872170) (lf 1630403) (lf 1630403)) (node (lf 16846315731) (lf 7785513016) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 14429659287) (lf 9298275991627431346204) (lf 14429659287) (lf 14429659287)) (node (lf 15101190349) (lf 122609640308818) (lf 15101190349) (lf 15101190349)) (node (lf 68727732019293) (lf 7785513064) (lf 68727732019293) (lf 68727732019293)) (lf 918820090991370268)) (node (node (lf 1319067) (lf 7516717108) (lf 1319067) (lf 1319067)) (node (lf 138003542139083) (lf 108856349229068) (lf 138003542139083) (lf 138003542139083)) (lf 3293449) (lf 981891933633462330)) (node (node (lf 31339772796967) (lf 9298167937122211463254) (lf 31339772796967) (lf 31339772796967)) (node (lf 942115) (lf 97860561813542) (lf 942115) (lf 942115)) (lf 3293511) (lf 3490037776))) (node (node (node (lf 13892706439) (lf 9298077831044803428376) (lf 13892706439) (lf 13892706439)) (node (lf 14430101703) (lf 14496030776) (lf 14430101703) (lf 14430101703)) (node (lf 8121147479) (lf 120953259130940) (lf 8121147479) (lf 8121147479)) (lf 107212584542232)) (node (node (lf 87971199107220) (lf 918836583665713198) (lf 87971199107220) (lf 87971199107220)) (node (lf 6241804357) (lf 7248609375) (lf 6241804357) (lf 6241804357)) (lf 16980590812) (lf 13086752814)) (node (node (lf 4362346525) (lf 1135026961187029044) (lf 4362346525) (lf 4362346525)) (node (lf 51133398229021) (lf 107759387836428) (lf 51133398229021) (lf 51133398229021)) (lf 3391773) (lf 963882483530252364)) (node (node (lf 66524816023607) (lf 7785406472) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274567) (lf 14495973418) (lf 7047274567) (lf 7047274567)) (lf 3539285) (lf 7516618768)))) (node (node (node (node (lf 1138823) (lf 702645112269930520) (lf 1138823) (lf 1138823)) (node (lf 35738222026781) (lf 12818645004) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129722712141) (lf 97864320385074) (lf 62129722712141) (lf 62129722712141)) (lf 3162467)) (node (node (lf 14161207443) (lf 85766202359836) (lf 14161207443) (lf 14161207443)) (node (lf 1679437) (lf 122608700686404) (lf 1679437) (lf 1679437)) (node (lf 140754200477912) (lf 118760410021956) (lf 140754200477912) (lf 140754200477912)) (lf 113262784528400)) (node (node (lf 12550627467) (lf 1008919572671741998) (lf 12550627467) (lf 12550627467)) (node (lf 119311441748167) (lf 107756703416328) (lf 119311441748167) (lf 119311441748167)) (lf 9445859000902036996286) (lf 112155286855732)) (node (node (lf 11142328850567594852366) (lf 1116994970222854202) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103322218653) (lf 801722101559345172) (lf 139103322218653) (lf 139103322218653)) (lf 3162419) (lf 1135026965952036954))) (node (node (node (lf 13355901063) (lf 918817891967991832) (lf 13355901063) (lf 13355901063)) (node (lf 1564855) (lf 12818137126) (lf 1564855) (lf 1564855)) (node (lf 1657395039200723052) (lf 108858899480632) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408241)) (node (node (lf 10470228117) (lf 1008892084880932892) (lf 10470228117) (lf 10470228117)) (node (lf 120960038027460) (lf 122610043666506) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980599027) (lf 990902975944425546) (lf 16980599027) (lf 16980599027)) (lf 963877532842246168)) (node (node (lf 990879889489084564) (lf 1135007169977434164) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711884953) (lf 111055640772620) (lf 16711884953) (lf 16711884953)) (lf 3187075) (lf 918841538581725238)) (node (node (lf 31339638579221) (lf 1117015860944044096) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843297) (lf 882786898610257940) (lf 1843297) (lf 1843297)) (lf 3473729) (lf 981868287690473488))) (node (node (node (lf 42333143965709) (lf 918817891968090136) (lf 42333143965709) (lf 42333143965709)) (node (lf 6778626117) (lf 122610311200810) (lf 6778626117) (lf 6778626117)) (node (lf 68727597867123) (lf 107759119401020) (lf 68727597867123) (lf 68727597867123)) (lf 3391869)) (node (node (lf 14429642887) (lf 112155286732846) (lf 14429642887) (lf 14429642887)) (node (lf 1728595) (lf 14496366687) (lf 1728595) (lf 1728595)) (lf 68727329366077) (lf 981891931620196380)) (node (node (lf 1826977) (lf 1008918473160097844) (lf 1826977) (lf 1826977)) (node (lf 9224371956933029675162) (lf 7248216076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 1135014320964337722)) (node (node (lf 30239992635415) (lf 12818137096) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 14495973414) (lf 1892547) (lf 1892547)) (lf 3244363) (lf 112155286683664))) (node (node (node (lf 1224988445433233416) (lf 9150593950447406153752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8486466157489704943750) (lf 12818677816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986667575) (lf 7785480252) (lf 7986667575) (lf 7986667575)) (lf 13086752803)) (node (node (lf 118757994471574) (lf 1008908577555300398) (lf 118757994471574) (lf 118757994471574)) (node (lf 5570600981) (lf 7785513055) (lf 5570600981) (lf 5570600981)) (lf 1056879) (lf 119859854393390)) (node (node (lf 6509830169) (lf 136347495825460) (lf 6509830169) (lf 6509830169)) (node (lf 6510321693) (lf 111057654333452) (lf 6510321693) (lf 6510321693)) (lf 3490079) (lf 1117004870861127756)) (node (node (lf 66524279119897) (lf 6375653388) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911047) (lf 97860561862706) (lf 16040911047) (lf 16040911047)) (lf 3473751) (lf 1116992771199516688)))) (node (node (node (node (lf 1597579) (lf 837753097467314200) (lf 1597579) (lf 1597579)) (node (lf 68723570860061) (lf 14966226956) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429734148749317144652) (lf 6979813432) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342691)) (node (node (lf 1677893651) (lf 85769423585308) (lf 1677893651) (lf 1677893651)) (node (lf 59929625469003) (lf 107759924928580) (lf 59929625469003) (lf 59929625469003)) (node (lf 140754200477912) (lf 107759388131396) (lf 140754200477912) (lf 140754200477912)) (lf 13087146000)) (node (node (lf 33537051025421) (lf 123152819290158) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076798002144061571222) (lf 7785119752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067521) (lf 119859854393396)) (node (node (lf 32439284441139) (lf 9298167921729048674362) (lf 32439284441139) (lf 32439284441139)) (node (lf 1135030266232520860) (lf 118757188370452) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3424567) (lf 136352529055856))) (node (node (node (lf 1188959098322862084) (lf 83570400329752) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11806492703664705601568) (lf 122608700391462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255348851) (lf 990907372917112888) (lf 8255348851) (lf 8255348851)) (lf 3539313)) (node (node (lf 3691192343) (lf 7896125283639350624284) (lf 3691192343) (lf 3691192343)) (node (lf 12322920488879339945998) (lf 118761350226002) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315739) (lf 990910679370924114) (lf 16846315739) (lf 16846315739)) (lf 1116999920173121560)) (node (node (lf 270363) (lf 102262098051124) (lf 270363) (lf 270363)) (node (lf 51133398212635) (lf 108856349114380) (lf 51133398212635) (lf 51133398212635)) (lf 3318163) (lf 1008913531129298998)) (node (node (lf 64324987412501) (lf 8043708269816829296716) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 8117513229723985657876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178821) (lf 1134990677302771728))) (node (node (node (lf 1140973579) (lf 1008889885857677336) (lf 1140973579) (lf 1140973579)) (node (lf 1630279) (lf 882810542271004722) (lf 1630279) (lf 1630279)) (node (lf 68727597867061) (lf 111057654333500) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)) (node (node (lf 31337759301641) (lf 7516618798) (lf 31337759301641) (lf 31337759301641)) (node (lf 50033618214931) (lf 14496464959) (lf 50033618214931) (lf 50033618214931)) (lf 114852675792889672658288700) (lf 1135014318951071772)) (node (node (lf 1826971) (lf 113257214492724) (lf 1826971) (lf 1826971)) (node (lf 6510321755) (lf 120952453562380) (lf 6510321755) (lf 6510321755)) (lf 3457297) (lf 113262784528448)) (node (node (lf 104465887019158) (lf 122609103093768) (lf 104465887019158) (lf 104465887019158)) (node (lf 133056612319426) (lf 6979813414) (lf 133056612319426) (lf 133056612319426)) (lf 3408207) (lf 136347495284752))) (node (node (node (lf 1204243) (lf 85765397004316) (lf 1204243) (lf 1204243)) (node (lf 14497136836) (lf 122608700391484) (lf 14497136836) (lf 14497136836)) (node (lf 16577880247) (lf 7748542345840383574084) (lf 16577880247) (lf 16577880247)) (lf 123158389325859)) (node (node (lf 3959660571) (lf 112155286831150) (lf 3959660571) (lf 3959660571)) (node (lf 7852498965) (lf 945837291111350280) (lf 7852498965) (lf 7852498965)) (lf 115457138689183988937637950) (lf 13087146030)) (node (node (lf 10805813401) (lf 918834384642506806) (lf 10805813401) (lf 10805813401)) (node (lf 8389369933) (lf 990907372917112844) (lf 8389369933) (lf 8389369933)) (lf 3227943) (lf 1008919579315667022)) (node (node (lf 33539064487979) (lf 12818251788) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642341) (lf 97864319959090) (lf 66528037642341) (lf 66528037642341)) (lf 3391835) (lf 138546787123216))))) (node (node (node (node (node (lf 90117) (lf 702645107840745496) (lf 90117) (lf 90117)) (node (lf 94905178124558541550665754) (lf 108858027065356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 972885283597484082) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 5570256915) (lf 981870486713909276) (lf 5570256915) (lf 5570256915)) (node (lf 99740291179273090748661770) (lf 891820484734795844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528440295481) (lf 909834884653596740) (lf 66528440295481) (lf 66528440295481)) (lf 107212852920336)) (node (node (lf 6107389979) (lf 138546787123246) (lf 6107389979) (lf 6107389979)) (node (lf 1531287651154952212) (lf 97864319909896) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 2105535) (lf 138551552344110)) (node (node (lf 417827) (lf 9150503894947532996662) (lf 417827) (lf 417827)) (node (lf 139103322218715) (lf 120953527566348) (lf 139103322218715) (lf 139103322218715)) (lf 3244331) (lf 1008923977362178134))) (node (node (node (lf 4630585349) (lf 1008889885857529880) (lf 4630585349) (lf 4630585349)) (node (lf 11658900734477227950108) (lf 1004413777510744084) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7584210991) (lf 945863679390810168) (lf 7584210991) (lf 7584210991)) (lf 3342697)) (node (node (lf 3556974613) (lf 9297978754052024352796) (lf 3556974613) (lf 3556974613)) (node (lf 59928551661581) (lf 122610043633734) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389615707) (lf 990900777458040902) (lf 8389615707) (lf 8389615707)) (lf 878301993096364056)) (node (node (lf 85837127663781805736280076) (lf 1135043453861691438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 123709622509721) (lf 882786895388639244) (lf 123709622509721) (lf 123709622509721)) (lf 8657969217) (lf 136347495333923)) (node (node (lf 133602945163411) (lf 112157702848576) (lf 133602945163411) (lf 133602945163411)) (node (lf 778331) (lf 118757188403220) (lf 778331) (lf 778331)) (lf 3506491) (lf 83566373568528))) (node (node (node (lf 2885902347) (lf 8264961083723387158552) (lf 2885902347) (lf 2885902347)) (node (lf 614467) (lf 14966226982) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 120953527566392) (lf 7718199347) (lf 7718199347)) (lf 3473785)) (node (node (lf 10268893331) (lf 8265123215508996046876) (lf 10268893331) (lf 10268893331)) (node (lf 13893165199) (lf 122609640210514) (lf 13893165199) (lf 13893165199)) (node (lf 9298289549712696230074) (lf 120960775520348) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878304192388087836)) (node (node (lf 188431) (lf 117653516058676) (lf 188431) (lf 188431)) (node (lf 104576584825608357357961242) (lf 97864319909900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761) (lf 918841538850160698)) (node (node (lf 11363464596172608782356) (lf 9298276018015710412876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 17248821465) (lf 990873289667346452) (lf 17248821465) (lf 17248821465)) (lf 3162439) (lf 927827290380009488))) (node (node (node (lf 3154239495) (lf 8265060162915189489688) (lf 3154239495) (lf 3154239495)) (node (lf 12027736546106338197510) (lf 107764957872184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023543) (lf 14496366652) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 10330428900450345582600) (lf 100063074762798) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1089988771729391762) (lf 120954064437311) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17181942010) (lf 107214866432046)) (node (node (lf 8191210140627507527822) (lf 1008926169741606964) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389369947) (lf 118760409694220) (lf 8389369947) (lf 8389369947)) (lf 3490073) (lf 136352529055808)) (node (node (lf 31339772813337) (lf 7248535560) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693637) (lf 97864319909930) (lf 7315693637) (lf 7315693637)) (lf 3375445) (lf 112155286732816)))) (node (node (node (node (lf 155655) (lf 7526974227183351070744) (lf 155655) (lf 155655)) (node (lf 1126004372998078618) (lf 14497079308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250187) (lf 882803391284674610) (lf 16846250187) (lf 16846250187)) (lf 3490145)) (node (node (lf 12013707411) (lf 1134992876326207516) (lf 12013707411) (lf 12013707411)) (node (lf 8634058124478226456770) (lf 118760409915460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872496543863466164280) (lf 945863681672626244) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107214866432016)) (node (node (lf 14698127515) (lf 112157702848558) (lf 14698127515) (lf 14698127515)) (node (lf 12617996332616565440534) (lf 14495973384) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2056383) (lf 4496818228)) (node (node (lf 10994736881380117200906) (lf 918836583665762362) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 139103053766813) (lf 81371645394964) (lf 139103053766813) (lf 139103053766813)) (lf 3440943) (lf 1008926176385433690))) (node (node (node (lf 2617319431) (lf 819738698689445912) (lf 2617319431) (lf 2617319431)) (node (lf 516151) (lf 122605479460884) (lf 516151) (lf 516151)) (node (lf 62129856946281) (lf 107759924707384) (lf 62129856946281) (lf 62129856946281)) (lf 3342701)) (node (node (lf 85772108734610) (lf 9150422815860589019164) (lf 85772108734610) (lf 85772108734610)) (node (lf 14832738507) (lf 108859436556358) (lf 14832738507) (lf 14832738507)) (node (lf 8255266875) (lf 118760812642378) (lf 8255266875) (lf 8255266875)) (lf 918817891968114712)) (node (node (lf 121506840682645) (lf 1008906378532012084) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711950553) (lf 81371645247500) (lf 16711950553) (lf 16711950553)) (lf 17249018081) (lf 138551552344116)) (node (node (lf 133053390676114) (lf 1008923970718318656) (lf 133053390676114) (lf 133053390676114)) (node (lf 1827035) (lf 7453367392674450538516) (lf 1827035) (lf 1827035)) (lf 3375425) (lf 918817891967762448))) (node (node (node (lf 42332338626571) (lf 837753097870065688) (lf 42332338626571) (lf 42332338626571)) (node (lf 1663171) (lf 122608700391466) (lf 1663171) (lf 1663171)) (node (lf 16846315699) (lf 945863679390810172) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 12282159251) (lf 100059182432302) (lf 12282159251) (lf 12282159251)) (node (lf 1843407) (lf 120960776134748) (lf 1843407) (lf 1843407)) (lf 68727732019261) (lf 918841536836894748)) (node (node (lf 1319063) (lf 136347495432244) (lf 1319063) (lf 1319063)) (node (lf 120410684874907) (lf 111055640920076) (lf 120410684874907) (lf 120410684874907)) (lf 3326217) (lf 1008913531397734458)) (node (node (lf 31339772698647) (lf 9298167939321234718810) (lf 31339772698647) (lf 31339772698647)) (node (lf 106994141370981130044981282) (lf 882803388063301670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663) (lf 100059182383120))) (node (node (node (lf 113259295359110) (lf 9150512885654113337368) (lf 113259295359110) (lf 113259295359110)) (node (lf 15503843527) (lf 14497079352) (lf 15503843527) (lf 15503843527)) (node (lf 8121147447) (lf 120953527566396) (lf 8121147447) (lf 8121147447)) (lf 107212852977692)) (node (node (lf 972865490711134356) (lf 927843783054671918) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7852499027) (lf 12818743400) (lf 7852499027) (lf 7852499027)) (lf 17181941980) (lf 112163272884270)) (node (node (lf 6509830173) (lf 123152819290164) (lf 6509830173) (lf 6509830173)) (node (lf 68725718605853) (lf 107759924707340) (lf 68725718605853) (lf 68725718605853)) (lf 3490077) (lf 981896882039767116)) (node (node (lf 66524279136281) (lf 105013292728332) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274535) (lf 7248216106) (lf 7047274535) (lf 7047274535)) (lf 3359063) (lf 136347495333904)))) (node (node (node (node (lf 1204359) (lf 9150287705672744402968) (lf 1204359) (lf 1204359)) (node (lf 68723839311931) (lf 7248535564) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930661) (lf 107756703416376) (lf 68727060930661) (lf 68727060930661)) (lf 3195235)) (node (node (lf 14161240211) (lf 918820090991247388) (lf 14161240211) (lf 14161240211)) (node (lf 51132458688581) (lf 107759388057668) (lf 51132458688581) (lf 51132458688581)) (node (lf 17181909238) (lf 118760410087492) (lf 17181909238) (lf 17181909238)) (lf 117660831105040)) (node (node (lf 14698373275) (lf 1117005965339246638) (lf 14698373275) (lf 14698373275)) (node (lf 135804116066455) (lf 115454224334856) (lf 135804116066455) (lf 135804116066455)) (lf 8658067577) (lf 112163272884276)) (node (node (lf 11142328850567594819598) (lf 1135009369000771642) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103053652125) (lf 81367887446036) (lf 139103053652125) (lf 139103053652125)) (lf 3227955) (lf 123158389456992))) (node (node (node (lf 108861718642823) (lf 927825091356950552) (lf 108861718642823) (lf 108861718642823)) (node (lf 11806208975238779568160) (lf 105015306240038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723048) (lf 118760812396600) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393)) (node (node (lf 1237015) (lf 1116978477548437532) (lf 1237015) (lf 1237015)) (node (lf 1695823) (lf 122609103372362) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 990902976481296458) (lf 16980599019) (lf 16980599019)) (lf 981891931351760920)) (node (node (lf 120957017759898) (lf 102258876825652) (lf 120957017759898) (lf 120957017759898)) (node (lf 1117015867454570648) (lf 7248068620) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3195139) (lf 927848737836482614)) (node (node (lf 64325255864371) (lf 1135030259721961536) (lf 64325255864371) (lf 64325255864371)) (node (lf 1585337444088922204) (lf 8117477200926966628372) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506497) (lf 1008889885857349648))) (node (node (node (lf 9887797105876965343236) (lf 927825091357048856) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 5167947781) (lf 12818645034) (lf 5167947781) (lf 5167947781)) (node (lf 8121131123) (lf 107759387836476) (lf 8121131123) (lf 8121131123)) (lf 3416479)) (node (node (lf 14429905047) (lf 113254932578350) (lf 14429905047) (lf 14429905047)) (node (lf 6107619411) (lf 14967046248) (lf 6107619411) (lf 6107619411)) (lf 68727329235005) (lf 1008913529384468508)) (node (node (lf 1269911) (lf 112157702848564) (lf 1269911) (lf 1269911)) (node (lf 9224371956933029609626) (lf 7785086988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 112155286831139)) (node (node (lf 65424633258023) (lf 12818284552) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 7248216102) (lf 1990891) (lf 1990891)) (lf 3293515) (lf 119852807602192))) (node (node (node (lf 1224996691971784716) (lf 1116976278525575192) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1630405) (lf 7248535608) (lf 1630405) (lf 1630405)) (node (lf 16712130775) (lf 7453376426261984362564) (lf 16712130775) (lf 16712130775)) (lf 112163272884259)) (node (node (lf 118757994471572) (lf 102262098051118) (lf 118757994471572) (lf 118757994471572)) (node (lf 7852417045) (lf 14966227052) (lf 7852417045) (lf 7852417045)) (lf 1007735) (lf 123151745138723)) (node (node (lf 4362346513) (lf 138546787516468) (lf 4362346513) (lf 4362346513)) (node (lf 68725987057741) (lf 111057922768908) (lf 68725987057741) (lf 68725987057741)) (lf 3522847) (lf 1135019269370642508)) (node (node (lf 66524816023577) (lf 6375686156) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 882803388063350834) (lf 16577781959) (lf 16577781959)) (lf 3490135) (lf 112155286831120)))) (node (node (node (node (lf 1597587) (lf 83567179055128) (lf 1597587) (lf 1597587)) (node (lf 35738221977629) (lf 105013292875796) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429788191944845590604) (lf 7248248888) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178857)) (node (node (lf 29139004465171) (lf 1116978477548339228) (lf 29139004465171) (lf 29139004465171)) (node (lf 51132458688525) (lf 122608700784708) (lf 51132458688525) (lf 51132458688525)) (node (lf 17181909208) (lf 107759925002308) (lf 17181909208) (lf 17181909208)) (lf 136352529055760)) (node (node (lf 33537050976269) (lf 1117015860944044078) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076798002144061472918) (lf 909834881834975240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034801) (lf 123151745187875)) (node (node (lf 63225878454323) (lf 927853678659469376) (lf 63225878454323) (lf 63225878454323)) (node (lf 1135028616763637916) (lf 990873288056438804) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3506487) (lf 138551552344176))) (node (node (node (lf 1188963496369373188) (lf 1116976278525083672) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11806492703664705568800) (lf 122609103093798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852679251) (lf 115456506216504) (lf 7852679251) (lf 7852679251)) (lf 3252619)) (node (node (lf 5838675991) (lf 8265060165114212745244) (lf 5838675991) (lf 5838675991)) (node (lf 12322920488879339913230) (lf 118761349439570) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315707) (lf 118761349546066) (lf 16846315707) (lf 16846315707)) (lf 1135014318682636312)) (node (node (lf 270359) (lf 1116994970222805044) (lf 270359) (lf 270359)) (node (lf 67626072694859) (lf 6979665932) (lf 67626072694859) (lf 67626072694859)) (lf 3326211) (lf 107214598438966)) (node (node (lf 33538930286613) (lf 8265105227498765598796) (lf 33538930286613) (lf 33538930286613)) (node (lf 1585337444088922144) (lf 945837292856688660) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195205) (lf 85764994203664))) (node (node (node (lf 1140973575) (lf 83570400428056) (lf 1140973575) (lf 1140973575)) (node (lf 56630687948871) (lf 118760075051058) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121131109) (lf 111058459639868) (lf 8121131109) (lf 8121131109)) (lf 3359103)) (node (node (lf 31337759285257) (lf 136347495333934) (lf 31337759285257) (lf 31337759285257)) (node (lf 63227757748243) (lf 14497079412) (lf 63227757748243) (lf 63227757748243)) (lf 114852675792889672121417788) (lf 3490037795)) (node (node (lf 1237135) (lf 1117005965339246644) (lf 1237135) (lf 1237135)) (node (lf 53332555817037) (lf 6979813388) (lf 53332555817037) (lf 53332555817037)) (lf 3490065) (lf 117660831105088)) (node (node (lf 135252682399922) (lf 14496292872) (lf 135252682399922) (lf 135252682399922)) (node (lf 7315726437) (lf 7785119782) (lf 7315726437) (lf 7315726437)) (lf 3440975) (lf 138546786975760))) (node (node (node (lf 1543675923) (lf 819740897712652316) (lf 1543675923) (lf 1543675923)) (node (lf 1663051) (lf 14497079356) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 972888583340376132) (lf 16577781975) (lf 16577781975)) (lf 136352529055779)) (node (node (lf 6107144219) (lf 113254932676654) (lf 6107144219) (lf 6107144219)) (node (lf 7852302357) (lf 81371645247496) (lf 7852302357) (lf 7852302357)) (lf 2105595) (lf 136347495284771)) (node (node (lf 15100813469) (lf 1008906378532094006) (lf 15100813469) (lf 15100813469)) (node (lf 6241755165) (lf 115456506216460) (lf 6241755165) (lf 6241755165)) (lf 3309863) (lf 113262784806990)) (node (node (lf 33539064422427) (lf 6375833612) (lf 33539064422427) (lf 33539064422427)) (node (lf 1621357445551800420) (lf 882803388063383602) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440987) (lf 927853678659469328))))) (node (node (node (node (node (lf 286725) (lf 702645108243398680) (lf 286725) (lf 286725)) (node (lf 94905178124558541550600218) (lf 111057050353676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8255266891) (lf 8117450195821876772914) (lf 8255266891) (lf 8255266891)) (lf 3408225)) (node (node (lf 5570453523) (lf 1008892084880785436) (lf 5570453523) (lf 5570453523)) (node (lf 99740291233316286277107722) (lf 1004413780731969604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528306077753) (lf 972892981386952772) (lf 66528306077753) (lf 66528306077753)) (lf 13086605328)) (node (node (lf 10537361555) (lf 963882476215304238) (lf 10537361555) (lf 10537361555)) (node (lf 1761367) (lf 4026990600) (lf 1761367) (lf 1761367)) (lf 2056439) (lf 107214597963828)) (node (node (lf 10847144907794593103878) (lf 9150593966940080570422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709890977949) (lf 120954064437260) (lf 123709890977949) (lf 123709890977949)) (lf 3260715) (lf 117660831318102))) (node (node (node (lf 4630618117) (lf 83570400280600) (lf 4630618117) (lf 4630618117)) (node (lf 11658900736126696718364) (lf 118760074805268) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449731119) (lf 118760409694264) (lf 7449731119) (lf 7449731119)) (lf 3178861)) (node (node (lf 3557007381) (lf 837755296893321244) (lf 3557007381) (lf 3557007381)) (node (lf 59929625468941) (lf 990900776048754758) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389615675) (lf 108859436662854) (lf 8389615675) (lf 8389615675)) (lf 878304192119652376)) (node (node (lf 85837127663780156267462668) (lf 837769590141796404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16711885015) (lf 909808493555515404) (lf 16711885015) (lf 16711885015)) (lf 8657838145) (lf 136347495456820)) (node (node (lf 102266796662930) (lf 1117004865827602496) (lf 102266796662930) (lf 102266796662930)) (node (lf 778327) (lf 81370840268820) (lf 778327) (lf 778327)) (lf 3277117) (lf 819738698689216528))) (node (node (node (lf 5033517067) (lf 819738702581776408) (lf 5033517067) (lf 5033517067)) (node (lf 680003) (lf 12818251818) (lf 680003) (lf 680003)) (node (lf 16577880275) (lf 120954064437304) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 10268893319) (lf 9298140883638609985564) (lf 10268893319) (lf 10268893319)) (node (lf 8781650092016033906830) (lf 115455969452114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 14496465004) (lf 2072701) (lf 2072701)) (lf 107212853215260)) (node (node (lf 516119) (lf 119852807749684) (lf 516119) (lf 516119)) (node (lf 104576584825608357357895706) (lf 4026990604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529) (lf 927848738104918074)) (node (node (lf 11363716799950966136852) (lf 8265123242996786741326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9445746397716005191840) (lf 81371645935636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211591) (lf 1008892084880637968))) (node (node (node (lf 5301985295) (lf 918817894384107544) (lf 5301985295) (lf 5301985295)) (node (lf 12027736550504384708614) (lf 107758515421240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121147507) (lf 14496399420) (lf 8121147507) (lf 8121147507)) (lf 3506559)) (node (node (lf 119307280507029) (lf 1116992771199516718) (lf 119307280507029) (lf 119307280507029)) (node (lf 1089990970752647314) (lf 122610311397468) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 140754468946140) (lf 4295344163)) (node (node (lf 2214830105) (lf 119854284357684) (lf 2214830105) (lf 2214830105)) (node (lf 6241869853) (lf 990899676335603724) (lf 6241869853) (lf 6241869853)) (lf 3522841) (lf 138551552344128)) (node (node (lf 66524279136309) (lf 14966161416) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 107756703383594) (lf 7852564549) (lf 7852564549)) (lf 3391829) (lf 113254932578320)))) (node (node (node (node (lf 155659) (lf 7600761203478323494936) (lf 155659) (lf 155659)) (node (lf 137451705688218) (lf 14496292876) (lf 137451705688218) (lf 137451705688218)) (node (lf 137454927306954) (lf 990889782341763122) (lf 137454927306954) (lf 137454927306954)) (lf 3514795)) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 8043708269824413548682) (lf 1004423676336767044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070710259417144) (lf 990910678431400004) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086752784)) (node (node (lf 12550627475) (lf 1117004865827602478) (lf 12550627475) (lf 12550627475)) (node (lf 12618104422856248672278) (lf 7248216072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023663) (lf 13086752820)) (node (node (lf 61026049810471) (lf 1008908577555349562) (lf 61026049810471) (lf 61026049810471)) (node (lf 139103322218701) (lf 81367618895892) (lf 139103322218701) (lf 139103322218701)) (lf 3506479) (lf 119859854573658))) (node (node (node (lf 4764803079) (lf 837753097467363352) (lf 4764803079) (lf 4764803079)) (node (lf 516143) (lf 122605479493652) (lf 516143) (lf 516143)) (node (lf 70926084186217) (lf 118760543928376) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)) (node (node (lf 10201768082) (lf 9297996768450533867548) (lf 10201768082) (lf 10201768082)) (node (lf 121509793849541) (lf 1004418179181199434) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255135803) (lf 118760812675146) (lf 8255135803) (lf 8255135803)) (lf 918841536568459288)) (node (node (lf 87971467575444) (lf 100063074762804) (lf 87971467575444) (lf 87971467575444)) (node (lf 15101272217) (lf 2818883596) (lf 15101272217) (lf 15101272217)) (lf 141304157634784) (lf 878304194132918326)) (node (node (lf 1089973376620322962) (lf 1008926169741606976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827031) (lf 972885281584218132) (lf 1827031) (lf 1827031)) (lf 3408193) (lf 927825091356721168))) (node (node (node (lf 15944059559941) (lf 7527109335172172431384) (lf 15944059559941) (lf 15944059559941)) (node (lf 1728707) (lf 122609640030250) (lf 1728707) (lf 1728707)) (node (lf 16309182643) (lf 118760409694268) (lf 16309182643) (lf 16309182643)) (lf 3244411)) (node (node (lf 14429642899) (lf 102258474123310) (lf 14429642899) (lf 14429642899)) (node (lf 1843405) (lf 120960775348316) (lf 1843405) (lf 1843405)) (lf 70926889492573) (lf 927848736091652124)) (node (node (lf 1319055) (lf 138546787123252) (lf 1319055) (lf 1319055)) (node (lf 9224371956933029675210) (lf 14495973388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178765) (lf 107214866874426)) (node (node (lf 65424767508519) (lf 1135043453861691504) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925351) (lf 97864319909926) (lf 1925351) (lf 1925351)) (lf 3162443) (lf 102258474074128))) (node (node (node (lf 9346855575561) (lf 9298086838244058185752) (lf 9346855575561) (lf 9346855575561)) (node (lf 13893165191) (lf 14496292920) (lf 13893165191) (lf 13893165191)) (node (lf 7986896983) (lf 120954064437308) (lf 7986896983) (lf 7986896983)) (lf 13086605347)) (node (node (lf 972865490711134356) (lf 963872580610506798) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 6241804309) (lf 14966227048) (lf 6241804309) (lf 6241804309)) (lf 1056891) (lf 113262784528430)) (node (node (lf 2214797329) (lf 1117015860944044084) (lf 2214797329) (lf 2214797329)) (node (lf 6510321741) (lf 118760812396556) (lf 6510321741) (lf 6510321741)) (lf 3522845) (lf 1008918479804039244)) (node (node (lf 35737953542169) (lf 81370235961356) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986798631) (lf 909834881834975274) (lf 7986798631) (lf 7986798631)) (lf 3408215) (lf 138546787024912)))) (node (node (node (node (lf 1597575) (lf 9297861658262689251352) (lf 1597575) (lf 1597575)) (node (lf 33539064504349) (lf 12818743308) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129722662989) (lf 14496006200) (lf 62129722662989) (lf 62129722662989)) (lf 3228003)) (node (node (lf 14161436819) (lf 927827290380206108) (lf 14161436819) (lf 14161436819)) (node (lf 59928551710789) (lf 122608700719172) (lf 59928551710789) (lf 59928551710789)) (node (lf 140754200477912) (lf 990899677409542212) (lf 140754200477912) (lf 140754200477912)) (lf 119859854393360)) (node (node (lf 1286173) (lf 1135020364117164078) (lf 1286173) (lf 1286173)) (node (lf 9076798002144061571270) (lf 14496006152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067569) (lf 113262784528436)) (node (node (lf 91277957943849737030778894) (lf 9298077849736501100602) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1135030266232520908) (lf 882786895388934164) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3424565) (lf 1117015865977405536))) (node (node (node (lf 13745036271623) (lf 981868287690702872) (lf 13745036271623) (lf 13745036271623)) (node (lf 11806492703664705601592) (lf 12818251814) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200706664) (lf 111057922768952) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3482023)) (node (node (lf 1677910035) (lf 1134992876326354972) (lf 1677910035) (lf 1677910035)) (node (lf 61028197556295) (lf 111058459811914) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599003) (lf 111057923014730) (lf 16980599003) (lf 16980599003)) (lf 1008913529116033048)) (node (node (lf 120956816408724) (lf 918836583665713204) (lf 120956816408724) (lf 120956816408724)) (node (lf 1794139) (lf 3758440460) (lf 1794139) (lf 1794139)) (lf 3219847) (lf 963877534855512118)) (node (node (lf 33538661834773) (lf 136347495825472) (lf 33538661834773) (lf 33538661834773)) (node (lf 1585320401457348640) (lf 909808495837659156) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522881) (lf 83570400100368))) (node (node (node (lf 9887797112474035109892) (lf 963853888912883736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11953940561512599404548) (lf 12818677802) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8389566579) (lf 107759924707388) (lf 8389566579) (lf 8389566579)) (lf 3441021)) (node (node (lf 1253401) (lf 119852807651374) (lf 1253401) (lf 1253401)) (node (lf 5839151123) (lf 14497079404) (lf 5839151123) (lf 5839151123)) (lf 114852675792889672658419804) (lf 107212853608476)) (node (node (lf 1269903) (lf 1117004865827602484) (lf 1269903) (lf 1269903)) (node (lf 9224371956382669815962) (lf 107756703416332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375377) (lf 112155286855744)) (node (node (lf 93696104730989123407855638) (lf 107758515421192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 14496006182) (lf 1925315) (lf 1925315)) (lf 3391821) (lf 123151745138704))) (node (node (node (lf 1224996691971784712) (lf 1134990677303492632) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1777863) (lf 14966161464) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 7748524331441874059332) (lf 16712130743) (lf 16712130743)) (lf 117660831105059)) (node (node (lf 1269787) (lf 1116994970222805038) (lf 1269787) (lf 1269787)) (node (lf 7852499013) (lf 3758194696) (lf 7852499013) (lf 7852499013)) (lf 1007727) (lf 123151745310766)) (node (node (lf 6509830161) (lf 1135043453861691444) (lf 6509830161) (lf 6509830161)) (node (lf 53332555702301) (lf 111058459639820) (lf 53332555702301) (lf 53332555702301)) (lf 3162407) (lf 963883583041880142)) (node (node (lf 11511308765289750364184) (lf 105015306240012) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 135255904018630) (lf 118759201636402) (lf 135255904018630) (lf 135255904018630)) (lf 3539287) (lf 123151745286160)))) (node (node (node (node (lf 106662426919046) (lf 918817891967942680) (lf 106662426919046) (lf 106662426919046)) (node (lf 68723839311925) (lf 122605478952980) (lf 68723839311925) (lf 68723839311925)) (node (lf 1957999) (lf 7785119800) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 1946329107) (lf 1134992876326256668) (lf 1946329107) (lf 1946329107)) (node (lf 59928551710733) (lf 909835982755938374) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056315) (lf 107759925035076) (lf 2056315) (lf 2056315)) (lf 878287699444989976)) (node (node (lf 85835946946058649289785356) (lf 1135030259721961518) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9076798001593970114710) (lf 120954064437256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785) (lf 123151745310772)) (node (node (lf 63225878437907) (lf 963882476215304256) (lf 63225878437907) (lf 63225878437907)) (node (lf 1135030266232406172) (lf 81371108671508) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3178809) (lf 1135043458626453624))) (node (node (node (lf 1812045835) (lf 1134990677303001112) (lf 1812045835) (lf 1812045835)) (node (lf 1597507) (lf 12818677798) (lf 1597507) (lf 1597507)) (node (lf 7852679219) (lf 14496366648) (lf 7852679219) (lf 7852679219)) (lf 3375481)) (node (node (lf 3691175955) (lf 918820093407363100) (lf 3691175955) (lf 3691175955)) (node (lf 13893198023) (lf 122610043732050) (lf 13893198023) (lf 13893198023)) (node (lf 16846250203) (lf 118761349611602) (lf 16846250203) (lf 16846250203)) (lf 107212853067804)) (node (node (lf 270351) (lf 1135009369000722484) (lf 270351) (lf 270351)) (node (lf 50033349713947) (lf 7248101388) (lf 50033349713947) (lf 50033349713947)) (lf 3350935) (lf 1116999922186387510)) (node (node (lf 64325524332597) (lf 8265123241897275113548) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101305049) (lf 990910675210174484) (lf 15101305049) (lf 15101305049)) (lf 3227973) (lf 85765396856848))) (node (node (node (lf 3154255887) (lf 1116976278525181976) (lf 3154255887) (lf 3154255887)) (node (lf 47834057990151) (lf 105015306715186) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121131061) (lf 990907372917112892) (lf 8121131061) (lf 8121131061)) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 138546787024942) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 63228026183699) (lf 14496464991) (lf 63228026183699) (lf 63228026183699)) (lf 114852565098911132447113276) (lf 4496719918)) (node (node (lf 1564823) (lf 1135020364117164084) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 7248248844) (lf 68725987057755) (lf 68725987057755)) (lf 3522833) (lf 119859854393408)) (node (node (lf 1107989974220161174) (lf 14967046152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852597349) (lf 107759387836454) (lf 7852597349) (lf 7852597349)) (lf 3457359) (lf 100059182432272))) (node (node (node (lf 5570207763) (lf 837755296490569756) (lf 5570207763) (lf 5570207763)) (node (lf 50033081294923) (lf 6979838012) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781943) (lf 8117477227315245695044) (lf 16577781943) (lf 16577781943)) (lf 83565232717840)) (node (node (lf 3959644179) (lf 123151745286190) (lf 3959644179) (lf 3959644179)) (node (lf 1531287651155066948) (lf 3758440456) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 2105591) (lf 136347495456814)) (node (node (lf 15100813465) (lf 100063074844726) (lf 15100813465) (lf 15100813465)) (node (lf 8389369885) (lf 14496366604) (lf 8389369885) (lf 8389369885)) (lf 3326247) (lf 1117005970372755534)) (node (node (lf 67624059232299) (lf 107764957872140) (lf 67624059232299) (lf 67624059232299)) (node (lf 1621361843598311524) (lf 990889780730888242) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490139) (lf 1008918473160097808))))) (node (node (node (node (node (lf 548869) (lf 6715317487938654404632) (lf 548869) (lf 548869)) (node (lf 104466155454618) (lf 115455096930316) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181262891) (lf 882803390479368242) (lf 7181262891) (lf 7181262891)) (lf 3440993)) (node (node (lf 10134659219) (lf 85769423536156) (lf 10134659219) (lf 10134659219)) (node (lf 120410416455883) (lf 945863686705791044) (lf 120410416455883) (lf 120410416455883)) (node (lf 13872528070710259515496) (lf 8117513256112264724548) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086654480)) (node (node (lf 10537361547) (lf 981896874993221678) (lf 10537361547) (lf 10537361547)) (node (lf 65426781003847) (lf 107756703383560) (lf 65426781003847) (lf 65426781003847)) (lf 2056431) (lf 107214866432052)) (node (node (lf 10847144912192639614982) (lf 1116992771199991862) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 139103053766861) (lf 7785512972) (lf 139103053766861) (lf 139103053766861)) (lf 3309867) (lf 1117010368419266646))) (node (node (node (lf 4630683653) (lf 1116976278525034520) (lf 4630683653) (lf 4630683653)) (node (lf 532543) (lf 122610043224084) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 990899676335603768) (lf 16040943823) (lf 16040943823)) (lf 3195245)) (node (node (lf 86321931657363) (lf 7527109337371195686940) (lf 86321931657363) (lf 86321931657363)) (node (lf 12249124504285601103884) (lf 108858631249990) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255332443) (lf 972892981789605962) (lf 8255332443) (lf 8255332443)) (lf 107212584779800)) (node (node (lf 85837127663781805736230924) (lf 100059853537332) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564384921) (lf 118757188075532) (lf 14564384921) (lf 14564384921)) (lf 17249050873) (lf 138546787024931)) (node (node (lf 133053390700723) (lf 1135019264605519936) (lf 133053390700723) (lf 133053390700723)) (node (lf 778319) (lf 81371108704276) (lf 778319) (lf 778319)) (lf 3326269) (lf 837753097467133968))) (node (node (node (lf 111061010333835) (lf 9150404799263056248856) (lf 111061010333835) (lf 111061010333835)) (node (lf 1614019) (lf 14965735466) (lf 1614019) (lf 1614019)) (node (lf 16577880243) (lf 7248609336) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 12282175639) (lf 9298167905236374257692) (lf 12282175639) (lf 12282175639)) (node (lf 1695949) (lf 122609640243282) (lf 1695949) (lf 1695949)) (node (lf 68727732084845) (lf 120954064568412) (lf 68727732084845) (lf 68727732084845)) (lf 918820090991108124)) (node (node (lf 86441664369572614215221262) (lf 123151745286196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121510733439179) (lf 107756703383564) (lf 121510733439179) (lf 121510733439179)) (lf 3227913) (lf 963877535123947578)) (node (node (lf 1499191) (lf 8265123247394833252438) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 81371645968404) (lf 942187) (lf 942187)) (lf 3227975) (lf 1134992876326060048))) (node (node (node (lf 13892706443) (lf 9150503878454858579992) (lf 13892706443) (lf 13892706443)) (node (lf 98531217821735768159698950) (lf 108856349286456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 14496464956) (lf 8121147495) (lf 8121147495)) (lf 3539327)) (node (node (lf 119307817394325) (lf 102258876825646) (lf 119307817394325) (lf 119307817394325)) (node (lf 8929206034056095482002) (lf 12818677864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140754468946140) (lf 4496818222)) (node (node (lf 2214830097) (lf 1117012562409111604) (lf 2214830097) (lf 2214830097)) (node (lf 68725718605901) (lf 107759119400972) (lf 68725718605901) (lf 68725718605901)) (lf 3375389) (lf 927853686511222860)) (node (node (lf 35737953558553) (lf 12818743304) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986815079) (lf 108856349229098) (lf 7986815079) (lf 7986815079)) (lf 3424597) (lf 123151745187856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264843990133075312664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35738222026805) (lf 120952655151116) (lf 35738222026805) (lf 35738222026805)) (node (lf 68727060930667) (lf 97864320352306) (lf 68727060930667) (lf 68727060930667)) (lf 3539297)) (node (node (lf 12013723795) (lf 837755296490618908) (lf 12013723795) (lf 12013723795)) (node (lf 8634058123378647646346) (lf 107759119622212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710125199416) (lf 118760409989188) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 112163272884240)) (node (node (lf 14698111123) (lf 1135019264605519918) (lf 14698111123) (lf 14698111123)) (node (lf 12618104422856248573974) (lf 7785086984) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023647) (lf 112155286732835)) (node (node (lf 11142328850567594852390) (lf 102262098100282) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709890863261) (lf 801722101290909716) (lf 123709890863261) (lf 123709890863261)) (lf 3522863) (lf 1117012567442522202))) (node (node (node (lf 4765048839) (lf 83567179104280) (lf 4765048839) (lf 4765048839)) (node (lf 1564859) (lf 122605479559188) (lf 1564859) (lf 1564859)) (node (lf 1657386792662171752) (lf 108858631045176) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375473)) (node (node (lf 10470203538) (lf 918820090991345692) (lf 10470203538) (lf 10470203538)) (node (lf 14832738501) (lf 118760812568650) (lf 14832738501) (lf 14832738501)) (node (lf 114248065300118170422165562) (lf 118760812740682) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 927848735823216664)) (node (node (lf 990879889489084564) (lf 1116992771199516724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 136904298930329) (lf 107756703236108) (lf 136904298930329) (lf 136904298930329)) (lf 3162371) (lf 107214598045750)) (node (node (lf 33538930286643) (lf 1117012562409111616) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827023) (lf 882786898073387028) (lf 1827023) (lf 1827023)) (lf 3440961) (lf 963853888912556048))) (node (node (node (lf 42332338626565) (lf 9297996766251510611992) (lf 42332338626565) (lf 42332338626565)) (node (lf 1613893) (lf 14497079338) (lf 1613893) (lf 1613893)) (node (lf 1126035163082014898) (lf 990899676335603772) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3375485)) (node (node (lf 12282159239) (lf 4295393326) (lf 12282159239) (lf 12282159239)) (node (lf 15034073292) (lf 122610312216668) (lf 15034073292) (lf 15034073292)) (lf 68727329366109) (lf 963877533110681628)) (node (node (lf 1564833) (lf 927853678659469364) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 120952453529612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244301) (lf 1116999922454822970)) (node (node (lf 65424767508503) (lf 12818104328) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990887) (lf 4026990630) (lf 1990887) (lf 1990887)) (lf 3195211) (lf 4295344144))) (node (node (node (lf 18143082815497) (lf 963853890657894424) (lf 18143082815497) (lf 18143082815497)) (node (lf 15503909063) (lf 14967046200) (lf 15503909063) (lf 15503909063)) (node (lf 7986896951) (lf 7248609340) (lf 7986896951) (lf 7986896951)) (lf 13086654499)) (node (node (lf 118757524684948) (lf 981886979388424238) (lf 118757524684948) (lf 118757524684948)) (node (lf 7852417093) (lf 12818743404) (lf 7852417093) (lf 7852417093)) (lf 1056887) (lf 117660831105070)) (node (node (lf 4362346521) (lf 1135030259721961524) (lf 4362346521) (lf 4362346521)) (node (lf 8389402717) (lf 990902974870536204) (lf 8389402717) (lf 8389402717)) (lf 3359007) (lf 112163273179212)) (node (node (lf 66524816023605) (lf 122605478772748) (lf 66524816023605) (lf 66524816023605)) (node (lf 6912794663) (lf 120954064437290) (lf 6912794663) (lf 6912794663)) (lf 3424599) (lf 100059853537296)))) (node (node (node (node (lf 1204363) (lf 83566373748760) (lf 1204363) (lf 1204363)) (node (lf 68723570860085) (lf 7785406476) (lf 68723570860085) (lf 68723570860085)) (node (lf 68727060930637) (lf 120952453562424) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)) (node (node (lf 1220629) (lf 1008892084880834588) (lf 1220629) (lf 1220629)) (node (lf 42336231399437) (lf 107764958265412) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712122584) (lf 990899677946413124) (lf 16712122584) (lf 16712122584)) (lf 123158389325840)) (node (node (lf 15944730714125) (lf 1008923970718318638) (lf 15944730714125) (lf 15944730714125)) (node (lf 8191327264458147414166) (lf 6979813384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067553) (lf 117660831105076)) (node (node (lf 1466419) (lf 8265123232001670463546) (lf 1466419) (lf 1466419)) (node (lf 1008927827197264028) (lf 945837291111645204) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3359031) (lf 1135030264486920288))) (node (node (node (lf 13745036271621) (lf 1008889885857579032) (lf 13745036271621) (lf 13745036271621)) (node (lf 96718788228421268288241696) (lf 12818284582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990771) (lf 118761349333048) (lf 1990771) (lf 1990771)) (lf 3506545)) (node (node (lf 1677910023) (lf 7600977378459460927516) (lf 1677910023) (lf 1677910023)) (node (lf 43435743043599) (lf 122609103437898) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980598971) (lf 111058459918410) (lf 16980598971) (lf 16980598971)) (lf 107212585173016)) (node (node (lf 120957017759892) (lf 1008908577555300404) (lf 120957017759892) (lf 120957017759892)) (node (lf 67626206978123) (lf 107756703268876) (lf 67626206978123) (lf 67626206978123)) (lf 3293443) (lf 981891933365026870)) (node (node (lf 64325524299827) (lf 1135043453861691456) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450695200) (lf 972892978165727252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3547567) (lf 1116976278524854288))) (node (node (node (lf 1171471) (lf 981868287690801176) (lf 1171471) (lf 1171471)) (node (lf 13691822274) (lf 14966226986) (lf 13691822274) (lf 13691822274)) (node (lf 8389599349) (lf 108858631045180) (lf 8389599349) (lf 8389599349)) (lf 3506557)) (node (node (lf 13745439023113) (lf 123151745187886) (lf 13745439023113) (lf 13745439023113)) (node (lf 7718264915) (lf 14496399455) (lf 7718264915) (lf 7718264915)) (lf 114852675792889672658419772) (lf 1116999920441557020)) (node (node (lf 1564827) (lf 1135019264605519924) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 14496006156) (lf 1810525) (lf 1810525)) (lf 3408145) (lf 112163272884288)) (node (node (lf 93696104730989123407757334) (lf 122608700391432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 120952453562406) (lf 1990851) (lf 1990851)) (lf 3359055) (lf 7516569616))) (node (node (node (lf 1224996691971768328) (lf 9298275989428408090648) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1777861) (lf 107764957872188) (lf 1777861) (lf 1777861)) (node (lf 16577880279) (lf 972886384317087812) (lf 16577880279) (lf 16577880279)) (lf 119859854393379)) (node (node (lf 1946378259) (lf 1135009369000722478) (lf 1946378259) (lf 1946378259)) (node (lf 6241689621) (lf 81367887151112) (lf 6241689621) (lf 6241689621)) (lf 974959) (lf 123158389325870)) (node (node (lf 6510092321) (lf 837769590544482358) (lf 6510092321) (lf 6510092321)) (node (lf 68725987057693) (lf 118761349333004) (lf 68725987057693) (lf 68725987057693)) (lf 3211559) (lf 981897981551394894)) (node (node (lf 1531963) (lf 97862910623756) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 97863783088178) (lf 66528037642343) (lf 66528037642343)) (lf 3359067) (lf 136347495432208)))) (node (node (node (node (lf 872488965) (lf 927825091356901400) (lf 872488965) (lf 872488965)) (node (lf 68723839311901) (lf 882810540257738772) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211047) (lf 891820483057057848) (lf 7584211047) (lf 7584211047)) (lf 3228009)) (node (node (lf 29139004497941) (lf 819740898383806492) (lf 29139004497941) (lf 29139004497941)) (node (lf 59929625468997) (lf 945864779774967878) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389615731) (lf 972892981521170502) (lf 8389615731) (lf 8389615731)) (lf 107212584632344)) (node (node (lf 85837127537679366701088780) (lf 136347495825454) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15101272279) (lf 81367618715660) (lf 15101272279) (lf 15101272279)) (lf 8658034753) (lf 123158389325876)) (node (node (lf 92487031301390908245950482) (lf 981896874993221696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1826911) (lf 81371645542420) (lf 1826911) (lf 1826911)) (lf 3359035) (lf 702645106632753168))) (node (node (node (lf 2885787659) (lf 819738699360550936) (lf 2885787659) (lf 2885787659)) (node (lf 565315) (lf 14966161446) (lf 565315) (lf 565315)) (node (lf 7986896947) (lf 14496399416) (lf 7986896947) (lf 7986896947)) (lf 3424633)) (node (node (lf 5838659603) (lf 9150503880653881835548) (lf 5838659603) (lf 5838659603)) (node (lf 16040714443) (lf 1004423677276291154) (lf 16040714443) (lf 16040714443)) (node (lf 16846250171) (lf 990907373990936658) (lf 16846250171) (lf 16846250171)) (lf 107212853116956)) (node (node (lf 221207) (lf 112155286831156) (lf 221207) (lf 221207)) (node (lf 104576584825608357357961290) (lf 97860293378060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3482023) (lf 1135014320695902262)) (node (node (lf 64325255864341) (lf 9150593979034708475980) (lf 64325255864341) (lf 64325255864341)) (node (lf 17248821469) (lf 118757188796436) (lf 17248821469) (lf 17248821469)) (lf 3293509) (lf 85766202163216))) (node (node (node (lf 5301739535) (lf 1134990677303099416) (lf 5301739535) (lf 5301739535)) (node (lf 12027736550504854511682) (lf 122607492759602) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389566565) (lf 115455700910140) (lf 8389566565) (lf 8389566565)) (lf 3408255)) (node (node (lf 10330428896601853558792) (lf 100059853537326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1089990970954113218) (lf 14967046260) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792886373586534460) (lf 13086654510)) (node (node (lf 1826967) (lf 1008923970718318644) (lf 1826967) (lf 1826967)) (node (lf 53332555816989) (lf 7785119756) (lf 53332555816989) (lf 53332555816989)) (lf 3375385) (lf 123158389325888)) (node (node (lf 135252682399894) (lf 6980100104) (lf 135252682399894) (lf 135252682399894)) (node (lf 7047258181) (lf 108858899480614) (lf 7047258181) (lf 7047258181)) (lf 3490127) (lf 102258474123280))) (node (node (node (lf 3422740499) (lf 85766202310684) (lf 3422740499) (lf 3422740499)) (node (lf 99740291233317385855918146) (lf 12818645052) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577650871) (lf 909834883848290372) (lf 16577650871) (lf 16577650871)) (lf 83567380201488)) (node (node (lf 6107127827) (lf 7516717102) (lf 6107127827) (lf 6107127827)) (node (lf 1531274456344330260) (lf 97860293378056) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 2105583) (lf 136352529055790)) (node (node (lf 319523) (lf 1116992771199598646) (lf 319523) (lf 319523)) (node (lf 68725718491165) (lf 14496399372) (lf 68725718491165) (lf 68725718491165)) (lf 3162411) (lf 1135020368882270286)) (node (node (lf 32439015923739) (lf 107758515421196) (lf 32439015923739) (lf 32439015923739)) (node (lf 8255283307) (lf 97864319991858) (lf 8255283307) (lf 8255283307)) (lf 3539291) (lf 1117004865827602448))))))
set_option maxRecDepth 524288 in
private def p19919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c40a3456f8ae6051a29dc56f028d003e29d800e8a6f14dc00745338a66003a297c52f001d080e1148202840b08a4102434387460d0a184c3a506110c361d2830c86170e94185430f874a0c3a15dc3a705750a061218280850b090c142427f848609fa6adc3a1076d0ece1d083b2876b0e841da4d4982ee3522044c3ab011134861d48d209a2708bc6894d1d849a34726acc1750771192e292864a9a03101c680428d84960a32314c2290c51174e12085d292ff0e2c4bf42c5875e0b121a6c3ab06990a2e125828a83b708c40ed41df8462077a16fc24d05bd08261178208840f08bc10342e7849a0b9a170c24d05c10c761d6831c86370eb418d4319875a0c620ecc23103b1077611881dc84e3092413842e5849a0b9218ac3ad06290c5e1d68316878b0ea41e2435587560d521a8c3ab06a10d3e1d5834e86a70eac1a9428f84960a3a68cc24d1a3115d61d685748b0308c42c04d5781ba355630385618c8215826a9c141023935461b78d388be718342f945998c8216626a7c109025935360be832d01e1352e1188475018e07726a4c3a10a4a0eda6a3c52506e202846988cdf1a81350e1088d429a8b351417982ef175935165db82fb19090b8e12682e29a870dc469c4d4182d2084469fc0f9024134f628e83a51a6e0b4c2fb85f90cba194c30185ed076e04ec1864d3b82d6183c090856d8b6e15b269cc1771a5134de08184ad05a60d0a1ddc3a1077534d611880c703b134ce303863f8c8218fa698c3a102d60dc41db4b75852a0a8c5ba4bc39786325c1788cc085c711341714d2f820e04b2696cba918c20bc462a42e3812a0b8a695c279057a09c2694c3a10a4a0edc59682389a4f03ec16983409a4b0ea4196817d0a520f12105c22f0415348e0a4815301d13486196817d0789347e68b817902a604c268ec08d05c9346e1d683a9066534661d583ad05bd067e0c1819e9a2f05e40744d15849a02341714d13896e082a688c40303021732687c24d05c534361f4802d07fa342e01d8b838c4215263008548887f01740c943ed87da10fc0e983cb030e14f430c420d845e08325b9c22f096e08325b7c10902652da6289845909b12d861ef83fc8533060401f818a85272d841498b65052a2e0a149cb6105320a4c5b4429985322d865b98b6f053e2d82415c8471056342449381f3125d34260f381eb129520ae423883b105607a441744998a0a13ec24c4d078a2a1362682c29b052e3252681c14902a603aa680c181008a062a2dfc6010b7d16260a4815301e1130e1e683cf0985160e05281208ab305d429083a1084608b402e81f70c06182432e86350ade162432d85590c6633fc0c9807300ea10c421983eb005600fc00f840307b6062c2c385830c0218ec29b86150af2003c1e58187017a11bc0a384f901ea12741064cff884608b402e81908c631454251841706ce136c21886510ca618c267ec519046d0ee61d085210771164612483af075a09c2079c6490b2103be077814b01e5075611581d499f315142dd464b844e192a678c02304a9068e00e8cd103460772146c10b020e0a32669c3ad19a60074082816299df19742c44ce987420ee408f8cdf8c0a15a63298568967b03240784b399672175a259c4b309620f6259dc14100e52cce07d834496630e2c2744b2f874205dc32583b9165b16cc305c60d0c15192e0bb823a8c5312b40818202826f113404a81a8826b04d40a481368b9b0f2c2e6841a8ba70fbc01782648a8b192c2a2449b81aa00ea24bc49b09fa125a2e6c6250c9218422e4c255083616f42e1c63b0c51160623f80d303b915f62e686490b7115de22584c1035515d623f80d3063113ae2b1860d0c89022625a83508007022404381628003017c02e80010005001e1fe800599f215d2001c01f09d615dc1488007000a000c1548b73167a101c677457784ae13ae011801f16d113a627484fb09d514f629e857c8a7315ec29ac6010b91000602e805f0b862cbc2e9801f00022cc45964001803e00042bb857b0a6a14e42c085c919e22cca2e9c291003e001c0018b3b080633c42c385390ba60a0c66f457f99d215fa59cc65d0c5d2cde32485cc8b87095c59745318a62170a599cb3316712cbe011801f166e33c42c085350aee2d9c5978001800a00041f5818484af091c12b4cfb8b8633e6324861a99ef19242bf4cf5802e02ba679c5c50b9d33c6002800308060622599c00700020fa41314b31848e001c00280031666100c0c482570b0e0a4415485391662174c141461d8a6a18722e2c5350b892ce61398b389677007c59d4cef83120a0c671858699db106c675c5cd19d319243124ce78c9615da672c08b015d338e29c85d299c319242ba4cdf85522dc22cec5750c9216722c9c59319bb18ec2c14cdb811a02ba66cc07719af182466ac6350ab1334e06680d10039334606780cb0039030e06280c3003925fe25a810b06a1150602e80748473089c11c453f884614841d1805d02ea0ee430186090a8214fc2fb85590c660d14039829d0861211e423897f03e2079441f497f908e25fc0f1885c908f07bc0f081ed108d31ae0a58153026530d606380f0851f041c085828e984331ac61a82a3184131ae14e829718512d7617a82e918752d665ac8b5d054231aa5acc2a3053e2d62667c2d30ed1333628184fb0212082a665c177046d) (ReplayFast.packedGroup 6 0x36e24adc95b04a935c60bb8d709bb312b46c14d9b870e366a689c1091a251fc60f087f09baf0e440bd8b6e9bab05cc67f852319de16ac11d458381f60d942c1455582ce145402885549677059c2ad856b167536c602f81671b62373666b807299b30e8405d8cd90775043e6e6810f0349374e01581869b9b04dc6e681a69ba305ac6d84dcf8946136a6e6c44b06a115de282857703b9032e06581d89b970ae46e4c5dd0c11371e04581a49b8b034c18d4dc381920c6a6e0cd5b1b7f341426c4dbd80be01744894dbb849a092c1a74db988e207526dbc56f0bc1368e69580748b4715ac2d14d9d80560fac665497581f60d0a4b8c61d0c2520ee15d82b907d220ec142496d81fa080a4b3c18b005614dc2c3495b87fa255630e85ba897708bc25d494b9a0a356a49dc5610b5e08ea278c4b509e124be08583850265236e050811e8fd717e430247258472048c391c56b0b65176602f80728aab105c6dc44e78bd6180c1dd420581f2081214dc105020e0072102c219040903b63f58d9d12e21c9446d892f09ce1fac076817b12e21c8c4aa894b084601742aa85d9054a0a6c2188b39057115563338073082e15546d189748bb32dbc099893b01ea042c4b38db51b2a17e42ec492f92e21fac02e872312aa139c076892f12970b2c4ad492f88460e141c8896712ea36d420b85d70c5e10c2392c52312951c8e16684e68c8304245b944e789ce25d44b689710fd603b446d894b1b6e25546dd8c6b06da108c116852102ea0e8439287231ab2190469486030ab233bc49d8cff087e07f430a8463039a24ba6ddc7250e460d5c1c58d5912ce156449d853f820612b429f4db78a4205d408a82910776108c301860919de33543198cff1b660a0c2188433007e100c00f83db00aa106c315c5530c55139e4b689710fd6236c4a5836f02ea1c943918d591a5215642734db584fa36b621282b8897712ec1058447888e144244dc425032120ee6718570897f12fc10644e7842624ea076c89b1b5a25541bd8db51b5a36ec4ba85290fd6226c4aa805102ce236c02e80730aae15a44a58db7127612dc5b984e701ea05240a983bd023e025c05080ed107536ee4b887eb1136255402881670a2a105c46d8db980ba108c3334db781f208440914d7f843e35fa6dac7eb113636b44aa896d12e20dd402881671ab2182466a807300ba236a6d9c05d00e536b66d6889a9b630ddc6d7c5171ab536b616687eb12da252c392872312e236444ba8dad042236bc49d4d91843e36426d7c8db0ab235641af896702262dca6d6c7eb12da059c1b88d28840b12941024dab8a3236a611c8da789b6369631685ac9b47175c15c827b04fa259c25a83529b43177c30c4d9f86462cf26cec1731295366e25a810b09e1358e6b184309aab0eec6aa80e09b0f108c6c34d998b66182c1dd4d878a46361a6cbc1411b113656256827d0689364e03282ba9b2305a41bb8d289b1f13041aa4d8d88e20304187492f83be24ba6c5c0c703b935b62108d6c9b1308e46b980729b0f35dc6b284309b0b15b432c4d8382060d120a6c14d02b603aa6c0c0c703bd2cee59d81229aff146411c435382160d4a6bec421057135ee07d836b1af3128c1a244f1850e0d4a144c289008d10d608984c106a510be21a84f1085d35de0b48d758a4608e26b9c55b0b6535c629282389adf2cb46ad4d6d80be0ae26b5ccd500e935a631984329acf048c66fccdf1ab535962da86389ac734dc1dd4d618ac616ca6afc0fb0946357616983429a7b356c69bc60b0c6d34ae2eb85549a4f10940c94d0989460d0a682c62d0c0933f66ac8cf199ae01d2674c2550b7f16fc2b84cd98a76180a665c5370ae12cce66c8d58965f051c30c466780e610c42ae86388ccb017c03a4663812a11340d54661802602ba32fc62d09bd156611785588cbb092c69541a38462068a2e4c23f0b9114fe1ad853e8ca711a469e43ed82fe0fb2328c16b19d119261d18d26876f14741db4641844e2cba31dc3a31a6d18d614e8d04887f08b421f460d83c63422300c22719f917f611f8cf08a830e8c599423b844e08ea0c8c22d0321062e0c0818a831306040c4428382e6150212fc24104bd0996120826483af08ac0eb418782fe061a0c2c17f0309064e11681928343090c1414195845a06520c7c22d031d060e0c181a08b6f089c6654237844e08da11ac227046908ce113823284ab08fc12a426184820982131c24104c5099e120826686830e8c1a0434587460d1215cc3a705710cfe1d1833e8adf16dc2b745b58b6e16d22c7c5b70b1d15962db85648abb16dc2ae41478c1a051a2b5c60d0ad5177e30685de8b5318342fe455b8c1a156a2b1c60d0ac5003e2d4800e8b4f16a42d345538b52154a2a5c5a90a9514de30085368aa318042a846338c6a18ca2eec6350bb9179e32085e68b2b19042ca45ef8c8217ba316c6530ca117e632985f88bcb194c2f245d58ca617522d0c6530b41185632e86148a77197429d45f78cba17da2f5c65d0bd5175e32e85d68b3f19742cf45978cba165a2d2c62d0b4912be31d84ae8ba318ec2e8454f8c76153a308c6490c2114be324852e89f3198c27c465b8cce13e2326c65f09f1186633284f88c2f198427c46158cb613e2257c64d095d0f2e30a83ca8c27184c1e546118c220f2a2b9c619079515c630b83ca828f)) (q (ReplayFast.packedGroup 6 0x954201803f054600944eb433992aa2d820c4caed13b206040c48aed14560f6c0468339073e0ebc544824513ca186c1fe43af94562bb4046833915ca0ba4564439f94560fac521433986720bd473e4339880606041ed8a8906720e7c546418995da28ac1ed808d0312292c5448339151a2a6c0c08403073f091415284cf087617320c4c27b0312295c2428a46831328b45728403007e0a8c01283db07520e7c1d583af0b92142412a84cd099211942dc85c10b7a33dc2a985c30532062470b8e1f083208a41b5837700ba10ac4e28da11b5928b61518025011a0bd455f843b0a13100c0c083db047e09542dc85bd0c22170c1fb8418855b28ac15683dd15e50ab6516808d158e0ab412b8a9505de2bca156c509052228ac24d8a2d1476095454a8af3055a2b8404682eb158d28ee2dd861d14760ff453a848515e528ee1f58a3e8153005c0544a23855639ea4f2c4030c2210ec54d49d994a2292c174808d1499275e1d483ab14bd126e51d89d91472288c24d8401008202342c88a3b13ae0a8c4f28a2b07b60ea41d58aad14bf17042de85530b86015420d8115158528ee51c8a230b22279424d808d145628ec121829d150a2a24515833907b62a6c21d8a7914be292a542ca2b1472288c24d829d080201044f283db07520eac2fe85c90b8213142a98e7494770f6c7408a85054617f42e085bb0a9618745b084811562346c06a8a971475297e2688d1093cb007c012859113ad126e24d8509803e279224dc9e5156628ac02082430a12057c0ac850f0936338453a81df147e392c0e48a5f041a371a24dce8714ea28fc0bf849b00f2022c29b8a5f0af638f224dc5431d0e126c0564e87805628fa742c46b0c2938f60e48e4a956f0fac1fd4aad9c7a2ab41778ab69c7b0a5c12a4acf82ee149411d8b2d1a91288e51c8a23159e28840128a2b07be0a5c12a8a2d008216f42e183a907563a1408a8399098a38f2742ca21004a28ac1ef8ad395a6095216ec52f05ba184251cca39145228bc56782f514412b3e13b8a2694732b3c51c8277011a2b7c1758abc9d072b7c2428a6e9d030fac51d4a39959e28e40468e8105ea2b22740cacf05d228e26dbcdb7057128e60468a9b05d62a2219cc3eb14710cde19c8337165d39fe04581aa959f2b94567808d157e09dc1778a8c9cfb0bbc55f4e7b87520ebc1674e799a6e10c268cc02f07de098a2c8c2af04ad0f3e1d683ab05c2346400983cf0b2139de6ab8d5a95a717042a98054945728ac13b8ad29ceb0e6408a80549ce70ab412b4aed8552095a561c4c507312a4604580ac9137019444d4a2b952228ac0468ac305de2bb2738c16b1cdf39946ad4a2b9cde28aa03ec07d0876332a737c2fb15d939b62a785469cd7148c21081731cd335a411d4e678a423564732cd370865398e29182349ad335a42d84e619b4a1362046c3ad0756023272fc08b0151023604682e09b2f14a41c88df48e4b0dfc02881670a2a087c6cb87249cbb1304089820c9b5314642518da89cb70e841b78457076e396669984889caf25541fd4593805e06120c1c1830b260a62041c4b50699014e020829d00a500f61228083007a14ba72ac39502160e72729c395073a394608583549c9f0fac01581849c8701042008e429c9b0fa40168262834310040d04e4b87d6374a724c3e907f9391e67385329c8b0ef46634e43853a0682720c50509fa138a6f0c47f1bc133b60208401053a33b40d041118222081a68ec3471a3938fe0b487249c7b0a54200841a801b00340c146478b6a191a71dc51f0912191c2da823a9c73147c11d49fd8a7a17024f5ca151c6e27ac17d89fc9c6f08bc1188dc68ccf105c3334a97805600ea50fca9705e6287a71ac03917060fea719c041034138c61f483fa99e733cc0d04e2f8b0e154470b4a4983f22922716c5350ae138ae01185c10b76152c30e803b03d62d822f8c5dd0be138a627580dc9c4f0acc1674e25805a00ea711c48501d9388600980ac9c3f00fc029497192e20ff270ec4030c21386e4338a419306079c0f589a4947b171429947238e46048212fc3e904bd28de0208054946b0a8c12a4a31845e08c450dc095089a06b24e7ca31143628dc51e815d045e053c0ab89cf01d228d406d882f105a08440968804947b07045204a33842224f2518ca3d046208bc6e38a3314622904285822f0a0628dc2718e19836e13440fc893c9c2f00fc02a4e1583f20a662018298823704b408d888f9122223c109889c9c270fa4708c02d04c9383e04680ac9c1b108c2184e0b843a1802704c229094a18526c4c52302e63622703c5b50cb53816169827d06c232a2223c44b088d136e25284da824701440b381229c0701946d64e0185462eb26ffc0c901d5372e0ba805f1b960eea6fec0dd0ac2181c1dd4dfb822613041a84dc18a2e370224ac52b092937e62958df49ae735cc11d4df781f212941014df582f60f126f9c1750bb137c60ba83ba9bdf11c406081d69bdb0ddc0914deb817611a41864de99a0a137a6f3c421086137960f580b908d6075a6f1c4691bbe191430585f3077604ec1864de181a60c726efc469091132b6082812c81270a4c31a8c7d054632c2048c0930122058a5bfccad16fe0a5c6484d558a3a05c46aa4d0789460d8c6834ddd82de087428c81ed046d376e084820c8513019c1444db98182) (q (ReplayFast.packedGroup 6 0x7cc420459b8d4607cc2cd442f9a5234dc217464b9b32192a6b1c5211ac527be05089ee91b7059446d4ec582ee3a5629283bb165a35c26b3cd651ae91cf629184308d73092412382788cbf1cf435c45a3843a197c74a4583842a18a42d18582966714745994c8186e6356a511c15302b6011c06142bf88120afc1454203944604fc101463582ea359a149c45706de3702049c293012618d415282a119013b0e10b898a9a0b34145b44d6780a20dd46b3465f86fe197a323c64715c91fe63fc82210fc13b063318de09d7f00bc0c3498f843a263a747c1f11d1d3af6134831c916b085410b88b49d4f147c7534ebb80be01744884eb98c8e377a722ce4519893ade0b781650f7d3ad64a681e513013ace48188cf042e239a758c17707753abe1b88592931f085c4c74ead8c5a13526b7c5251add025604a82e489c30e0c2704d119a221fde75687f703e21ea2756c1ed03de1eda688c0ed0fc207cc3d148cb83de07a446548e583c223923f8c7f11a221fda3f8c7f103de07a43ee47f18fe203b2133c02f04cd1f1e3e3821d043e1ef23e3c7c704361fb2092c56b02493aae47c8417120500ce13680329d53100c2e446a38b3607a43514ea78a2626ca39ec76303ce1cf24c8c2151321136e1bb84da8c73159431c4ea587e209c25d7c297175d28060528a0099f308844db4c1d99f225225f8c1b517f1068e60e8b9303722fc2067c0cf034522b6107821b043a22b2156c0bb05593a8e4b9821f11313a861f18a969193086c10e88c89157086c10788aa9d3f21e410f88dc915322a444c8211127122a610d820f11513a7610d821d11153a663b287590eb61b143a0851308ae0e9c2348e86901f203c05288369d2707ac74c4d1b83e6346a2afce930abd37a61b88de899bf03ec0a34a5786ee337c52b4e9b817611a40f88e009d33144c0b280a11d2f115c6fb4e8986e23a222cdc6a703d61cba2b1ca230b36165c30585630c7a0edc06e82f9091139de28b8e769d2b05a410d82369c530dbc714459383de164a300c169043e18043238e7a9d2703ec29d4d1b814205bc10f837d0c0216bc2d985610ad6346a6fbc0b908d637da748c1ed01d93a3e28b809f06ee3a22090c37d02413a3613a831c9cef05c4051836f1ced3a2e0b88a5e891734cc2454e8982ca356c30386050ac215a468dcd1b01b93a1e70484a504323a0632784d89cfb0e9452184a30bf21932214cc41077a3112213c429084d39ee2898457091139d622e80a500a22caa739cc3f184a0a8c5a642ad82de0ab2700c0a308ba37da156c09f04360ab26fec24d04920c526abc1710142355c6984b27817613246ef82f31bf913be25681030685123e5df8e01164d122e24784ef091538f671e89029cb7084c2528e5988ae136272bc16b0f7d387e28e845d06da387a6b7c177043635ba4e1c9c308ba255a6c2c17106da0bec6f4412189b236140904e3d88ae24024a5c45708c203b226dc94b09b538a610e8aac9c3f39641d94e1d814204921a9c38b06a537de71484889bdb14741dd4013802e004c0354de99aae0ed26dac51d08b236d26e2c0c1061936d61bb8dd1044237a26d6c0a10146226269dcd3b1ab506260c480389b43027c06e4d9f958604e26cac51706de356a6bfc2d3061904be18f8a28820f005c083812e8a8b02e451145338a8a14ca6b7c3751ade16da6afcd6114310c3e234830e9a9314841dd4d298a420eca0ebc59903ad197e32f85ac969730845a88b47052a2d2a263c4c70c29164e10d8aac84cf0fbc13344eb8226043417240e181c213ac24444ff81a6077a09cc3ef0b25049e2fc85ac824b049409c812681c7141c27f84e281bf038c09d80de9a3704fc0904d118fde07943f04cf990b607c44da4cd98c8e08da1fdc02b152d00161f58e4f000a0fea5c3c45d01462f02599c4591cb20eea579c0a308ba0712572c51308b21222570c46b01722cba564c51d158f05c41dd4ac38af614d42e94abf853a0ae2559c4a705092ac604581a8955b352459685b6895f12bc1e54a9b8a9e15e254bc02300722a5667c85fc951b327465b8297170d126e011802b1c9e126c01c4a899cae0952542c4010b9129e631e848894eb05c466c41a387ae068a2e4c3e30b91133e1ac84ce94bf144c72d4a5782d637b24ebc17513ad29460328db4949b040c6ca4a4b82e636ca523c1751a51290e1b28d5e8c930d9432443b787420eda067c0cf03bd28fe10c8df6947705a46bf492f82f624ba278c38709e125fe0be8d9e8b6f14942db408d812e02321d5c3ab12fd28e61ef85fc945f000c0574a2d86b23522514c47f1b89288e23581d49443356c6e482ba943b148420b8de91ba10d460858350825f02b409741ab888e06aa50cc16f01b91ac635883d8941305a40b9816f0f3d2806051881293df0dc45de49e593ca0294050882e93cb2024051889093b30b4c1b28bb8884f109c1ec49d780ba37346ac49c580be108415d49558a4e1242284c35b1ab1139e2108e66899f18ec3f583b4899b14746ef44c98a3a05c42738dea893733842a141898a96172a046ca39031227bc50c808d14120bbc2c88a00887705d4599439f83020f6c70e42ad81ba358411b4189893628ac1568189087628741ed8e7314420094151839e8877062424d8a29145e0bd45768a2083130ab424d8a2303110ebe15582ce873f) (ReplayFast.packedGroup 6 0x92c12684a5180d3c367858a430ec6144c6d686e9045a092c12683a102d60ddc6ad86030c1618647048c069e171ba421187609e131ba402e868c94873c243af816b0a2e092c1268a43097a1d0407c8219094a04843864a439e121d7c3ae87eb1b8e1d6a3f5c37702d6145c52187eb1ab53c2616685558eae1d8437485550d193c1e1c18e149e0b091c12582b101261d5a781c1751a790c8e124824d06460c5a780c249049a02e405d8ec18e7237843c14e8f9bc21cc2740c6891bc21a4a732c51d076538be71787950a421e62717c51b0a3a1e4a360c6c11bc21b3a70ac24b049a020a6f6c4211ac5371e19284731bf936b6124824d08d611a43978de10eb533ae5e5875c82430294230812099bf0e145e54c8d8492093461ac0c9064e0c5a21dc0510875302e1c48bca980f1d0425184bd0eb93016123824d180732e464682ef198530060f98ee49797042c6dd4b018946290c28984570bee3a0256dc4171a7928ce10f8230915b08c44568a3295ab084c1494acb84423a3a55ccdad1022029441c495588ea255253dca7b1572079c0f189489097217c10b884a957320e40f0885a932708844c94a7b925a21140f6897c94b72ddc1778b80863311cc18c4a4f87be0fac544400d83f200340c54a318cc61602512c4a712e90c4e07d83129417372477148a582ea37b22f8c4690176108402f82b90be20c32005c43d0366002a19cc3391471169e1a380948a7b38bc14c4225844a22941518b01054a301414885cb0a7a09d41de8c071802389c726453d914a0a8c6014225914a0a8c60382a3114a089460082751805089615188a50b4e152c29e8b01003e0fa40168e250072282c0288ebf17e6079c0f18bfb044a13446054245805a0914298852f05b6384a16ac02d07d2091400f83db030200fc20186130ae2171429b82d51c25282e45282a3179524f672685391c9d22961488256911f0cc407744e580be05a411383a71a6e39ac2d98cdf09c9199e0be8c348aff11d46c044e58b6218cc2d985df0ab6148c0b98de70842017c1ed82b900e61004024841b19d60a12269c371159d0f4e0f3873c86bf3b042c0431382d60d7c1dc87eb0685046e08d8a7a8463223c45688b51149046e56d850b0a06138c1188a25038208c4512822f029e055c08d8a0a84630c4c0e48591045e08c46e38a5b15b606dc285850315961394269893d03f2293a189cad515b6282c1778ab914f613445188a5b07c60a8c527819f0afe3852172c3d305c904f628a866680ef0c4c138407180e204f403b4e47845602e42b745e59ab60c0c2f286049b47146407d836b1c7d332e02f8da3138933266ad87eb0689066610b81989977108c648c5211cca3b8a61dcb9d05e230a25cbcc3b172d270e4a589c298ef02546f04a878eae0072356c6ad0039219e5438e9110cd2a1e0f781f3106129de1698dea927705bc49d4a63848e249252cc85112f2078c49f4a498b361d5c3b887730e621ab40b785131d2d287e1f183df07ca3322101c20318ed286e23a81dc924b0ef404941859c8e06120e4ca1b14b2273c53181c9045e08c450f8a77035e249250fca4914ed286e1178231143638dc50f8a86977f2efc64882f11975327e0b781730f65067e201841a80170fac0e483fd0c36338407981870016067a2cbc17f1995080e65082ef193d06660f2819908d61294101863d15c9080e2cb859f04052cb67718b2d1a6d04c6085817b070a04c277fc3630c7525d61b289749dfb11cc18a45ed8bf217b22afc55f01b902261c180889df703240bc80ea9df318fc73d460183d218026d3c1130982082a6c7cda7046d2b3625a8354897b044c6c744b9897212f41ec457d85ea2b32140c025050215f412a4ef788e6124277ac53104be2a82140c3a707460a0213fc3a70746100413f425f874e0e9412f428180820a02779c02d04c1010e67b8043031603f42974ef1872613a2142c40105093bbe00f80389c570fac01585b91c5633846e94eed86520c6a775c615099610c25c2c94b0f3a11743954445889211142884b7b970a2dac1748b7a8b0706642c14eb982e6147c75c823a9b7f128c1b184d49a4f36fc1d94a6f80ca349a535ca6f14d6058a325c5250c953ba6211843e9ae705cc6b94ee788ea12526b9cd7300e93b9605d84690a3e08ec2d785610bde18fc50c8deb05e61222187c0bb061d35866b08d369dc714846f84ee18a3637c430386090c7e18cc24384f708650c6e239831a9dbf0fcc2884edd82e608e276dc36305a6330276ccd7300e53b5e06380e89dab10846b24d8980be3622769c36308ae2f0a325c1770c953b4644d8e030bbe1632738c5211ce13b3e0a082b88ca70d643294ea78a3a3a9a75bc16d1d6d15160f585449b2710946c94353896a0d4a27fc47f09fd0cde1d1833685bb091416e4db7874e36da73cc78505a61e32694c5211cf234a269ec5211a7a10c239ec73d1a6d3b366f0833289372c345e98c290936311a6f4c16b014237a2765c01f054617226b2cd750e7b359439e4ccb805e332a5cbcb95173e0bbc5cb4c3b9d960bec1788c3a9d9730ac1798c229d9300bc0bf8045199539be2908e6e9d8f030c0784d77992233141778cba97bf00b40158bde812b113404a4d698a4635a46bb4df7864e2cf26ccc1eb1bed197e0b781f31a6d166e2cd865e9a6f148c11d46a383d2)))) (q (q (ReplayFast.packedGroup 6 0x1ada1adce27082a38bc11482050d360e8c256835b1af21bdc54a869709f219341b0805d19aa18cc2fc84311b0618ec14e87830d7201cc193816d0d690d6e08184ad074638bc11482050492092c1ad83b30c1e182c29f8619083a108c162868500ae194c0ba86b919621bbc72383270d3d14fe234846b196214fc675469b845208141238249049609343c586f108be1a541b683a10766017465d842302ea275c30186091a7a33bc30a8cd5053a0a8c0c884a900ea31cc16a8c788cf7350c060445f84920934234846b18f511566f086031d0a1cc220ace2f045208143bc877b0eee0e843298359095a1ccc1d9846b0c16186421186ec840b1bfc34d84150f0e1e54102877106da05d41da86090c6603042928e0d0f31105634d84150f310d36125824d06aa39541a644158f0e1e5438682050ee20db437f8e67082a14840ba83b50c12335412382490496275c02e82a3053a01d46e58c731c9a0f9e67d8e48840b117c3c38795074219ec11e87991c5e1c3422a86030c1233bc2eb8cd50c66081430a86ff0d3605d467f8e0d00ba32ec201807507b60f9c16383fd0efa186c6c985310c2211b47094205840a1e3c256874f08aa1e1c3ca87990cf61bfc34d84db847a156222fc22d0dfd11563c38795040a1e3c1ac8e2f076508161028c0b0dad08163c387950aaa1e741b7824d049612f43a784a5066a1e643868e2f052219ec11e8247049205ac698821901f2180c3028dc109b6295c2cf85d70ad2117c22a840f040a33b401f82f305f60b1c6448c7918ea1df415b883a8f0f0b2c166877d0ee21ae41de831f0f0e38143c78e15197d3816125824d1c0932fe3b88799048e09343ce8379082e32fc64a82ef198d37361de86b89b5b091c12582b101261db2521c05f14851af602e86bc8aaf092412684690aad16de10e81ef0b6d368e125824d0c2a38242518b629b17092c12684a509461c1c25e87188ec30924126846908d61d82678c17519e135e6124824d08d211ac7604d778bbe16a413e8ecf1af135161d283a30f01298e123824b14c61d6269fc05d0ded33b610c8d3e8e67092412687331bc21dd2675c249049a3a02266c51d0492093424484cd0aaf11ac2ab4cb1849209343708de10ddd322e124824d08d211ac3604c7b8f02378439b4c5b9d5a1812603c5250a321e5a5bfc21f1b452db611686f696c71e2c25e874a959b148c2194a9588461bda543c05d0dd5296e51d80c0948709f46be4a33852e316a391c7231db9289602889d6915b006c00a80190d3a0e3c35647658e8e12f43c047638946146426c47618e0a378438b475f94b62d8a0edc47503b51d7608482068e83091c125874119251d6e51988ac8eb32dfc3ac8c7b053a2d8a3acc29505462db23abce2b14711d065c08297195d1ba63748cae8e5f108c375470d88461bfa374c2470496093463d82ef194d1b1654a803a8d1b108421182c70dd919c61f78ebe8c53091c12685a19a8a324c5e082f11979155e39f8de10f1115561c38e1481831a3406087650aaa1d7c2ab8f05071a0e442d045578aaa1d7c78280c10eca3c1c3ae86e90d1a01741ab83910d8a059c07d80730aae15a408f80a50e1915563b0868d0dd23c141ab89d70d1a03043b2824d0aaa1d741d583870b411556346876102ea1ba421183571a7a15546ac80c11cce0f6c676860319de10fc1f58cff080617dc3b28671047a18a414883930b9a1b1425385408c530cd437487610d1a0ec406087650eae0e5c29f86410e8116863ab80510d89155634681750ec21484374842300ba03043b286710036005400c823d06ae34f46ac8e671442180c30483db07d233bc2eb85f719aa33fc6be8075007e101c14e801f0b9a2a1c20d8393070e1894362875d048a28921f6c24b049a2b321aec05d05bb05d403940c181821b142d08f0505ba0e243ab84170ec10b763ae835d0aaa1d7c28b868d02ea356c3048cd50c06167c67786e900ba168416e83e109a20e840608c07045a08f43b08423082e103c4eb8cff00ea185421f801f00560fb4314853c86bb15543af80c10d8a0d5c1ae8cea85bb3c142aa875f0a2e301c34681751ab6181431684d90c1218cc66a860319de1ba402e85a107420304362822d0ce2006c00a8019048e09343b08423082e104c20789d719fe10cc7758075087e2a1c01f83eb1b5a007c01583890672385c3ae8c8b05ba15322d0c5a10ec11a9e0ba8dcd1ab516862aa875f0d4e0d5c2d046a78aaa1d7c06086c517961d741ae85a18dd2108c781868c8aab0b342aa87570ec2105c1de8247049a35da2aac7570ec2105c06086c519be1d741b3824b196209f41658758818303040b3868c81833c4452187630a26301c2aa8f0b0dd208b46d68f0d0ebe3c4c32685a1147e065c32d80f91e12092c126856f1e1e1d6c05d80c10d4e1cbc74c875d07020d342828d8a9d331ba41168a430ec636b42898c070aaa3c2c786875f1e26196c78880f91e1215bc78a8f0f03ee0454262836b1d313c56786875f05921552789c3a705921d62788cf0d0ebe3c440b286a71e261d6c191c0c906453c4e52187630a263c2c374822d1b5a09341258741097a39f43ae4f11980e09341258741097a1d7407d8a430ec6144c6d686e9045a3c2c1d1865b1e1a1d7c784856f1e1e39f43ad4f0f816609241268de106461cbc05c86a6980f) (ReplayFast.packedGroup 6 0xd6c6598c97052e2dea1adc04f0522012c191ca630729013e1028125049209341ad849d19be14cc3b58457009e37843b48edb05a60ef465e404f8a6604941ad849d19be1dac025804f040a091c126873108d60fb43b483230aae3b4c04b8a488aaf337c3b5873108d60fb43b483230746144c2528229115a07ac73d863d0c2a1cbc3b74533859a0d6a24ec35b040a0494289804f1916030410986750d3a07cc0b78cd91cf50d6e1ad83ab809e0814092849d0da50d6e2998bcb06b614cc5e58205024a144c25283d703ee006c22b836f075606b46068bef03f2349a299c533040a049424e876c8a7f07ac745453387120814092835b093b030422ac4a502ee2b521adc125040a0d6c1d584a504521e2c39c83a30f2635e42898a950c2e18fc6468e7b03d61ad21adc3ab024a08141ad87831af21e2c39c83ed8a7e17b477f43ab849209346f08d45040a049428984a504520eac3c18d790f163bfc2d48619152a1e4a1d5c249049a37841adc35b024a129410283ab052605d434943ab842e1c5a1adc125040a194c1ad82170e310d6e32984a5052605d434a4125809e012c1028249049a1b641ad8de10f1204943b982cd0f2e194c6058790824b012c124824d06b637843c48205024a1e443298a630f2d0d6e1ad81258096013c36c8bcb040a337c3cb851d07420d5c092855704521c0c1d9860307da18521adc04b0e7e013c36c820506b61e5c3c883ab0e060fb41d181250aae08a430c85f30a7e1e241cdc31f0d710d6e02587910746013c36c8125040a155c114851d06b2399422a8602824b092c126849d095a39443c8404f81820814025804f024a0e6c3cb816b0a3a0d6c6ad86030a661274125824d095a1e441aa86050ad2351c6a086bb012e348a299c51d0742155c11484558c2a1c0c1f6c4230f350eae28d879a87370b34027435b86e20b343cb412586fa049209dc1ef01810496102821908ae091c1268d2d094a0814289821908ae136432b856b012e3504060404f822a012c102801b048e09341f6804f07360d6c2528219024a1dac09d8ed3160202ac1918768824b0d6c10c84a500960454027839b07da081428982470496093422b8cb31982325c26c829705e2049432b435b80960454027839b07da1dcc1ad8c050f22045400d824d075602ac35d80a113b20c7c3c443ab865a3012027c04b009e129422a8772809f013c02583ed07551156531804e87db0dec1be87728757012c1028a630ee6144c10c845709b219642da8a5a809f012c1a6849d009d04ee102876d0ee605ac149404f809604541ce8205048e092c6d6809302d61dcc10c8292809704ec70a835707da03d412683ab1e0e08a410284550da61a0c28e81751ab6183c35e804b074209241268a751c8e1b02025c455049a04ec1d586830d7a3c1c3698175040a147470a83571ab6182466a86030aaa1b2c1d0866b07da03d4114823d0d3a3234367853b00ea01cc014804b009e12ae05f84678a6600ea22ac13b0aaa3c1c22a867b0ed9115609d8f071c5e04ec70a835707da03d478380c102d2084422a80971a761c8c34b4455842204ec1f680f51e0e081422a871f0c6a1a1a22ac1ef1ade39d434b413b827611542558685059a040c25683a304520814124824d0d1e0d940b38a870ede119c2d481470c7602cc3b4831f062d1a162558455095a04ec11482cd0d091a46123824b05611a1629482050d960e446cb864d8746006c00a80190ede119c690831f0be61ab453b87688bff0b2c16687668957115409d85ff09560b2c1b4824d0d22014435c83bd0d360b4c5bc44ab88aa17fc1b4813b04fa045400d86b9077a0cb405584aa8bff11541b080c108aa040c256813b0c9a0e446cb85ff0b6a349410283d707aa0f4434245ff8276365c22a85ff149a18ec34dc2cb063e1dd2342c2cb063e1a141698e790cbe1ac2346c16f1a6d1a16125824d068632a42fd827d0bde1dd46f586ae8c9b115409d864d0ceb0cb435c464d803602ac6e684ab04fa0b2c36644ab848e092c1268c7d19520bc45d944678a360924126872f0c3211a4235845f9d1e1da222ac13b0a521ae406083bd040a348418f86b30f021a540b68c0082770814124824d08aa04ec3c9878d0ca60d643c28de10e7603040f48aad04223bc436a413b88aa0a4471784c50452081411e813b0cee1e2c22f83a10de21a5421181751dc632ec3018d6307ee0fe430a84a90956173209dce2f04520814124824d074612b408184671af22a5430a86190b5617cc32687391bc21e0c169830d0276030469b81ef0e3d19361d18e2f152a08146bc86190be6196c29f87830d2e34fc64686b502da391a29fc2d31b89119e71784670a7d17e630183b28a7f12b41d18229040a194c1ac8ceb08d614fc30a86031cc914fe211868488cf040c256822902ea133c1028ee30c0617dc0ba83a3052213141ac8cc906860b5c29f867508ce11ac30a84230ddd119e77186090c66180c11e85f90c2a10c4733846708020fe42e6453f9dc6183c30181750492093429f85f90c2a118c18e80b30ade017465845f9884632c229fcee30c0611ac346861488ab38bc1148205049209341ad876d0ede1cbc3b5868f0ca60e841ac84ad1ab211543b4435b840a0924126835b0f261e3437c86990ca60e84081805d02ea1e144528de10c1e1cec7238415991a)) (q (ReplayFast.packedGroup 6 0x13416387850eea017c2108431150a35f20cac2ff040900661eb801b07aa0f44124824d00320654055c6b101563784123824d0b362e5a0cac2050032181c64686cf032a0bfe22e8716832b179c1808145814a1c5a013c6b5191a1e0a00cc6030bee181c31f85e70bde049400a85550276015c102823d08d20c2400c86790da61e2c3248975080a13b42538145090e0c0417e83e907be009c67441458276081422e871e8033081409280150aaa147400c86d10096049400a85550c0e17bc1028469061a19dc0a2814306120e9430185d70bce131411e82c70f1a1ddc2108d7d04b6185420281950602029438c419588a6116c2574019840a181c2f78469061a04fc30185f706820d0c2028019032a0bec09284c500ae093417f8af9004617245dd42ff803602ba101c0230d8906562f382ff012e09341238205191212145cb4019840a11a4303863f0a3a17bc184848707d2180c2fb830d027e0d0c25384f5068210140a18cef0bce015c11e830105fa009c1ef82550b7218440bf8181032a19b200ac13b00ae081400d801500321db419d86ad06b232343b482030d1e05d41db860700ae0814234813b0eda0cec1ac851d049a179c31f871308ba318424481bb06010b561c9869082770e6c09d42538142157a09dc13b059a080e02b8ccf067504ee092805700960b343a1813b1bae1b2a09dcdcd00ae0cec1b28115024a006c00a8019049a349435680ab01422ee2092c13b024a1e5c02b82cd0ee5049609283610645049619182d5040a115c2898253074e015c124824d06c6128c6df812504060d3432782b50c2a11a4235845f059a0c8e16a820508ae144c09d8253074e012c124824b049a1d2c5b68d79097a1e2c6df8ca50c9e368c15a8cb685ab04ec025824b049a0b541b18b6305aa0d8c1b042d585aa0c8c19e84a306c10cf6102845706460d34092825304060ad428983a709b2193c30a846308d20cf418f8dfc867b015c19e4361859a0cea1adc24b049a1d921a6cad9077a2b8a19ec2cd0ed1080e1238249049a080c1de8ca28647081422b85130276094c1d3804b049609343a58b6d1af212f43c584a309b2193c6d184250ded0b5616a813b0182087438f42d589961ae4060822700ae08141de83c3059a193419d413b85aa081409d836f1cca180c28e8253074e030411383231b161b7c212861486471d8410242d5840a04ec1b78e650c1e16d42db80c082772e140258205049609343a884bd0f220d6473286070c7e133409d872a84a708141298457067a1dfa129c25300ae0b5419182c70ed90c8e16a8323067b015c16387728677015c025824b049a1d0c25e876a864708141b78e6505aa015c02582c70e8619cc375876f09b61a3a16ac25300960814125824d0efe1d143bc8513097a0e841b78e650eee181c30186050c16128c2f7863f0bee18b46df82d50e6611a4169830d027e342216ac513045611ac243861908561dea129c0570bfd06b6235853e824b092c1f68cb280af012c1028249049609340d6874d097a1e341d1836104a638bc3c982d51cf2378439d822b08d60ecc301860f024a0cec19e827d0c2a1dec20e82c5191a1a6402b86b702ea391a092c205035a094c7178793049a092c025874d097a0b5473c878d06c20ecc303863f064609246f0812505220f5c00d824718fa0e540d48d1285ab06b4124824d05aa1e146f0873b04a61e4c71781250496012c3a684bd0f1a0d841488205048e0ecc30385990c7e0c8c64383951a26065c2a28414864709241268de10e7611ac64686b7017207ac6c2848885ab06b412987931c5e0494126824b00961d3425e878d06c2081423482d50766132430386b70bde179c18683010166025c68b42d588ba1c82129c1ad04a60b2c3bd4253835a0934125804b0e9a12f43c6827d04a639e418f86e884a706b4126824b00961d3425e878d06c232a41de8ca6824b06b4126824b00961d3425e878d06c2081436a80fb024a1e4c129877b04fa1ae418f8e790f0a0d042fd85ef065a37ac35b4253835a04941658792824b06b4126824b00961d3425e878d0daa03ec1b08291040a091c1d8851d072e1a64092805116ca0bc432841ad8522012c123824b049a06b43ac892504a60e5c25e86c30e961b8c102851b1a62182466a816b00961a2c0288db284a7092c1238759124a094c0d6835700960924126835306460d343a587490dc61a2c4eb8cbb053a0a8c63c8bed163631cc16b82d4869b1904129432384a606b41ab824b048e1d64492804b064634a4320874a8647092c1238759124a081454a842f04a203042428ace84a70814123824b04a6115c1284253835a0a44025824b049a1d4425e8322835b091c1258092824b091c125824d1952321c14b8b78809f092412687471bc21cb2025c205024a013c1bc804b035a030422a8d790a26115472d87390caa07a477c4251951a2dd4641829d16d506b60278125040a115c3a08205024a013c02581f700360f5c0d6837908ae08f41238249049609341de8cb31982325c6518c0d17de2f84221808504a2094c1f784071d91012e027812506f2081422b801b048e09341ad804b17962f0c6dd80ab02a635341d5404b9b9a0d6c124824d1bc2013c092820508ae0a44025801b069a1d0419980c70aed0fb61de8cae86b70934027812506f2081422b82470496) (q (ReplayFast.packedGroup 6 0x155e60a8c63090a319a2aac1790259002e24283dd0015124e2aa8505009511d623a8492872f036c5d140b381660e5a2aac52709c5040628281008a7f0f7c544453380560fac71a45118536057a287c50f0f4602943cf450f8142028c3de450183ca25ea26fc1e901d90076023801c83530eb40d4410d821a007226ec1e703e6260a26dc48112960dbc66144bb814607b4292821b1d110f162948383078905661be8158849b115c1be824c85cf0cd417344479a6a13fc17143f1802e02b2046c08d07e106ae04681aa888b023422243cf811a28ba1d6c08d088d024604680908753023425d4003811a000a0b1c08d0a21057e046816282b3144c72c41518a560c8477b40e987de1842046c15f07520eb40a884db011a03a41998a2702b22b7c4ee802114560f747418d0d15460bcc1e78abc89b7143c280849289b31e940f087a882c3078c4bd415982c2057c0a8815914d6277406d8a2689ab00a423344cd90ce269442881f1127d11c61c78df887cf11c46e2435b83de116418bc41706b50c561f38e12819b0c5406683168983153470b44b980ba1152259c375144912be23481f115c9127605d80b9085d12560288b3a88ef145422c81ef09ae3694731445f822613046fd82e30415116e0bc8d23025901a6034801c852705d4149445582ea33f218ac315145211dc0d442639c5a098a229c515082e373a119c0a303da02ec6af8232888701d4039802d003e010401d8e6d00a90dce1b98ada885f2b0c33843f187e23b7a213c1ef0c8e382a00ac01509710a6e00a829a883b00547634415802a288a203c015084d101600a8cd287e7005425943ed802a3342061c0150185007600a801c87b300541ec43d786ce108420b8515094635dc32b84d487ab11841b784d884a7087c12943d188462b32140c29705010f0e0bb8b2c855b147c15643ab8a4a3ac203bc3f300ed0e761968666873705dc64f436b84562b821b0c171164d0d6e28c85a2855b07cc15640cf88f2033a1aac5191cb50d360f88af286830dcc50e433f8a3a378a19ec20f116900ce0348032867730241128b40864733bc21f431d83e6192a185c4231ac9048611081208403009470b41d381923bb20e8c20103a2074c597430980be35ca181c1731a6d0bfe1958df885ab05cc76a42c586de291a129c36b0ec5093626f84ed09b9092e210802684930bdc1788c38848f14647308234847b0874460420587de165a0fbc0230b9106561b2837d06e2272a0a2c219129903060b5816902ce1fd2059c355069e12d41ce40278a4639a200ac1450d72005419580270e3d013e0b78d611431009e35c801506561ae40a2804f004e005405983310f061ad405d80a30d2e05b406e85610b5e34dc06041458182009c325413b86da2b3a027c0c1004e013c3258792824b0cbc7734027802a009c19886b8804f009c34080c1004e013c35a86b71dc605d4334823d1d2a1a7c2ac86a5041e1a82059cdc70029009e01380c103ce07b43824027802a11d406080150d720cac192802703da1c1c0b7801501661e0c0258e9504261e22059c16f044e0054125824d074a02ec05986971a7e012c603879704263b742d985a9028e3bfc07a878b06aa040627d849281673a54109872b002a012e2938492804f03040f3802700961a24370804f0e72093412584bd0e6e07dc00a8a2d06b2181c30185ef19de17dc35c83250e6a02ec169830d061613cc27b833f087e0644338857919ba3402027c04f0029012e06081ed0d0e012c01380c103da02ca07fc475028902ce36f80b3002a093412584bd049237846a2871701761c6423a813b01fe0404092889b0b1a182c6f881950e3d04960fb8015040a18240924205884a19bc11e8cd5032a1c7c6e58d010506161c01a80370a6d065600a81458656125209dc16f044e005429d8603024b37c438f804f86561ae2025c027018207b4126824b097a09246f08d4502de089c38b8715017602cc02780f50a76180c025404f802a013c0ad801a8167148c390404f8492092c16285070419012e75882cb0e3d009e06081ed0d0e017436f401b88ea077a00ac205002a02cc126824b009612f40278015028a05c4102851d0276006c6458027076e181c31f848908ba1afa00dc04b024a344c00a80d502760f5c00d8249049a02b40d48ecd0c51015e0b8851d08d602e42b1404b802a05140b88205024a015c0258743032a15543a48359076e181c2b0824701ba028c3834247802a0814059c1f30181013e10281450a3a00540928057009602cc3a18d310aaa181c3a485ef032a355c0f58a77009d065600a804b017202ec02740b3824a12dc1268205028a147400a80d50276092406081f31aae02cc35c8333063a13f42718124828b030409d8697002a05b478082051af2147c0f98e010e3d00661d18252802b049400a82d5003102ae22e81ef1d71006609280150aaa04ec00c8027804e0d641b886d0804f1b4c1b2878a8033081400c8027018204ec102801b048e0934057871f03de2e5a013c51d076e34c40ba86828033009c00c8125002a155416986d1040a04ec09280150aaa1e2c38c85930181009e02580ab191a009c1ad40ab87ae006c1ea83d1049209340554027991a1a4c36780fb032a051409d802702ea081428e86090c6618142b486030bae181c2f38015024a131402b8303023e) (ReplayFast.packedGroup 6 0x3bc412b44cf80e60b7419d4157928e24cc0888945099e250a0a7c157029d18ae3f080a30f510e461c884e8840318ac10047059c2e18ae315819e8cbf108432f410f826e37ec087470381f6357237fc5d71ad91be630481431ad51bde0b7846903e638ea378c32b092d1bbe28a84171bcd197e02f816d03e6197c376c73d0b66156c2ef8abf00e51bae201818a8dd3009456946e39ace0f42314c629134205bc431462982ee18a2370c1e703da24a236fcb391c051b660be841c8daf0e146fa46d5872604d2369c16700a2047a368ce8d06651b3e01c8b831c911b36366883702de251a366c17102ee20ba204c3eb030d094669c893e8373094420482fb03711b2e25b852909c51b160158b048bf734cc2fd46c380820a12360cc1717fa2f5c636800b18d11afe613824917351af66048c9d19322f740058c288d77287c1ed83e119351ae650f86b919360f8464c46b987b60f7464e467783c207bc4c344df89be24b2337c1bf1c450a5e14b829d18fd13764a48acf12d5131e21584c687370e6c26e433b873619dc0b687f4837306e419d466b8cd619ba33bc39b09ba21621f9c4e30cee0fca066ca29019913760ba84dc8d6729bc21f87fa87eb2824404420785da308a088c6b3128d04361038111021900561fa80148d4b1a9407646b78d6e25bc1bc89508d6f0db41b7895689d713ac4b7836312c509c61d8827082bb07cc0ae46b5876201a20e8c22903a1098e120826288ef087423b464983da1922338c2710ce10a6e14d8132834b059c6f6408b81160692225cb5d18550696558844b03491ab635680ec8d2f255c49f821312691a4e34988cf0d2e251a359c1750fc110ee1ba843a8ac709d42b146b182ea395a329cc15188206dc5fa41a38ca6068a357cc41182a07045cc42c385861602356c68b03e6205a352c89103e62012351c94903e620e219ec33d01d91a8624a85b28d3f2ef466182f31971038623580b901c11a7627a8d3c8d37146c21845a38a3a1222057c661079e168c057469982f60e3c5b746918d22315234bc6731291199e54d8e16867b232433342319096083c10e884e828b0514118875b067905163ad814504611a56211861880d33a9c28b85211399019e0338068842b24fc457821513151a4e325896b0d26235a348ca3316bd04a6095812902bd0b0e075857484db16040758de0803b09b416182bd0039112e2258dda8a0f09d46f0426f8a0e09ba174cc0305d20bd434842e985d2324a275c35906de25a210bc217043a083c4cc4449905a20f4109882e8413397404a8209040e1124275469388461cf2338c8c706c6230a075c6710129023e558808f01d519c672e866280e30144038413d884204f229cc5390ce11a461758c84852f0a5c1518cb48d1f03b441981f312811a2e467890103e2206a344ceb5136d140628080ed128e07a449546538ca606fc0d98b908ca72ea40d88bfe87e70fcc27145018a0207840f789848817102c6c043d9934a194c49f43a987520f62343c08b0355136626c85868d0b274c4f384d113c119ee3e387f90f7d19363268af4808f056c02346798cf6130e261867910b1130e0f881ed13610a86261829f853e0a841518c42853f2d4414f8b4e8d072d645aa8c53054a313a340c1b703822e3a33dc0ed128e07cc41b467983de21c233bc50507e919d64308d931039130e6148c27054a2d1a25fc4211b6d0d261a484c287b312fc1ec46738846358a138c19506de09c2337cec3134d19b649b821312dd19ae107821d1329085e4c6821713650d561bc83548cd33aec6b9431b864a0c6a2bbc0a50146202a11ec23d127e224c10f895682c7058c1ec826b051508f611e89a7044222ba11ec21b04790f4e0a983d2835314340d4456398ee0cca137c26f07e5000e00180ac8813158c2bb829d05462eaa145c28b02c710240b140df813e037a229c1f31d21113e4fc82a314e1101e27a8daa87ab1434283844f080d0ba61748cbc829f053c09643d3829604b21e4c51707a9015e0f5805686cf144c1e4418182de06020aec16f1dc9023e0ae808e80ef0d9c2294031806201da00cc165003106160bf8184879307ac74b4245879209120c0c42307a5010e0c0804286c314741b04659934a115c4d346558caa196410e821f112d07761f681dc8ccf33e44594659928e08844584655918e26cc10d896e889b113427586628ca707bc0f2897882c30584329883703c2210a329c1e703da24aa326cb0705462c32324c16f043a14646c74647842a25da31ac99101d905160a28932867b0cf44c9462982e2214230bc51718b6356a245c51d08ba122c698447b85f60bcc625423382de08ca023c153008e0fb2137c47b04dd09c61ac88c4819300c406482708c032544567893e840b090410245ff98362d141518c1288fb386c23e86a310a111f623e8a408bf7146c246440d916622440f2889e83531414206840a811f023c0d445c9946215d22d1c01700d5166e23586008167336c0594597864e3bea066c1370199157e2af8cc682c3251c0b088588a0314044d8459388d6079459945878fc21e8c0f387dc84df09bc1fa429382ea0a4c2798a5e89bb05c43d44315890a0c52048c0911a1d11f626e847c8aef2ebc5da456396462ca414a8b2488fb07ac4bc440b88fa11e41ec41638816058a2afc2fb05f232521cbc3971629))))) (q (q (q (ReplayFast.packedGroup 6 0x7e612f89ff03f2097c13082f5141d07e613f825f04c227fc0fc82fb13d907e612f826103f20bbc50341f984be07e41338a0483f3097c4fd83a307420d1c2d38d1d057e27cc10489f7088a07e41df899684cf097c509829504cd09fe12f82910556284c4ff8a0504cf09fc2e785c504be284c13082ef140e28341de89fb09a20a041888a0304ce27c2140c3a3074a0e844dd89c9070e271a133c3a7074a099a12fc281062a2a4c56b825f15d10c5613b8ad68503098418a827304ee0f841d28aa105022b4218ac315151e00942b68541154e16e4298853913bd0c5618a80250ada150412f8ef50b710c564ea826107c20e941f28a83062a29921f2c27515150a064ed831514d9097e2b6856904c20f941d2825f1552278c18a8a7284bf0f941408025054615042dc853104be2a742be82f5154915f61d183a1068e0ef415589bc8adb15a413083e5050209d413083a7074615f456b8aaf068e0aac15182bd137115a6130802505de2b142a085b90a6215a454f8275157515a612f8ac084c32bc4130827515b909861308aaa8ac700942a0426193d2285c1d383a5005a098429885b90b8e174400f8e43156a15045768a988a830f8c51a4539874e0e94779427f852a09fa145c5d70bee0aec27a834283af075c21f41338662125a018c32d059a05e412b8133125e0b2c078841504f200c4145413382f216241df81328a4f05cc76c42eb97be00ea0c4ce4d005a0622147c28f0d3e0b0c1758bb6879f027c247400b80160f3a094c00b025102be00580ae8123002c048428b80160a2a046c00b011906ae00581aa888b002c22243ad80160eb20afc00b02bd06560ca867088f700b410142f785ee11ea288c1730842017c37683028007002c710806b000506d60da81b70585142e0b381690fe5140e41881e1108113863708a5889bb002c0bc8510896f045405884b513860b0a25ac115014215dc41844a99d3e233a106c00b09fa1414286820d0d0d123e2478ba104ee2e8a247caf7174a2e9c59082a317261d5c5c4447b85ea0b0a227c44f08f6249c10f893088f7088410d8980889f227c446821d11450fd61168694800f0fac003435f8ada17a21a5c0410802367208dc93b1431002e08d800a845f0d7c75b83f4839311ac2d1414f87be256a005c14f13d6273c50889f5142a002c4fc414f8392009450f85030a16138c0a782a3045e27443428ea8845f0a8c012822f0696294c5758a7f09a21c1408a814486970a8c01289cf14721d5c2de8a61019e29120a7ca1f0a06142c27189cf045e2b9c5778a8114aa00fc0a28115029e1ba471b8a5d0016113a17cc049006a003a176c47b1a590b9629086a6851f1a7c17c82ed19790416082834b05ca0a3a079c02d0d9d003626883e10806067c3128cf701e610f400640e9848203a223ac13f0c0a15a446d41d783ae162a0c9c42303250a5e14b8295053a2d9c13b8b7c87170e2c04a429796e20a5c13b8caa86cb0d9438144118a5210420b8c36f02e10cee19d839b87620e6a0ffc1770d6107460ff81d088bf19ac34b444b8a723462224c3430bda37aa208c4b509c110161c2845e82e305c46d742b980be03ec13e86d30ace175c2fb82b909ea15021f9c6f91aa90d7e0b2816702d21ea2178c2f10a4614644e042f1934614544d342c385862ec45e382f105462caa178cb8b05862ec45e38afb178a00ac01183e314720fac2dc8a4f152e080c19c8ce1085a05b46cc8e4a827304e44fe85fc85bf100c02142c384ee2f02137c02d147a384a128c2310891088e111844b1889088e1118c3905de309a111cb5d05d6308a0d7c1af037a034208dc2770235001e0038e4a833b12a40ce896c842b03b449881e9129908461ed8d0c841709444a84109821205e46a741098afe0cc404581090932082a100c6c5179d06a6291822703d211ac7038302834f08540d388a7041e224a0d3c211043624d2023c0470352077a0adc2a31d41052e7248e311c9a384c2f88e24826f17cc0a3803d061903460688b4281c7033c2de40d1960603441128c1081a330445f18bff17f2303c5e683db003e0fac01580d107fa120406785470af200ec3068e4a819f00fc66e854f019d034601f861b0c42187c67b8551019f170c14c80550432067a065c5850b4a088a025c0170e0e012c61f86bb1ce61c1c6128b4d098a04541008be880970e44720804b0666033c28180cb0da2052c0ad80d1034e1012065c017019604dc70780e30346058e3408bf1173d038e7788391002e13a406581370d9a344c1ab87070722131430084dd0bfe1c3434984110e2607e44998acf126d032e1c880ca819f0e44720804b02c6138c25884b7002e038c06786531cfe1aba071c391002e13a41ab8ef10c022cc438380e2834f0fc469741638e0e005c7788b310722069c071c4e30962142c72080e31696058c1f941a789c612dc25881a71c82012c27483570c02194c199826f09c5005e00b849310550776356868b03de07b441340178722005c065c0cb06661604274838b0ac5033e199827506bd032e2938474802f255400b81dd019e02b454880ca819f1c1c36a82f10999005e1618b3105be0b8400b80ce83bb1c1c64781dd1c1e2eb43378c9283bb1c1c2d083f1152239040ee42f1977e0a8c5bb82f1091d1c4e5f58b3515fa3b2c5f2470d97e62fdc1518b3e8e0f) (ReplayFast.packedGroup 6 0x29c01881790536105400e83ae8067029c033803309b903a60bf80e882c700e40b1426f8a460f92047c3ad011d0906120826e85d710b41d142b986d20ae2173c37f0d410b6e20b8379058b101c6b242b787b6001a14fc58907510a6628b8c8084e70dc46f48475076909561af8300848b0914434885104e6084c426881d05320954314886310ca1aa435583b90ab21eaa14cc24510d209541b7886284e709543d5824510d22144162886284c7065c6d34255848a21a4124808510a2087c017424990a21eac08a8865048a21a428a8173103a0174418821d1dba16cc2ad85df0596218433a84431ad90916428804b010a20c410d802e83ef08746a8419f84b22714436418d859a208a0c4cc1d08a620e40f78872829734d423c8e7e826f04dc0a5414f829e232c47280ec829f237c46781e51201052e4be894903ca26d209bc67709bd03ce52c84e10a05037640981ed116502f619085c8807b0c846fc402f810a02c425a848e804702ec027400f804600bc13b800f184100be1ef801f005e0fbc120817f147214fc1fd8203029e04e42dc851b084601b4037849d045a14c42e98469026e163431b864503f233fc21882490911003e1ef801f004600bc1f7817f04f6003c51c853f07f6080c09c85b90b8216ec211806d00de127411685310a96187468c814b007a36da007c27b07be007c01183ef04ee09d4151829f077a03cc03783af0566346449e844b0b9614c42a5861b05d62d8455b8beb005e09040bf803f031a003c05e809901b903ce24d80f30a66062421186df0d35008e13b8275183e30bc58481f700460a8c618402380460fac1ef823f14ce28e429f814f0b7216f467085c31c9e30c42118be7033e0ad41cf41f784ea2d220dec2b50c2106ee121801f07b60d2a0d5c0b113ca038a0c2c1ff018222c207ec94b058502fe192849680f31564771405389fa14142868ddb035500e60de81bb058500165858c3d17a200e40028c3e807330fc5a6803900da01bc03c4039803e00ac0298039017e150a002c401000901e600f83db005629a403c80bf0a8616e430d803b0a8230941398c2d093a38c45f4842b0482007c1ed83eb005605fc01f84031b3a0f2c1318cdd1b6e03f414c40bf87d614c46708e4f017e30941398c2d048239341cf8ed0817f08fc1cf8be880f3007c53483c7017e30947398a4f085601e205fcaed1865014e00f802b0072056c2a18c250a6233841398e4f185a39347688e03007e176c2f780be800b07dc12183db07d600ac0bf8a69030a0f2c2b886130a9e17442e18ce7083210242158b4d003e01040028e43146e14dc029828500be0aec0b380fb017a0afc2f0418583ee0f6c0c2842b0832189c30e8ab683ef0a745a6418594d201e46128273185a00145a6407987d60ce415a81f6800b0f6c0bf8a69003e010414e800504aa0194212818500f2186c3128e49056a106a03cc437005a09042988b370a5e0914709828500f230dc18282e6856b119424f84510a26099c53c4185853a010400f83db02fe0fa4016824101d20f2c6ce861312e217342a1854d0ba2339c2898e251dde28dc142840902da03dc2518346817f00b42988ce1048a384c1f38408800b010414e8255056a0adc00f817f07d200b412083db000a393c6cf8185085a15ec2bc8ce119ce02fc2a4855119c6170c30d86131c4a3bbc51b82850836392423682db02da03dc25183370891092621c839e840f1afc1248206888b0aa413c428d864211c2096c28d02f604b2205c43d081619ec254865519763a8a205cec50816225c0b387e6887b1f844a488cf1976251a205cec511ae1b8c4b543e58a3e14644e643dd8be609fa1e6c17f1b39038e1e68b1f004a038a06ec69b0c7203721e6c3dd172909566798e4c84770f3420540e3973a2e4c58f8b8d07c608ec15180e284770f8c12a823b07bb09dc5cc423b972a0a8c58f420583e226a20d4c3bd1ca5059605d8d7e82bb05940f88da0810b22bc1f280850c9622ea042c8af02ba202c1ce88a1035222e41f284d10a3e1f040b9823b0b5e16646dc8def0c7e22f42d886330b66177c2f784691c7612346c683e7087a0f7404282cb116e13e402f8d6d1bce149c2008041003e08120aec4d10352057445c43e5915e111426841a989a206a445d88af07ca0c7440541a9915e0f9450484d10a3e202c0f9823b0b6218cc2d985df0f820b2c45b805f060a1b1c36488bd09f210846f38d7d1cd62714293840107ee0fe412c8e13008204bc2e385c5114217443098ab30351134629c880b09a222bc32581ed112514e609988be89f31f0445e8523061222da268c8bb0de222fa263c413081e25c21fac32f092d0f9645783f507ca22fa1fac8af07ea11160f7889287eb147c3e08173047616cc305897f1be222ea1f2c8bd06520f940be8b3c87cb22ec1f2860f0b6a1f042918edd034e1b1c364855911010f961d588ba812302442d043e18a3e149a1dfc54d146d0e9e409880903de20121d2ccd71dc50046008841d1c4107e60fc83f4835307e40d4413783f204da1d1c1f9098d07460fc81d0874307e4597436b83f2391a1a3c1f906d50c560fc8e86862307e4704414783f2051a17ac1f90a750afe0fc856e852b07e427c428183f2196a13fc1f90c31099e0fc861484c319840188e2084bf378413a857483f3097c0fc82771419)) (q (ReplayFast.packedGroup 6 0x9a6076894700ae0acc1bd87e11292041413d84db04ee0ac20f5c1111286015c159826906f60e3c14681ea84d304444a18385007a0e140f5c391129a252c0888943063e0b346618379127d04460f58391129a04444a28305080a24cc252822912921454046882f0176015c210826905a209b41ee830c84db04444a281eb070a11a417f80ec84d325241c8894d0a2a0e14085805708421f841a7835104f613ec6b686d70bba0a54234832b01d907ae0888945011a20bc3f0894900ae10844a38521020a2b1c13d86070c060d4c2f785d7129a271412d815703a30b4418384bd062224ca0abc05712921f844a3882f017605b415987090e161324186846d0652131c21e4111811a20bc18287e112921c2438583350222251c0ab8521158e1564467411180ae0acc19a82cd06f5015e4a08057059625244a38111119e108c163893f06e6124c4a6405792820dfc076805712820da441781eb10562b2430386030bde33bc27f8943061e112c0c1c9490fc23ba44674057928203b41b483a3105e251c564860919aa180c67786070c7e16643f0816d0c1e252428d8361128609a44678693045a0174211835d087e064402b826d124d015e1b5805702fe0744040818287470b2c4a043979922352427b85fa86d30b2c4a3808d11220da4163893e86d325241b487e086ff0b2c4a3437b927e1f844a489451282290c2eb862f06f61bbc4a6437b8fc225144a4893f1282290c2eb86030a12251c2f0855d07220b6444843698966233a09ec05f02790be61bd849485bb1e8c1c68383048a20d416c8d2b14a1029e1b480a685b3059c1cb421984320dfa139c03705f108960b5827283ff144427241cf882e216a0e6c22d039a073c1124185874a0b72060c0c103fe0b640c241539a22054a1d0ccf11dc50bbe32881410d4d0b7e2c384d903da078c3f742bf845a017415f42d982e61f12102c68f03da08120d5c1ab159e0cda14bceab11fd0a161428b1104ee2c52142c285052e336c58982ef16310a16142848f011a2c641778e0f16250a96672800f15210a5e247828585f62c6211fc23f0b7e158a121cb1501aa0a8c1ed820300562f520eac08d009506f61f98ac882d334146d740a782d22dfc053821f053a36a20ddc37d1c3905fe05c846f04ce11040ea415b82fe06ea09cc40f037901be0378c18825b0b2c09640e98b82158a037c3a118a2010424782fb18e101061d08c6f00de0a5c62c8bd916b6318c13a8c5107c610040208243162e00ac0bf801f18ae158c2dc8531166e14bc07485d3050a0b6421b83051a2a317a037cb1718de2f640158b5b003e29f413d815b00da01bc1d08c51047e0f8c1518c630ac6080c2dc80d90a6209d462b81391a32109476882df1b6d056e6378b5b02b6314415482770b22125c2ab8c69054a1ffa0adcb1718de2f64015815b16b50e8613b8c62873f084c762439780a217621bfc4a502b10a0628c8173047216cc2ef855b0842362416a8665138a35a402684131a19072e02e82810742163c0e5843e80070fc40014375801e347a05bc0b5016e14da176c2ed091d0d7e22b8d0686971a7430b4349928a13bc4994347828a123a1a2c8cf1036027c43f43399d3a12a219bc0b10142038a194c6731bda23ea170c41705890ade00780168537014444b412384fa048a065c03f019614f2144cd6d1b92356213cc679031203740ee84b31a2109ae0f7886a84ab24e46ec8964840b081434740dd8d4a0e9c0f880dc84930b341224225828e16340c940a1901e02840518896840f081c07142158842085210bc423042b146c21941df856e10fa0b1c0b102c506fe1ba86a68373003c68b41b789da13d421941a39c1e003c66d416384420f3a0a9c0b10a1e038a065c41701961baa0a5c00f0b2d049e00780ee824703ec02881231c7e159c27685f70689047e0188248820b10842908dca81e30e5c60a40e5864e0b8a070c1eb01c103261b8837d12dd03160b181a2818705cc23b84f50e79029e51d81271af5023e21f896703210236007845a8117095408f4075801e223a034c031128e003c2aa803100d204d41c989a10e0e01d401c8b97020a11340dc4075826a0e4c247807505f606fc60940758d2204146964069801e1554085813506ae05e46568d4f1a0600c44d98461042e26b44c68069065226ac17082d318c101a64d984ad136206645b4897b0cae16a431d84ef13560b442834055931e0152033c14b03bd01564a482131271003e0078331092e003a029c1ef0c95004610a868903c207bc4c4400f802200c408a80d500a6022c007814f0fe2140409b805d1976108c0ba80691dc619cc301860919de335467f843f00ea01cc01f802b003e00ec2a1854719ee33842a786eb1c9601540e88224801f014c007806716a1014e0538d3500a63602033c011001e2d4c59a808b0eba2d1470c8b3e801f003c019c2770009003e0338031022a035413c86b901ca00cc1678291011602345e98b0d0d7a003c623408d811a30ac6098be517e600360db800c811b00942b186e90b82002401f854b00762bf2033c1791bee0044018852d00ce0394046826b018603140a984150512095c32e408d818e0314072817901923a94046808f082a04341a48c6a80cf05e413a80f0803b39046c040118022039401880331de20b3a008c1790b120044078870704f2) (q (ReplayFast.packedGroup 6 0xf9c18684f7004e1cf40ef88d681eb0b441698c3b040e258c07a838912a102063f3803712d6015c18185b10c6616cc2ad85af0b3216ac291822702da1c746f2854511ae108c02e821703023754525817f028e0fe4201803f01020f32048c05712d61f9c0b680d5001a19e40488cd50b6235d424986550cda04060808dda8123015c3f3828311ad0046017839d002100be01784e9077a0f041c88cf5083a02c2017c09109d20ef41c1838d06ae0e44165849702a604f4017848f025e2794002814d01ba048c045413d81220e440a982cb09d20e0c1c6813d01da04bc07184cd01ba022c10d82b9135d04f6048839102a60b2c2748383071a04f407184cd01ba022c15c814d00ae07c442b414d83de07cc41a413d87220b2c27483bd13ca001406e808b03de07cc16e81dc812313a41de852909c612c41c68257078205346ff8090825f2804076411d8846017411681cd039501c602880710a4e016402d800108cd01f60f980bb0dee37ac03e804e8047028c0f680228223028c43a40f99ba218243198cd506ee1454210805f1b62139c51086651bce013410840f592de105c4b540e1839e217a066c3ed03b1004e1608012814f26fc3fe80ab1375026e22e81b501a1026602f805d1b7a3aec18e881e81170814347826b10a5022640084a305220b3c04487ad0c921f92044c031014e1f0a041cc6d091e0bcc62e400d800a003413b8b0680e70a74361400d961a093c5878afd0c9a01cc00680e280e70bec583400d854a2bfc00682848033010c0348391010a00644ce80f9134a01cc05d80830bea15940ae8056810703e44d28019133a01cc021806908d237ac1688083011205944cf408381ea00644ce807301f226946f582d1134602ec02180690722021428584690fe605944cf83830226020c4c5827b059608a44cd805f097d01ce1228019133a010c04580698fe6010c0348085023e05b407c8019134a269c289899d1d36015a034c0f9008612dc196839d07b2001200cc019008601a41ce824480d3026c4d2806901aa010c18f805701622e1a034c01901a6010c034852b06420c6436b8095143501a63f98043076201a4122816d0722269c08a8019038e269428989a3059604bc4cd825900be108466582bb006e17842eb858f0aba18bc039843307ee23e4359889b0cce374a00cc043076225e447c801900d20e4408f82cb1336268c178809b08fa02e421287f3134a11ac0eb816d134e0174115865906ce39ec0708099056a191431e86430ab6177c133863300e6380c0db815b1bcd026e0a880428033010c06680190822267a00cc085019a1fcc47c805d12f203e404d822b048a11f405c8018819b021402186f1019903e63788042819b269c4bc8043134a3a4c4bf824481370334021c04311f1023e04d811c8087268407c82450fe61d543a989a30846017411681751a920e843398cbb030a180c3078035006e33bc67f843f080600fc0888043011e1302088c36b05ea02de72580b70af5023e02e808e81f3268c21187f300ba26840ba87530eaa03546a483a10ce632ec0c2860307b633bc2cf8cff087e0fac01580ce811f03e407b808e81fb282c4e240cf880600fc00f803b08ce150c2a38cf70c22033c0ce86ea819b0cb40be83c505960dec0188085065a05f41e2899f0a160e744bc85830d96262a045c7f30596266c02f8031010a0cb40be83c5133e03ec69283570a1603543a9875505a60dec37880a5134a11a422e808b0602013402485e30bd217ac145855d061a0974255866480af03f44a6813d00ae0abc274405780ae1f844a480cd112204444a383710512055c200813d052203f44a6827b0842059c02f852114421c2438582b109ce0e1c1f483db128a173425382d70625055e06688910222251c3f08949034a015a09ec1111c4e015a07ec0570fc2252406688910222251c1b8828904f6059c2908d5b0c06108402f8a21027a250c3f5894502ae074407e4157819a22444a187eb128a0dc43f0894900ae059c2908d5b0c06167c144827b032e0b8c51f84bd126503f606688910222251c1b887e11292059c2908d5b0c0e17bc09e894307ce249c3f5894501fa18143168d4b01da08646d38932827b03f408889470fc2252402b80cd11220dc40b385211ab6181c31f85e70842017c51082590c161c240e983271b8630d4076894b15b2118c16882fd198a09fc2438413081e2e0424f83f7047d03f626280570fc2252406688910222251c1b8828904f620bc4f280b1068e03f409e82d1097a25141cc87eb13de0c944a1413d819a279405880fd027a02fc4a1413d8fc2252402b80cd112204444a3837102ce14846ad805f0c0e17bc2108a2104b6055a088c057056604444a682cd08220dea088c7e1019a22440b3805712920b3449f80510279033608887e1011a20bc4a4805703d6251c2908ac7020a180c13d8cef0bae27140668353129a06b40c180ec835b07ac4a387e1011a20bc4a480570a422b1c30185d7138a09640888943064a0c6c77e81a307a50336046882f03d6251c02b87e11292148456386030bae271412c85f70222250c4a28359035a0c9423980cd1dfa12441688ccd069106b60f5894700ae0acc1bd808d105e1f844a48521158e180c2eb89c519de04440768269072625340c1c1ad085e060a134c05705660dec1348ef11299) (ReplayFast.packedGroup 6 0x166165889480ab00b401080010a2207a41ce888c806f1204000802f005a00844028725059a12da016c00105960004018802f005a20f402d895c805b01640108173005a256401f82db129d00b602a80ed0a32016408a802102e6089c02f803705aa362476e84170b6616ac2d8855b0bbe18cc3328d7d138a085400f802d088628dc1f4854d0a62099423482eb0ded00de000803700e70b344a9403780b214640108173000200c402a80ed0d4608dc2d6862d052200dc1aa893880ab146402c8001006200840b9852b06560b3436b8df906ae018c02a895312ca09f47738a7b046e16cc2d4803704a90156240802102e600041628055082e03fc0794063804205cc4ac82e1129d01660008031005e01644ac895d007e253c20b86f1004225640b9808b0e7a108c4694059800200c40178059107a016e02d8061859a255a02dc001005e25cc010865f0a2203b40f3832b1dce24c202cc03f042600840008031005e00dc128893908be197c37880ec806f000401b832b004d015601083030a2239ac3878711006a091201bc5190042017c0008031022a05cc11380ed00aa108402c83030a2239ac18483e10e7a16cc3878711048a0fe41fb80370bbe04e41df8d7c80b303b4000803108a6133422b83d7125e20d202ac953000200c407686a312960de4214403580be10842918173044e16cc2d585b10ab6177c31986650576379c01a83e90826103c4b883fd093e186c133853108da0992010c0010de2008201fc2cd000100860108001005e1fb41bc82cd0fc5008600087e9005e1fb44a58e45059a105c3f14009882e103c03c85210ae615c42a58ce3001236c43538059034100266ac860919aa180c2eb8175009a38cc4e28e250cc9000601f800900aa008402b81770772183c2da800100b61f24181808d03b9016e02d80090f91016e0008493007e008402b8009148e2374109810111990006000800910f100fe010836f0012000443c802100aa015c1d5860f0b6a05dc1ab805b0d6e1fb4275803f04f60a1c082895c80b7015c24980ed1c720dd400b4009804200241b6836f0002015402b805b00ba05dc21183ab0742324433981850c06007c1ed8cef0e0a33fa02dc7bd0fda3bc43f1400980aa0004010805702ee2b3c69c80090f7a016c24987ed042604043ef405b811a3442027c08d1a22013c16f40098772180c677860b0c1e108c69e8e6f0a42275c25c8cff087e007c06581fb03fa0afc0fc811d01b2120c0fa859d1c9500060108371000203b4004802102d601541dc811500ae34e46c884930cf61ca439385590eb5002600080ed0926008446e8d9100ad0006010816b00aa0dc41dc860f0b6a1824319860319de182c08a808100020a4402d807900ae36446a18d7100120ce402d802100aa05ac1b883b90c16180c67786090c660204000829100f2015c6c88d430012018421082c711a5018601080571a8601540b583710772182c3018cef0c1218cc04080010522016c03c8d910012233436e86db0f92089c66a85f70bae1484648843107f2120c13383ff0122106c46a8625022613c42988b3700e6234a004c52108460f4433983f9090607e41ff841b0c4a33dc67080630316002403084090325018e0c8818f00c6061a03cc3f7083e39c2039c16b020a27143328df300e6384c048836480b702ec02b40018042015c269802106e205ac02a83b90c1e16d402b8d71022a00040d387e30e1e1c4403c88d08003120405b805708a6045413c8001003a1fc2000c02106e2015429084b300a210ec03386db0dba0bbc02c805b0002027423340bb89a6008205bc11500420dc405b823d041502de02b8021022a015405b87ed09660ce476240b788ae087c1a0409187fe128c25385cc8103008402b81e909a5015602a805680cf01440df405580ce20e4010808112e6364444c8d5102f2003c6a780548103019c41c80211d8a02344548b731a4605540a4800a80fb124c4b9821f00aa042444c4067804214943f4817500ce03b403e8961077618243078cd50c9616d405d80d50a4a1fa40ba8a7b11b2292c76e82bf0232013c44c407d81aa01f427f8a7a80fb192c0104067863a008201fc389021604d40d1834e804f12646ed40218fce25ac02b8021004e20dc04881f303ce058446b803f0cf2124c32a804f8036076c15283d2807f108c0b9852304720c2c37185ab07b6001c19140278266009c07680210a0225ac193895f08d2031c0dc889711ae108c02b8523044e00fc242801d12de032473e831512c6397449b403f803a102a013c0210266140407780c70476019c6c084fd0a1a0a7a010c96b11ae108c3f3805702e6009c18185ab19de10fc0068dd500ba148c293873d07d600ac2cf85af0bde0f6c201803f009e038c010871b0e3a02fc07680b701ae01f44af808109fe24aa05bc71b0e3a1f9c41b80cf011a0a6a027c0570fce235c02e896b0846003407a8837006e05b404b871b0e3a148c1818dd5004e149c2d5803f19de10fc02780b9016d03d6006896b0e361c743f380d5001e03d444b80ed0a36015c18185b30b5616c42ad8cef0b3e18cc46b842307a2375421f8a4b1c1a0fe41fb802b00a2033a07ac057017f04cc4b580bf12be148c00688370176046c002809709260cdc091827701e9048e41b80bb0fce25ac18185ab19de16bc2f781730902)))) (q (q (ReplayFast.packedGroup 6 0xfdc27b846506e6358c00c840f0ae214d470889c500d90026004817500e63b8c30785b500f201ec0a78e3880f701e446f8593000101e600781791dad01ce47f800f02f201cc76b88e280e705d423581e914bd00260048889110e21fc035c22702ea145c22b8d9506de192c762834b1dc2180c24184cb0856099a004c0091b2223fa004c06b1b2200646c889010dce0ddc3728175000208845658db502d2104c24f8009051201b616388fa80d7364447f851700a20ddc1778175053218142ea841706960bec15340658596245202cc82910061c94122401584f21332009cea704de1ad44d8400b84ea09dc152800b1c1e01b40438059016204ac09481d500060f5416582c700260e5400a81a880b30a940058e0f00020164111806b00c901b600580ac80d706bc02081b3050a2f243ab8bfa80cb06bc020828518aa1d5c5ed405b9242087447f40438fb608743e7400b8016003c07382c7015d002e13b800f0cc20cc4193832d01ce000416782a5001604340aa82c100b6024c0d382b10126010c76280a680c723f448d80ab122d01861ed820280b70b1c16080b280b31a0c0d782a0806b00d473540158a0a005202bc05d0741015603682f501ae01ec26a4045816a090201ec39d1cbe02a40664037818a0002016c2c912250096016879f004a1ec407d87b50f5208bc2918037005e1ee42518121000100de01b87b2804b0004016879f004a1ee411080370f661ed43d08423066a19f433f87a9045e28ec6c386e30b6616ac2098417081e177c677859f048a0e0416487ad00ca226c701827b008a10d441d87a7033628fa01bc0250f7200b43cf8d910f51009601787b309261edc0128000805b00dc24987b9005a015201bc001005a1ecc01287b6805b00bc3dc80010f52087402c8057005a118401b87b106c6091c68880bd05bd00de1c2802f0f7200b401e803680b300bc3dc84a500ae1e9a01bc7b7005a015c3d3800103321e94165810b02f6034c0af83850262041c130806a805b00b43da8417049100b63d786f100ae1e9c25280370f52089c3da85150f6e115c23484d70c9e099c210802c80af00dc3da87a10846015434c82451cba18c43d84055806e1ea46a887b2806f1ea410e8000805b0b2c3d6402588ba0094016803705a20b8c02a805700b221bc01f885480b31174016803705a200941718055067d015e19f87ae80ab06c4068403789020ec40168333004a025c2d08591051d00b6010845d006e00b43cf88111dc6181c301863f0bae0044403847f01a6378412c89c51d7a2032016c02d002e00dc274835707262b3c122825f1c3e11ac41f4037805a015401b84e90716344a01bc02d00aa005c168802508ba198c02c805b00ae18ac19a8acf006e0db4122405b807e3b8c303863f0022160441f4059802e216c09d8acf048a0d6401b40578a3a1e9c3d8810306b212b41a185f70bf1015601280210f3e204401f89e4805b0094010805900ae183c2da802d102a16dc4f2402d80c21174012802d00b2015c303805b012a179c168806305fa0dbc02a40638762025c12782f7059e0a441c4855f07c6018c13a8cc280c70bdc651847b1639018622e802500b2015c30785b502ea0b1c122836d00aa16dc42d80e10695015602a811080b7117402c80570c1e16d40ba8025012e1474068809b03620a4c11b885e80b31ee402c860f0b6a016a02cc7b906de3992016c51d08ba097c01681e50392191430580570f720dbc1d9405782ea3b8c6ca8874805b1e94422803f107d009622e802d00b20e6c1db86070c06183c2f3863f0bae16d4180801105a2009402b87b900b716dc3d4405780ae16dc41f885b08fe034c6f08259138a3af4429405790ea016c4244025805a1204030805709020ec4199845d00b20e6c1db86070bce0c04168851d0bca093c174860f0b6a00842db802510b501863dc87a91a2238a2012c24f198a1d7c20b8025048a0aac65780e90aa628da02dc47f01a6378475e819e80b300b41b787b900af21d402ac85f007f07bc1e1402d80421204016835906da091401b879f1022202406e83c2806f005c32587a910b6215c45283531b36180c13d86ff10a500b628e845d0766181c2f3863f0602004416882c301620adc6ef8acf107e097c42a4021814a117408a80b1058500460f281c88003015c0008011059a00fa008c0370a460084008802d000200bc1818edd08a6079c1958ee7089d00fe01b8011005a008401f80ed00b2021432f805480b316cc2ad8059002200fc010803701aa00040178725096d0166000802f005a008444e895700a2292c46e4055805a0164000403f8de2000201bc011005a0084000802f12e6226410f80370b6600fc2b5895300a206ea01bc001005e25cc0168899043e146476e802080230004017801101da00dc1fa883c806f00dc000801101da00b40108055100a1c94124405587ea000201bc001002203b40168021005e25cc41c889900fa0b3451d82e712a500460168021000200bc008897311320b2c51d89590b66156c16c8072802312040108001005e00dc41e8011059625742888060806f00b4000803700aa016c02fc2cd0109016e02a80210002087c51d85b30b5a16c42ef862d0c6600fc387871106fa05641af824d05962cec03184f5093e12840db84130092017c41d4055805a0084000872500aa) (ReplayFast.packedGroup 6 0xdc0728b96803b02842878ab90786279200cc025102621cc43b885d050221aa00bc0db01c1004653d82df00ae0582007c25901f90026007801100320024017890306f2005c71e82971c89005e378800880230b34004c0230022131403c8009002e0074010802707a6006a013c00b004d008600780011036058c43f401d804600440008017001e206c46f81e3017239da00bc0110046003c004808d10fe23fc3e78175098a03542408001044211841a080f900da01a2008c00f1206008c2498017001e0084000845d0f9e23fc77186070c7e004400e88de804723f4007c02d059a00c4016802f004600a40b7800f006a248c16d890c806b00c4011802908a600d40074031805a00bc011802908a600040078339041e0874021803f0d32243c2888064805b00b4011802901aa01d44428031001e114c02980358d1a16bc2ca834d000100c60118001041e087401f864100f500b6011802908a6003c34685b30ab615ac06a807502de000410d809f005a1f54018890900a2354c2674031804600b401a802901aa01d40008053055a1bcc3ea8453001e1a342d985df0ab605bc29182c701322444334824b099e07fc01889c4806b008c0148d1b00a500b6011802908a6003c346802f005a1f6437d86fd12461c9448682c9006a244a016c02f0052000410d802308a6003c34685b30bbe156c0b782ad005a1f6c38082cb122a36240ff89c50cca39ac018c049009a0112016cd1b0053008c00780310052009403a8823005e0b3402c4029806200a40178339005a0154017833900021eec445839d10f6066401f805b00bd01560188029005e0ce4000802d00aa01ac01787db001e148c0f7823505f216ca02ac00f0a4600c4014802f0672000401681ef046a16b431685af0b320d6c22c8253059a241c1ce88e1033200fc4bf890504c636e2016c02f0046003c3ec888912461c944868281005900a6011802900a7246c010806680530004011800f03de00a41e180528053000401881ef0182003c29182270faa1bd437988850606086c2d785ab0b2a018c4848029123a116403882c7122219a46c48049009a01540e24071828211640f783030b5e165410d85230a4e045c0e24063860616cc2ad852300e203dc0314029898a00c444280010faa07bc0078029027e07fc03b4029800200c4442821b050a13140f7800f0faa1bcc37a80c1005201de163891080530c0c2d785950b56086c1138d8903fe012402680550052070c03f846680c70c0c2d9855b0ad6086c2918051011e01c2018c077004600c403181d500f7019c48e40638062000401180090faa052c03140778002008c00781dd004a209c03a8823005e20a403b811f082e030a03bc023031a01d600b8066804704cc249802300ea01ec00040238266008c03a8493001e01f4414882300ee14ac1668059048a1b5c165882107ae207a03ec00103da0014011c00f00ea124c1958331064a000403d88230046245a03dc00f1d8a0f0c10e81ed105101d6249807d0faa1f6c03d8075004a05c430785b51bba000203dc07d0faa124c03d87da80fb124c3ed800108c20cac77387cb0002078429584930fb6003c03e87bb059a37e436b87d105960d5c3e9841707ae022203ec00f059a0c5c3e8407788c20002035c2cd121d016e00785231dba16b431681731116105c03b82c51106369c1ab810e801f000402d8921005e24640358825001e221c7578133123d003e035882500b6248401789190926003c48f86d503de04ec485406b80b62484017891901aa124c00b405b80fa2094262806b123e115c000805b01460b0c0058c6680d71bc4035891880fb13140408067123200c403e88868103020447184c5024a0212040c0870102247a043c087065e00040f08004810f1314042c085110e364448c4085821200c403c891881031314240859b00ce221c018891880fb247c51d85ad0c5a087c3eb817302b213cc213800080f300fc03c890300fa083c000407d80f23b14481407b9b221eea03cc03f00f20e7c3e74079807e01e41cf88fe80f300fc1b78d590c0a18b403c8213148d01e601f84a500023acc1e4406780f6019a01fc07911ea00fc03d88f1010221f4018881911e61f34473807d11d2197c16588ea80fb01e447a803f00f902063e688f3007e23dc473872511d201e447a807d80f60b34478403f91e601e447a87cd005e23c401f88e680f301f424988f700f2000203ec02f11ee020443e807d000102063e688f311ce1c9416688e880fb01f403c849311ed01f647388f3005e14ac01888f7103208746ee8461046616b4476862d0642341c36b88ee80f323c40fb88e680cf0024491402180a62404010888906e2291c10d80008043240400b800f0daa243409d8079029d005e0ee8001002e014c0ba80210a3a23fc37286e710362b243038561009621fc1a2815d01be050c05a845d09160dc411283f900ce179413985c10bf9008648080178042005c444882709760002010c021002f005c3254021863a200c010800080f7014c0048903124200fe01f800080e7001400580e280a71f6400080530f9d002600487d900021f3c03985b70b66182c6ca407382ee1f3a004c009120201ae0fb8000801300240358825063a23fa035c00902ea01ac37386e510362b2430386030c7e175c00081dd095e06f41cb8b3307f2)) (q (ReplayFast.packedGroup 4 0xc00088470fee0624005805d084604d4023801906ae0aac01c833b0986115469e84cd091e34e400b4003801e00140048021009620ac0c48001038e108c3fb804700ba09ec001833b0026130c1d083bb0ce60414648860307b6022c67782bd0326001c22584851941000e0bd82cb059a000c0964005800a09dc005803701d62e5a006c2310019003e0008021003a211c023827b03121fdc00780190986005408282c7011500660058277077a0b3426680390d05003e0008021003a211c02381890fee00642618015058e1114007808a8033211c01782cb007a00e42ab80f1003100760008021000a09dc0398023059a0072011c0730aee17fc0e08b5318920a8c615400d80660032010c0d50042008c196808d018200040058009004a009c223803905d9009e00087f1026e140402e8cbb08463b8c33983a1030a180c1ed801f19de10fc01583eb0076150c2a58ce10c46392c0f283fc804b09dc011c021024e008c077858900020094013802916e600b44558635081900b600081e503de191c206402980020cf40f2844e804f03bc0208b57189a090c63240259a6a08346c04023804203bc0d180010b12049c67a82a504ae1b6406681af0a02164415484e90d820d3c1384021800a002c13b8020801b00340378c1b0bfe304c10080608043) (q (ReplayFast.packedGroup 2 0x1204004801b001a013c0088a7b02c201742118ee319223c0c172860307b6007c677843f00560fac00383fd03c6342a006c0e301460032007c0010006124c002800f0656004c1048e5d073206540d580390105004e0a2834713ca3b14050400b8016125a007c497000500160998003801e001400480210096) (ReplayFast.packedGroup 0 0x1800b0006003c0808003000a00040078497065604d41ab83d30926))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19919 : (runProg 6 (evenMask 217) (s19919,get4 s19919 0) p19919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6457 := (m.poolC false [27, 34] [30] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h82 h84 h86 h88 h100 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u90 := (R u86 (R u84 (R u82 Z901 82) 84) 86)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4878 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1465,(R Z6064 u70 70),Z1465,Z1465⟩,⟨(R u49 Z2706 49),Z7588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩,⟨⟨(R u1 Z423 1),(R Z5093 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1893,(R (R Z6526 u94 94) u118 118),Z1893,Z1893⟩,⟨Z3071,(R Z7746 u118 118),Z3071,Z3071⟩,(R Z3976 u72 72)⟩,⟨⟨(R u15 Z633 15),(R (R Z5462 u87 87) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z6808 u68 68),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,(R u127 Z3251 127),(R Z4365 u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2376,(R (R (R Z7030 u44 44) u70 70) u122 122),Z2376,Z2376⟩,Z3519,Z4676⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4961 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1519,Z6132,Z1519,Z1519⟩,⟨(R u63 Z2814 63),(R Z7644 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u42 Z472 42),Z5118,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1942,(R Z6583 u44 44),Z1942,Z1942⟩,⟨(R u63 Z3126 63),(R (R Z7790 u44 44) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4068 u90 90)⟩,⟨⟨Z694,(R (R Z5507 u87 87) u120 120),Z694,Z694⟩,⟨Z2274,(R (R Z6890 u70 70) u94 94),Z2274,Z2274⟩,(R u63 Z3272 63),(R (R Z4412 u90 90) u120 120)⟩,⟨⟨Z1260,(R Z5721 u96 96),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7118 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3591,(R (R Z4736 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4982,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6290 u83 83) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2930 49),(R (R (R Z7681 u44 44) u92 92) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩,⟨⟨(R u15 Z531 15),Z5164,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2007 104),(R Z6663 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3166 127),(R Z7839 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4140⟩,⟨⟨(R u15 Z732 15),(R (R Z5534 u90 90) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2317,(R Z6961 u70 70),Z2317,Z2317⟩,Z3341,(R Z4472 u96 96)⟩,⟨⟨Z1307,(R Z5815 u120 120),Z1307,Z1307⟩,⟨(R u104 Z2495 104),(R (R Z7166 u44 44) u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3641,(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z5021,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1787 u36 36),(R (R Z6450 u92 92) u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u42 Z2984 42),(R (R Z7722 u94 94) u122 122),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3883⟩,⟨⟨(R Z590 u44 44),(R Z5434 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z2131 u106 106),(R Z6696 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3224 u118 118) u122 122),(R Z4320 u87 87)⟩,⟨⟨(R u79 Z755 79),(R (R Z5574 u90 90) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2353 42),(R Z6993 u70 70),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3434,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨Z1395,(R (R Z6022 u68 68) u118 118),Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R (R Z7394 u83 83) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3688,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4910 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6080 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2738 113),(R Z7595 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u65 Z437 65),(R Z5100 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1901,Z6548,Z1901,Z1901⟩,⟨(R Z3094 u44 44),(R Z7756 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z5477 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2210 u44 44),(R (R Z6820 u68 68) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3255 127),(R (R Z4377 u90 90) u96 96)⟩,⟨⟨(R Z1046 u22 22),Z5652,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2383,(R (R Z7057 u83 83) u94 94),Z2383,Z2383⟩,Z3536,Z4692⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4965 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6156,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7650 u92 92) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R Z5135 u120 120),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨(R u104 Z1951 104),(R Z6595 u118 118),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z3137 63),Z7804,(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4085⟩,⟨⟨Z704,(R Z5512 u90 90),Z704,Z704⟩,⟨Z2278,(R (R Z6899 u70 70) u118 118),Z2278,Z2278⟩,(R u127 Z3293 127),(R Z4419 u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5730 u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7127 u94 94) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3613,(R (R Z4740 u72 72) u96 96)⟩⟩,⟨⟨⟨Z249,Z4990,Z249,Z249⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6310 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2955 113),(R (R (R Z7687 u92 92) u118 118) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨(R u79 Z545 79),Z5192,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 Z2058 104),(R Z6672 u122 122),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3185,(R (R (R Z7852 u116 116) u118 118) u122 122),Z3185,Z3185⟩,Z4155⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2329,(R (R Z6973 u70 70) u92 92),Z2329,Z2329⟩,Z3357,Z4496⟩,⟨⟨Z1343,Z5859,Z1343,Z1343⟩,⟨(R u49 Z2522 49),(R (R Z7321 u83 83) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3649,(R (R (R Z4799 u72 72) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z5028,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u100 Z1796 100),(R (R Z6473 u44 44) u92 92),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z3024 63),(R (R Z7727 u94 94) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3898⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5445 u87 87),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u42 Z2141 42),(R (R Z6703 u116 116) u118 118),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u15 Z761 15),(R Z5580 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2357,(R (R Z6999 u70 70) u118 118),Z2357,Z2357⟩,Z3452,Z4600⟩,⟨⟨Z1401,(R (R Z6027 u68 68) u122 122),Z1401,Z1401⟩,⟨(R u49 Z2597 49),(R (R (R Z7429 u44 44) u85 85) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3715,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4918 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1503,(R (R Z6090 u70 70) u116 116),Z1503,Z1503⟩,⟨Z2756,(R (R Z7632 u118 118) u122 122),Z2756,Z2756⟩,Z3765⟩,⟨⟨(R u65 Z447 65),(R (R Z5104 u90 90) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1924,(R Z6560 u116 116),Z1924,Z1924⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7761 u44 44) u118 118),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u79 Z658 79),(R Z5484 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2217,(R (R Z6829 u68 68) u94 94),Z2217,Z2217⟩,(R u127 Z3263 127),(R Z4387 u90 90)⟩,⟨⟨(R Z1153 u24 24),(R Z5661 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2390,(R Z7096 u94 94),Z2390,Z2390⟩,Z3553,Z4708⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4970 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6234 u83 83) u85 85),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7658 u92 92) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3827⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R Z5144 u96 96),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6612 u44 44),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z3151 127),(R Z7813 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4100⟩,⟨⟨(R Z720 u94 94),(R Z5520 u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z2288 100),(R (R Z6924 u70 70) u83 83),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3318,Z4436⟩,⟨⟨Z1291,(R Z5748 u96 96),Z1291,Z1291⟩,⟨Z2454,(R Z7136 u122 122),Z2454,Z2454⟩,Z3617,(R Z4746 u72 72)⟩⟩,⟨⟨⟨Z262,(R Z5003 u96 96),Z262,Z262⟩,⟨(R u42 Z1729 42),(R Z6336 u85 85),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2966,(R (R Z7694 u94 94) u116 116),Z2966,Z2966⟩,Z3874⟩,⟨⟨(R u79 Z556 79),(R (R Z5422 u87 87) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2083,(R (R Z6679 u44 44) u116 116),Z2083,Z2083⟩,Z3195,Z4172⟩,⟨⟨(R u79 Z746 79),(R Z5555 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2344,(R (R (R Z6980 u70 70) u92 92) u118 118),Z2344,Z2344⟩,Z3378,Z4512⟩,⟨⟨Z1355,(R (R Z5970 u68 68) u85 85),Z1355,Z1355⟩,⟨(R u113 Z2532 113),(R (R (R Z7338 u44 44) u83 83) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3665,(R (R Z4804 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z5052,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1817,(R (R Z6486 u92 92) u118 118),Z1817,Z1817⟩,⟨(R u63 Z3037 63),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3930 u96 96)⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z5450 u87 87),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u42 Z2145 42),(R (R Z6711 u118 118) u122 122),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u63 Z3234 63),(R Z4352 u87 87)⟩,⟨⟨(R u15 Z765 15),(R (R Z5584 u90 90) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2361 42),(R (R Z7013 u70 70) u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3465,Z4616⟩,⟨⟨Z1410,(R (R Z6039 u70 70) u83 83),Z1410,Z1410⟩,⟨(R u113 Z2632 113),(R (R Z7567 u92 92) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3721,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4954 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1510,(R (R Z6100 u70 70) u122 122),Z1510,Z1510⟩,⟨(R Z2776 u22 22),(R (R (R Z7640 u92 92) u94 94) u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3774⟩,⟨⟨(R u42 Z463 42),(R (R Z5112 u90 90) u120 120),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1932,(R Z6567 u122 122),Z1932,Z1932⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7766 u116 116) u118 118),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z679,(R (R Z5503 u87 87) u120 120),Z679,Z679⟩,⟨Z2238,(R (R (R Z6838 u68 68) u94 94) u122 122),Z2238,Z2238⟩,(R u63 Z3268 63),(R Z4404 u90 90)⟩,⟨⟨Z1236,Z5704,Z1236,Z1236⟩,⟨(R Z2397 u106 106),(R (R Z7113 u44 44) u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3575,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4976 u90 90) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1630 u24 24),(R Z6256 u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2917 49),(R Z7674 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3832⟩,⟨⟨(R u15 Z518 15),Z5159,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2001 u40 40),(R Z6654 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3162 127),(R Z7833 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4116⟩,⟨⟨(R u15 Z726 15),(R (R Z5529 u90 90) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2304,(R (R Z6937 u70 70) u85 85),Z2304,Z2304⟩,Z3326,Z4456⟩,⟨⟨Z1298,Z5791,Z1298,Z1298⟩,⟨(R Z2478 u40 40),Z7159,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3632,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5008 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨Z2978,(R (R Z7709 u94 94) u116 116),Z2978,Z2978⟩,Z3879⟩,⟨⟨Z573,(R (R (R Z5428 u87 87) u90 90) u120 120),Z573,Z573⟩,⟨Z2096,(R (R Z6685 u44 44) u122 122),Z2096,Z2096⟩,Z3200,Z4188⟩,⟨⟨(R u79 Z750 79),(R (R Z5563 u90 90) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2349 42),(R (R Z6988 u70 70) u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3395,(R Z4524 u96 96)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R Z6000 u68 68),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R (R Z7350 u83 83) u94 94) u116 116),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3682,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨Z406,(R (R Z5088 u87 87) u90 90),Z406,Z406⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z6496 u94 94),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u127 Z3057 127),Z7742,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3958⟩,⟨⟨(R u15 Z621 15),(R (R Z5455 u87 87) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u42 Z2155 42),(R Z6742 u68 68),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u63 Z3247 63),(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z5599 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2365 42),(R Z7023 u70 70),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3501,Z4636⟩,⟨⟨Z1452,(R (R Z6054 u70 70) u92 92),Z1452,Z1452⟩,⟨Z2658,(R (R Z7577 u92 92) u122 122),Z2658,Z2658⟩,Z3735,(R (R Z4858 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4906 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1470,(R Z6067 u70 70),Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R Z7592 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3758⟩,⟨⟨(R u1 Z424 1),(R Z5097 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1894,Z6535,Z1894,Z1894⟩,⟨Z3080,(R Z7747 u122 122),Z3080,Z3080⟩,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z634 15),(R (R Z5463 u87 87) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u42 Z2162 42) u44 44),(R (R Z6817 u68 68) u122 122),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,(R u127 Z3252 127),(R Z4368 u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5623,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2377,(R (R Z7032 u70 70) u118 118),Z2377,Z2377⟩,Z3521,Z4680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4962 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1525 u22 22),Z6140,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 Z2815 63),(R Z7646 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3800⟩,⟨⟨(R u42 Z475 42),Z5126,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1943,(R Z6584 u44 44),Z1943,Z1943⟩,⟨(R u63 Z3127 63),(R Z7793 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4072⟩,⟨⟨Z695,(R Z5508 u87 87),Z695,Z695⟩,⟨Z2275,(R Z6891 u70 70),Z2275,Z2275⟩,(R u63 Z3273 63),(R Z4413 u90 90)⟩,⟨⟨Z1277,(R (R Z5722 u96 96) u120 120),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7123 u44 44) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3595,(R (R Z4737 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4987,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6292 u83 83) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z7683 u92 92) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3862⟩,⟨⟨(R u79 Z539 79),Z5183,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 Z2010 104),(R Z6664 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3175,(R (R Z7845 u44 44) u122 122),Z3175,Z3175⟩,Z4144⟩,⟨⟨(R u15 Z735 15),(R (R Z5536 u90 90) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2318,(R (R Z6970 u70 70) u122 122),Z2318,Z2318⟩,Z3351,Z4480⟩,⟨⟨(R Z1309 u18 18),Z5816,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u104 Z2497 104),(R Z7169 u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3642,(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z5025,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1788 u36 36),(R Z6454 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3018,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3018,Z3018⟩,Z3884⟩,⟨⟨(R Z591 u44 44),(R (R Z5440 u87 87) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z2133 u106 106),(R Z6697 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z4324 u87 87)⟩,⟨⟨(R u79 Z757 79),(R Z5577 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2354 42),(R (R Z6996 u44 44) u70 70),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3437,(R Z4548 u96 96)⟩,⟨⟨Z1397,(R (R Z6023 u68 68) u118 118),Z1397,Z1397⟩,⟨(R u49 Z2547 49),(R (R Z7422 u85 85) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3707,(R (R Z4817 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4912,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1496 u94 94),(R (R Z6082 u44 44) u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2743 113),(R Z7596 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3762⟩,⟨⟨(R u65 Z440 65),(R Z5101 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1918,(R Z6551 u44 44),Z1918,Z1918⟩,⟨(R Z3095 u44 44),(R Z7758 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z648 79),(R (R Z5478 u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2211 u44 44),(R (R (R Z6824 u44 44) u68 68) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3256 127),(R (R Z4379 u90 90) u96 96)⟩,⟨⟨(R Z1048 u22 22),(R Z5654 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2384,(R (R Z7067 u83 83) u122 122),Z2384,Z2384⟩,Z3539,Z4696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4966 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2860,(R (R Z7651 u92 92) u122 122),Z2860,Z2860⟩,Z3817⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z5136,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u104 Z1952 104),(R Z6599 u122 122),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z3139 63),(R (R Z7809 u44 44) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4087⟩,⟨⟨Z710,(R Z5517 u90 90),Z710,Z710⟩,⟨(R u100 Z2285 100),(R (R Z6900 u70 70) u122 122),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u127 Z3296 127),(R Z4420 u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z5739 u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7129,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3614,(R Z4742 u72 72)⟩⟩,⟨⟨⟨Z251,(R Z4991 u96 96),Z251,Z251⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6312 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2956 113),(R Z7691 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩,⟨⟨(R u79 Z550 79),(R (R Z5418 u87 87) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6674 u44 44),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3186,Z4156⟩,⟨⟨(R u79 Z743 79),(R (R Z5540 u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2339,(R (R Z6974 u70 70) u92 92),Z2339,Z2339⟩,Z3359,Z4500⟩,⟨⟨Z1349,Z5865,Z1349,Z1349⟩,⟨(R u49 Z2524 49),(R Z7322 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651,(R (R Z4800 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),Z5034,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u100 Z1797 100),(R (R Z6474 u44 44) u92 92),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z3025 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3902⟩,⟨⟨(R Z613 u68 68),(R Z5446 u87 87),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u42 Z2142 42),(R (R Z6706 u116 116) u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z4336 u87 87)⟩,⟨⟨(R u15 Z762 15),(R (R Z5581 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2358,(R (R Z7000 u70 70) u122 122),Z2358,Z2358⟩,Z3456,Z4604⟩,⟨⟨Z1404,(R Z6030 u70 70),Z1404,Z1404⟩,⟨(R u49 Z2598 49),(R (R (R Z7432 u85 85) u92 92) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716,(R (R Z4824 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4919,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1504,(R (R Z6095 u70 70) u118 118),Z1504,Z1504⟩,⟨Z2764,(R (R Z7633 u92 92) u94 94),Z2764,Z2764⟩,Z3767⟩,⟨⟨(R u65 Z450 65),(R Z5106 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1929,(R Z6563 u118 118),Z1929,Z1929⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7762 u44 44) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5486 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2235,(R (R Z6833 u68 68) u94 94),Z2235,Z2235⟩,(R u63 Z3265 63),(R Z4388 u90 90)⟩,⟨⟨(R Z1154 u24 24),(R Z5662 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2394,(R (R Z7107 u92 92) u94 94),Z2394,Z2394⟩,Z3557,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4971 u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1627 u24 24),(R Z6242 u83 83),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7662 u44 44) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829⟩,⟨⟨Z512,(R Z5146 u96 96),Z512,Z512⟩,⟨Z1977,(R Z6624 u118 118),Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z7814 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4104⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5521 u90 90) u96 96),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z2291 u106 106),(R (R (R Z6930 u70 70) u83 83) u118 118),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3319,Z4440⟩,⟨⟨Z1292,(R Z5749 u96 96),Z1292,Z1292⟩,⟨(R (R Z2475 u40 40) u44 44),Z7148,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3618,(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5004 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u42 Z1730 42),(R (R Z6338 u85 85) u116 116),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u42 Z2968 42),(R (R Z7695 u94 94) u118 118),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3875⟩,⟨⟨(R u79 Z557 79),(R (R Z5423 u87 87) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u42 Z2084 42),(R (R Z6680 u44 44) u116 116),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3196,Z4176⟩,⟨⟨(R u79 Z747 79),(R (R Z5556 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2345,(R (R (R Z6981 u70 70) u92 92) u122 122),Z2345,Z2345⟩,Z3380,(R Z4517 u96 96)⟩,⟨⟨Z1356,(R (R Z5986 u68 68) u94 94),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R (R (R Z7341 u83 83) u92 92) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3668,(R (R Z4808 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R Z5054 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z6487 u92 92) u118 118),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z3050 127),Z7733,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3938⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z5451 u87 87) u120 120),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u42 Z2146 42),(R (R Z6712 u118 118) u122 122),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u63 Z3237 63),(R Z4353 u87 87)⟩,⟨⟨(R u15 Z766 15),(R (R Z5585 u90 90) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2362,(R (R Z7014 u70 70) u118 118),Z2362,Z2362⟩,Z3467,Z4620⟩,⟨⟨Z1413,(R (R Z6043 u70 70) u85 85),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R Z7568 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722,(R (R Z4850 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4955 u87 87) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1512,(R Z6106 u83 83),Z1512,Z1512⟩,⟨(R Z2778 u22 22),(R (R (R Z7641 u92 92) u94 94) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3793⟩,⟨⟨Z465,(R Z5113 u90 90),Z465,Z465⟩,⟨Z1933,(R Z6568 u122 122),Z1933,Z1933⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R Z7767 u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,(R Z4044 u72 72)⟩,⟨⟨Z688,(R Z5504 u87 87),Z688,Z688⟩,⟨Z2240,(R Z6840 u68 68),Z2240,Z2240⟩,(R u63 Z3269 63),(R Z4405 u90 90)⟩,⟨⟨Z1242,(R Z5717 u96 96),Z1242,Z1242⟩,⟨(R Z2399 u106 106),(R Z7114 u92 92),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3578,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4977 u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1631 u24 24),(R Z6264 u83 83),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2920 49),(R (R Z7677 u92 92) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩,⟨⟨(R u15 Z519 15),Z5161,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2002 u40 40),(R Z6655 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3163 127),(R (R Z7835 u44 44) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4120⟩,⟨⟨(R u15 Z727 15),(R Z5530 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2312,(R (R (R Z6943 u70 70) u85 85) u116 116),Z2312,Z2312⟩,Z3327,(R Z4460 u120 120)⟩,⟨⟨Z1300,Z5803,Z1300,Z1300⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7161 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3633,(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5009 u96 96) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1782,(R Z6430 u44 44),Z1782,Z1782⟩,⟨(R u42 Z2979 42),(R (R Z7711 u94 94) u122 122),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3880⟩,⟨⟨Z579,(R (R Z5429 u87 87) u90 90),Z579,Z579⟩,⟨Z2099,(R (R Z6686 u44 44) u122 122),Z2099,Z2099⟩,Z3201,(R (R Z4313 u87 87) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z5564 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2350,(R (R (R Z6989 u70 70) u94 94) u116 116),Z2350,Z2350⟩,Z3397,(R Z4532 u96 96)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R (R Z6011 u44 44) u68 68),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2542 49),(R (R (R Z7352 u83 83) u94 94) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3683,(R (R Z4812 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5089 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1871,(R (R Z6514 u44 44) u94 94),Z1871,Z1871⟩,⟨(R u127 Z3061 127),(R Z7743 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3966⟩,⟨⟨(R u15 Z622 15),(R (R Z5456 u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z2156 42),(R (R Z6747 u68 68) u122 122),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3248 127),(R Z4361 u87 87)⟩,⟨⟨(R u79 Z788 79),(R Z5604 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2366 42),(R (R Z7026 u70 70) u122 122),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3505,(R Z4640 u120 120)⟩,⟨⟨Z1455,(R (R Z6059 u70 70) u94 94),Z1455,Z1455⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7578 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3737,(R Z4868 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4907 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1471,(R Z6071 u70 70),Z1471,Z1471⟩,⟨(R u49 Z2717 49),Z7593,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3759⟩,⟨⟨(R u1 Z426 1),(R Z5098 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1896,Z6540,Z1896,Z1896⟩,⟨Z3086,(R Z7754 u44 44),Z3086,Z3086⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u79 Z645 79),(R Z5475 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2189,(R (R (R Z6818 u68 68) u92 92) u94 94),Z2189,Z2189⟩,(R u127 Z3253 127),(R Z4372 u90 90)⟩,⟨⟨(R Z940 u20 20),Z5648,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2378,(R (R Z7033 u70 70) u122 122),Z2378,Z2378⟩,Z3522,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4963 u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1526 u22 22),(R Z6150 u44 44),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u63 Z2826 63),(R (R Z7647 u44 44) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩,⟨⟨(R u42 Z478 42),(R Z5127 u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1944,Z6587,Z1944,Z1944⟩,⟨(R u63 Z3128 63),(R (R Z7796 u118 118) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4076⟩,⟨⟨Z696,(R Z5509 u90 90),Z696,Z696⟩,⟨(R u100 Z2276 100),(R Z6893 u70 70),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3274 63),(R Z4415 u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5723 u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7125 u94 94) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3602,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4988 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6302 u85 85) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2952 113),(R (R Z7684 u92 92) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩,⟨⟨(R u79 Z543 79),Z5186,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2029,(R Z6667 u118 118),Z2029,Z2029⟩,⟨Z3177,(R (R (R Z7848 u44 44) u118 118) u122 122),Z3177,Z3177⟩,(R Z4148 u96 96)⟩,⟨⟨(R u15 Z736 15),(R (R Z5537 u90 90) u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2319,(R (R (R Z6971 u70 70) u92 92) u94 94),Z2319,Z2319⟩,Z3352,Z4484⟩,⟨⟨(R Z1314 u18 18),Z5828,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2503,(R (R Z7171 u116 116) u122 122),Z2503,Z2503⟩,Z3644,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5026 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1789 u36 36),(R Z6455 u92 92),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3019 63),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩,⟨⟨Z595,(R Z5441 u87 87),Z595,Z595⟩,⟨(R Z2134 u106 106),(R Z6700 u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R Z3226 u94 94) u122 122),(R (R Z4325 u87 87) u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z5578 u90 90) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2355 42),(R Z6997 u70 70),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3439,(R Z4552 u96 96)⟩,⟨⟨Z1398,(R (R Z6024 u68 68) u118 118),Z1398,Z1398⟩,⟨(R u49 Z2549 49),(R (R Z7424 u85 85) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3708,(R (R Z4818 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4913,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z6083 u44 44) u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7629 u122 122),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3763⟩,⟨⟨(R u65 Z441 65),(R Z5102 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1919,Z6556,Z1919,Z1919⟩,⟨(R Z3096 u44 44),(R Z7759 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z5479 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2212 u44 44),(R (R (R Z6827 u68 68) u92 92) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3257 127),(R (R Z4380 u90 90) u96 96)⟩,⟨⟨Z1142,(R Z5659 u96 96),Z1142,Z1142⟩,⟨Z2388,(R (R Z7070 u85 85) u92 92),Z2388,Z2388⟩,Z3542,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4967 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2870,(R (R Z7655 u44 44) u92 92),Z2870,Z2870⟩,Z3823⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z5137,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1955,Z6608,Z1955,Z1955⟩,⟨(R u63 Z3140 63),(R (R Z7810 u44 44) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4088⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5518 u90 90) u120 120),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u100 Z2286 100),(R (R (R Z6917 u70 70) u83 83) u85 85),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R (R Z3316 u96 96) u120 120),Z4424⟩,⟨⟨(R Z1287 u81 81),(R Z5743 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7132 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3615,(R Z4743 u72 72)⟩⟩,⟨⟨⟨Z258,Z4993,Z258,Z258⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6328 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2958 113),(R (R Z7692 u44 44) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3869⟩,⟨⟨(R u79 Z551 79),(R (R Z5419 u87 87) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6675 u44 44),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3191,Z4160⟩,⟨⟨(R u79 Z744 79),(R (R Z5541 u90 90) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2342,(R (R (R Z6977 u44 44) u70 70) u92 92),Z2342,Z2342⟩,Z3372,(R Z4504 u120 120)⟩,⟨⟨Z1350,(R Z5872 u120 120),Z1350,Z1350⟩,⟨(R u113 Z2530 113),(R (R Z7331 u83 83) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3661,(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨Z354,Z5035,Z354,Z354⟩,⟨(R u100 Z1798 100),(R (R Z6475 u44 44) u92 92),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3030 63),(R (R Z7729 u94 94) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3914 u87 87)⟩,⟨⟨(R Z614 u92 92),(R Z5448 u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u42 Z2143 42),(R (R Z6708 u116 116) u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u63 Z3232 63),(R Z4340 u87 87)⟩,⟨⟨(R u15 Z763 15),(R Z5582 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2359 42),(R (R Z7011 u44 44) u70 70),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3458,Z4608⟩,⟨⟨Z1406,(R Z6031 u70 70),Z1406,Z1406⟩,⟨(R u49 Z2609 49),(R Z7445 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3718,(R (R Z4825 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4920,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1506,(R (R Z6098 u70 70) u122 122),Z1506,Z1506⟩,⟨Z2765,(R (R (R Z7638 u44 44) u92 92) u94 94),Z2765,Z2765⟩,Z3769⟩,⟨⟨(R u65 Z452 65),(R Z5107 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1930,(R Z6564 u118 118),Z1930,Z1930⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7764 u118 118),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,(R Z4032 u72 72)⟩,⟨⟨Z671,(R Z5487 u87 87),Z671,Z671⟩,⟨Z2236,(R (R (R Z6834 u44 44) u68 68) u94 94),Z2236,Z2236⟩,(R u63 Z3266 63),(R Z4392 u90 90)⟩,⟨⟨Z1155,Z5679,Z1155,Z1155⟩,⟨(R Z2395 u106 106),(R Z7108 u92 92),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3566,Z4716⟩⟩,⟨⟨⟨Z146,(R Z4974 u90 90),Z146,Z146⟩,⟨(R Z1628 u24 24),(R (R Z6246 u83 83) u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7665 u92 92) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u15 Z513 15),(R Z5147 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1989,(R Z6627 u122 122),Z1989,Z1989⟩,⟨(R u127 Z3153 127),(R (R Z7815 u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4108⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5523 u90 90),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2295,(R (R (R Z6934 u70 70) u85 85) u92 92),Z2295,Z2295⟩,Z3320,Z4448⟩,⟨⟨Z1294,(R (R Z5750 u96 96) u120 120),Z1294,Z1294⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7150 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3619,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5006 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1735 u36 36),(R (R Z6342 u85 85) u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u42 Z2971 42),(R (R Z7696 u94 94) u122 122),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3876⟩,⟨⟨Z565,(R (R Z5426 u87 87) u90 90),Z565,Z565⟩,⟨(R u42 Z2087 42),(R (R Z6682 u44 44) u118 118),(R u42 Z2087 42),(R u42 Z2087 42)⟩,Z3198,(R Z4180 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z5557 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2347,(R (R Z6982 u70 70) u94 94),Z2347,Z2347⟩,Z3392,(R Z4519 u96 96)⟩,⟨⟨Z1364,(R Z5991 u68 68),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R (R (R Z7348 u44 44) u83 83) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3672,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z5055 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6488 u92 92) u118 118),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z3051 127),Z7735,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3950⟩,⟨⟨Z618,(R Z5452 u87 87),Z618,Z618⟩,⟨(R u42 Z2153 42),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3238 63),(R Z4355 u87 87)⟩,⟨⟨(R u15 Z767 15),(R Z5586 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2363,(R (R Z7015 u70 70) u122 122),Z2363,Z2363⟩,Z3498,Z4628⟩,⟨⟨(R Z1418 u20 20),(R Z6050 u70 70),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7573 u44 44) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3724,(R (R Z4855 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4957 u87 87),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1513,(R Z6112 u85 85),Z1513,Z1513⟩,⟨Z2806,(R (R (R Z7642 u92 92) u94 94) u122 122),Z2806,Z2806⟩,Z3794⟩,⟨⟨(R u42 Z466 42),(R Z5114 u90 90),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1934,Z6571,Z1934,Z1934⟩,⟨Z3124,(R (R Z7768 u118 118) u122 122),Z3124,Z3124⟩,Z4052⟩,⟨⟨Z692,(R Z5505 u87 87),Z692,Z692⟩,⟨Z2241,(R (R Z6880 u68 68) u122 122),Z2241,Z2241⟩,(R u63 Z3270 63),(R Z4407 u90 90)⟩,⟨⟨Z1254,(R Z5719 u96 96),Z1254,Z1254⟩,⟨(R Z2400 u106 106),(R (R Z7116 u92 92) u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3581,Z4732⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4978 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1659,(R (R Z6286 u83 83) u118 118),Z1659,Z1659⟩,⟨(R u49 Z2921 49),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩,⟨⟨(R u15 Z524 15),(R Z5162 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 Z2004 104),(R Z6656 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3164 127),(R (R Z7836 u44 44) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4132 u87 87)⟩,⟨⟨(R u15 Z728 15),(R Z5531 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2313,(R (R (R Z6944 u70 70) u85 85) u118 118),Z2313,Z2313⟩,Z3328,Z4464⟩,⟨⟨Z1301,Z5807,Z1301,Z1301⟩,⟨(R u104 Z2491 104),(R Z7163 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3635,(R (R Z4754 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5010 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1783,(R Z6442 u118 118),Z1783,Z1783⟩,⟨(R u42 Z2981 42),(R Z7719 u94 94),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z3881⟩,⟨⟨(R Z588 u44 44),(R (R Z5430 u87 87) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2102,(R (R Z6687 u44 44) u122 122),Z2102,Z2102⟩,Z3202,(R (R Z4315 u87 87) u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z5565 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2351,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2351,Z2351⟩,Z3399,(R Z4536 u96 96)⟩,⟨⟨(R Z1390 u92 92),(R (R Z6012 u44 44) u68 68),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2543 49),(R (R Z7360 u83 83) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3684,(R (R Z4813 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5090 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1873,(R (R Z6521 u94 94) u116 116),Z1873,Z1873⟩,⟨(R u127 Z3062 127),Z7744,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3973 u72 72)⟩,⟨⟨(R u15 Z630 15),(R (R Z5460 u87 87) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u42 Z2157 42) u44 44),(R (R (R Z6781 u68 68) u85 85) u92 92),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,(R u127 Z3249 127),(R Z4363 u87 87)⟩,⟨⟨(R u79 Z791 79),(R (R Z5605 u96 96) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2367 42),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3506,Z4644⟩,⟨⟨Z1456,(R Z6062 u70 70),Z1456,Z1456⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7584 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3739,(R Z4872 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4908,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6079 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2719 49),(R Z7594 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3760⟩,⟨⟨(R u65 Z434 65),(R (R Z5099 u87 87) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1899,Z6546,Z1899,Z1899⟩,⟨(R Z3092 u44 44),Z7755,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u79 Z646 79),(R Z5476 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2203,(R (R Z6819 u68 68) u92 92),Z2203,Z2203⟩,(R u127 Z3254 127),(R Z4376 u90 90)⟩,⟨⟨(R Z941 u20 20),(R Z5650 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2382,(R (R (R Z7036 u70 70) u118 118) u122 122),Z2382,Z2382⟩,Z3524,Z4688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4964 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6152 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),(R Z7648 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3811⟩,⟨⟨Z486,Z5129,Z486,Z486⟩,⟨(R Z1950 u40 40),(R Z6591 u116 116),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3136 63),(R Z7803 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4080 u96 96)⟩,⟨⟨Z697,(R (R Z5510 u90 90) u96 96),Z697,Z697⟩,⟨(R u100 Z2277 100),(R (R Z6896 u44 44) u70 70),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3291 127),(R Z4417 u90 90)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z5724 u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7126 u94 94) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3604,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4989,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6304 u85 85) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2953 113),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨(R u79 Z544 79),Z5189,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6668 u118 118),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3182,(R (R Z7851 u118 118) u122 122),Z3182,Z3182⟩,Z4153⟩,⟨⟨(R u15 Z741 15),(R (R Z5538 u90 90) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2326,(R (R Z6972 u70 70) u92 92),Z2326,Z2326⟩,Z3353,Z4492⟩,⟨⟨Z1341,Z5853,Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R (R Z7172 u118 118) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3645,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5027,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1791,(R Z6457 u92 92),Z1791,Z1791⟩,⟨(R u63 Z3023 63),(R (R (R Z7726 u44 44) u94 94) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3886⟩,⟨⟨Z604,(R (R Z5443 u87 87) u96 96),Z604,Z604⟩,⟨Z2135,(R (R Z6702 u116 116) u118 118),Z2135,Z2135⟩,(R (R Z3227 u94 94) u118 118),(R (R Z4327 u87 87) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z5579 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2356,(R (R Z6998 u70 70) u116 116),Z2356,Z2356⟩,Z3451,Z4592⟩,⟨⟨Z1400,(R (R Z6026 u68 68) u122 122),Z1400,Z1400⟩,⟨(R u49 Z2596 49),(R (R Z7425 u85 85) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3710,(R (R Z4822 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4917,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1501,(R Z6087 u70 70),Z1501,Z1501⟩,⟨Z2755,(R (R Z7631 u116 116) u122 122),Z2755,Z2755⟩,Z3764⟩,⟨⟨(R u65 Z446 65),(R Z5103 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1922,(R Z6559 u116 116),Z1922,Z1922⟩,⟨(R Z3097 u44 44),(R (R Z7760 u44 44) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u79 Z657 79),(R Z5480 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2214 u44 44),(R (R (R Z6828 u68 68) u92 92) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3258 127),(R Z4385 u90 90)⟩,⟨⟨(R Z1151 u24 24),(R (R Z5660 u96 96) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2389,(R Z7095 u92 92),Z2389,Z2389⟩,Z3543,Z4704⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4968 u90 90) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6168 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7657 u92 92) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R Z5139 u96 96),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u104 Z1961 104),(R Z6611 u44 44),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3149,(R (R Z7811 u44 44) u122 122),Z3149,Z3149⟩,Z4092⟩,⟨⟨(R Z719 u70 70),(R Z5519 u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2287,(R (R Z6922 u70 70) u83 83),Z2287,Z2287⟩,Z3317,(R Z4428 u96 96)⟩,⟨⟨Z1289,(R Z5745 u96 96),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7135 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3616,(R Z4745 u72 72)⟩⟩,⟨⟨⟨Z260,Z5001,Z260,Z260⟩,⟨Z1712,(R (R Z6330 u44 44) u85 85),Z1712,Z1712⟩,⟨(R Z2961 u122 122),(R Z7693 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3873⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6676 u44 44),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,Z3194,Z4168⟩,⟨⟨(R u79 Z745 79),(R Z5551 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2343,(R (R Z6978 u70 70) u92 92),Z2343,Z2343⟩,Z3375,Z4508⟩,⟨⟨Z1351,(R (R Z5966 u68 68) u83 83),Z1351,Z1351⟩,⟨(R u113 Z2531 113),(R (R (R Z7332 u83 83) u92 92) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3663,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨Z364,(R Z5044 u120 120),Z364,Z364⟩,⟨(R u100 Z1799 100),(R (R Z6476 u44 44) u92 92),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z3031 63),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z3918 u90 90)⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z5449 u87 87),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u42 Z2144 42),(R (R Z6710 u118 118) u122 122),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u63 Z3233 63),(R Z4348 u87 87)⟩,⟨⟨(R u15 Z764 15),(R Z5583 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2360 42),(R Z7012 u70 70),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3460,(R Z4612 u120 120)⟩,⟨⟨Z1407,(R Z6032 u70 70),Z1407,Z1407⟩,⟨(R u49 Z2610 49),(R (R Z7485 u85 85) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719,(R (R Z4827 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4952 u87 87) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1507,(R (R Z6099 u70 70) u122 122),Z1507,Z1507⟩,⟨Z2767,(R (R Z7639 u92 92) u94 94),Z2767,Z2767⟩,Z3773⟩,⟨⟨Z459,(R Z5111 u90 90),Z459,Z459⟩,⟨Z1931,(R Z6566 u122 122),Z1931,Z1931⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7765 u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,(R Z4036 u72 72)⟩,⟨⟨Z676,(R Z5495 u87 87),Z676,Z676⟩,⟨Z2237,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2237,Z2237⟩,(R u63 Z3267 63),(R Z4400 u90 90)⟩,⟨⟨Z1235,Z5698,Z1235,Z1235⟩,⟨(R Z2396 u106 106),(R Z7112 u92 92),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3572,Z4720⟩⟩,⟨⟨⟨Z152,(R Z4975 u90 90),Z152,Z152⟩,⟨Z1629,(R (R Z6250 u83 83) u94 94),Z1629,Z1629⟩,⟨Z2912,(R (R Z7673 u44 44) u92 92),Z2912,Z2912⟩,Z3831⟩,⟨⟨(R u15 Z517 15),Z5157,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1990,(R Z6628 u122 122),Z1990,Z1990⟩,⟨(R u127 Z3154 127),(R (R Z7817 u118 118) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4112 u120 120)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5528 u90 90),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2303,(R (R Z6936 u70 70) u85 85),Z2303,Z2303⟩,Z3325,Z4452⟩,⟨⟨Z1295,(R Z5752 u96 96),Z1295,Z1295⟩,⟨(R Z2477 u44 44),(R Z7158 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3620,(R Z4749 u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5007 u96 96),Z300,Z300⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R Z6348 u85 85) u122 122),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨(R u42 Z2977 42),(R (R Z7702 u94 94) u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3878⟩,⟨⟨Z567,(R (R Z5427 u87 87) u90 90),Z567,Z567⟩,⟨(R u42 Z2089 42),(R (R Z6683 u44 44) u118 118),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3199,Z4184⟩,⟨⟨(R u79 Z749 79),(R Z5558 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2348,(R (R (R Z6987 u44 44) u70 70) u94 94),Z2348,Z2348⟩,Z3393,(R Z4520 u96 96)⟩,⟨⟨Z1366,(R Z5992 u68 68),Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R (R Z7349 u83 83) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3680,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),Z5056,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6494 u94 94),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u127 Z3056 127),(R Z7736 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3954⟩,⟨⟨(R u15 Z619 15),(R Z5453 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u42 Z2154 42),(R (R Z6737 u68 68) u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u63 Z3241 63),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z768 15),(R Z5587 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2364,(R (R Z7022 u44 44) u70 70),Z2364,Z2364⟩,Z3500,Z4632⟩,⟨⟨Z1447,(R Z6051 u70 70),Z1447,Z1447⟩,⟨Z2652,(R (R Z7576 u92 92) u118 118),Z2652,Z2652⟩,Z3733,(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4958 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1516,Z6130,Z1516,Z1516⟩,⟨(R u63 Z2811 63),(R Z7643 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3795⟩,⟨⟨Z471,(R Z5116 u96 96),Z471,Z471⟩,⟨Z1941,Z6579,Z1941,Z1941⟩,⟨(R u63 Z3125 63),(R Z7782 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4064 u87 87)⟩,⟨⟨Z693,(R (R Z5506 u87 87) u120 120),Z693,Z693⟩,⟨(R u100 Z2273 100),(R (R Z6889 u70 70) u92 92),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u63 Z3271 63),(R Z4408 u90 90)⟩,⟨⟨Z1259,(R Z5720 u96 96),Z1259,Z1259⟩,⟨Z2401,(R (R Z7117 u92 92) u122 122),Z2401,Z2401⟩,Z3589,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4980 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6288 u83 83) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2927 49),(R (R (R Z7680 u44 44) u92 92) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩,⟨⟨(R u15 Z525 15),Z5163,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 Z2006 104),Z6660,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3165 127),(R Z7838 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4136 u90 90)⟩,⟨⟨(R u15 Z731 15),(R (R Z5533 u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2316,(R (R Z6959 u70 70) u92 92),Z2316,Z2316⟩,Z3335,Z4468⟩,⟨⟨Z1304,Z5812,Z1304,Z1304⟩,⟨(R u104 Z2494 104),(R (R Z7165 u44 44) u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3639,(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5011 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1786 u36 36),(R Z6444 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u42 Z2982 42),(R (R Z7720 u94 94) u116 116),(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3882⟩,⟨⟨(R Z589 u44 44),(R (R Z5432 u87 87) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z2130 u106 106),(R (R Z6688 u44 44) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3203,(R (R Z4316 u87 87) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5573 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2352,(R (R (R Z6991 u70 70) u94 94) u122 122),Z2352,Z2352⟩,Z3432,(R Z4540 u96 96)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R (R Z6019 u68 68) u116 116),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2544 49),(R (R Z7368 u83 83) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3686,(R (R Z4814 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z5091 u87 87) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1892,(R (R Z6522 u94 94) u116 116),Z1892,Z1892⟩,⟨(R u127 Z3063 127),(R Z7745 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3975 u72 72)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R Z6806 u68 68) u92 92),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,(R u127 Z3250 127),(R Z4364 u87 87)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2368,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2368,Z2368⟩,Z3517,Z4648⟩,⟨⟨Z1464,(R Z6063 u70 70),Z1464,Z1464⟩,⟨(R u49 Z2705 49),(R (R Z7587 u94 94) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3741,(R Z4874 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19919 ok19919)
