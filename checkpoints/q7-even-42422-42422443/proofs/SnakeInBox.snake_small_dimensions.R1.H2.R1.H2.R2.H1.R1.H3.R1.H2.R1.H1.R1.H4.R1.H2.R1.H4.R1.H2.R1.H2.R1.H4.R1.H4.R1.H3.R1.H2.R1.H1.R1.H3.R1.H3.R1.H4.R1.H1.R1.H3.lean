import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 93468420816916) (lf 57349)) (node (lf 10773348921001831055364) (lf 981890282822516800) (lf 909828284765208632) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 9298023804341949300790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478797) (lf 120952655151172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11342520453) (lf 3178845) (lf 7748380198661611896868) (lf 11342520453)) (node (lf 24741897609229) (lf 927820693310373904) (lf 990907372917112900) (lf 24741897609229)) (node (lf 114912858267791) (lf 1135020364117229646) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332403) (lf 7674512142180183867400) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389081661512728588) (lf 878294295977984016) (lf 7305757421183091310630) (lf 10035389081661512728588)) (node (lf 1098979476094877844) (lf 864776896133988380) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733373595) (lf 945860934504169484) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 891787497708224520) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 10939367468) (lf 129754989428796) (lf 14698111115)) (node (lf 35738222026781) (lf 8855419032465845207080) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 846770194809847850) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 103363488743436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3506497) (lf 134150351650836) (lf 1597575)) (node (lf 127005875314855) (lf 13087211596) (lf 8117513249515194957880) (lf 127005875314855)) (node (lf 50033081294923) (lf 9298023806540972556346) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 1044946171204460618) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3309933) (lf 115459727441956) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 79170609184784) (lf 9002947965552190685254) (lf 11142328850567594852366)) (node (lf 7583965261) (lf 105015306608690) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 9002749773083725561864) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 127554758180906) (lf 5570453523)) (node (lf 135801968418983) (lf 1080949679992782876) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556749) (lf 860285395295158292) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527037) (lf 8560226073697495678984) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 134153707094086) (lf 86322065875085)) (node (lf 16980091067) (lf 100063611633708) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 557119) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8560117989505461846028) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 936830091722784788) (lf 4630683653)) (node (lf 57728185999369) (lf 119859854393430) (lf 8560181066288524214332) (lf 57728185999369)) (node (lf 44535388921869) (lf 927847082126590016) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 1044956072647655516) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3375481) (lf 8117459195324550135844) (lf 86321394720907)) (node (lf 11289920813158002606098) (lf 756690504942682140) (lf 8117513259410799607882) (lf 11289920813158002606098)) (node (lf 102157552558725185994768402) (lf 801715506838388744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926621122617) (lf 9127362568) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537312403) (lf 89620667269148) (lf 8707773023381373927466) (lf 10537312403)) (node (lf 106115288719529) (lf 1134999473395957800) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 1062954525352886292) (lf 778319) (lf 778319)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 864791194952532022) (lf 127558113624156) (lf 270351)) (node (lf 1581121) (lf 131948912148524) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 16375513183) (lf 8121032805) (lf 8121032805)) (node (lf 3178789) (lf 7748524300655548481548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 9002920916466635718676) (lf 13355835527)) (node (lf 1044936279962468488) (lf 138551552344184) (lf 945864778902454340) (lf 1044936279962468488)) (node (lf 59929625468941) (lf 119852807913548) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192107217) (lf 630578719186059272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956875) (lf 3383707) (lf 6567806593440074252326) (lf 9731956875)) (node (lf 12013838485) (lf 783712102170083356) (lf 8707854110164899299410) (lf 12013838485)) (node (lf 51132995510293) (lf 738667311078342668) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 9002812823478508863496) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 819747502097350696) (lf 12348588088) (lf 12416360585)) (node (lf 94905178124557991190806554) (lf 8855301938875533361192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 1044940127917113380) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 747674508521160716) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 981886984287633466) (lf 8707755013380910923826) (lf 4362346513)) (node (lf 1663171) (lf 864786791067549742) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 1062954527768805432) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 9002956940865608237068) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 8560054943508725055508) (lf 155655)) (node (lf 1026913085091496068) (lf 107215269593152) (lf 1044936275599589432) (lf 1026913085091496068)) (node (lf 4765294601) (lf 100063611813942) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930605) (lf 129749620613188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885787659) (lf 3342685) (lf 6936741473815424745508) (lf 2885787659)) (node (lf 59926403964941) (lf 79172890624016) (lf 1044956066809086020) (lf 59926403964941)) (node (lf 1071971074416656582) (lf 1135026961187029076) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662547) (lf 8707529810309797806088) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 1098969576328691750) (lf 114908697059469)) (node (lf 31339772796967) (lf 85767544733724) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241098) (lf 1044940126306500620) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792886373586534460) (lf 990866690986770440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069837) (lf 113262784528428) (lf 13959299140) (lf 51129237069837)) (node (lf 68723570860061) (lf 1134999473396580392) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 936853737262678058) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3227973) (lf 8117369114535909539860) (lf 1335443)) (node (lf 8486322021408760414342) (lf 113262784593998) (lf 8707854095871248138296) (lf 8486322021408760414342)) (node (lf 99740291233316286277107722) (lf 102262635135034) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573168868) (lf 945870283775557712) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 42333143932939) (lf 3408241) (lf 134151425392676) (lf 42333143932939)) (node (lf 131403384971407) (lf 927820693847523344) (lf 9002956972751445442630) (lf 131403384971407)) (node (lf 16174948559) (lf 115461539487826) (lf 16174948559) (lf 16174948559)) (node (lf 16980549875) (lf 93467615510536) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 8707691958588081111082) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1134992876326813724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043788) (lf 81370236354580) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445872513900345131196) (lf 8707809033486695284744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730843) (lf 107214061273134) (lf 127556905664586) (lf 121508719730843)) (node (lf 139101174472861) (lf 102262634922028) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 13288333382) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 7748479264659274694668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 1062930883168206868) (lf 11074084997)) (node (lf 128104447402149) (lf 138549404860502) (lf 8117477222917199183932) (lf 128104447402149)) (node (lf 59929625469003) (lf 1135012667535818816) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 1098999263142838335) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 3473785) (lf 8707773020082839044132) (lf 79174300680324)) (node (lf 16308953267) (lf 819740897712635932) (lf 8707854105766852788298) (lf 16308953267)) (node (lf 133055538421954) (lf 891787499385962504) (lf 133055538421954) (lf 133055538421954)) (node (lf 13872528070710259515448) (lf 115457848393736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220741) (lf 107212853379100) (lf 9003001993354556440618) (lf 1220741)) (node (lf 1581241) (lf 6863008542915004121128) (lf 1581241) (lf 1581241)) (node (lf 17181671632) (lf 12819136548) (lf 17181671632) (lf 17181671632)) (node (lf 2105595) (lf 6272631652368769122316) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 981884785264377910) (lf 134155988795496) (lf 778267)) (node (lf 11806492703664705601568) (lf 113257751363628) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032745) (lf 936853737799548978) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 7674755338759085572108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 8117513229723985657876) (lf 7305658333200028598407)) (node (lf 58827026571307) (lf 702640712344371216) (lf 1098987168514752580) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 119852807929932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347153) (lf 7748263089678137262088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222795) (lf 3506559) (lf 97867675353126) (lf 11745222795)) (node (lf 12685090965) (lf 819740899189112860) (lf 9003074072938827055186) (lf 12685090965)) (node (lf 12618104422856248672278) (lf 12818939916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 7674674271766769500168) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165137297544) (lf 92369916100648) (lf 115461069619256) (lf 101165137297544)) (node (lf 138001394393259) (lf 92364748718120) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 765703202493775910) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 93467883945996) (lf 8657969217) (lf 8657969217))) (node (node (lf 352291) (lf 102265521111098) (lf 9002947954557074407474) (lf 352291)) (node (lf 46734412128261) (lf 927837186387722286) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040960235) (lf 103360468910140) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 8707908114877520871436) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 9932668948) (lf 1106053)) (node (lf 30239321546759) (lf 113262784528460) (lf 8117459206319666413624) (lf 30239321546759)) (node (lf 7047094341) (lf 100063611879478) (lf 7047094341) (lf 7047094341)) (node (lf 110016824881924623630630956) (lf 945864779774967878) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3228003) (lf 8560054952304818077732) (lf 9597722763)) (node (lf 59927477723149) (lf 7084369458605781860368) (lf 1099005860212703300) (lf 59927477723149)) (node (lf 1071970524325265550) (lf 1080983764853276758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315731) (lf 90169080578056) (lf 16846315731) (lf 16846315731))) (node (node (lf 114358941237388) (lf 89619861962768) (lf 9003001991155533185062) (lf 114358941237388)) (node (lf 65424633258023) (lf 85769960652828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020317460381850) (lf 1098983321835044876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105067180253) (lf 7674737322161552801800) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 13086933036) (lf 15838576708) (lf 51131384569877)) (node (lf 68723570745373) (lf 95663283355692) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1044940128319766570) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8117396136133673811988) (lf 872488965)) (node (lf 22542605918217) (lf 113262784872526) (lf 936852081955340348) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 927847081589702720) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1062963868517261392) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217707533) (lf 3506545) (lf 909817289648930852) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 79172890951696) (lf 8707908146763358076998) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 630578720997998600) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 85766403620892) (lf 909820588183814186) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 864783491727196200) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121517887267174711324) (lf 936853735786283028) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872510601273245884) (lf 9003001974662858768392) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730829) (lf 107214061338670) (lf 120960238452816) (lf 121508719730829)) (node (lf 532543) (lf 105558753935404) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 14094426194) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 909804095509397516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 7748524305053594992660) (lf 2617319431)) (node (lf 101716168319113) (lf 119859854639194) (lf 8560235109484052758588) (lf 101716168319113)) (node (lf 59928820162629) (lf 1080969471739166784) (lf 59928820162629) (lf 59928820162629)) (node (lf 70926084186217) (lf 5460866824533992112136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3219847) (lf 8117513238520078680100) (lf 1171471)) (node (lf 8929061901273685835922) (lf 927827290380140572) (lf 8560235120479169036368) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 945830694914506760) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 134149546344456) (lf 2056315) (lf 2056315))) (node (node (lf 1237127) (lf 1080953531236483100) (lf 11945934898) (lf 1237127)) (node (lf 33539064487979) (lf 8855256902879259574312) (lf 33539064487979) (lf 33539064487979)) (node (lf 827459) (lf 90166329376804) (lf 827459) (lf 827459)) (node (lf 2056439) (lf 738667309266403340) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 864793393975787578) (lf 8117414167024857743410) (lf 1269903)) (node (lf 140750441922748) (lf 138546787287084) (lf 140750441922748) (lf 140750441922748)) (node (lf 131957033582820) (lf 1098983324385181746) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260711) (lf 8707773006888699510796) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1140924421) (lf 3490135) (lf 8707854076080038838292) (lf 1140924421)) (node (lf 90068884478223274941366282) (lf 756683907336044560) (lf 1044946171204288580) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 1135026961187029068) (lf 61028331806791) (lf 61028331806791)) (node (lf 1085498367919587536) (lf 9002641686692668473352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892968591) (lf 102265520676922) (lf 114360350015526) (lf 13892968591)) (node (lf 16443187349) (lf 7084387479601361141788) (lf 9003074085033454960744) (lf 16443187349)) (node (lf 67626206978131) (lf 860290892316508172) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 7305757404690416893960) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 134152767569976) (lf 6107389979)) (node (lf 138001260044443) (lf 927833887852838952) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 936839988334166054) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 765688907030675468) (lf 2105585) (lf 2105585))) (node (node (lf 1400995) (lf 105564055633984) (lf 9003001997752602951730) (lf 1400995)) (node (lf 6912860231) (lf 1135002771931168814) (lf 6912860231) (lf 6912860231)) (node (lf 16040943819) (lf 990895278490615868) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 7748371182666264117268) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 115458653700116) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 13086933068) (lf 8707773031077955321912) (lf 88859811120685952419553314)) (node (lf 1477224662940811272) (lf 1135007169977696310) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 110016824881924623227781164) (lf 936859785985917002) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476787339) (lf 3211625) (lf 11006410788) (lf 11476787339)) (node (lf 1433647) (lf 864770298930003984) (lf 8707773038774536716358) (lf 1433647)) (node (lf 44535523155985) (lf 1135039055815114838) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 7748371176069194350600) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1812111379) (lf 107212048072720) (lf 11409063978) (lf 1812111379)) (node (lf 101717107957927) (lf 1080949679992766492) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 860280997248581652) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 8707754990291166740488) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280084) (lf 10939727916) (lf 115462009143366) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 864791188308672556) (lf 12953559227) (lf 12953559227)) (node (lf 16443547813) (lf 12819251250) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 7305739392490930634764) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 8560136008302017871892) (lf 1409392645)) (node (lf 57727112241161) (lf 119859854393428) (lf 1062952873400762428) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 1080969471202000960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1044950575089516626) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 1044925280483311652) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 756690502258327580) (lf 8117504252211544850506) (lf 32439284424723)) (node (lf 47834460741651) (lf 738665112055087112) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 9002776794681489833992) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243039678521843730) (lf 819744752848519196) (lf 1044928579018194986) (lf 1243039678521843730)) (node (lf 1405158271937331240) (lf 92364748455976) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353181) (lf 990896931314827284) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 6051198665889813790732) (lf 1056863) (lf 1056863))) (node (node (lf 990895282651873420) (lf 1080971124630487086) (lf 120960372670546) (lf 990895282651873420)) (node (lf 1581247) (lf 113254932774956) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 15570108511) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 1044912086343778316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 7748542319452104507412) (lf 10134560903)) (node (lf 828755251310133384) (lf 131954482544752) (lf 8707908141265799938108) (lf 828755251310133384)) (node (lf 59928820162573) (lf 113255469662284) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577380161132323242064) (lf 76974940848136) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 3441021) (lf 8707908128071660404772) (lf 5301739535)) (node (lf 16443187379) (lf 1080949679992438812) (lf 8707908152260916215888) (lf 16443187379)) (node (lf 64327135158341) (lf 1098983321566609416) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 7748434226463977652232) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237141) (lf 1134996726765027356) (lf 127555295051826) (lf 1237141)) (node (lf 67623924949035) (lf 837761897721184296) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 936838888822538276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 8707601870102859120652) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 927843788759089210) (lf 990889780730953778) (lf 1564815)) (node (lf 581699) (lf 138546787581996) (lf 581699) (lf 581699)) (node (lf 131957033582760) (lf 936853738202202168) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522857) (lf 8560226075896518934540) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92918464454791) (lf 3440987) (lf 6272640672762163413028) (lf 92918464454791)) (node (lf 1053937981793255562) (lf 9297915697060171284496) (lf 990906273405468740) (lf 1053937981793255562)) (node (lf 114912858300615) (lf 113255469711438) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 138549404860483) (lf 129753513033766) (lf 44531361882121)) (node (lf 16443023509) (lf 837755300651417628) (lf 16443023509) (lf 16443023509)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 8117414143935113560072) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 100066497314860) (lf 114361826410556) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 1080956277062533160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 12819185706) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8707628891700623392780) (lf 3187075) (lf 3187075))) (node (node (lf 55528357437477) (lf 927848738507571264) (lf 7674692312553558081592) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 9297996782744185028662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 114355585286212) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 6567788569145960087572) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 6567806583544469602324) (lf 90117)) (node (lf 10773348923200854310916) (lf 981891934036115520) (lf 936849882932084792) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 100061195894838) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129722662989) (lf 127550328700991) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11342585993) (lf 3244381) (lf 8560036937906308562980) (lf 11342585993)) (node (lf 59926403964965) (lf 79170474704912) (lf 1044950569250865220) (lf 59926403964965)) (node (lf 131405666967695) (lf 119852807929940) (lf 131405666967695) (lf 131405666967695)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728584) (lf 89619861700624) (lf 936839987327434790) (lf 10035389081661512728584)) (node (lf 1098981675118133396) (lf 864776898415689756) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003542139035) (lf 945832893937762316) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 909801896486141960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 5100822572) (lf 134153036005436) (lf 14698373275)) (node (lf 68723839311931) (lf 981877085797302312) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 105014769516586) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 9395798028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3522881) (lf 801722102096216084) (lf 1204363)) (node (lf 6715398561535624495238) (lf 138549404860492) (lf 8707809059874974351416) (lf 6715398561535624495238)) (node (lf 99740291233317385855918146) (lf 102260219150394) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051044) (lf 1062960575552520266) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 120957285662756) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 1080943082922934288) (lf 8117513257211776352326) (lf 11142328850567594819598)) (node (lf 5436448785) (lf 105015709261880) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272316500) (lf 91268592222216) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 129753781469226) (lf 12013707411)) (node (lf 135801968320663) (lf 1134992876326535196) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 860288693830090772) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664395965) (lf 8707800026287440527368) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 864786796906020910) (lf 114362765934666) (lf 121506572230805)) (node (lf 139100906021021) (lf 864793387331960876) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927719) (lf 1564740) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 8707691942095406694412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 945837291111743508) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 131952334995542) (lf 8707755018878469062716) (lf 10920940896786378440712)) (node (lf 51132458688581) (lf 105558888316992) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3408249) (lf 8560181053094384680996) (lf 86321394720901)) (node (lf 11289920815357025861650) (lf 8855193845887406506012) (lf 8707809069770579001418) (lf 11289920815357025861650)) (node (lf 102158438002440724053245970) (lf 860288693024784392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 108860778528776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220755) (lf 107212853313564) (lf 8560226092389193351210) (lf 1220755)) (node (lf 12953526455) (lf 783718699239850024) (lf 12953526455) (lf 12953526455)) (node (lf 1810641) (lf 1062930883168428052) (lf 1810641) (lf 1810641)) (node (lf 974943) (lf 7748299120674179547148) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 878307492667850806) (lf 129757136912476) (lf 778273)) (node (lf 11806208975238779568160) (lf 8053686316) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121098345) (lf 860288695843356722) (lf 8121098345) (lf 8121098345)) (node (lf 3195173) (lf 8117459182130410602508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 8560226080294565445652) (lf 11208417415)) (node (lf 1044936279962452104) (lf 6198808649475800924176) (lf 990900775847247940) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 131948912214092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956871) (lf 3408255) (lf 6789167522324991524902) (lf 9731956871)) (node (lf 16443138213) (lf 783712102706954268) (lf 9003002015344788996178) (lf 16443138213)) (node (lf 64327672045589) (lf 747674510333100044) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 6936804508817045258248) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220745) (lf 837761900606865448) (lf 108863999754296) (lf 1220745)) (node (lf 103916399648939) (lf 864783495485456424) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 1044925280483532836) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 7674593209172499939340) (lf 8658067521) (lf 8658067521))) (node (node (lf 1335331) (lf 981891933633462330) (lf 8707773027779420438578) (lf 1335331)) (node (lf 1728707) (lf 864786791604420654) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062950674377728056) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 8560280119092047478796) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 97866467393556) (lf 155659)) (node (lf 1368103) (lf 1135012670153392192) (lf 1062950674377506872) (lf 1368103)) (node (lf 7047094343) (lf 1135007169977614390) (lf 7047094343) (lf 7047094343)) (node (lf 62129722466349) (lf 134153237332036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033271307) (lf 3318163) (lf 765702101170208804) (lf 5033271307)) (node (lf 33538124849165) (lf 1134986279256424464) (lf 1062970465587003460) (lf 33538124849165)) (node (lf 936862535504150670) (lf 131949449314388) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 837759150552727568) (lf 8707800042780114944038) (lf 114908697059465)) (node (lf 31339772796951) (lf 85767678951452) (lf 31339772796951) (lf 31339772796951)) (node (lf 990912328639266970) (lf 1044912086343999500) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245805) (lf 1044909887320522760) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537319477269) (lf 10939433004) (lf 14093533252) (lf 33537319477269)) (node (lf 35738221912093) (lf 864786790262095916) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 936842187357421610) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 115458116829196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8560090972305744085012) (lf 1597587)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 9003002001051137835064) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1135009369000935482) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 945870277333106768) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3441009) (lf 8560118002699601379364) (lf 15944059559941)) (node (lf 131403384938639) (lf 8855364976076177129488) (lf 8560280150977884684358) (lf 131403384938639)) (node (lf 14027448465) (lf 120959097626716) (lf 14027448465) (lf 14027448465)) (node (lf 16980549861) (lf 6936741458422261956616) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 756694358065217564) (lf 846770192997908522) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 783718697226567720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839352759550854397980) (lf 891794096455729172) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 9445872513900345000124) (lf 9002956938666584981512) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 927837191689322542) (lf 129755928952906) (lf 103914386137229)) (node (lf 16980091037) (lf 1135009369000722476) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 13557555274) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 8117414146134136815628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 1098959680724041748) (lf 10000375941)) (node (lf 101716168335497) (lf 138551552344150) (lf 8707773033276978577468) (lf 101716168335497)) (node (lf 51132458688525) (lf 981890277923536960) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 1098999268176199772) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798154) (lf 3506553) (lf 7748569349845961801764) (lf 85771571798154)) (node (lf 12550824083) (lf 837755296490553372) (lf 9003002010946742485066) (lf 12550824083)) (node (lf 119860928987282) (lf 909801897895477256) (lf 119860928987282) (lf 119860928987282)) (node (lf 13872496543863466164280) (lf 120955406614536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 89620667351068) (lf 8707908131370195288106) (lf 1237015)) (node (lf 1515689) (lf 7084369471799921393704) (lf 1515689) (lf 1515689)) (node (lf 843877) (lf 860288694903832612) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 90169349013516) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 981891933365026870) (lf 134156257230956) (lf 188431)) (node (lf 11806492703664705568800) (lf 119852807913516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820840) (lf 990896933328093234) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 7748542315054057996300) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3408215) (lf 8560235087493820203028) (lf 1122313)) (node (lf 32438613270539) (lf 756683905188560912) (lf 936859778536783940) (lf 32438613270539)) (node (lf 100344827939109294114897932) (lf 131948912230476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419314385) (lf 8117197971152999383048) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706443) (lf 89619861889040) (lf 101166210285606) (lf 13892706443)) (node (lf 16443220153) (lf 819740899725983772) (lf 8707908158857985982556) (lf 16443220153)) (node (lf 12618104422856248573974) (lf 9396019212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 8117396129536604045320) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 927833893154439208) (lf 120958627840056) (lf 1269787)) (node (lf 102816351084699) (lf 1080956277062467624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 12819152934) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 6567806579146423091212) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 1135009371618508858) (lf 8560235103986494619698) (lf 417827)) (node (lf 97926681115943859833552900) (lf 981880382318870574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 891816086688284732) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 9003074034455920082956) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 108861583835156) (lf 1138821)) (node (lf 56628540153895) (lf 10939433036) (lf 8560181064089500958776) (lf 56628540153895)) (node (lf 5436383241) (lf 1135007169977679926) (lf 5436383241) (lf 5436383241)) (node (lf 110016382146554406048989228) (lf 990900776048754758) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403029131) (lf 3260771) (lf 97867541135396) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 819734302656217104) (lf 1099008059235991620) (lf 11068532857727317475340)) (node (lf 1712209) (lf 119854821228630) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 6789140484234552836104) (lf 16846315699) (lf 16846315699))) (node (node (lf 114358941237384) (lf 107212048007184) (lf 97867943788586) (lf 114358941237384)) (node (lf 65424633159703) (lf 1134992876326453276) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 860277698713649172) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 7748524298456525225992) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 119857706909740) (lf 16375513156) (lf 51131384569869)) (node (lf 11658900736126696767532) (lf 95665565057068) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638241445) (lf 1044928579018416170) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 134149814779916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 9002839851673342902292) (lf 1409359877)) (node (lf 57727112241189) (lf 1135020366734786638) (lf 945859281344299068) (lf 57727112241189)) (node (lf 981897982089117834) (lf 105558754033728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1098992666072973375) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888517) (lf 3539313) (lf 936838887815807012) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 981863889644470288) (lf 9003056051943247773766) (lf 1071961176664227982)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7674611221371986198536) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 107212853051420) (lf 936842186350690346) (lf 1220629)) (node (lf 66524816023607) (lf 92364077367336) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 936830092729516052) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 8707908112678497615880) (lf 1056891) (lf 1056891))) (node (node (lf 846763051944411276) (lf 107214061355054) (lf 127557308317776) (lf 846763051944411276)) (node (lf 516155) (lf 1080969471201902636) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 14765514844) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 936825693676273676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 8117459186528457113620) (lf 4764803079)) (node (lf 128105521160357) (lf 1135026963804553306) (lf 9002956967253887303740) (lf 128105521160357)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 6051162634893771505672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973579) (lf 3375485) (lf 8560235096289913225252) (lf 1140973579)) (node (lf 12685090995) (lf 85767544471580) (lf 8707809073069113884752) (lf 12685090995)) (node (lf 51132995625029) (lf 990866691188293640) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615731) (lf 6936777487219280986120) (lf 8389615731) (lf 8389615731))) (node (node (lf 1499287) (lf 1080971123422527516) (lf 108863597101106) (lf 1499287)) (node (lf 33539064487963) (lf 7084387486198430908456) (lf 33539064487963) (lf 33539064487963)) (node (lf 876647) (lf 891817740586237988) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 7453223273088327909388) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 878307492936286266) (lf 8707709977384637136946) (lf 1564827)) (node (lf 140750441922744) (lf 119854821228588) (lf 140750441922744) (lf 140750441922744)) (node (lf 1080992019110461608) (lf 105015709040696) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309863) (lf 9002920912068589207564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3539287) (lf 9003001981259928535060) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 756683907872915472) (lf 1062960569982206020) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 131949449314380) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837136) (lf 6051198663690790535176) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7600842263877932630150) (lf 107215269134371) (lf 115459861659686) (lf 7600842263877932630150)) (node (lf 12684927125) (lf 837755297698627612) (lf 12684927125) (lf 12684927125)) (node (lf 67626206978123) (lf 846753702135431180) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 7453331357280361742344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 1134999476013858856) (lf 12617023548) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 927833890268758056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 990883183862710310) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 7305676342096147333132) (lf 17248952513) (lf 17248952513))) (node (node (lf 1466531) (lf 105558217089088) (lf 8707908135768241799218) (lf 1466531)) (node (lf 5302181895) (lf 7084387493895012302902) (lf 5302181895) (lf 5302181895)) (node (lf 16040943787) (lf 1044940129527726140) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 8117306064141126238228) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 120956211920916) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 119857706909772) (lf 8117504242315940200504) (lf 88859811120682653817520134)) (node (lf 1477237857751449608) (lf 864793388137316410) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 139104396091627) (lf 936859779543466058) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3178861) (lf 108862657576996) (lf 13624270987)) (node (lf 25841409253391) (lf 864770301345923088) (lf 7748569368537659473990) (lf 25841409253391)) (node (lf 7583965263) (lf 1135039055815180400) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 8117306057544056471560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 89619862044688) (lf 108863060230186) (lf 3422724115)) (node (lf 101717107859607) (lf 85769960718364) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 765693306889125908) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 9002902895471056437256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 13087211564) (lf 120959567364166) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 100060658843692) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008067021611172) (lf 12819300408) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440913) (lf 7453313345080875483148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 9002857866071852417044) (lf 2483134469)) (node (lf 31338833158153) (lf 131954482479188) (lf 1098981670956597308) (lf 31338833158153)) (node (lf 44535388921925) (lf 105561169952832) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 1044950569250971730) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136398098442) (lf 3309941) (lf 1062939679261229092) (lf 81000834017453136398098442)) (node (lf 63225878470707) (lf 6715371533333206204444) (lf 8560226109981379395658) (lf 63225878470707)) (node (lf 63228026200147) (lf 747672311309844488) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781943) (lf 97865662087176) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678052057092) (lf 837759151358033948) (lf 1062942977796112426) (lf 1243039678052057092)) (node (lf 12953526455) (lf 981877083783659560) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 990873288258060308) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 81373255860236) (lf 1007735) (lf 1007735))) (node (node (lf 990895282651824268) (lf 95668451344430) (lf 127557442535506) (lf 990895282651824268)) (node (lf 1564859) (lf 5637767212) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 15839256684) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1062926485121695756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 8117477200926966628372) (lf 11208302727)) (node (lf 1044936279962468516) (lf 1135039058432458864) (lf 9003056046445689634876) (lf 1044936279962468516)) (node (lf 59929625468997) (lf 1080977167783411788) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323209296) (lf 6567671468958578475016) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154239499) (lf 3506557) (lf 9003056033251550101540) (lf 3154239499)) (node (lf 12685041829) (lf 85769960390684) (lf 9003056057440805912656) (lf 12685041829)) (node (lf 46734814781461) (lf 860268902083624972) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 8117369107938839773192) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376969) (lf 1135014318951071772) (lf 129754318340146) (lf 12416376969)) (node (lf 94902964506261946789871642) (lf 9297996775047603634216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 945860936114782244) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 6272640659568023879692) (lf 1958079) (lf 1958079))) (node (node (lf 104463940632718) (lf 927848738104918074) (lf 1044932977064706098) (lf 104463940632718)) (node (lf 614467) (lf 819750795330633774) (lf 614467) (lf 614467)) (node (lf 131957033566376) (lf 945860937456959544) (lf 131957033566376) (lf 131957033566376)) (node (lf 3162411) (lf 8707800028486463782924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520455) (lf 3473755) (lf 91270471270436) (lf 11342520455)) (node (lf 1053944578863022218) (lf 819734300642869264) (lf 1044949469739221060) (lf 1053944578863022218)) (node (lf 131405666967755) (lf 981897974504931406) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 666607516205088776) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 134151559610406) (lf 10035172900632860393480)) (node (lf 846777896962130068) (lf 9297996768450533867548) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003542139091) (lf 909832137485139980) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 8560136001704948105224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 102265520603180) (lf 115461338054716) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 92367030485032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 11409285162) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 9002776796880513089548) (lf 3219847) (lf 3219847))) (node (node (lf 10773096719422698307588) (lf 105564055699520) (lf 7748479288848530505784) (lf 10773096719422698307588)) (node (lf 127007486173319) (lf 864791189114060854) (lf 127007486173319) (lf 127007486173319)) (node (lf 9224444023324234301610) (lf 115461539381316) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 747678906567671828) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 765693305077186580) (lf 155653)) (node (lf 11342749829) (lf 1080969474624847936) (lf 945857082321043512) (lf 11342749829)) (node (lf 5436399685) (lf 100061330112566) (lf 5436399685) (lf 5436399685)) (node (lf 62129722662957) (lf 127550328922180) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 756683911430455428) (lf 3277149) (lf 93469494558756) (lf 756683911430455428)) (node (lf 33538124898317) (lf 79170608922640) (lf 1062964968028782660) (lf 33538124898317)) (node (lf 131405532717255) (lf 131948912230484) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 8117233999950018412552) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512712200) (lf 783715955024183312) (lf 945847186716393510) (lf 10035389081661512712200)) (node (lf 1098981675520786580) (lf 9298023790048298139676) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 120410684874907) (lf 990896930777956364) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 936823494653018120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 13086851116) (lf 13288128580) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1080956277599633448) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 93464864260138) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7453286327881157722132) (lf 1335435)) (node (lf 8486322024707362447522) (lf 138551552344140) (lf 9002956965054864048184) (lf 8486322024707362447522)) (node (lf 99739700883462732043010058) (lf 102260353368122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554573168874) (lf 1062960569982378058) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1155085) (lf 3285391) (lf 127554355527716) (lf 1155085)) (node (lf 96218744414351) (lf 79172890886160) (lf 8560235114981610897478) (lf 96218744414351)) (node (lf 62127843418129) (lf 105015977697340) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798484) (lf 6789149491433807593480) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 107212048367632) (lf 134151828045866) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9298140883638609985564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 846758100181942292) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 9002947931467330224136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 115462277578826) (lf 103914386186381)) (node (lf 12953559197) (lf 102259682132012) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 778308) (lf 7986798631) (lf 7986798631)) (node (lf 3227925) (lf 846753700323491852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 990873288056537108) (lf 9463472261)) (node (lf 101716168335525) (lf 131954482479190) (lf 9002902924058358759484) (lf 101716168335525)) (node (lf 59928551710789) (lf 1080969471202066496) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 1062970471157170268) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3424633) (lf 9002902910864219226148) (lf 702640716170477700)) (node (lf 12550856883) (lf 756690507358601244) (lf 9002956974950468698186) (lf 12550856883)) (node (lf 102158438020455122562727954) (lf 860290892048072712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515496) (lf 111059801817096) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 8707800044979138199594) (lf 10537312389)) (node (lf 12416639145) (lf 783718699776720936) (lf 12416639145) (lf 12416639145)) (node (lf 2105565) (lf 1098983322371915796) (lf 2105565) (lf 2105565)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 100066497495094) (lf 134155183489116) (lf 221207)) (node (lf 11806492703664705601592) (lf 138546787221548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 97862910771250) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 8560181039900245147660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 8707800032884510294036) (lf 13355901063)) (node (lf 1400875) (lf 702640709660016656) (lf 1044943972181000260) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 8053751884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347177) (lf 7453115184498247565320) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 3441023) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 16443138197) (lf 6863008536317934354460) (lf 8707908153360427843666) (lf 16443138197)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 828737102790721544) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515669) (lf 864783498371137576) (lf 111063023042616) (lf 1515669)) (node (lf 103916399648923) (lf 927833887450169384) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 1062954526426628132) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 8560036924712169029644) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 1080966176089964602) (lf 8560226096787239862322) (lf 303139)) (node (lf 5704884293) (lf 9298023799943902789678) (lf 5704884293) (lf 5704884293)) (node (lf 7315742763) (lf 1098983324787834936) (lf 7315742763) (lf 7315742763)) (node (lf 3375405) (lf 8707854071681992327180) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 101165002326036) (lf 548875)) (node (lf 30239724216359) (lf 1135014321366990912) (lf 1098979471933341752) (lf 30239724216359)) (node (lf 5436399625) (lf 927841584568451126) (lf 5436399625) (lf 5436399625)) (node (lf 68726792233005) (lf 909835982755938374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885902347) (lf 3514795) (lf 7674611236765148987428) (lf 2885902347)) (node (lf 59927477723173) (lf 783705505100316688) (lf 1098999263142838340) (lf 59927477723173)) (node (lf 1071971074416656526) (lf 1135039055815114836) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 864780748316999696) (lf 9002947947960004640806) (lf 114908697043081)) (node (lf 31339772698647) (lf 981870486714155036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241050) (lf 1062954524816015372) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067245789) (lf 1062924286098440200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 13086916652) (lf 14764703812) (lf 33537050976269)) (node (lf 68723839311917) (lf 95662612267052) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 945860936517435434) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 120955675049996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 828743699860488212) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1080977171206242382) (lf 891816085010546748) (lf 1384489)) (node (lf 129207314800843) (lf 981886979388653626) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 990906273606893648) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957921293) (lf 3457393) (lf 8707691955289546227748) (lf 24740957921293)) (node (lf 855780147877691534) (lf 79170609250320) (lf 8707854103567829532742) (lf 855780147877691534)) (node (lf 132505178595473) (lf 127556167467103) (lf 132505178595473) (lf 132505178595473)) (node (lf 138554908754148) (lf 765686708007419912) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161240211) (lf 85764860043292) (lf 7453331375972059414570) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 819747494782402600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 909832138022010900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 8560280116893024223240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 927848737299611694) (lf 134153975529546) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 105558217064492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 13960208464) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 8707709956493916209164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 7453376399873705295892) (lf 11074117765)) (node (lf 128105521160359) (lf 1080983768276009050) (lf 8560226102284798001212) (lf 128105521160359)) (node (lf 59928551710733) (lf 1080969471202082880) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 1062977062656868447) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 3539321) (lf 8117504231320823922724) (lf 85771370446980)) (node (lf 16308986035) (lf 864776894657429532) (lf 8707908148962381332554) (lf 16308986035)) (node (lf 133055068520594) (lf 936823495659749384) (lf 133055068520594) (lf 133055068520594)) (node (lf 13872528070710259417144) (lf 127552476479496) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 107212853395484) (lf 101167015591986) (lf 5838921751)) (node (lf 12953526441) (lf 819747496258879528) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 860290893927120932) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 6789140486433576091660) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 846774591044419634) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 131948912214060) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404841) (lf 1044932977064927282) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 8117477196528920117260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1140924423) (lf 3424599) (lf 9002956945263654748180) (lf 1140924423)) (node (lf 58827831877675) (lf 6715371526736136437776) (lf 945866977925742660) (lf 58827831877675)) (node (lf 1695823) (lf 8053768268) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014928) (lf 8559919828922833928200) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222791) (lf 89620667195420) (lf 103365233573926) (lf 11745222791)) (node (lf 12416491669) (lf 819740899860201500) (lf 9003056064037875679324) (lf 12416491669)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8560117987306438590472) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 92369916166184) (lf 127555697705016) (lf 3959660571)) (node (lf 138001260109995) (lf 92367030419496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 91265841004582) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 6789167508031340363788) (lf 2105597) (lf 2105597))) (node (node (lf 1351843) (lf 1135014320964337722) (lf 8560280139982768406578) (lf 1351843)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 909830485197799484) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 90169885884436) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 111060607123476) (lf 1204357)) (node (lf 30239724199943) (lf 13086916684) (lf 7674755362948341383224) (lf 30239724199943)) (node (lf 7046995977) (lf 981884780365398070) (lf 7046995977) (lf 7046995977)) (node (lf 110016824881924623630434348) (lf 1044943972181205062) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476770955) (lf 3309923) (lf 101166076067876) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 819734305072136208) (lf 7674755370644922777670) (lf 11068532865973856059404)) (node (lf 5436465229) (lf 1135026961187029078) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 738665110243147784) (lf 16309182643) (lf 16309182643))) (node (node (lf 114358941221000) (lf 927831143100301328) (lf 101166478721066) (lf 114358941221000)) (node (lf 93696104730989123407855638) (lf 927827290917290012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 738671709124853780) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719085) (lf 8117459179931387346952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 119859854393388) (lf 111063962566726) (lf 85835946946058649289785356)) (node (lf 11658900734477227884572) (lf 1135002771930857516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443613413) (lf 1062954526829281322) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 801717704049704972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 846758098370002964) (lf 2483101701)) (node (lf 31338833174537) (lf 1135020368882270286) (lf 990895278289092668) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 105558888251456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 990907379560972370) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143932933) (lf 3178869) (lf 945846087204765732) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 79172890968080) (lf 9003074066341757288518) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 666607518017028104) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 8560054936911655288840) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 783715955829489692) (lf 945849385739649066) (lf 46731190509587)) (node (lf 66524279136297) (lf 927833887449907240) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 945860935041040404) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 9003056017858387312648) (lf 1056887) (lf 1056887))) (node (node (lf 990878240020267148) (lf 981891932828155950) (lf 129756331606096) (lf 990878240020267148)) (node (lf 516151) (lf 105561169854508) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 14764728412) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 945832893065232396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 8707754996888236507156) (lf 4765048839)) (node (lf 128104447385737) (lf 1135026965952036954) (lf 8560280145480326545468) (lf 128104447385737)) (node (lf 59929625501773) (lf 1135012667536113728) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279995991999184976) (lf 6124949611188743929864) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973575) (lf 3391869) (lf 9002956954059747770404) (lf 1140973575)) (node (lf 12416606373) (lf 85767678689308) (lf 9002956978249003581520) (lf 12416606373)) (node (lf 64327672045651) (lf 1044909887320743944) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 801715505026449416) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 89620667629596) (lf 114361155321906) (lf 12282159251)) (node (lf 67624059232307) (lf 837761895305265192) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 891802892548751396) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 7674584201973245181964) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 102265520750650) (lf 936846584397201458) (lf 1237135)) (node (lf 1597507) (lf 131949449314348) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461608) (lf 101161445654584) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326247) (lf 7748569336651822268428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 8707908119275567382548) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 8855193839290336739344) (lf 1098989367538040900) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 1135039055815114828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 81372987424776) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1187857) (lf 105564055560256) (lf 120957419880486) (lf 1187857)) (node (lf 16443220133) (lf 837755298235498524) (lf 16443220133) (lf 16443220133)) (node (lf 104576584825608357357961242) (lf 105012756250636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 7674692286165279014920) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 95668450738220) (lf 108864268189756) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 92364748783656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 1044926379995160614) (lf 1990819) (lf 1990819)) (node (lf 2105537) (lf 7674611223571009454092) (lf 2105537) (lf 2105537))) (node (node (lf 1351717) (lf 107215269232704) (lf 846777889579302968) (lf 1351717)) (node (lf 6912925767) (lf 837769591886659638) (lf 6912925767) (lf 6912925767)) (node (lf 16846250187) (lf 108858027065412) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 9002749779680795328532) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 127553281785876) (lf 1204359)) (node (lf 100617059377319) (lf 119859854393420) (lf 8560226100085774745656) (lf 100617059377319)) (node (lf 1477237857751433224) (lf 864793388674187322) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 139104396091621) (lf 945866978798223434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3244397) (lf 111061680865316) (lf 11476885643)) (node (lf 61026049810471) (lf 927820693310636048) (lf 8560226107782356140102) (lf 61026049810471)) (node (lf 5436465169) (lf 105012488036360) (lf 5436465169) (lf 5436465169)) (node (lf 66528306045013) (lf 8560027915313891016712) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 981874338628845584) (lf 114360618450986) (lf 5570207763)) (node (lf 135802102669479) (lf 1134992876326518812) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 12819005460) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224653501) (lf 8707773004689676255240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663780156267462668) (lf 138549404860460) (lf 127556637229126) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 927841584031383596) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 12819333180) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7674674273965792755724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 891794094777991188) (lf 4630618117)) (node (lf 57728185999397) (lf 13087211604) (lf 7748524327043827548220) (lf 57728185999397)) (node (lf 51132727140427) (lf 1135012667535753280) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 1062964973599031378) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136196747268) (lf 3342709) (lf 1098968476817063972) (lf 81000834017453136196747268)) (node (lf 11289668611578869858322) (lf 7084306414808068325404) (lf 8707800062571324244042) (lf 11289668611578869858322)) (node (lf 50033483997203) (lf 12818907144) (lf 50033483997203) (lf 50033483997203)) (node (lf 135805928259766) (lf 101164197019656) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 8560181056392919564330) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 1080956277062205480) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 1044940126843371540) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 6567707499954620760076) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 1135002774548742190) (lf 129756465823826) (lf 270363)) (node (lf 1564855) (lf 5771984940) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 15838576735) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 1098955282677530636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 8560199058696801173524) (lf 13355786375)) (node (lf 1044928033423917192) (lf 1135039060579942512) (lf 909835981346619460) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 1135020364117164108) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132188991568) (lf 6789032397843495747592) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154239495) (lf 3539325) (lf 9003074047650059616292) (lf 3154239495)) (node (lf 12685041813) (lf 1134992876326191132) (lf 9003074071839315427408) (lf 12685041813)) (node (lf 64327135158293) (lf 666609717040283660) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 8560090965708674318344) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237129) (lf 92369915838504) (lf 134152364916786) (lf 1237129)) (node (lf 94905178124558541550665754) (lf 864783492532666408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 990896932388569124) (lf 1925349) (lf 1925349)) (node (lf 1153058960071049406) (lf 91268860657676) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 2214830097) (lf 107214866645050) (lf 1062947375842623538) (lf 2214830097)) (node (lf 680003) (lf 837765193840148526) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 990896933730746424) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 9002947933666353479692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907717) (lf 3490139) (lf 6789149506826970382372) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 864770297587662864) (lf 1062963868517138500) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 1080977167783477326) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 7305577260705321746440) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 8560118003799113007142) (lf 82209907356971112272592904)) (node (lf 1098981675520901284) (lf 864776895462899740) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 121510733439131) (lf 909804096918732812) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 8707709954294892953608) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 105564055535660) (lf 120958896275516) (lf 14698111123)) (node (lf 1548349) (lf 1134999473396285480) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 801734198536060970) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 97865930522636) (lf 3260675) (lf 3260675))) (node (node (lf 10773348923201055662114) (lf 107215269298240) (lf 8117414170323392626744) (lf 10773348923201055662114)) (node (lf 126457663250626) (lf 864791189650931766) (lf 126457663250626) (lf 126457663250626)) (node (lf 1941613) (lf 115455096930372) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 7748380189865518874644) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 7453250299084138692628) (lf 286725)) (node (lf 15369314469) (lf 1080971125838446656) (lf 990893079265837112) (lf 15369314469)) (node (lf 7047012421) (lf 1080963973643862070) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930637) (lf 129755190755396) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3293533) (lf 6789167521225479897124) (lf 1138699)) (node (lf 59927477723179) (lf 1080943082922672144) (lf 1098993765584617540) (lf 59927477723179)) (node (lf 113813078204559) (lf 1080983764853276756) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 8559955857719852957704) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 878297594512916496) (lf 1062940778772856870) (lf 79724190736521)) (node (lf 1499191) (lf 927827290380402716) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 990868890211549196) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852565098911132447113276) (lf 945830694041976840) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 113260637044780) (lf 13556596804) (lf 1286173)) (node (lf 68723570860077) (lf 9298239969427482083368) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 909832139498405930) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 111060070252556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7748434233061047418900) (lf 1597579)) (node (lf 8486285992611741450374) (lf 113262784577614) (lf 8560280143281303289912) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 1080966172667183162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 1098989372571549770) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 15944059559947) (lf 3375473) (lf 129753378816036) (lf 15944059559947)) (node (lf 131403384971431) (lf 1134986279256686608) (lf 8707809067571555745862) (lf 131403384971431)) (node (lf 7583965201) (lf 12818571332) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 8560036922513145774088) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 6789203553321033809962) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1080949680529866780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 105013293121556) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345131228) (lf 8117513223126915891208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 95668450983982) (lf 120959835799626) (lf 121506572230797)) (node (lf 16980123837) (lf 102260219002924) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 13289119814) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 7305757406889440149516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 1044916484390289428) (lf 10000343173)) (node (lf 92919941079177) (lf 13087211606) (lf 7748542341442337062972) (lf 92919941079177)) (node (lf 42336231399437) (lf 105561170018368) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1062970465587028060) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3449251) (lf 8117477209723059650596) (lf 702640716170477700)) (node (lf 12282388627) (lf 783712100156801052) (lf 8560280153176907939914) (lf 12282388627)) (node (lf 102158438020456222074355730) (lf 74773166587912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950943288) (lf 114358336749576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286293) (lf 927848736091652124) (lf 8707854088174666743850) (lf 1286293)) (node (lf 12953526441) (lf 783718702192640040) (lf 12953526441) (lf 12953526441)) (node (lf 2105553) (lf 860280998322323492) (lf 2105553) (lf 2105553)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 107214598225974) (lf 129757942218856) (lf 221199)) (node (lf 96718788228421268288241696) (lf 113255335444524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161833) (lf 909832140035276850) (lf 7584161833) (lf 7584161833)) (node (lf 3260709) (lf 9002902897670079692812) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 9002947938064399990804) (lf 13356032135)) (node (lf 32438747504683) (lf 702640711807500304) (lf 1062958370958917700) (lf 32438747504683)) (node (lf 100344827885064449117683724) (lf 138546787287116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057856721) (lf 7674476113383164837896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 3473791) (lf 8707628905994274553894) (lf 13892722831)) (node (lf 12685090981) (lf 7084369465202851627036) (lf 9003056058540317540434) (lf 12685090981)) (node (lf 12618104422856248672326) (lf 765688908842614796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315707) (lf 7305739390291907379208) (lf 16846315707) (lf 16846315707))) (node (node (lf 1515657) (lf 878307491728326696) (lf 114361557975096) (lf 1515657)) (node (lf 103916399583387) (lf 92364614500392) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 1062939679261450276) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 8707610877302113878028) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 1080971125435793466) (lf 8707800049377184710706) (lf 319523)) (node (lf 55531042086981) (lf 95663149383726) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 105015977476156) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 9003001976861882023948) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 103364025614356) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 113260637044812) (lf 7674737348549831868472) (lf 56628003282983)) (node (lf 7047012361) (lf 1080963973643927606) (lf 7047012361) (lf 7047012361)) (node (lf 110016824881924623630630988) (lf 945864778902454335) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3162467) (lf 8117333094534983532580) (lf 5033517067)) (node (lf 59926403915789) (lf 783705505637187600) (lf 1062977062656868420) (lf 59926403915789)) (node (lf 1071971074416623758) (lf 138546787582036) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880243) (lf 6272631650169745866760) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 878307490117713936) (lf 9002956955159259398182) (lf 79724123619464)) (node (lf 30239992635415) (lf 1080949679992700956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820175514) (lf 1062926485121916940) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067245757) (lf 1098953083654275080) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 10939449388) (lf 15570108484) (lf 51129237020685)) (node (lf 68723839311901) (lf 95663149137964) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 990896932791222314) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 127552744914956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3342661) (lf 7748461254658811691028) (lf 1089541)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 909830483788464188) (lf 31338833174565)) (node (lf 120410416439435) (lf 1135009369000951866) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 1044949469739343952) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 3482023) (lf 891802890871013412) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 1080943082922999824) (lf 9003002008747719229510) (lf 1071961176664260774)) (node (lf 16174948497) (lf 129755190755423) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 89620667007004) (lf 891806189405896746) (lf 14161436819)) (node (lf 1515577) (lf 837761893560320040) (lf 1515577) (lf 1515577)) (node (lf 12839492372788972978204) (lf 909808494965243924) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9335178535360133824700) (lf 8707854069482969071624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730837) (lf 95668451049518) (lf 115462680232016) (lf 121508719730837)) (node (lf 1564735) (lf 927847081589604396) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 13959422032) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 891789696731480076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 128104447402121) (lf 1080983770423492698) (lf 8707800054874742849596) (lf 128104447402121)) (node (lf 51132727140421) (lf 1135012667535835200) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 1099005865245966440) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 3187075) (lf 8707800041680603316260) (lf 85771571798148)) (node (lf 102816619585683) (lf 85767007600668) (lf 9003074068540780544074) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 945860934235734024) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125199416) (lf 129751499767816) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237139) (lf 981891931620196380) (lf 103366038880306) (lf 1237139)) (node (lf 1531963) (lf 819747496795750440) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 105014366863396) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 6936714439023520940044) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1135007172595253302) (lf 7748479285549995622450) (lf 1269911)) (node (lf 1153027620231151800) (lf 8053751852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 1062954527366152242) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 8560199054298754662412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293829) (lf 3473751) (lf 8560280123490093989908) (lf 22541129293829)) (node (lf 90068884532267570048622626) (lf 7084306408210998558736) (lf 990902974870536260) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 138546787303500) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 8707493781512778776584) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 10939293740) (lf 11140628518) (lf 13892706439)) (node (lf 16443187365) (lf 819740902141902876) (lf 9003074078436385194076) (lf 16443187365)) (node (lf 51133398278219) (lf 860288693293219852) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 846751501300236296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 981877088682983464) (lf 129754720993336) (lf 6107144219)) (node (lf 138001260109979) (lf 1134999473396219944) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 909818390569893926) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 6936741460621285212172) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 105558217064483) (lf 8707854092572713254962) (lf 1368227)) (node (lf 5839118407) (lf 95665565368366) (lf 5839118407) (lf 5839118407)) (node (lf 15906726059) (lf 936852082962071612) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 738671707312914452) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 114359142055956) (lf 1335429)) (node (lf 56628540203047) (lf 10939449420) (lf 8117477220718175928376) (lf 56628540203047)) (node (lf 7047094281) (lf 1080963973643943990) (lf 7047094281) (lf 7047094281)) (node (lf 110016824868412175078228012) (lf 1062958370959122502) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624254603) (lf 3342691) (lf 103365099356196) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 864770298393133072) (lf 7748542346939895201862) (lf 11068532865973856010252)) (node (lf 62127843434573) (lf 131949449314390) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 927848735286345744) (lf 103365502009386) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 981870486714220572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 747678908379611156) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 8560181037701221892104) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 131952334995500) (lf 114362497499206) (lf 85837127537679366701088780)) (node (lf 11658900736126696652828) (lf 837769590141796396) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15906676901) (lf 1098983323848310826) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 828739301813977100) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 7305757411287486660628) (lf 4630585349)) (node (lf 57728185999399) (lf 13086933076) (lf 1044938474622844988) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 981890277923455040) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927759) (lf 990907373118521426) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 3228021) (lf 990882084149559332) (lf 42334217805837)) (node (lf 1466419) (lf 1134986279256768528) (lf 7748569370736682729546) (lf 1466419)) (node (lf 63227757764691) (lf 860277697908342792) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 8707628889501600137224) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891726479364) (lf 878297595318222876) (lf 990885382684442666) (lf 1243008891726479364)) (node (lf 66524816023593) (lf 92364614238248) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 9003074032256896827400) (lf 1056879) (lf 1056879))) (node (node (lf 990895282651873428) (lf 1080959579020197934) (lf 134154378182736) (lf 990895282651873428)) (node (lf 516143) (lf 1135012667535654956) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 15570821224) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 990868890010025996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 7674755343157132083220) (lf 9597689991)) (node (lf 128105521160329) (lf 131952335061104) (lf 8707854098070271393852) (lf 128105521160329)) (node (lf 51132727140365) (lf 113255335444556) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992464) (lf 6272523563778688778248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 3416479) (lf 8707854084876131860516) (lf 3154255887)) (node (lf 12416606357) (lf 981870486713892892) (lf 8707854109065387671632) (lf 12416606357)) (node (lf 51132995624981) (lf 1062924286098661384) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 7674647250169005228040) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 107212853674012) (lf 115460666966066) (lf 12282159239)) (node (lf 32439015923739) (lf 8855274917277769089064) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 909832139095752740) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 8560027917512914272268) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 107214866579514) (lf 945853783786160178) (lf 1564823)) (node (lf 565315) (lf 1135039055815114796) (lf 565315) (lf 565315)) (node (lf 128108541542568) (lf 909832140437930040) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424553) (lf 8117504218126684389388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9731907719) (lf 3391835) (lf 9003056024455457079316) (lf 9731907719)) (node (lf 1053944579064422562) (lf 756683910288834576) (lf 945870276460675140) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 138546787582028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011597586640) (lf 6567707497755597504520) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9346855575561) (lf 119857706909763) (lf 127554489745446) (lf 9346855575561)) (node (lf 16443220117) (lf 837755298369716252) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 76972189843468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 7748479262460251439112) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 107214061027372) (lf 111063291478076) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 981877083783987240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1062940778773078054) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 8560054939110678544396) (lf 3162371) (lf 3162371))) (node (node (lf 24741763391493) (lf 927847087293972544) (lf 7305757431078695960632) (lf 24741763391493)) (node (lf 5839052807) (lf 837769594302578742) (lf 5839052807) (lf 5839052807)) (node (lf 16846250155) (lf 111057050353732) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 91269397528596) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 129752305074196) (lf 1335431)) (node (lf 100616656707719) (lf 131954482479180) (lf 8707800052675719594040) (lf 100616656707719)) (node (lf 1663051) (lf 864793391090106426) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 990902975072010314) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 3260781) (lf 114360215797796) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 79170474967056) (lf 8707800060372300988486) (lf 11142112669538808283150)) (node (lf 62127843434513) (lf 105012756471820) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 8707601867903835865096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422773267) (lf 981891930814890000) (lf 120957688315946) (lf 3422773267)) (node (lf 100617327796375) (lf 981870486714236956) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 9932890132) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 9002920909869565952008) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 819750800632234030) (lf 129755660517446) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 100061195714604) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 12617244732) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 8117396131735627300876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3539273) (lf 909808493555908628) (lf 2483200005)) (node (lf 57727112224777) (lf 138551552344148) (lf 8117459208518689669180) (lf 57727112224777)) (node (lf 59928820162635) (lf 927847081992372288) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194319) (lf 1098993770618060882) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 7748524313849688014884) (lf 81000834017453136398098436)) (node (lf 11289920815357227327522) (lf 756690504405811228) (lf 9002947967751213940810) (lf 11289920815357227327522)) (node (lf 102158438020456222141603906) (lf 9127583752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440393785) (lf 103363220307976) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243039678521843716) (lf 878307490923020316) (lf 8707755008982864412714) (lf 1243039678521843716)) (node (lf 1515703) (lf 92367030157352) (lf 1515703) (lf 1515703)) (node (lf 778327) (lf 1044916484390510612) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 666609715228344332) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 837769597188259894) (lf 134154512400466) (lf 270359)) (node (lf 1564847) (lf 119852807847980) (lf 1564847) (lf 1564847)) (node (lf 8121032807) (lf 16376127604) (lf 8121032807) (lf 8121032807)) (node (lf 3522847) (lf 7453376395475658784780) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 8707773011286746021908) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 138549404860536) (lf 936857579513495620) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 5772050508) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 6936606350433440595976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3359103) (lf 93469628776486) (lf 5301985295)) (node (lf 16443220147) (lf 7084333436405832597532) (lf 8560280157574954451026) (lf 16443220147)) (node (lf 64327672045637) (lf 860277698176778252) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 8707664918298619166728) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515671) (lf 107213658357800) (lf 103366441533496) (lf 1515671)) (node (lf 94905178124558541550600218) (lf 864783493069537320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 990882084351082532) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 6789149493632830849036) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 102265520832570) (lf 8117459203021131530290) (lf 4362346525)) (node (lf 1630403) (lf 837765196256067630) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1044940129259290680) (lf 7449976939) (lf 7449976939)) (node (lf 3260715) (lf 8707809035685718540300) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92918464454789) (lf 3539291) (lf 6936723459416915230756) (lf 92918464454789)) (node (lf 33538124898341) (lf 79169937834000) (lf 1098992666072973380) (lf 33538124898341)) (node (lf 131405666967751) (lf 113257751429198) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 7453151213295266594824) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389073414974177288) (lf 756694357259911184) (lf 846767993974652966) (lf 10035389073414974177288)) (node (lf 1098981675520901268) (lf 864776895999770652) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138003542139083) (lf 936825694683004940) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 9002857859474782650376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 107215269134380) (lf 127555966140476) (lf 12550627467)) (node (lf 35738222026797) (lf 1080956277062549544) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 828755796300333098) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 101164465455116) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 107215269314624) (lf 891813885987291192) (lf 88255274378863047984037892)) (node (lf 113263053914246) (lf 864791192066850870) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129722712141) (lf 120959097602116) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326259) (lf 9002758786880050085908) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p36600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fec7ff54438f5222eaa20c05f220a089aa1fc18126810aae3ae82ab03b550f60f986e30dba0b42882c0ed01d200b27fed01b22fa06347c644cd87c613327fdcffb1ffa13948824ffb89ba13647fd543b877e03949a1543983da16bc9d18011045150de0ef8381286b05b40cc543389ba4a02a18c4e509ba4a0aa17c181285b03840ed542b82da14fca1384b510ea21dc47088d70f5a21ac0cc81bf09d150a62c785d68f6b20943da419783320a440cb542782e21b6c25a84f4a84b1b8c1ba5423a70e065aa10c5af0bad507e31e863b0aed506e1de81530649231646388c49ca3506ca0f819103263942a0fce85031a39aaa0ec5af0ba5506e73c8e5f031e3be2929c44508be3f4a887d073251a136c97151098e961d4439344cd8d2a133257ccc1f16062be41bf8ada9fff3ffc88784db221140ee81d925309b648eaa0cd1932042136c8df44cd825e1332a0bc3e10bf215da60fcc1f176a0e045d4437787760ddaa0ac1cf02d11f8e40b87e2a82705a4a08c1cf036d503e09284cea81b5024a05c05b045150262db85b30eb90b060f582c0983f0e141c58c1ea80f0a447a5540587c6049426654038dc60dda7f9d4031fe2134c7f9540389c2136c86853798ed64de2a00c76f079d4ffe1f184cc8f1b222c3c653fd82a60caa9fdc3df0b5a10027e3cfc71fa611bc7ee53f9a4d249d4237927ea7ef07bc2d78224a66b0ee41d383ce8fd74cd43f553f581ae0a8a2d2c5a50cfe0c442ac821b0f0e225a1bcc3bb06f14fce1dd86e306f14fc60bb81b8a7df17e4050827a85670efc15953ed9ed23e041438f90a7d70abc9f4c6490c8a15da9f3c1e9011209ca9f2c77507a54f8e9f193e51f6e11147f253e5a7c64f942218fbaa7cb11249f1cfd11f9a116c7d853e188ae114c220926e8f070f6c2f3878327b54f7e225844725154f7601e93d8a7b707a40478272a7b316141f5482d911620b29ebd34702751ea644587a8a7ab20bc3d5c8170f554f4e7938f3109b23c229e8c45b08ba39ba9e7c5650ace1bba9e6c55d0abe1bba98cc5b926314f2e25593c981ce12329e3c3b90eea0f3a437c53f10a6216447088af0f2e21bc08081bf09d54f163ba83d0a78718cc1db80d705414f063b086d70c0e146c3828659277f235446b88a8a77b039408853bb87524ee63b783d0a76f18cc3048658a76b1d8c1e353b38b061be430b53b18b0e17940f4808926c609c49d7d3330f814eb63fa87a2a757023c13847f5919e1fd29d4d3a90b16161c94953a9a176160c85e53a7a13208c487753a58b06161493f44d1825e134218ac3b506294e8e2c980cea7430c6498c539f8b264e7602680cea737025c219539982f205d4219539791c21faa3d7c8d70f5d4e5699a8852a7271b7c36e8576a72303940894209a13e43c41188ec6819f07b410440cb8196004c067422783de089a9c7c09708694c660f79318a71b46d422291a2a7174e2c93e938324d54e2e9c58447088a3f6a9c5d2bd08be3f229c4c3b907a54e1e0e38100a70b05bc27b5383889a11147d9532981e24ca29c0c097086d4dfe9bf927d08ba3f6a9bfc45b08c23eca7ebcfd725ae117c93c537d8bda188a9bdc6db02e20d72375c3bb0dd64de631d875ca6ef0eec376875ca6cf15649b38616a6eb139408d813c91a31604100478b8f8623443c553738c8219ca9b8c6e30eb94dbe3b58726a6db22743e2536b8062116407c80b8a6d31c9431253679136233c44753658dee138c352536383ca00ec1478202a6c306bc29d535f83ca09fc101535d8bca0a24309535b8342076a9acc36703b54d5e414889d917e22729aac6f90d491dfe3bf88b90d49210642088cf104d4d4e42088cf0f814d462c4804109ca0faa9a7c6650cbe1d729a6c4dd023a04f29a5c58b04054d261ee867b023a13129a3c7c70f4f22943d353458c7e19ca9a1c64105654d06370850ca67b0254062467787c24cf230cc5af049a0c6c03182288c2b18642a686148ce319c43a68676a67f178c2248616a67b17e40508434a6771bac1ba53398fea233c45a53298c961232158c3bf0561423e32584908e630a1c847472f8e5e1d2439847d582a60cfc0b447878f0e1f523edd3290fb54cde3a3865b11be4cd647088a69063233c42047798ef220c2997c15303b5001e0038005265d213e457884ea667233c3ed53318892463244cc5e50bc644c2432c77f10c91dee3bd8898a65f0d4433e82c28ff71dfc3fd48338ef620ca3f0c845117e218a3c1c4270f061f82996c61726572104994c8cf11351f3e46887ce855b0efc1565327806e00d4424c0311ea11e0e3c188488f9b233c3e647dd8ff21e7645f87dc8c5322bc3ce46258c521574312532582ae0554016532382a2053c01643d187720f42990c6e1263f05e4286531d81ae040a98dc6730b1e19d298cc06704514c5e1cd83d0a62b202447088d287930ec41e4531380f201fc0165311815a03ea987cf69051e448a986cf4b214e0a24842530b83de0a9413a5309851e3e4a983d307240e111c90b530788961174900530582ea05e421b5303a606486422f9200a6071134223920aa603137c269922483ff07940ff52ff943a4bf625a8a18a5f71d3c3a4817706ed4be602f806303b54bde97b92f9006200d479c52f9a5ee39cc01d8e50a5ef00cc01c803f1ca54bd614882871ed14bce143828d2109) (ReplayFast.packedGroup 6 0x1d8c1e4441b9076106aa7ac0d7020153ce36c835ea9e31dc42a454ef8bde09daa70c64101ca19d4a708112a9db1d8ca7454eb8ee619d2a74c3c90e0a539e45c881aa9cb078405894b4a9c705140a0802ca9c3093c9a154df84ce0d7aa6ec85b112d536e43684eaa9b31dd4a6154d3815a534aa58c7692961191615682b30c8a09eaa6bc1c7296953563e5882ea9a7035c1338101278653469cb8796a99f0f94210926aa99b020ca5e94cb83aa05a2a64c6db084213daa63c0df08ed53163768510a9870d349c454c187de52fe35b814d09d552f6041810ea977054c194547d8c6251f2a5cc0d7296952de02580c6a96b0f24a418100a96718cca58d48728d21962a57c6070ec2149c0b786d708421c14a4784f6a95b21d43d654ab8e0a23763da88dc9eeb0a3c7ba54a982e21b6c1af54a7846203eaa52c19b285750ac08054a382e213daa50c05b044d4e1e9c3819aa93f16bc113549da9060f22a4dc5390a91526631f80e70cea4c6ca2b848ea92f05e428754958b72100aa49c16f0a3e524636b84f6a91f20f446d548d8b0e0a3c9b1948ba6da185aa31c6d9269618cc13388a7272e2024a3182a0a913060c376850e8cbb0d7c13282b08caf197439b8656a90f077ca42c7690791520e3cf8820a9030394158547f81ca5172a3ec0d908e951ee2c885d6a8f322b432d5477a31a114c7c65475808a51ce04b80cca8e311447c1546f8dc2143aa36c63107de11daa35c733079151a641188b2a8cf02dc3058296a8cb0fbc20d5463838e0d7a02cc059010951860b786d728bf12d427a545d8c820ac2a2dc64b0561516631c82a2a8af16b42eb545582064f7432d545383365106082942b8c521ec2432c8651055509e452877ca81b1b5c27a53bfa77e1c12a03c23921494f961dc93e48fc71f8c3df405980ae01640ed53fd8f021ef29fac58f0ba54fae0e68896a7bf040432c93dd8f4222ca9ecc63f091d4ede31f866c918f1b5c46353b581b2040a9d8c63f0ce94eae26c9010a70b3e3c8e3828922414e0e32082ae85570efc155537f8a3250aa9bcc3bd27f916960f385a4a6eb0efc9f5536583de50329afc1ef28814d2e3b093b6a63b160c9b24fd7a6fe3f5a988c1dd262123a629e942691cf11349ef48e588be4f7236fc6df26f11e0e047878291c70a34a0348e1876e4fd246bc3b1276923561eb93d891a30a3c9d848cf8bce4eaa463c53d27090f4e3b883d2917f00fc9a548af8b164d7a446c1e511a1222e21f938290fb01049ba42bd83d60af20fdc1e503f50f2e1d883ca85430edc150426f83d209ba139c1e904e509c60f4827088570f6c215482583c24c7218bc3b5062d086e0f3821a8433079c10c42a3876e0a8a14fc3b7053d109e1ed84268403079410041fd83ca07f2101c1e504050b0e0f582c2857f07ac15f43c787620f1a1e2c3b107890f0e1d883c287d70f5c1f544c387ba130a1fcc3d907f112fe1ee84be898f0f7426344c187ba130227bc53d09ed11d62a084748f7320943dc4823904a208a402c82510091fce41287f28fb320943ec47a1904a1e820e6c88d03991ece44687b290a32234428485b911a216a41ec88d10f91e7e446879e902f223441e400f902e003a3e5c8170f951e5640b87948fff205c3ff478191161e02443c88b110d1e4e4458792915b22bc4564859915e21623f7c8af0fdd1fa645787e890db231c436483b918e20ea45cc8d711a921de46b8876909b235c426480b91ae202a3f3c8d70fcd224e47088928f0b23843c2487591c221d2434c8e110d1214e470885290132384404480191c22002452c8a5117122164528884902b229440a4883917e220a422c8bf1089204e45f88128f2322fc3c8488f919e223a3bbc8cf0eed217e467885e8e8f239c3a348df91c61d1a44bc8e90e8d225647287469127237c3a3455991261562448c8910ab1223e44785588f7f225c2ac47bd912a15620e6c7bd03991eee3dd81cc8f731efc0e647b78f7207323c2c7b70399003e3c2800e8f031e04007477d8efa003a3bbc777001d0d861d9836086b70ecc1ad435d87660d721afc3b306bd13d629e84f489cf14fc27344e98a7e13a2275c53f09d511de2a08476884b0f6c212442987b610a2211c3db084513161ee84c4a8730924a1c542587765092a00c3b92801502e0f7940aa82f07c4a0b54038776500aa07c3e3281d4e862dc93a0a7b7179c9ed539987c24e629cdc3e12735134634a84d0a7030f849c0535187ae4d429b1c58726c54dee1d9937aa71f0f849c75343877e4d0a99dc3bb26754c8629b9320855f0efc15742b5877e0ad213ac1f104e909e60f8827884ef07c413b443987c210e2219c3e1086510c61f08430864f0ef4193432b877a0caa196c3bd065913261f184c886f70eec1bd437587760dd21b9c3bb06e508a60f78228844b07bc112422b83de08aa13dc1f104f54c2e04c930a89970f8c265422383de088a201c3df08050c961de832486530ef4194531787764c5a168c1f305a109f60f8827c88030f7c20043fd87be0ff21ffc3df07fd10d61f08434886f0f8421b44cf87c6133a1e7c3b9079d4c161f09304a8a3165c9ce53ef83e24fba30cc1ef0c31513e3208674a89b046c16093ad0279512e089944980be089a3ebc8c70fad21c644688709007231c401544780be076aa22c6410cdd3ffe41688ba9ff7)) (q (ReplayFast.packedGroup 6 0x1364352963b07062d526edcd6b041607d46ed563b87722d7a6edc2590bad32ceb048d6b0466368c0218cb305ca591c33c82d7111a1f1c4528163082a333c66c963b09b21a8a698c6c30d4532ce6d18d6b0b7607d4b04820b07760ef46ed8d3519b6599c26c8d450d160b4400a801d05b210546988cb2accf599c20a8cb2accf35ac2dd81f504160eec1de80452cce351434582d1003a0b64698c4112cd634c2b33d6091a6a19ec0218d6b046622343e388a50d461b0c0b38d229bb7368c0218d6b046658241dd83bd111a1f243e387a9114a599c27284151b4e333c0b3813b1bb6045c36182d10cf21a8ab33c0431ad608cc44687c90f525824b3496671a0159a60218d6b046622340fa96092cd2597471f8015003a0b64b368415199d59b62dd8d6b04161044714966b821a096c04256698f921ea4b33c11d09b604eab1bc3bb077e17bcb1b5665851e07fab19c4ef085158c69b6861299f73394b188cfaac431a249ff4da7823a04ea6b5cd6b2c66368c1de83bf27ee093cb108da7081232f2b31c1ab019959862b6827cacbf0474b2ec3bb077a5824168868b1c7d596e17d83012cb31644391960aacaf17b4b2ac58f0cce188ab29c6670ba11f8e2f387e327b5594600880ceac9f159430f5633ac6635aab26c5950d5a15b430f564b8ab659262b28622ac8f0eec1de964582460b42608c3311821590e2ca96418e3e1ab2b1fc5650c4d58f627c84c8ac7733643618cc28ef71a24a0245cb8ef6172ab1cc1b1018d58ceb198db6ac6f025413e56358022032205cc089017158ce6d19621080e369ab18c3bb077e58be2fc80a104f958b601a888cac57579498e56298bce109ab13c5650869589643884eaac47162c100478b8f1607fab10c3bd077e587e2dc8067045558762f69380a67f161c101936d267d586e00d80c6ac331f043e487c510621e4c44e84270172127c309552faa5e0662b0bc08b0f921e4c05e561588f219dab09c4f92701584602e8402a6d7022c9b5560f8e460eb2b01c1872c052e8e1c48ba2ac1b1f1c452869eac171a24356560987760ef4b03c12f0d2a0b42b02c5ed0c3d580e37883acac03227430855ff87760efcaf855fd895e044aafdc3bb077e53baafcc67d023657e416087fd0f5204eaafcc3352bef04eca2186a2abeb022405e55f386a217949f347918f221f12af8c09504e957be08e858b2bdb00fcaf5c13b2bd34d1c10055e78b5a100a261c6830242130aaf2c8a50f8d578e33e86a2abc30ef41df805b0445577e3198658a7b312b49ec55dd87661b6444955db8ed252d60f094b4abb353540ff55d783e207bc15755d58ee6530a347c6930d1d1c1636c8704aba700fc0fd55d1815e07740cd55cf8ee212bc2a455cd8d621b12ae5c633094e196aae4c7772b8f1e8c09d550781be541aae2c74b0eae19baae1c78b040157060c186ed0a1956fe07080e3005956f60ba81732b7701f403b802ca907520c1e555b982da56de36c835cab6b1adc0a68316a957149ca5555b3ab160332ad8c3a5278956be1cc93c4ab5b4674204918eab5708ec85254ab871252aaad4d0a7047a471aad3cebd22da08fc84a55a5a64a00b41638328ab4722b43d855a1812a0332acfc7752b2556767c7828f2149566e7bf828f21294c2685493092395566635886c8ab2f4f8c473926f08be4b22094c12d0252076aacac60b0c0e2f62ac9c349271156461d393b8ab1f004400d80ccab1b1d8c36b851b29d1562e1dd817703b5562629a8548ab0f05dc1bc5585843a0ad2a9ec2790c8654f2ac1c64b01e2123aac0c2811a9155fe84b8f810502445aaacc14d2ab155f61bf94a984ce52a2abdc5d104bd55e6405881aaaef0254abac5ef04f14fce249949a8fd30e8c9f947e584ce0dfc14a87e50fd24e5c40f82a10e6e0f22a96c0ad1e95176e0ee8761015e54b22ecc5d90ab6176a9c3c1dd0f3e1ecc9c347bb8f760402ab9c04501895106a208194aae3014410d556f89625576325955caadb0ab40ea832caad717dc13d556989621522ab3c1c506bd559636b8704aa3f214c434951f08ed558e132945aaac34414159555f87c60f84285555d81e20acaaa4c267278655241af555b82ee06daaacc6b70629555e99493ef28b555563b081dd0c1202b49ef54dba9b6215aaa9c17d03b555463ba8548aa9f1d243a6850f03a21232aa6c8dd0335552e3d9880eaa93202c3f654ab82da1b64a55819aaa8f01442d093fca67b012c99e554582de13d2aa1c21d055e0ab43ab81d50655516e078945aaa831d54396550587765412a9fc1d1022554f62fc848caa7705e429a81b8aa73060c1bb5537a71a4622a9ad06525ba139493e5533879254c60cd952f8f662082a96c60729f5526e3b6949aaa57164c2eb55298a863b2aa79c16d29e5549e0b98175005954960bd81daa9e70e24a79552386fe5392a90c7a1107d547e3a084ea8f7718a43dd551d90ee2152a8dc5c700e651529f9c17727e554663a587510e59545e3ca88a2aa2b1d8c1c694e4aa271db4371872caa233e347c184431f0d543e4298474aa1b164c1249420aa17099c88b55098842541e31c8474aa0b1b9c1bb868f8d1e1d72a81c77307a11f0e31c82a08ef71dec3e15501807a02f2a7fd4ff08ba112c8c354ffa31a111c8d354fd8dc214cc39654fb81ae18cc9ef54f982da0e040cd54f7871e) (q (ReplayFast.packedGroup 6 0x8043e0867f1c7e0c040b38cd900a21ddc0478e2709f2584c340c56d099119fe26d82eb1b6e596c6d846519ad608bc6df82eb1b3509b668e84e109ca09b40d88db284db35ac119858d008608043e2889d06fa0eec1de83b9075a1bc46df82eb0e461c846ee8e4506120a0c2f28611172e2e64564865106ae09ae0ef9532842b57fc1dd83b91a3213842728d8f1b2e084e0d8960e8423360c6cc8d1d042208546df42118236163402183d71ad6079c1dd83bf0cfa0ebc45f82010d020844109820d17ba09ac13693fc875f046c9eb4215842a0ebc6908d6b0d020c241758d22875f16340218d6b07760ee41d7867f02361a0418482eb1bc21c841d68187036204f46ee87a7088620ac1f5468187760ef41df8bf517b6099c5cf467f8b1a010c6b583bb0772373c39083ad05d606c46e18dcb045e110c6ae8200875f163402182831ac90e4e1f5882f0f96080a10ac2150b1a010c6e38d2d02360e4c711828327ae080a1c9c58d008635ac1dd83b90e420eb41758187075e375a10ac215072636ea1d7c13d045e57a21c9c7211a2508562c680430506085469082170f821f2442f882d07d6116c69c81b10e4614ec27684f91a6a062e090818a842f16340218202842b0a0c2c6804304061f043e4885f105a0fac228845b1b6606c4391853b09da13e410a811d0316356a10ac5431c51062e34184c4811b36746a4855103a6062c67a8ced19b606cc021858d023609bc10187c10f921f1c3e287cb0fea1ea440a889d05f60c0c10b82c30cf2023468685952c861ab468286f103220e52046c7f502360b0c33c8557057a4ccc1eb8c9f1ad6079c1dd83bf011a339467d84450536184c37886ad0aba164413e8d09010e170c3bb821517bd085e08d83d7077a0efc1dc835119ca33ec1c9813d09b613846808d050d12590c686829b07062b7c10b8ae687270d4467d8ce502360f5c1de83bf077206441c483811a0a0a6c686871f18022f9410bc2bb042d0a6e22285e30c2d085e6b581e707760efc10b82150f7e1ddc2ee808704f909be13f828d19ca57ec686418b9a9215445ad8da2811b205408d8d6b06a2179404682bd04de08345a9408d823635ac1d783510bca09bc13982c307260e5415e8611053a0a6c046867f0d021da40c5830f27d52d6e17d83031b321a5c6ab8b5b1a39353600582c29a271654655c5ed0c4d2d6e021858d1b921f1444e87c7102a1f243d487c10fea4ccc6b583bb0236136c2708d8704fe0d4415e93db0586155c33c826f04e6083414d808d1956344c5ad8b5387760ee409b838f06962d4a5adc34b16b5344e3788d129957353465586ac9a9b15742ca8e451c46584c71e4cab865e1bc41ca818b1a9a32ac38f8cae9b0f138426d80430b1a37243e2889d1bce57fc27084db0b1a36346c786891b121ab4378871f1b2a344c2ee85e32c26361a6c4c5911b2210442a18d889bcf0a34aff8d951b1a363c2ca86892c813726101827f1b05355e68e8d571b0757fc6bc4d5782360cbc2c680431ad60eec1de83b904fe0d441018bf5183a1f2418887a9027a062c6ab8c289acb080c2228d5d8f9220b41f54d5b8a8637226abc7670d920f2c6a9c8231199353e16187ff0f7d20463fa88109a9b35ac1d7830f041a0734410834b07760ee45a98b590ece0f2a5d5c38f1755351e22d88d49a4f15742b686ac9a270f9430b4cb38b5a58423c6c555058115463c685511a91307e0c380cc8d4715b42af86f10c4d154660f82db0d460b842a896091b4634746d88d9d0082376c45d87a9105a4d349a8819108a236cc2a18dac983f0b8c6df46a385c636fc6d18dbb0aa233a4b0482e105b60b546cd8d9d28a20eec1dc8d1d1b620104272867b023a22f412a8db70d86307c3519443027922f60eb81688aa315442c48da28aa31e34b0483bb077a22f46df868b05a20b8c17281171ab6344c26d80410afe16142bc854f0aa235ac0f383bb077a1a2c168801d05be0b8c6a68d6119be3594b1b8d4719661e8c42f84c509da58746ab808f0eee0154af38d52996704f40c896411ab922f66a782e31c151e36b048d6b0f1a15e42c6858b0b0e33d46fd8e0b1c0e0b6416f82e50d1658dc6e98de71a4e360c117803f2cbe09fcae987c90f5204ec26b96411bfd1e366d188bd0f1a33a468e8cb309b61394b2e8df3804600540644cb3808632cc6f982010f921ea40658187027d58ee00d80c8abd7005401180c69be737cc6b5535587d64d5c3094cb385b232cc6df4ccf830e032a659c0432c120b4c6d8811d02761e9caff87c71af222bc6ce478d917a34746b5963b045e03d46d180431966582410087c90f521e349aa8ce9199e57acb33c4db1b6157aeb2f8d6b008608bcaf5565f822e597a71cc0230199333eb0484e51c72369c6674e3989ca5824b338da71c71599e08684e507761d6c3a783bd010604ec2ec811726360b442b385d6aca715b42af87250c4d58ee6d188bd2c75591e2c79652ac773474674963b1b7e0b646cd563b80865824b2382032c7636c2b23d5ff1af2366c13f82d31b3958ee26e811d27ad4d5602880749bb7137433d9354917b32cc6d182d71ad6010c6ed88bd0f9608046f9c22f1b35376e0b182d71be6376a727cdbf09b236c26f9cd6b045e08c46614ddb85ba0b5cb23855f0cf2159c17281f52c12376c6b5820b077638e47278df304be) (ReplayFast.packedGroup 6 0x5b241564f359e363cd42038f0eada7019420156d1a08e3c4483b56cf8c32076ab0dc0112c355b360d280c4ad9711fc0338400a16f024c0d280cc8837106c42b4ea1a16e3a82b62d6c516695b261b3809d0c895b1e1b3827aad8b0fbc59c56c3878e3916722881cad83025415656bf8b922cf2863d0c72d7b075408756bb81ce1932b5cc40f082a499ab5bc1b101955ad60b18304a18f15742ad875b2d42043c862d66901ca193285bc409218942c635986cc817f02fc85b8449216102fe222845b218d02ee05f800301755ace02e93faad6305dc1bb56af9682181c59956ad918a22aab55c0e505595aa659e85c3167d5a9e5988b4107062cba7a9cf53216211347a84f5388be11147a956a588a211647a856a3812a0322b50c1d1021d5a7e94992cf088e3faab4ec10d2d3701140645699967a2dac3068b86ad2f11ec9c7569580ba1002b49c67d02360b0aaf4c11b2bd15a4600d82788f1700d43c5544387ba510a6b2c43f1ac91f8e1ed87e29a6315f4698426f8aa209ba9d6c4d7275933ee2c18cfa9a3300c468c4dd1888a37422edc4a50bb552ce3b494b2a8c70e1ca3154b983c252e29b2d5e126c90e4e2c68392accb00ecb32568f807e0802725c03d1c95370e1dd8dc29c7f00f471f429b8b0a0a6aaf9c2872be5542606f9508a99305c4a64568d83c253d2a36c49b28d9518628c946084e30a24138567f849e59fab45c38b290d339611c8ce49b2f054c6cb4b5380862d4aadcc3892b7153de0ef94f691cb0f5c47248cf83d2233a1e9c3b907a522fe0f288beacdb0124b3653d981ce4f62b44c1d102215a1e2c684e107255a162038eec84e302242f28270ad0713e421b56818c8a09d2a6bc57f0086535ab3fc591284159f62d485ab0eb959ee12c859304c159e629a94f0acef025404882b0aceb15a42b085d0ace701941ff5671839e06d2b37c5b1080156ae03081da9e430904ad54f1781c6076a788c4df09ca41ba780cf011e223c842078f169e233c047888f0508163c2a780cf011e4259bc78b4f019e223c02b37cf21082e497a78bcf1724f53c862098f20a53b4a74203840525b54a76959841125413c8620a840925393c5e20b840d24c93c4678b8f21080e3c4278bc411080a3c5ab36c255274533d66b58233045e377a3c5c2310f1601d2137c26f19e959ae6b58231197959a607381daacbf07bc1ef85b9272559764418862a493597422d84452491597691a8449245d596e33a825d0c7a08aab20c6430aed58fe30487610cb158de34586acac67027c28084368727010c1c9562d812a09eaaddc74d0ea61c9aa17d42f2aa656eab0cc4af02215336a66808301860304b07d32302d119760b581d10cb953e60ef94f8a857077c05680d9285653e2af4c67d058157960d5933cabb3231436455338b324e726c6c2470109360e2778d831b1954461d580ca8f6f1edc27553ad83221bec9d654ffabca0802a74c03f0275535e11e8200a92b15b42af8626a8f3025413c4d4589a6110c6a2544382421a0c6a753e78bde09ea9ebc23d1119225636288c511294eb633d8e3526991ede43687b6a6e319f4352477f8efe20aa9aac55b2c7d4cb608d813a9c97111c1f54c01980220ba722c8c50d99390602195d907d538fe22e83ea9c7b04ec71ad4430d4938a639682eb0e4d389e194832b059208842bb4e2381be1f0a705c7690c62078424f8dff9bfe0f2a703c769078937fea3c881e9bf7539c3814de7824a132a268c3e309a137862f684309bbb01741ff4ddb8a4e129405781dd0ec20e3ca6b953286f31bb40c183789baf1d8c36b94e89ba3178c6e7c58526a9372ea7f95109b93019ca4a4dc78742500a6e1c76b26e1365e1a2832a9b2b046c33e813b1b234eb41614d8f82524ffa6c6c08b089658ca6c4c2811d6d361e16187dd19e1360e2ab84c49acb022c2f196189abb0d8c9f74d5b8e4a35026abc6e10a1135162778c609a8317bc3134d3d8bde188a69cc5ed086934d62fc84369a5b150c7924d1988b203e405f4d1382be076a686c1790a2134263b687289a0b08fcb164d018b7a1a7a213c08b0bc6109a67dcddb031a22ec3d4934c99e3179414493e699cb1684ab84427889a109a66dc86718031eac09d4bf58d561ca25f2c55d0ab611e42008bdf803610d25adc08b0bc61134996842696a700ec01a8e60857f00fc1a8811b04e61f7c99987fb0f820b0c2a7820284df33b413782f719e109be178826f0086163410187c126661fd415f8ce519f620c43e68d6b19de0c241178b53058219e434194051a012d4e0f88d6b00160024090821b1a02154c2ce85a107c61a24a078d0909da16442148577088a17bc68642bf9ad60d4415f830905e233ba56fc4f9281d0afe15f82bd0aae002c1394651858621f41c486a484db1d9c10ac3c71aa61b22109c89311821b32046c08d1b4508462c5867d04020b043fa87c0811b02346a4855119d20eec1dc8211042a348427084e51b96084c6e84215842216340218d6b042a09b432884e109be134c69e8d451a6a164434486ad05d61bc43908d231a8208bc14185e508b619fea4582008ca3084410a826d06fa35ac1dd83bd0772347426d84e50ca2392c7208e350b221a2435682eb07561c846ee8e4506120a0c5cb8b9915922e841ab81df0ece54ca328c4e509b6046c10a858d00860f5c6b581e70ca2)))) (q (q (ReplayFast.packedGroup 6 0x122c06696d3002a5eb2834d06909b2411203fc5e900fe190404197a526255f961038622af7b1da41e5577b9f1e1b0c7c9534f8ed2196203fc07f0cc2020c9a796e782260454102977f2ef5536eb7094daa7574eac80c56e1881610448c254dba31e10148ce53bd8b1e188a989d6e70c4501fe03f85e92dc2188a03fc5e900fe188c1d597bd0eb61d4c3a68563040e596c35593bd01ce1cac06081a7035a044c0ed9313024e0c0a03fc5e90c46081c2c797e500fe596c2ad94daafcf45b42089160a9b71d6ca6d96baafcb09741318115067a563cbd04fc588123f12bf1c41322715d5ea3494849c4f0cf4bab8e2681730a0405c57d1afa25c460b497992e215f1ebe382d0ab2f1d4c3a697a52f661ca290ac44724294f8e0e781d501464c8a23dc5f108f610c20e2c1c506b9239e9f1959711ce118422e9272a91f1d8c1c194c9291e1c12bf0c5430ce1354e6a986caafbf10847e457dd80aa086abedc6070e09525e29a94969913149c28e852319115d8e0a9815d2ec55f666a99598afaf49fc2a1928caf6f4b742a192eea88f1d6cbdb944704555f562998726afa749fc95084091e495f460a997b6af9f051c0b447b78d6e0fbc0a687b6af0f0b14bc38376af9b1acc19996c2adff0154b7f57cb802e009406357b58eb6076c1b397b4af93165430f57c78eb65c0e0939702af6b1d6cbda97c528595aee07396baaf8b0274bda57c38ad615c432657c18ece0f1abdec3df2f795efe2239048af7b0f84baf97bb81ce122ab61c7672d855ee60718068af6f018cbd057b58be609f2bd9c5912e9d5ec62d883fcacb7156cb2d57af803e006c008821f264a01a2bd6c1852cd15eae518849514415ea64fc849513e95e9e2a19288af4b163cba7565b8aba19329a7c75b0ea61d343ab934f0cc2098c1a2965aaf470d2c131576382a2057cbb1575f8ad25d7abd0c75b0ea61d34bc8579f8be210d2bced28d25da101c957579ba55610249445763af1a5d8abccc75b2e0f024c04881daa713059c9c442a78eb60a9c1549706af2f1d6cb58973126b15e560308400ae131ac41f7970909d55d0e0499742af2702740ed5791a81208aabbad3232eea00b2bc7c72705ea1cb2bc6c5a90b660982ba9c6b12ea55e2e0a4814701995e260a3834b282606dc040807b02e605d401681ed03e60bea0d0c1a101995e1e0e78328af0b17c49c744b389665702bc1c01304f15e061a385d6aeff14e4ae7577d80361002bbdc0e101995ac62f98276a57b125c21092bc859b0e7c16696b0aadb07c40f781f32ad95de62d485d4aeef054c1a294bb02d20b8413157118292033294ed29d2e215dd60a18168aee707bc0f68258ae7f0cfcb9f48d783be0e3c46b8d530d915dc60579712aedf1254a84576d8ace15b432648df8a82532436d88de978f2f1c5dd8421179520464088394aa730b34a9c576ba73a033c0248114aed30ca41938157044d5d9e0ea8112aecb075408848dd8a4a2372bb1c22b04c15d86ba78260aebf15bc326575d8b861b32badc5e90c415d660bb839f058a0ddababc1ef03e60c9abaac5f328f15d4eaee86d907125d46469870291bf21dc46f574f8b521742ba6c5e90c4559063239640ae970b341bb46c98ebe1a6c36457498032009c06657478a720eac396574583e60f8c34a8576a66b0d1c99a499b9332266c2bb5743834e0332ba0c33f29755cfe16494baa187430c20490b8ad7f127406c84768e6b170cb5f46cf83e207bcb5546cb8d9e1cd4365573d816e53e2b9dc17903695b9e1a596e6ae730e0c36c97378d361c0ab9ac0f303b5589646583ef029a5892b99c4af0ce15cc604c8278aa3b5324a8e9508ae5f037c23bc14d08ed237638188dd0331596e08980e32cb511de1f786b708ed483e90e920f080e480a94ed29d2522102c934572d87ca49fab95c5c90839512ea50944aae0b1d7c34d9704ae5314841f2846aae4f14dca4b572586c609dab91c0b1015a2b82b90c79f101d5c7e24e84a317715c76011801d01e544ce8a1841522655c6e0a684e8ad835b0432257199fb21b0c7ee54dbae020332733ce671fb210547d94477a9b611dab8bc33321615c561f2841cae270f942918fb6ae234a7493f570f858a371ab86c1cf06595c2e287850902fa4ffa461c8b911855c260e58476a15f105420790aeae0f5b240ed55c3ab8601d2b7cc04307d53c8eb7c8f22ae0b148438457038256076ab80c0e70126025cb3496d309154c0e9818fa31f2e11147cd56ff8b4e0fe2b7ec44511a95bee0c1817b099d3dce72b8f73081e3dda958c04304013cce799928f08124ac2b00d6010f895be693e8409253d5bde0ef838f11ad1e461628b2e817300ec3c880b8817700ec05d87918f2207faab2c16f2a9a5592927d3530851067e92b8543249d06760ce81bd033d2fd63a9874d17e95bd61d283d0ade702bc59956f189ca0e4ab77c40101da0ab2b76d6d900ce192cb3756bb895604429dec55d0ab64ef4b5d56eb991631141998c0eadd30d8c1804b5196c20ccc5a856e7840e098ab72c06304515aeeb5d8110adc315742ad96e0ad9b024cb6656e3812e0322864d0bb1eb2111c86456e189561932b6fc045216d5a96b5290bb08a63d62b6ec60918795b6e0c1837a817f02fc86490bb0886435ab6cc067044d5b5e304860b16dd5b0607496c0adab0d1c2ec56c983a2) (ReplayFast.packedGroup 6 0x42c086854309565d34c24855f0ac2158c355908702ba058ca17983d215611ecc088dcb30b344cc5b358578a92058cc29566f88fe59bac2ac2fb0e420c02c0fc65f303d614e392871f060908ce11990eab0a3526c066584fafce459a9c5c5b10aed3f469c58fd108a2116421f8fb0a43f487cc27845108b23e5ac27cf9d08be480a90fd21f2416114c7d150898c960f84844979eb09b11742278f9cb09718f431f930fad2a536a986c44f087a461a8a2c1670c993f6e98697d1261e0a047c8464381ce150c29986432d753dd67ba91451fb60a04867508bb0960a3c144908ab0973dc41418f508faf090c3eb881c9edf291452784b514753d3e7b78f4eafdb17c421850d9975a5fb45674e9fa1b23a7c7f44fd19fa2110422992729fa33eec21d8fd0a11300949f44f6f85220a1c1468f489e9f42247a782831edd42261479088b0930174b37584780926102c22c05b301d610eb0894da910714a4414c88310515e3604f850503095dde26e8fb4a8332f745f1838115c541de619838b16113fd697384db20ed3fc67f897771fe93fc626c84e51fe14eaebc693ab283161062cb80ceb07f115c22e9188b07b60f481084df202160f627184e12325421e8e0919b080e46327a6cf4d215919363269087307712bc08a58398f2a228c30a51459eea45125a7c333169d60762d9822496932d241c08abaaef30b14a1250c7b03a2d82846cebd22da08e487550878c9a01fcb5d90c7021e038cb3797792b593d3684382891e993dd684682831ee942367aa8289211939b65d683311735395673682371ca960de5989835967e0ccc596512996da2d741998b4ca15b42b47d1828122515f469868283261d4226144829121113a3ebe88289051e3a3ab65c5b32d9656b2a34d469290960ce72e84151f2d60c68b69161082a3af2c17c4df07d5398e73184071cd94ace20a8409256560b62e485c7191551a6a34934eac53023cb144ba797622b4c1c08ba6a87f50fc69c50db89be134c79550ab8eb6363a841c3a7280141f62c490daa05f40b481984d9205d3a9e19b833517313a4e11d8ea29d1b41f47528e9d1d1a08dc7494ea59d4a08f41178ea69d4b3a94776507da0fa090411a823b210541f687e907d047242aa87ec23f046243f2c15c5850afe4362c13c5810b0e163494757fb84fe5feac07c5b3044d48968e584e5203d3a961198ea49db33b6427284db24493b6690684dd2409015602a81e7011e4ff2745c67b0cfa3b62741d80f1cf63a0c26c8e8ab01f603c27284db1e55603e78784dd1e0d5dde26d90d4a80f501c76697771d21501ec07940720f5603e11f823121ed6006766823d1d215e36bc69418afef405480d90111a8a4062bc6c4dd09ca462a71cc0151c715dde11f82331d455b0e33d86a4a16b42d47f784dd2179596e7678ec39d220a0c7544bf59d8646245fa8ec09d87596c5fa84051d85596ebbb8ec697eb103420991848c9b609cb2d85a90c9a564403f85d70cc6603c31d863f271e1904baa85bb0ea61d342af859317ea1aac1be83ab0e4e5b0c29984c8ad875fdcc00978d30122ccc5678bad177a2f0c0ef86b1066e5b0ac14d0eb1d7a08c484a5827acb6609603f85d8b047039c2558112b04346d4141911cb01f18fcc07966f0756563ab2dc64d302a56b423f966f2626563a326c75b0c9a18f432f866130263c02326c07f303e596c2f483a12c5a1c943a6854909561934ad6581f8b524fd2c0ecb5707022b0ac0dd12122fe09fc8525815b02a606676391b3302f10548c45815b02a104420b8ec0b02b3b34209918eb0275d9ca9f81132cd25e52b2dc5e92cb61aac3115811a352463c8e08d4523751e2e028878aab5b56b47668ec3080e3b02ad6d5ad081e10548c2565b8ea61d3439585432cb519362d896cb2d561932b2dc5e90eb654fcbb393912cd2596c311580f8c7e0f7cb37801f2fe95f8e35597e2afeb1d4c3a6872917ea5f8e354941ea43b0e04bfa4b5196a22e12774d2031dd2105490e51338b92171c6394eb3a2663ab475a84111d6544ce89984172fc5601ec038efb1dde104477a5807b00e105c20a9230b00f48dc209924cafa3395c1418e529d3f0a048a54d899cde362474f548b851e522aaf7c4dd2bdd5d8e2c38200ae2316149d452599dfa496420a923880ff020c03f864106965d8c33181152ece5dfcb88578db00e5fdabbbc409232d565e8b0916308123af2714d191233e1024767407f810601fc714959701ca150c08955978696020cbb1974f2b2e431cb3d83ab2fa15d8e041834b2f1a1d5c13097632eee5f3cb8896a1288d603684f828f1f115fde8c8919f080a46d2979d2f32fed602e355859aaff30ecc46f4e298ea61d343938e292f1e5fe2c04c43f08a2461ac03d803080a601688c82832131600e84d8283223560068da9189223a46dc84f938d235e0a0c26c8392a9b7536cbffd189232e101c8d952f3a5e6448c13f90a6affb445c1449180a5eb0a1497a9122aff7023c15f57f9af66098abfbd11723020a0c84b578f8ea61d34bc75761acf65d82714c7530e9a38a2bfac16d04d55fce0f6820500595fc69078411081647fabf7d57d04ce20343f78e22afdb0e041c58ba49aa71d9c6a983caafd70e1460d57e98eb65eb609484caae8f005c01280ccae03170c32d53138ea61d34ba346438eb6190c32393812e02)) (q (ReplayFast.packedGroup 6 0x14f429f849318f612142a284a10946324455998cd0bda19cac66c53f0a7a150463d848727025862c65c09f086d32762098c9cad071144702468189f21a04b4158c9910a14aac63c5eb0bda1422c5ec5ed0aed33e6c5e8cf91962159cb0858c58a8214f404785e70855630e31f93cab18310446d2532b8bc6108c995860eb163108cc588e10b17f1f2c9b145798af237029a9d353085562e62a0853d317162f6681940519b9597627280049c2314f4c624e0d8a7a14fc33d84be8af3156c2bc8d559b4a104c208840519aa584470a45798af23692668c53d0a7e19ec26a8cd12cba12fa668c53d0dee13542944cc9812e00b22bcc58f08261014c5e98bf0b26157c2ad857919723324021886519a2100c56fc01d27fd219629e853f10c915e62c9853d0a7e63046aa80430af23844432c4d90cf6219446a45798086157c2ae8579318633e414782170726359426f84e51c1a384c56f8d2ab18714f4c6188d5104e20ac418888508463834b098e13318b1bdc29458c389ca058c69558c18ab65842c5fc58f0ab6385cb088cd690cb219425f58bd8ac615842ae855b08a6114421d8d0f195e385c66b8e25271e121c022805d2da64e0404b9553005962ee04880970919108e2a0853d0bc6108ac5cc08b084962de0c7852ab16b14f429f811d098162ce21298b190622202c57c771276d62b634182c0b0b71be42c186109b1b012402d8d8cad635ac4c27d62f09194e463b8947f095e613c9b9931b272259dcc2d8d408c9b1da43264d35814234d2c55c4ad01ca4d0c9d7c067275d62a61d5872ea25f005c01280c8a1874be411550afa25e44e42078eac9d2f3a5c85790c2a75f16e42004e9da75e080a74bce9d1d2a101c74b57818ee61904bc09445278a4f9419d8347074e0e649aa98a127ce62a2c53c6412686629c157554b8aca15742eb54ada99252b4ae854f382da53ccaa595d0af035e042ad855d0b9e62aab67d6cf268541c683890490886417ac55d3c527ca190419d8399314209ecc54c2af056203b411458a1803603a411493428d1b1a44346875caf034f943b983b9314259f4bc058a1a78a19049f298a131364d0c074956b86d255aac53c0e904f5629662b83ef18bd5e569fd85ad2f2a019c9a158a38b5e08a2c50d89b055d4c5698a835eb13f1d7c36c94f3262a1c0ac4cc5fd3131627634386850eb9626e1269420b133150c9b957d983c21d9cbec83cab12f1b5c28b86feb12b0784c49c38d079162460f0837f0791516606f9458aebb1ac4bae4741ae021d04366588f8b1e17429eec4a70ed220949ee95caa9070784a41545583c203643b48631093e5152c46c34b0bb1520ea418102b11712a431f98898ee219d26ecc025086d374e6e984ad27b218fc3b58cb30ce9374e25680e7022533be6ec8cef08a6374ac43c1b5014a0232298c4e326a220a429858858b1221f433e8e34b1070e7cac3584f81ca5862326c63301ae1932119c233309e08f411b907ab1030ff4bd8987f8b6a1d72c3ed67d0ba16196c3285d8b0f710248c958799b920acc32597b0a5cf134c26f92e6b0ef575c016910500b60acac3ac017003e0212a34c1e128d15ab60f083c8a9bb170c31996ad2b991fae31c83ef0db2537498942a38c660a8c3f597018eca5c02c39c517096a4b8ac35c6310eca170c32d88ab116221b4c35587182a605a2c37c03f04024d1e9a38136b0db07846a9557b83de15ac2b181ed2af561ae42d9708a93b0784a4e80fab0d31a242645867a31246c42709016b0cb09642d785d0b0c7159c2e8586197ea16b42e84ff59fea4a42c2fd49d0209615e2b39794b07b60f48c691c509ca406ac28c4e12315593e2ad964eb057021402b805d091d609624f95da846745b41199094ad5b5ab432d58118806018424657f180ba0212be1d18d082a3b2abdacb7b0b862de2bd2d1bb231e136c80e4e459c8a0f2abccd18d2372136c80d556583ba0e440569564886317d421841c5903a20644018809038a0c52bc7c7530e9219babafc7530e9219cab9fce232a0e5c9e42d87f0827f17342e793928273163426d811d2bd9001609f800502715c462d685d48cab09342ec4475884218c43b086070a361b5c32a88b1107a216c27b81c708e9475e08e811b23ad5b660c78193201d4e2e1ef938aad933e3c1409120ad2f5ab4362520fa41e5fc49048405242533ee01c8cfaaccb1634c1555398bfa5c42a8dc65f2f494cd63b79334a98f1bb4a9c53138c72531a8a2c5872cc944a635c973e859b1b9c16650ab8dc25c9a736c5b92db1353e2f89696981307ac6a7464d894e546a321d1290c9a190c61d464d86620cdc6044643866a2fea03fd0ab228a193403f87530e9a4c4c73685a92cda615c39487270742150c29986432fda057403e8163304a5e6418084d10c7619047e893ab2f2e43167ed8bba9cdb42ac326807f02ba01f4bcc8e6d2f1e033c2a1855b0aba19c48624e6d8c9a057403e97992d76612403b91452156420c03f875b0ea61d343ab981129b6042c257854303b61cb439382df29764d94b6497c32f6a5d7c7ed942f306e11ec4738e6caf330434bcc9850b0bb45b48b1840722c1616e022810d30a1615e35585d6a18b1d6cb4490c50221613e87b822f214960468b0916d309e101cb379162addb16ccb7650ab80fe607c8a2864d308e1d6c3a698570cc2) (q (ReplayFast.packedGroup 6 0x114c22f92d8a0fb4a3c22c927a9fcb1d5cc22832a99bf17b421b426f84de337a70cc453088e38627cec5710ac6189a6f8cdf11f2e3e7421d8f9a9be337c49018441240137c622992149bd315ac2b185d09b9b1a6c9764c4f88a2313a6e2c1f11fb626026c9c5850afe16249784d858afe41f26b2c45308be433a64cc03b051e326264dd59517aa183464d4d558ae2158c30f4d258ade158430f4cc98aca15742e84caf877e1dc4320875c99530b1c1924ca7aa4e06ca652d41f0cdd328e25494f09943422c89d90bb05023eea64fcfd10a86239a64bc1e700a2572264ac2e90119324e1068bfa992300e40c680bc9903161cb18914498ff228c9d94c7d877a0ee463ccb9b175a0ccc5e14c4f9fae114c2278fe498970cfc9bc4c418c725cba617c331041a43aa616c5e50c2d3066b6c8f3b03223e0260bc58b29fe5b0a60ac095181b012cb314c058e3e1c847d54b23823a137433d84c4962b05e429a81b695ef145c4744aed8a32551243bc0d70f7513d627a886b90ee21aa2bcc3bf0c921d7210ac53f0a7a150410a857918f52aa62d683fc8af315e410a8aa88af314d429985790a7e1ce40e185410e7e08542a28b1518b22bdc3568aed2b26310257bc5790b2a157410a94c5271e2bda576cc8118f21a5c292838f18fe44a4576833318192c86299934095ef2bdc6e28e0882fb06040be4b01808a332257bc45908a233da3f0cdf11bd213846924485aa9a1c0a10ac7e1090a15e424987710eda1514aa7842d2f9236143f0848509261514aa7842f0eda1dc410a874f0e9215e435685910a7e31b46358c5f15ee37f40bc931f0ef64ffc6c781b5002a039c0644af78a7e31bc29285c31c851f86242853d0a7e1dc46e642158af21a5c242868b0fc21db43ba874b0e8614f40e187390a7e32546258c9315ee085429f853d18960cbc19994bb18292bde29e853f06fa0e3c1c18b1f25f630b2576c70329ce5f023f0c48509261d243a685790d122bb43f0931f0abe1dc43b687752c0a36143a1853f18be31bc6368b0b186a31348948c0495db12246b2848c955b02bc13547e18a8a12121d7d5d3007e0eba242c4850a7e317cc6a84850a7e124c3f08aad01ce4f649d885ad2c22044a3f0c53f090a317c07a98d0890b124c2a484850af214f429f84930a661c7c634934509423242242cc970af214f429f84931aaa1ab43438685090a3254ac48b2315da1d749bb83b9077a30bc6278c1907020ccc3f04aed8a7e121431f8c7c890b15e464b8d550d5a1a14343853f0926327cac484851bfa1484576863f09422c82576d5890e861ce429f875d26ee0ee41de8af716022bb4b9c833311b2231436444858af2355435686850d121a1c33c96370a7a14fc242875d1ad632a46508121098e219c3ff82c105860c241c487e199460bac65244858c7e3554bad85250af2325c35686970e861cfc0e481c30e7214fc2429129182e31343f08349278e0df438188db0f66066c22c84531c11313619988d6982f128460b47e189423132242c63f0a7e31ac325875b0af23554356868730fa12143f04c9f8a7a14fc63485791aaa1ab434286870ada4f2c31f875d03b232bc6538d932c3a114c64f53cb8a7a14fc6348579192259343038e0908a610ec68793811c4938ee19d93c69aab15e42c8855b1aa937f629f8b0a9bb3060c3768376992f15e429f84931bb231b4ba783e50942329c64b863f276262742c885330d59376629e853f1925373664884a118d137162298d0e9b0b361470084511c8d32be6538451195d364e249848d1bb2531431f975b2795230e46186c49b0b113c22a8e0890c7164435644858af218fc24297b3319d1f862bc86890d1619e425088630ca610446e28d850a7a14fc6fb8dfd19ee048426387e13171361629e853f1b2637dc6fe8d850242131c3f098c49b2755dc6de48638a7a14fc7108dcd1c7604842638863108a108cc6298b91c9a364cabb8d0ab17b0f842ca98bca98b15e42ca8dd92797389421d8e089bb310fc2288df682fb05f40164d6583a2121c2884cad9bb215da64ccd6526c52ade0c194c4956b1db4c604579993237042a0853f31a61514c6b8533195a2ad463c98d10af24f2a55acab51b821a6c55b4ab58a8214fc63f857909464f2c55a4ab79b82150429f8c81094615e49e58ab6b1af14f429f8c690a7e14f42a08c7b0942128c64898c31565634e29e853f31a631a425084a31922573c55958d39932124c554954f0a9163062998548ad071b9437485768af363042bc87530eb618fcbad987d2d063932c66c63f091932762c584d50df65b0a64cc493193a3264c6684a10a9214fc3b88c84b19b14fc62f4c99993a370429f8c9918da14fcba7c4930a921dc42508c969933124c34d85490ee21db463ecc6f09423262554c5410a7e316429f85410942128c63e95cf155132762a0853d0a7e3274ba78c6918f612842518c9127b22acaba7cdc10a8214fc299974f18f2320434d8c7eae9f32742bc98cf1b8214ccc6698d30c7e5d3ac6ac4a11909634e29f8493091e039cc6884a3156f2adc34d8ab4b1a3128c55658cfb18238542028e04b19b14fc656cc5f18de1a6c6364c9d8a7a14fc6568c9d18d132b6c668c9d8a0213fcc608545319e121c2428cad2da658440ed8c9d194d32b62d685b5195a1d72c67c3fd310216b465658cd8a82) (ReplayFast.packedGroup 6 0xf8447389f4b04b03f4acf897f01ca51fc15698250ac215bc0d8810f048e3f6c3928620b04b03f4acf83e107c652043a98d0d140651fc503897f0ac215bc03f8a0d0c42609207ed59f01f965160628fdab2870c74114593b87c2327a955c2e71fb51c163048704a4cb0f7c1f192ab24ca134c95258258c1246ac8de84ef23855f7e1d494009f9f1d241e84fc9804e15bc3a986e304f60ac27dfc3e107c6355a32ec5610ade189a24fc76f073a0f4207ec0fd0c82127a07ed14713f2243c1f083e3093e27d424c80fd13a62adc50184210cba6484c9d83e10a863f2232ec9f507c60f8455b8a030842243c24c993b32423efc7e440fd921e451c4fc89f50932127c07e865d141a5f7cc12893f326a280c210992132763efe1ef83e111ce3efc7d88667080e3f3ac12c9f5121e009c00c8187015e031cb8989fc8cbb03f4487914713f227d4013801907c21b64c9e893f018e07740578527071260947e687ad0842202432e955f140564f61f099351406108428d9899b26e49ba07ec90f228e27e44fa8499093e0f844b38a0d01fa077449f9935140627f421094f387ca150c9354967921e27d4013801907c214e4299893f018e280c4fe80af08420f947d840fd8a260ecc8a389f9093203642a09899127e02bc0b6838929e6609413287ad0f621e1431480fd055e27fc0a689c3043a01cc4b358998a261dc48a389f9093264d450189fd0842532443d884f313264f2c12c0af304965061f789feb27f1ac44ff593d87ca118ac9dc0b112fd64e61ef92ad08124a2abefc9f5121e009c00c83e129362ad449f80c7140602bcbef449f921e451c4fc8a07093e27d42589189326f0f944fe59358a6a3f02c99c8b10f3e03fac98c3890e0964be0158021004e0064c93c42125f5451e32583df07c203c424850d787c6435c94084dd2089435e1ef83e321ae101c95184db20a5435e96f84db20dd3bae91384151dd51cc68a3873121ad451e13f828d228d54ee31f8488a7e364a405e894d2b9e1dc4013801907be0f842a484a91286031c4a383e507de3ebc931844b24b9414625a9280817b328c05e8a1114323f0450e83df07c612d41f792a324c213840a39050817b3f0405e8ca307ca4fc4515953b324e64b2a9dc3df24c60fbc52053f187ca0f841f18515250249bc25a842114513f060bc955e817b53c465183e1037654ec9f88163017a3f0464f8667325a0f94c95592d8a42145452a592b87be48fe9448f09247b103c9314fc1805600840138019143a28944eb85171f820e0ca8192fa9f830f7c91a923f08123be205ec64f07be0f841f186f13256239c50e8a11143212d41f7923d25463f0495392971e2600c414886152a2e02f2c95c66707be56b2c94c3e1129264a46e58a14b22315842b783e132222852c94d92302ee27742b0856f3242573c51d8a15131a188cc94860b06fe4602c94d3c513f9649e01380192efe0322c92cdc70dc60b94395508f81e2423ac91c147036d6486013801901915d4636b94610ebe1a6c43a9750add31a4426450c9add20c127a9cf532191647e6e19354b23b1c6c388875cb23711e469c53898ee64e22c8cc68d099d645e33986750b5a50a2c8ac76b26a9644e2da9610b223188c473590f8e264d52c86c3432835106e20d9312b21712bcc44590987061c12c83c0e7095a0442c82c5f704f110661f28418b20718fcc2445e98bd217ac3ae5735ae0e5cd2c80c64131e95496152952527cd63fe9f485770bde0ac2c13d55d2f3e609a1e6d56b079a1d72c13c677055d599604c809b0bf542eec139665217615ec85c58fdaaba19da074c3bf01d2027c0ed507d88b23d827ecd07d1fd241f4c7e8fd8b1f71144c7d58fda0fa11447dc58fb887e49c2c78c5ef31e163e6b1b82fab1ef039c0708434b1eb1dac33a4a6facee0332536ca6f066629b2c79c5952c6d35361a88d4d04e563c69f3827701320acac77d3d5000963b607282b288eb125c23a58eb8bde58b2aefc4a52bbd63a62558dc92b05639e0a996e4a5eb0df497a93ec91c7238c853828b1f2163968e58f9305124492c71c599019d638623c93aeb1bf34d4a2d8432b1bb026c23e8432b1b7159cc6cc55f0ba110c627f8430b1af117c23091d908b2150c8ea58d584524fdc02f82b0b1a702249fe58d188f21002c67c4f9099d631610e82b2b0bf07841c580ad30bd53ee0ee80af29f562b61c094868fb70a1c30b87db27b560960b6838903355ac613a80eb2d6102f60458193089602f2c0ec58f0cce187abedc4df1c7d5d3e2b684ceae97159c2af85d6ae5f1a3c16856d98abe187ab31c5950c4557de05b826aaba7182c8d555c98cf60474afb436586ca0b428a6d115229a0d448af55958c164d3a082c5e3087e185a07fc0ff038204123a0c765103a207c46288ad0e8156260e78376aacf1d8c0b7851f04d54cc606c98248e771114998435d8e760d72aa7c0731cb15536373974aaa8b1d84bed4297816e183414b54ff8c560a82a73d81d27ee19d29cad3952a11534e13a94c581325e4a9e5d567062d3af611782311d793a4e74990eaa7630774a6944fb89f6132264cc587193140be76c902ea117422c7f58fbd08a23f729bbd3550bad4bee4fa89f10059090e2e28242a5e3349464f521588ae11547dd50cf824262b2845d08b08a6117c96e508ba526116493f507da0fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4162492ca59124a12bc25e8a3107be5eac92f83ef148d249652c84bd146228f45308925326a29444abc5432af1249651e8a61124a009c00c8957018e02bc828c5432e2529865308a59097a28c44928499004e00641f0926b08422944c9a8957018e02bc7d94a6187ca28f252cca3d0ae6009c00c83e107c62964828926514424b4c530949b12ae4b8449280c7094a02bc7e88fd51f66590c7eec4d91fb94b869698a61016a2944510905114b228f41ef83e12f7628c424b94cea5a728848288a59147a15cc2b083df07c20f8c37886070d5a349497097bb1462125c96e927d09b24b4a970c5730ac21bc43568a3d1a4a288452c8607252a499482880270032249406384a5035a54d2932d05124ca1db42a452658ae615843568a2114b228f41f18a611a4a148430392e1251613649775051947a15cc2b096752b121ab4530905114a264d44ab85250a86435e1ef83e32f3a435c0b193d3325610542049264ab1302d48288a50aaf30f8428a842107ca49ba78acf091e2a101c7965051947a0f8c510851507ca150c8288a46aa8b01fc337552f8c7e19ba503c3df07c2281aa79c76529b952be2039010a7831ac452552f1a22a4254141916ea57b445484a82811efd4ac60418168a53f0e7caad52998a7e14f4520529587c24bc2936c771095e19ca867c1871f9315842b783e10c4e3906ba48c9e941b0e24a1a4a098d62253249fc683127d281e073849094071d8ca4149ff87de4c4a4fec7690cb527e625e861e93eb54bcb5649d3a78a02a24e1c2311d75269636b87630e0525feabc95b892cf02b413547f78b1a4ac23e7c309219e1fdc3e784ba927f04843eec35105861f749ed490f816a4bfa263c53f0a7a131a479c58d1c81231e01a85872c6207fa309c5e3088a184a42ac79f2d191eee1628327064a1d44ac447058b1a07fa322c6330c6226a48a38a108977169cbee44658ea21ca21f9c0a507e317f4be840a987e2283405a8a03097627d43b683df07c20fcc23283f1141a02d450184bb13ea03f44d28493095e12ac50389f90842542442a884d0c8a24fc28e80a90bfa64dc231464588ca0fc450685610ade14e4311994688cb0fc450684bb13ea15842b783df014a1194a4d977f021a281c4bf86230c07182c714446587e2283405a8a0313ea24fc28e83f1141a02d450184bb13ea1db41ef83e108ca0fce2a497bb07e627e2232c3f1141a02d450184bb13ea03f44d28493095627e4a84842110aa2134c9b8464897727f44fa860309760f948c6460387e2283425d8fbf140627d428a89fc8977180c05284ba8c07243c1f88a0d0c8a1c1429c86028e0b0f84382464587e2283405a8a0307c20f8c3228f8709de3e2a382cdcb13e919167c684bb87e2283405a8a030a7a03f425d8a07134a243c06b83b70a2614e44fa893f13fa12940ee816f02021eec3cb8799272e21d43d789ff2786066c474814d04ca0df44e997791385180e4fa80af127d12ee0158021004e006497d84bb07e2283425e896713f112eec9083e11b9511d61ef83e12a750fc623a893f326a280c4fa84bb13fa180c25e89f908420fc2301c475127e12ec4fe89f5326a280c37883df07c20f8c5038d250c0e150c95e89f92f7627fc48784b5094a4b4a25dc9f508ea24fc37884bb0c8a281c69286070c051916c9e84bd13f1180eca380a5092611d449f99351406146c07e89a507c24b2421089f9097a12ac503890f0ec2577cc9c9932897711d449f9935140627d428d86f107be0f842a494f10e9a281c69284890c0e4ab44fc92d708de4b2223ac6f10cba27d407e89a507be0f841f184750712274c55b860313f212f450385db0976243a301ca0313ea149c07e89a508da1084463887b10b25ea4a84447593ea11d450384bd13f2180cbd489f532820f7c1f0929524be111494f460393ea061c013801907c212bc0638c9e897b0f7c1f0863f0952122223ac0fd134a0f7c1f085db121e11d44fc84bb89565eea23ac0fd134a18cc3b0852707c20f8c2a094af14062adc4e9954511a65774c9f8a0881fb0f7c8a384752b3e27e450680fd140e27d4692860713fa27fc1f283ef24cd03f69c880fc88eb567c23a893f228e27e41f080b513ea280c210851d3132451c4fc89f5016a280c1f9c42113fa0fc64fa83e12f5253ca05ac5331f7d02a647983d507be0f841f199470a6627f450183e508424974939926d1f620fcc1f885ff0c0612ec25e80b501524ff223ac0fd2722567c4bf8475141a281c304914713f215842b7862107c20f8c3828ab70c891c164bf8a0d140e1d8431889d3070e27d424b963f278222a450188b91f82144c38244758ac215bc94c862301fa03947e48475004e15bcc12529981fa03947e48475004e15bc94c9825a8fe5d6413d5299a28e567c4fc89f512fe4a64503447581fa11d49c8c641272111d6acf897f228e27e42b0856f140e11d44fa86232533182c1f090ab0c8b280c4fa8421235511d6acf8a070c8a15842b78a0d0c42567c8a389f912fe18241ef83e107c660941c389d3156e280c4fa842108ea4a642039272b04b03f4acf914713f2009c2b783e107c6492cc93827b29021d4c6869824b24f451cacf89f900560084013801907c20f8c55b992714056096c978a028c8b03f40728021004e15a4c128229073e1912c12c0270ade60941cf827ab28f) (ReplayFast.packedGroup 6 0x150c06696888a070f841f187490a8a1422238c469124a0f841f185032abe14442898753109e281c2388877144a2854508869b313e0994a4089a90c72222a43bc84f0a86061c23480270032033443b48db830e11a47e448778ac215a494a811510f619d2427c1870ae6158423486ad124a009c00c83df07c2031c4279295097a21dc48c8929122e1a6c2a18fc727f2111c22992be90ef11a494a84bd0a8602bc289816d0ae6158423486ad124a0f847e885fd08e257443d988db10ee28fc3af993090ef0f847e885fd07be0f8cb828a3509323f1c7ea84d91f65213e0b685730ac211a4356892507c6289450a89130ebe0e2434d81dd11ba04cc9d545038ae6158423486ad124a213c2818877144a2854292869b238921de0138019030e031c2b0856f07c2189c4734503830e074c23485130a061d743158fc91115213e23485610ade189c0e988770a26140c3ae862b109e222e2348925144a285450c875f0d3614fcba9484f8ac211a42b4884f095e54fc338887b8106175a427c187109d21de0c385730ac211a435695cf2cea21dc5128a150a4a435a43bd5cf08d2213e0138019019a4a52318d249249648e4221925688e30df41c083d1015111a605a83b3124a291c29e86db08e211a43188645109e285428c83df07c6286425a83ef0a864a8a322c493095e287c3228c0510e2216cb848a18909f18c4236846908e21fbe50a89430a7212c41d580bc8c6311a42388493148e1b6c29e83b3124a28448a384bd1352287c31987650b862bb499b446988e2291c3f7851d0c6211a43da84b1228e009c00c8187018e1474249892507c2150c64f85fd101a24644d88a3b0eca53ea3dac925095659d45178a270b860f94bd344698c62291c3f7851d030e11c424983e10842532443d884f0f6a11a42fe8e408f6b15842b783e1014a188c64f4631804e0d3c01587ef030e0614523851d08e2124c0b8853d0766008425e84af0c620ee4bc080f303b6052c43b94c92a3a21fc48389770f6a0e14ae84877922e26b40ee80af10ed18c60138019030e12bc06384bd07c602a41c0888b0c62245c51480af07ca12d47da46318a3a1084a64887f0f6a50dc09985430c61222e28e8171144e52b448c47ef88e2124c52389250fde144c28a992912920df41d4898d111602a45138767084223f4ae7891901b2539247ec98d0ac215bc1f08a3b0c46574a3f7c7ef129214e41d599289117009c00c84ab097a0324c8847ef8fde14e4523880d924a0f8c1f29579250212d451484bd1ede59d42e192888fdf11c452383e3129a12d42a183e5250118c61f083e324de4b0426d905a88e31db42a4949b148e05c436d876d124a144c318888b08e2287c4a184bd142223f44d480df120202a482c8985070a099c1af880d0fde53fc339490183be0e049698a1891fb526c4a180fd27221d9c1c0891312ce2612238c6310a26291c36d853d076624941ef83e107c6243c8a380fd0ece23f45178421299229147b7883d0d624a5c95b8471112d23f6492890f01fa1d9c8a383bf1116144ca4d8a470ae6009c00c83e1272219040638fd10e4a590cc8e8901128e23f4499849901b2548a480c34f004e15bc13d892501fa1d9c2b9856903be0e0453086bd10425f0419783372a86257cc488900921f18c4289949b148e243c4dc8937097a26b4a64887f0f6a3ea4054973d12ed243e31885132936291c1d9892507c22ab44a98a09097a251c31c88df0ece243c0544aad911618c42898a47124a3ea405481df07022ab425e92d324ca28a2969c76711d221fc41183c8955b02a41c0876702e20f7c1f08aad2f7628bc932c4952a392ab60548aad12453ea6a4d83e1121f5d24932488b8c62144ca4d8a470db614f41d9892507c228ec50a8949146e12f451394c910fe20f43da888b136218e444b876701525d24a8187251fa1222e07e973d131918c6289949b148e24941ef83e10eca243c51b888b0c5618c42448a26946f28dc492488b942a1b6c29e83b3004e00641ef83e1112e224c46f883d114e289ca5191472f7626c448c80c71116577a487c9250eca144ca4d8a470db614f41d9890f14123ea444b883d11d225327d4c3df07c218ac3188489128d243ea4d8a47124a0f8448780a92e923ea4932cfd120b31c949e24fdd9f663f747ea4fa98a261b6c29e83b3180a20f44748a18980b1d94322889715db1ac450c490f924a1d94289949b148e1b6c2b9802700320f840ef838115da031c4878fd10e4a590c5308821290929861c086db07c62982487c913121e5ab2576c381148e1b6c6029487121f208441e890f15d930161ef83e12f76144c5238c05014a53e43d68875299223a45144c058702144c52386db0ae60f841f18fd10e4a590ca43882114c31ecc41e943715da04cc26e903a94b318c446f4a47804e00641f08a472936287452c80cd1fa1291e5238a1d14b2150c5308a4f147224941f0967507ca170c9388449251129865278a39124a59d41f285c3251d29665238a518ac215bc3114a47947224940138019132a291c257891f0192287405883e51f05291e4ca84bd14560f7c1f0949b129e05b41c28a1d2e92148c05b8fd1180a3f1c52383a70e4a02a4ae7876712ce247a523c3e31f4a13647d44a3d896a5c6a51bc6b1146d28863588a40924b288451e83e5124928c62728fcb035a)) (q (ReplayFast.packedGroup 6 0x3efc4f183a3129d1ed694684471fcd11a63da83e307c200ac23489e7156e067c49285730ac23dbc406949b0d5a2974692869b25d24b542289286901b0f8c1f0802b08d2279c55b819f149e14542a1880c8f6b11a41f183e10056279c55b8a4f07be1ed451784211ede29141f792968f6b11a41f183e10056279c55b819f112e11b40cf846907c60f8401589e7156e293c28a83df0f6a5eea44bc953004e00641f083e3018e248c05797131ede3ed47e5843b0a863f52445c44724fd1fa61f18fdc8a07140c29088fd12b51dbe0cf87e91f7e253c29186e3284a1dbc054892507c20b64bbc89cb0666213e9838f9e8edf1dbca0082d90e5511a60cf802b0ac215bc234884f093e3efc4f185151201213e234819f005624942b985610d5a349442789ec893f067c1f1890727560f7c2a1816317e911a624f888b112e11a4483c71f120d11a644b888b060e0f8c1dd819f2756243c49283e108d24f1405483330a8605946f8490f8ae6009c2b48019035a241c063807f0d7a647244bc88b07c60f8455b819f0ae61584356853b275606b494a488b87c60f8455b819f0ae6158444586ad325a225a445c19f0ac215bc44589018c462402445c3a107c60f8455b85150a46253c3b68177324a06da24fc5610ade127c48786231115225e1f191c5237213648c6488b833e225c44584d5120e2402487c3e307c22adc0cf85730ac21ab452886e3111612d44e59759129e241c2918900920f0f844839187235611442a1938c920f241c8c8843b0a8646d2483c3e1301211142a1918891170f841f1918b234a11148de449f87c60f8455b89250eca222c37189c72eb229044a6849f01520f544c8490187c2237e8e1873b234d23660b282fc912f0f848d691cb088a464a445c19f124a15cc2b086ad1a4a292c427c69b0c0e472a238c7510e5511a62b0856f07c20e8c3118e4087d31dac013801907c2327c2a180c704fb01fc339419f924a09f43b383e307c200ac4ee8ab7147226340cf83d51291067e0cf8a3f005627741f3c177074614e4c9143d582de14741c595f684fb067c51f802b13ba127c054419f87c60f8401589dd156e28e413e83e712920f540cf83e901520e6ca8143e987c60f8401589dd156e28e451b89250ebe09f41f383d5033e12f451383e91232126406c951513190fa61d884bd144e0f8c1f08ab714721b5c29e9391136218e444b885b2edd067e4a4851b0de20f84692929503620fa44c6838d2472067c21d924a87d3252437892950362274a1f3c6f1219d0f5601589dd12920e7cc94402b909e222c015827d1116213c0158471124a1d7c2348949326a28e428d83d507d20f9c2b0856f0c4e26341c3923887cf15842b783e107cd0fa62b0856f0c4e4a2a1eac949326a28e428d8561004e15bc00c83e107aa64a41d2862701524b24473948f0876032451384ab25ad0f564a485610ade0f841ea83e78362189c64f43d5929264d451c851b0db20f54a51887511a664244e943d5929264d451c843b0842289c8a384bd136228eca31898c84fb18344c64055ad3e494c93a844d1f7900ae4928469109e222c46f8fc9326a0d3c015857305a2148434d85610d5a0084013856f07aa15a41ef83e107c6240446c80fd015209f4115890725964b8c94692af23e24524888868302420f9c1f485a70bce0152483c7750ac215bc1f08543120e189c7e8490783620f42480c6b10d66271a46cc5210d361d7cb9c88d9118a1b2419989cb1202271a46fc88b109e1484492869b0ae6158423486ad121e24a446f888b109e1484492869b0ebe1b6423885730ac211a435683b3326a253429f8907112618ac1ef83e10a8612244a383e527f124a646f892508e264d450448df9116213c29089250d361d7c36c85730ac211a435683e111be1ac45108171121e24a493a84210a8628a493f84bd087e3494949492987c224a4a4888750a86234c95f84510dfd24a62b0856f0842111421d8a2913f25eda487c3e52519237e445884f0a42249434d85730ac211a4356856f07c2237c965928d088a189c97748df87c6213c492869b111615cc2b084690d5a14ec46f9295036206b481d8545070602a419d83ce91bf4a64290875f0db20ecc25e88df1456290448388930c7226d407e93910706247c24c80d929ca2652483c69b0ebe1b6446088d32b325ce4381832f01520df49e348df8a421a6c3af83b3120228a4a6488df0c7221d44d988d32e7203f2480c5210db20f841f184b515ee4a1c9628875088a234c37f488b924a213c3af86d90ae6158423486ad07660f8c4459935142a287434d853d0a2e2864358987315ee21e443a883d0a86151446288d3180a225c36286ff143e18ac2dd85fd0cd9236e19793e4911711c44a141bd837a4c5243bca3d10d62bda427c469144a11a41ef8a4b0a7e11c44ad8877124a4f0451f83b307c223f44808a5511d220f4445884f14ba1d9446d8897146a18ac2a18488920311a4238993512b523f62898fc13259236e1d9876514b121de1f083e30da21b6c6868a5488e311a4492850308e221dc1c488db143a2854ba88a1890ef11a443b488b947e203452a447188d211c436c887791b62892427ca4b07be12f451a849507ca0fbc2a1925e8a07140c2938523147d140e5128525142911c60c3802700320f841f1850308e21d442888509109e) (q (ReplayFast.packedGroup 6 0x5d1c0d88925137a470c29089ae925325d438085710ac6188c48f492592320eacba349058ae2158c31181ed03e244bc7ed470192ea269c4998905016224a449289190e0224d43928f89126f00942b884a9086a372a49ac9751252247a380c933120a24a449289a712ea1c044d181ed03e226f47ce95151eea036425489aa926724a4492891912ea07b40f884af2b9e3dd43928f9c92532464ba3912f0362573a492c91909262494ba381b129e1249649289191f3a1c944d395cf09462412492c975123f07b40f88fda9233247c4ba81ed03e2248c48c92f2924707b40f8957e9233158c2b889190c45247e4ba870113460dfc1c689a1120e26f248cc919126a3e74bbf912e9233061cba349178dc21caa489c51f1349234e0f9914e8e0307cc0f78701321a267a380c91913760d241e989b70eca245c48989a12b2226f436c89750c121c0446988090ac615c43108923123e45ba491c1f303da051c1d282fa923f244c4d081ef126a56e418490f89233244c4d08975070e0e144de93bb1269245e48b959113790d761ae8314922f26ec34d89ae922707cc0f883991f9e0dd2487cf9d1fb515a60c18568920f07cc0f883a128491c263b394828e0f1c24399870692031d2c1cc83ce91fb0fbca8f48bf8b5e093ca05489780821624afc488b86ee0dcc2fb947890f71984334989c901b37243f7d91326f11fa627084db24411ed63208fe48edf16342bf90a48e0722fc01f93468cbb1d8c6fd83c48c8b191498691a708764632322d1a32362110c8c445739d163b843418f2a8adf30647fe456983e607c4376837a8ac3077c0ee890c8a2f3e1c8c3845f2355140e3b48dfe89e7163c30f44bd897a3bbc2079236897b10242038efa893f103c8ff44759f42101c7cc4473903e0f0a234d6851dcd118e204841524250f8e35b8a3c87c3199cad643df8c664e549a7439b815a067e1338f6881fb3af474940bd9d1e362205ac82529a22382054c7530e5500ae20a913c80430e6c1e74019803215842b483df07c6008450c802b015228441f7926125361274208841312264a9443d8f128153008400c802b07be0f8425e97bb143e244c49283e30b86129cb3a92d08043006449283e3092600840158a15142228648a384bd1352287cb3a87650b86537494184df0a864b7a010c021005700640cf8a148043006401083ef143100862368021016a4a6400c892507be0f841f192971c1e150c9518a15093e146427986450fdd008600c8a25093e008423489250d361d7c23a8541017a15cc2b086ad0032145c36b98970cba00ac05488d308e62bb44494021804211a428b849e8043008428185730ac21ab405e8469124a1a6c054865d08ea00ac239875f0a821c0c46988930d62006450c40a99c92150c719402b87be4abc2a192a0804311a4492869b0ade0df4010856908c603f4054822b278e15cc2b086ad017a19742f1846900560f7c1f1876f0a8649fc95092d5274a443426d81e70b4e419c16b944323d11dbe23485730ac21ab401583df07c64a3495792e3221e44442c282d703ce169ca2191f088c70e3c1be8469124a1a6c231456f86fa11a4492869b1c7602a41c784638ade150c231456f8ae6158435683df27e259d4bce45038dae127e00c802b07c20f8c4eb8ab7143911d623485730ac21ab400c892507be11d45128a110d3612f4b3a929c88eb11a42b985610d5a0064015892507be0f841f189d7144a284455b869b097a2874b3a85170a865e72231c469003224942318469017a15cc2b086ad00320f8c96a819f833e4bfa234c019142902f600c8a15033e02f42b985610d5a00644928a25143a1a6c97e83df07c6101495440bd803200ac1f083e3017a006449284630ae61584356801907c64bfc94344638d3628920cfc01900560f841f180bd956e275a00cc02b07c20f8c23480bd092611d400c8ab7092a276a00cc19f08d202f42b9856100321ab424f849308ea24941f083e30a76140c2b784530ede4b142318fd28edf0f841f184d9146115be1f092750d36125451a45038032067c23480bd0ae61584356849308ea24942b7843b087e1dbc34d86272525127e24994f0804f114c0134019893e0062013c4d91fa5006628180bd092611a4013801907c24f84a4d95cf018e3f3421d8fb688c7136c0d6906087d317f423140bd817a11a40cf83e10a061ed43f4865d101a526c95c871f07d1203628183e1101a150c937480d87ca067a3f4c3e107c61fa42a1926f09b24b023f4c3e107c61fa23dac503017a11a40cf802b124a15cc2b083e107c61ab432e869b13da2adc52a87b50fd349ac26c92b68f6b12f44ab8a348cbb0f8495f8543259502f6234819f005624942b98561004e00641f083e30a0602f455b80b5326a1ab44f6869b0f6a031c257972c817b140c23484bd033e24942b98561017a1ab43b7869b0cba5edc22297d68f6b1ed42a1888b0fd11dbe52a8421146902f60158469097a1dbc0cf8573017a14e447e993b112e590c210894f101a265247ec5392e91225e23484bd0a72251c0cf85733276590c4c4880d816e150c3f4476f93c610844ed40bd8742140c013801908d2573c0cf80bd018e1b8c3b884bd0e564fc43b784212ee2245a3b7c0270ade247c4ca876f015e09e47d5838b01f902f61d180bc8a0711a40cf802b0a261454291850327e2) (ReplayFast.packedGroup 6 0x24a619687e506fe26040138007225e22bea4d8539126d1f960f981f1000e509448581ed12f6275489780b109e33da413f8f4a865b009c00393bb0659125e25280b10c164f7a196cde9065a0c4c1e28964865b07cc0f88007284a0cb44f4837f13310cb66f481f303e2001ca128313078a25c41968962878b07b40f7823302ce501a196c37f065a17144ae432d83e607c48ac835122410c4e01381f303da051c1e240278626009c4c8892e862707cc0f88007284a009c4998929127907162b1856b0ba9009e0e281f303e2001ca128025002e4f140138903128625d2013d3c503e607c400394250e0215d401480250ae25d1c189897b12fa260449496bb130e10d419695cf095e262c28985331fa2264c267871f084254749178027248d0cb64c081f303e2001ca12897b0e02158c2b88623132e269424b89930a3a5472189c0072e8e4f140f981f1284a22bc4e88929124507169e289a101ea07cc0f88007284a009400b80c5065a07144d189a109e205bc29e81dd03e607c40039425062607cc0f7814b0fca267c4bc47e5829a263a278c0f5004a005c06287e4838b07144d189a101ea009400b80c5000e1db427887e5132614cc4c089370a911f960ee870101ae07b40f880ad1e9e1f92278c00703e607c4a12832d924625ea189c70101ae0edc3c281cd10321fc4b5687370ece0a844f482671331071638089a31342077406b800703e607c4a1283b7038a0c4c19689e5148605b429f89a70f0a206427849a783e607bc0a5899f867e0c92196c1f30e02077406b800703e250941db857500521da4a42881d1032367c462939727860cb43c2816b02da278429993ff26810cb6380863303e607bc0f88007284a0edc0a58325065a0cbc3578893133e27a40f981f1000e50944d3431383e607bc0e28701134626840ee80d7000e07c4a1283b70a7a05bc18986330ed2521440e8821103223140e6814b064a0cb419786af11261b6c4f489a7aeba277a189c31309e35ab43b38a56862707cc0f88007284a27943808819101255f44cb41c58e02268c4d081dd01ae07cc0f88007284a0edc0f789a70a7a05bc18989e5139a295c36d876706661accb568821038a073418790ec862705bc29e84ed0e02077406b81f303e2001ca1283b70aea00a43198769290a208440c87b3039a4e5c40493c311c226a44d589bf06260c3c44991d109e2133c8e749ab8e0218cca428819272e23849e188090ed214f406b83b72afa4dec1888978935305bc29e81dd0e02035c0f981f1000e50941db85132ba227544e2831126f5269e4d189a113521c040ee89a1290a20649cb93c3000e07cc0f89425134e27841338992934f26843808633000e26942fe89a69353001c3b689cd14ae29343b383330d661b8429996ad0e56207434b95d8934f129ca5849a58eda53f24d1c0f503e607c4003942513a2009400b80c5115e25f24d0d3c513420e041c2897c934307cc0f88007284a4f1449489d0933f0d64469499593a205b449e4991ae8e248a4c2c0af130124ce9dc8006915f0e144914007800e07b40f88f9d25e506f636c8763321206f4a76431390324e5c41083b701ae07844708313039919763b196ad29ee23ea003c65d0696001a32ec00703de07b412c81f302c60bea1e2c34b05f50afe10a8dee800f4f14003897c853b07cc0f781f121be0d4487440078e02257400393c50aea07b42b1857103de15ac0f8899d12f60afc3b190ed1b3e425c88b829d045e0f1440c898f2bba1ac44cd44f78842261a15fc93312f9001e9e2870103e607c42b4837506e62614368816b02ee19745058973139e294c4ac8331041a001c15f84f70bcf147451142bf90f2200cada8a48800f19744b98985139e0d3c380820d278a282c0f981ed03de07c461790ed20f6437c87493db0bce023c15f87df26663fdc3fd87c105e2001c87d465d83e607c41b981770cba24ba003c007115d263601e95f48cbb4f1432e838f12f91976380898d0cba08344ae498d930a25e232ec1ef03da41fc0f981f121ca0dcc0bb83750da215a41a793c50cb926260ef94ec8cbb25f44ae8993125e0cc428f81df2ace19746eb803b0b163a74678498583e607bc0f8837506e61d44b864977927602b44854975818a248a4afc74d07a1256e0f681ef280d255e0f6802503e2005cca24953867a0c924a7c1f303e225368aa835122390c461ac830f06224faa4a4c6af0659251e3b1989492872434485838111f524d60a382fa92670e0c4bd4929925224bc1c0897a92530dfc1c5893a924b265c502837f13c9246619b85c50a0523a628c88e890ff01cc38448778a66239a3dcc3832d591c0638081ef03e21b3caeb955d270624643dc887703da14e46aa912f1b8921de3a695688f731c040f78025304e1c0436795d703de55740f893830e9a1ee4ab4486b90d623a23dcc7010d9e575c0f7955d03e20ab406887572ada24640e887530a261ee235bc6b710ed1ee60f981f106f6283c4a089d5122227142a0816d03ba285c0f981f106f627541d98a130aea00a40a693ff0f72144443f88e9143524662b187010d9e07bcaae81f12706575c2ba908912325f2c49489251fa124a62b185710c45249638086cf03de55740f893832bae1d342a19568923312c4a4d8d55225e3f42380c5630ae225d448c89a70e0226dc311860b1252)))) (q (q (ReplayFast.packedGroup 6 0x265c4f280ad29be4e1c407443988422484014895103ba28b40038701132e02b4a7a8797272e388c13383a113c91086014843903e207b42108025002e031427b8f75125e240c4c080af1f1113de2108771000e1c942a44421926e13dc00b8025018a15c4012843503da07c47ed89a10a2e261c43b8421132513de0f681ef0cce13da49bc701126e035cc3a8007004a005c062895b125625ac4ae81dd015a04043cb93971c46099c1d0896292b707b40f781f1280e08243338fdb134224bc057954e926f61d40f681ef03e223fca0382090cce256a21cc02903da15c40f781f1126e10e4c3a88ff280e0824c0e895baf963f6c48144398052575421c4937805224dc21cc00703da00942b881f1002e031421c83ac89ef0d2c12d44398ad210e47ce89a11fb6145c27b8992926f001c1cc95d5003e15ac2008025002e031438081f130ea26ac4ad89631256257413380ad1ee5247e47389a0915f3e74530402983da00942b881f1086a44bc48f88af120a243c2b88025086a001c3808029003e005c1d18539293642ac49b92fb141e2754bf78a1a915f15c40128435123e44bc4cb89031302261c4be89a9115e26724d4c701000e0df43b194b92d5a208440d885b11725424a838993089a112c2b489a912f5247e897800707523e7448f8a61993e260252ec1d3310d019603295aa94b3147cab24a57815e4e1a52ac1830dda5704266837694a302b4a5a4a4f943a06d2525c0a10bf209e2524c0d903c202c4a728421148f040439b950f0f2d2916b0e84370bea1cb2521d415036529068fe91fb09a647d251fc5152a3928f6077802c94770dec0ed82a5289128e60e781b30182030c4e24a378e461a2451ad6fb2805000600080090275131608e84c48343012c04981a094634e3c55b46df8aee1b7c2e84a2f8b6261fa435c86b07c5006600c98fe94570064ab04a2980322c02513c0192d05289600c8ca482fb00640be4a218032329a50fc01930ed287600c9526827f006409f4a198032583a50bc0192fc5285600c97f4942700649f14a118032389a504c0192fe5281e00c97ae93fb0064bba49fb80325e224fcc0192c8127c600c942e93db0064a6649e7803256f24f1c0192b7d278600c95a493bb0064a7149db80324fa24ebc01926bd274e00c941e939b00649ba49cb80324e4a4e3c0192649271600c9322805b00640164577803215da4e1c5c32b990d7640e8819100620241ae49bd8dee18524ddc167046526e61758006936f0e9c4ce4979936a25e220dc3ef083526d60f981ef067e506a47bc00706fa1c0413389bf11ee0e7c2b48399127227244da89c091ef001c4df83a1139d23d608d867d181123b647688f5134623da4dac1df0a3e268c1448dd6936707b40f88f4c936335ac6b082371a9526be3a98674935b074c3ae49ab8ac615ac2eb47b98ec61ee2489c38f122526a63b19908934f18cc4fe49a3871e559a4d0c1ed1b89267e2498c4e8c9b1d94bae443d83c219321acc3591d490a9e153843c8e0b010c38244fb8d2213ea4c8d66b1a91262e32098c486cb04ac1b249758b125f6a4a7c58d1b0925260f097bc82ab0554654494387425de249ac0952ad524ce10a8d32924b08546d74923842a37e2477c2151999234e10a8e2e9127085471647e5842a35c23f1c2151b151e1610a8d588c1f085467f45ff842a38c22d9c2151c35169610a8e2a8a6f006414c8701220910f62f9979687bf1a246c741e983d21f8a1acc23b21f90d5e2d99446865b1d9cb8b40fd81fa41ec84a82351d210c4ec10909e862310f47c3429d874a25f20dcc5850c1d009e84290df0462021475440078e0207c40dc829d2a160c44013800712e2001c0138571004a10d485581b91302261c4c9842122ed0c464928311004e0c4c0dc80070ac600942b8949b0956188c4c084350c610c4e0138539000d0c460138007277606e44698313053a1c041db81f303de07c4481899712fa035c31981e10ed2521488b90ed1b3e20641ab83590f0a0c44449814b129225e2189c29d03721c040f8950a853b07cc0f88007284a0a744bd81b9225e248a14ec027000e4fcc38081f303e2001ca12832d13ca24cc4e889d50372009c0128571293614e4255843513b242ac92483df13c106e6013800727e624d447781f303e2001ca12897b0e021f94319864f0626009c1db81ed0ac615c40f786231302250c4a7835506a206e408693bb12fa1da414e8ea9210a35ec89180510462161c2ff895d0b4a09742dd9336837300640f981f1000e509449a897b129e0d444c085710ac61f943278623004e15d42b581b90a6e262c65683e51ee244ec2269130929f24d44c085710ac61f94327862303e6253c4c583e523ba635c7ca494f9286158c3f2864f03e607c40039425126a25ec18981ed03de15ac0869093053a270c4ae85d104b9250e0f981f1000e509449a894f12f524d63f2864f124b07b42b1857103e22492494c1ed03e24212492c62325e51f960f981f1000e50943f293b912491f96189832d804e5dfc00341b983724c1447343138fca24a4196837f06262572196c9330fca0cb400380270e0200942b8949b095227c4249843513ee42ac500951d0a2a27ea494c9330fca1c044948935128627024b8c4a9293524d619f89350fca07cc0f8914c926b009c0f981ed065e24d24a1c20d0539) (q (ReplayFast.packedGroup 6 0x77c38089071216099c0b6814b01ba036c0cf81cd01661e043fe87d30eee1f040f782950576588c100854f05820c2c856830921cd0c2e0b88007073a249c4818701120e242c13381f10e42449215dc171073a249c4818701120e242c1338928852b07b40f781f10bfa0a3c83c89b306121e3410d41cd9e923dac0ca8133007e046cc2a87771ef21f04bb1419f8e02052c06d80dd039605c4003839d124e0e9c48183ab11f6241c485816d04ce24340ef8025002e031447587ed06fa07b40f181f1065e0bac19e83c31212206c1ae87e705720aec0cf8f49033606547bd8295007e509c98e419f82e20e74493800712060eac47d80b71221052e3f6834b02e2001c1ce8927075623ec483890b02da0e9c48185170e02099c48681df076e07cc0f781f1029624240cf90e11afa449c18681cc833f1c041db81ef03e2067c0e6830f0616438a0cfc1ef03e235a41848d7e829705c4003839d124e0eac47d8907121605b41d389030a2e24340ef8701076e07cc0f783251236052c29f81cc82e30e7438080d70fda001c1be8025002e05c41d3890707560314210819f125e158c4a084a329c9158e00383ab0ece25521f9c26701ae1fc44108620833f1fb41ce800702e20e9c48383ab004a005c062842106fa15d42b185710ad6067c1f988212d5a1d9c4cd43f3920e25ec0b68007074e0eac1ad80290bce0fcc4cb45e78ed612a44c287b3000e0df40cd85db8a2615220cfc7ed073a001c0b883a7120e0eac0128017018a108438080ad033e176c410879f2d1a128c4ea45db800e0df4b56876713d1067e056800702e20eac0128017018a1c040f8819e88430d6c38080d7076e07cc0f781f10746265449e89d1015a099c28b8ce71ed63d6c0e6830f0296254c4e0435b83c2077449e4171873a001c0b881e103ba282c1d2895882e30e74003817113d615a41cf839914a625640b7899d015a282c003837d084220843d9835a8843001c1be96ad0ece297a1adc5e7033505c61ce899d0e02035c3f68029000e099c1ad816d02e2256452983a51416176c21087970c524e5c40f862185421cdcc4845db920a2672210d6790e02124c21094f486b71c0413380d7000e0df40f8851706b61cfc3f195490952296a1adc701076e07cc0f781cd02960d6c4a989ce86b707bc0f8835b06160c3c1a590e28a2f1c04133800706fa1fc440782a10e7a537a1adc00706fa1c041db81f303de07c41ad90e1101e0734186834b224d0e8e00389b712f90a7614e8006873b1fb41ce83a312421bc438080070ac615c40f889030c4218244ab9123073e099c48543a38a2e1bc4aea8911225e216a1cec5170de244bc40585db10b60e8c252839c90b73e7400380250ae23f4421b85692cf20eb22edc6f11f3a00a42ed87732689176e00387010746176c25283a510b5202e3788f9d225e268228bc4930052202c25483a3000e145c42d83a5073b1c04319800706fa24144be839d1301216e00383f30732216a28bc5170e01216e380892f28c624ea1f9c90512fa26041f9892e90171bc40f681f1120644bc48747ed92ba1c0400381f303da07bc0f889b512c21fb4495839f028e258c1339001210a437c889811b061261bc88a858b05d644923f6c9b512c2202c4b9895d11fe001c38081f3004a07bc0f88017030e02b406287ed07320d244b182671ed63d6c1848f6c9017257447f8701000e00940f88017120e0eac4b180c5073624aa3f6c1870de2001c4b283ad134615a44b746db8e0223fc10689088da311848c8465983c25f3227bc4031e010fce3b4800706fa1c0425280af29710e8e4828996805300a41d1849d0946283a1d4cf9d13410e8e48a8029092a24421cec60728d100a61ce80290c9e00940f685630ae207c43108435225e22bc2588f74873b1c0432c80d7005213dc00383a307520e744a2892f1276099c9e187f110b651b44a543a38e02196406b80290c66001c1be81ed03e20e8c4fb94692bb60fcc4c343a38e02196406b802909ee18cc003837d074624f43b494692bb65ab4410885b28fa11344a043a38de21c0406b80290c66001c1be81ed03e20e8c3b494692bb65ab42fe80a510423f6c42d947d089a260232cc0290c9e241448144f78e020a640148025003e03cc27b8877122a242c481816d0e0218cc003837d28c6099c493973f1c461db420f87ed272e202c40c88a706be62b439986d10db6243432c891d077217f4299850907be1c9a43bc02909ee21dc4c3898503ba1c0406b81010f2e214ca36898e90ef077438080d7015a4ec4a7a89d90f2e214ca3689de89ef1c0401484f710ee035c0c38633000e0df40128017018a24dc4ce839d12fa51a4aed85fd015e268249bc02909ee21dc0ee87010ad202b4a7a879710a6241c5198a532a12288a43bc187000e0df438081ed004a07c400b8927073a0314481890d07e252ca27bc569005213dc38080290a2f18cc06b85db2aaa260227bc761000e0df4380891d12061b5c28f8609277e4d2a21cc97b0ad2264a210c0b114450e8e003837d0e0227dc50583a313a225f4133973f1c46107c3f690ab101652a450040298052108421c8a5b124225440ee8701000e0df427b8a4d0ad2279436c816d132e02b4a6f972129e913de49089510e02035c003837d02de1b5c28f84f7140a1d8c528899689ef001c1be87010732) (ReplayFast.packedGroup 6 0xcf4b0f4903a6aa5a52480c2270b6e647a167c04500b60b3a47fc15d03b50b3ea3c80950aca0b3c13a48fb8b4e430a47cc58f2c92174247bc15d11e35c1c064488ba81215da167c007005a08ac0bd82cf111523b6008804b30e208aa475ca1d03b51bf637b86fd230522be53e8a7b06662a22453d80d236921de389967c90e7427c7c4828b22f121a60ec811090b7289c284480f8e961d5c339480b865616ac2e84805b006467a3ffd0a3223e0a0c8e147f1a2d6063c7bf47ed8b165a3a3f1d59b22dd1f6e3b886728faf0a3c2f18c8087bb0f641ee91988f87178c92747b9a136446c1408f848f6f3e2484f828122391dfe3b995928db74de42d585d68daf17943ed465d8fae0f2a15dc11d031e00e415d87a3027918de08896890262278a31ac17f02f600b2310c58f2c0911067c191890882461a2f3d4db30926052277c2070c4d11dea9b9809235610ec8c84353b0262fd218ac4ad2689047e358876708ee13bca608333029a18dc31a887310d2201441188c1062a5f04acc86cd0cfa047c1a985c11811169e1de932e8aeb0de426845698b5a5b4a2b1c143029214da2b0c0e503b50e6619f97ce80530e6401445178b1e5c42277c541076a1eda1aec52506b912162c696f888e70124c714439887211cc83684df208511ce26984d5209510e6834907286370ee418e831b2f260f32210d0a9239208fc76843f1886a10cc2fa850c879f471c8c88415080e3b3cc24919e87873e3c7c18415080e3964c248f8487531d5c2da93c908010e8e356839d0d0a1a1c331866b0eb90e76c3186ac83fb161c0fe439b9e4260021aec75f2e6d0d6e0b686d909090cee0328400861f371c356430d80b6093ca4f430b8b4e223a161c67d061257a499c8d308583008c13d42bb9062217c6c142b9806a08ec60b429d823607e214ac283185909a62c59370841f170c2e38ac4841b15fc02083ea83f34d440208c0083ef1fdc2c694d52df1078e19b8c10839b011406481bd803602120cfc4ef09ae31820b8c56d0abe188a0a5c3ab036d03ee008963a81bb133c34486dd0e55036e1dd876d0dc628ba059c0d90f8502ae67a89b080530cec48097870e920f3a013c16730b9009633e85830df2179435288b526661fd46a6401f8b12137c22d86f70efe235200bc0dd0166052c00381ed004a07bc0f880170052007c0558399074a24ec0628977069254b47ae822f2579007e059822d003e07b40f781f1002e009a055c0290296036c05580a501620ea2055c029037a1c0413480dd01b602ac0b880fb033d06f6059870103e607bc0de90e8833f00a40598701000e07b401281ef03e2005c0cf80c503563fdc0dec20d136a23da0cfcf4b1eba3cec11782e9257905c601480dd0166001c0f6802503de07c400b8171073e03147a58f5d1f2608bc17592bc82e31c040f789d1136a26fc617820d137243ea07dc11b01661c0400381ed004a078c0f780170cfa0b0c3fe87ff0f5203ec06281b1030e04dc00281f709c6428a07dcf4b1eba07e410787be8157001c47888f90ad20e7c476402981ba052c06d802908da001c1be81f303e226744bd8439073e0e64497835b12fa268c28f816f0ec6197405780ab13ea208440d883d1172524ca0689130f0613746ca911281bb07c438080b3029603740128017030e03141cd800701b60d3c1d681ef01f608341a490eb066a266207dc1f10e02052c06e8025002e061c062839b12f10376059870103da07bc0f880dd01f6099c86f9085041a08bc88a89b50692270207dc29d125d0376059814b02e21c0406b81e1033e029407d86290f3e207c1f987b901b905c638081ed03e201ac0b8820d046206f20b8c0070e0207cc0f681ef03e2437c874907b1d26099c4dc82e902e225e20cfc00701b60d3c1e083ad01661c040f981ed03de07c40cf90df21d241ec133814712f23fdc61782b913721c0c87d419f81661c040f681f1041a067c0ded08504ce25e20cfc0b30e0208340a581e101b6001c1be822f078620644048007069e0f041d6837d0e0207b40f889b5028e25e44e7826707e255f40de89c90a265cea0b8d0fb1fee0ae4381414b8296036c493800706fa1c040f6802503e2005c4818267121615a41cf8399123a23ec062890d0dae147c1f88988829702cc11681ef03e205c206dc0db0166001c38081ef03e2241c1d5892f1276099c86f820d136a24e206dc0b3000e0df40f6802503de005c0c383a7120e03142b080db02da2654485897b12ee052ca968f5d0c5208bc23940db816608b438081ef03e2241c06d89031216099c0b8d0df136a1b6a06dc6f1000e0e9c48380db0f3e00940c38017018a02cc38081ed03de07c406b814b073626147a594a71eb9052e38080d7004a061c00b80c5016607b40f7897b12ee54b498882311eb9036e0128187002e0314059800706fa1c040f681ef1042036c06b80dd2a5a02b428b8f5d13a208bc1e140dd800e0df41d183c3066225e206dc821101e001c1be87011206243406d890a8167001c1be8701073a05c449383a7120e0eac486890b11f6240c0ef816d0166203c41080dba8d6537a059c171073a249c483890b0f66036c05982b9136a242206dc171073a249c4818701120e242c13381f303e2444a059c1e302e20e74493800712060eac47d81f103da07cc1be88eb004a005c06283a7121a))) (q (ReplayFast.packedGroup 6 0x4462610c38b07220e146104def9b4632f4537c4151b6d2456c759577012a24545374dd7812a57c4b3995b29b8f09dc13a85652ef936be3b587289b3f051c4f64d859af20a1c6dd4a7994f20a447144d7d9f1e3e0c2038f849ab33e3c14891c69253104c8bc40198032020cc0a8019010635f203cc41522e5006600c8667010617344b1835280330064126943b00f24bcc6ac8d8487533a442099098803336140418079000e098c12c85cf0b9a367c33386650cbe0064bb38daf043e24a454983290bda0ea26d7d61f17e9367e04182630b9a173c12c807925e6367c6d7821d1496630c6e2d3af17e936be979953f17ea4ebcb0f98c32aae5534a0b4d9f8106096425693af00f23624714828d1b173a4484d8409213136268ba8ebf081245ca6c2c0790106045419186671afb12b46b0825c9af7429484d8407213123b69aa88ed2c224f62167c8ed0ce1049e09382ce93fb45fc208917293c335e413f8d4891f710148ba44f1aafe13c41458285210923b69aa930e91c757ec6be432391c6425c7c0828f23010c5680e94af202501e603c808305ce0bcca6595fc80f3020cbd183230b9a01e4b2388fa80f3020c476811301c60c8c4b197672e0e54fc2e6807928fe0c543a589e091db1734041832300f251fc47643a987522fd218ad7672a7e258c78b975f062a265c5fa427d8ed609f2191c07928fe0c8c04194bd022a038c07086670cd227f412e8263068a35ea6c1c76b00fe19d26bfc5e70ce935f66bc958119d135ee1058d6b0456643cbc8443b8882114c21d8f869ae344647c18289232127f60f6834b040a27f26a0c9e3021d0c8e191983a94f33e142048e58864701e47ed966d2e650a9e88a916f05123dfa03cc2a700f24e44abb4079b0760a9c03c824b287629e20bfc0411fd901e66b88079022a09842568d6080f34e4403c8d71054e53bc191825b074205fa191c5ef2e4a0da4afd81f106465d94549822b322a5e42549c3291a821d2c3ab931a86470da4afd86690cc25e443ae8323152535c615385ef0b9a591c32f8115049e63b4b989618854f4e441534d69a7f62fd26b0d3af2b590a9e6ac961924da07541534d59aeaa49b26a0c6b9065134ce35c94ba9a630d2c18049358b1e189a2bcc5ab0b5e24d42bc4ccd82c63332692c1d7011a0b9c686d66d02d124d649a938299ff075430c82b299eb0274b6343cd877e0f34009801b0046628c5154c01a82a61c460041f989ca07e2673c5fb0aed33360b28258995b300412c4ca9813a09ea43cc8c510f1329e1dc8876994b041c47f4c4fadbe54fa43bc58f2a96175c43b8626989b1d943664c199dbe478420491dc982316242c6953921b930362c8870f30f9302604b8490980b05644b24c018b5e430a580c14913f923ee1a580832ece258cb838113181a532a476c1090696096410588ed1ad642dc47d49e186965dcc12c90c311da278257bc58f311e593c38e871330f9286e0d08a1a95db0b141d64aada0aa102474446e78dd61b9a553d66d12c6604a4c7c107008a279c060898e954b4d64a694a93aaea25ecafd942c94f71dac52d417fa6aa3e742cb8d41139205fa53cd57501c25862530c43b1f990da62fb836886f71bb4b6d417f85b60dec0bf817b1411297e0d297072c6a5cd252dca2f08050da61b4827694a71a349ff4a4d8ed655124d7c749135d28ee1a08262946701942014a2da812430a511c6b31899286e08481da941f5c2c26445638ac61f52505c61b0ed6187438986b90eb928161628a3a9403017c11449278036249a4efc9df1cc610547e249f780ca0ffa4f5c56727fd27a614c8701077e1d7415986b90b6e08a24f2d4090451277e7d78fb9081e39824ecca790d3629da4eac98525dd27462708438939f10e4272910e939317ac373c6e70aed249e0088926938b1054207926124d2135493149c195322ac41998a92937f15944c349b9a0ea412420a8e88936f0134b5149b389b613947f049b18d1a363a4d4cf3f1e8e13647a149a1af7e417a4cecf3f1e8a11147a0436786ce06941d6499b93361384271920c9337481c272922a9333137c8184997945e10024cad053208a102474249938b2e34f235cc6bb0d7215da4c7c9c503b5143e0be850e931317d43ae49878ada1af24c2c4e509c64a2a4c0d8f1055d25f62f7857692f70d9c04e93e692f3165c3134977827e1cb24b9c1d50ac605a24b7cee323ea10248fb496b80fe5d6a4b2d7070199258e0ec8112813302640794961831e63ba4adc74f0eb619ba4acc4792731255e71a813c92ab3ccc4a9d6b91e1a101c78c402ba15e254c0158eae92a7101c2048eb492a3189c36e857692973fa420a8fba928b1dc4337490f82b2076a25ec4bd121e48b249ed8331f4124ee2f4991d0c4d24e633b8fd0926f16dcca1492b800e1dac50a866e9253082c6b5868f064217a42bb4927803a287a490d54b04f524760e881b69237069c0ed4019800e039448d8018917f22fc1c6838b1639246e320947f2a7e5414c75491581ca030c4e2958a917f31241c88afe824f1904b3b8045143e0efc00398eb2a4a05ec4e38127117e0ddc3a4867492276274347830292232a9454f869b154d222e2ca888b0c4d243e92084151de124362c785af049e175a445c61d0ed621ec385888a92170394a058a1f02f6169a484c7153139241e0ad9706920b) (q (ReplayFast.packedGroup 6 0x5ec1168353273e60ea1a9c4af149a05ec4c88c4f2ebe1dc4b3e8352989f05ec5268667022a197c116866513225d9cb83953f285259f42d5954b0b1e21dcbc5893512761c2c0db83031c7250f2617d83d177529360bd822d185e3b8c1cd8a4d189e57140a9987105c20ca2627c22d02f638b4a3f864101ca043c9ce9677009a313a716c2251c5a088a771c33f185e05ec1168ea7a63256b2627cee9019930be0bd822d280e12bc7894a4da8a229324add39f27465af44ad4a4dad7a61044adc04f02d105ee00c817b07720ef44f481671b3505ee0bd807f24da256c0bd822d285216ac79049ab86020e84168495b82f61dac11689ab12b607bcaf08e410cea19bc30e861b1116059c526875d0e265ad2526c1ef0ea21ae49b249abb08e29320bdc07d00ee08b44d58c2f061a552cc51947f01ca05ec2d34c2f935608b4720990a935700640b383d313560ef44f48d9a935705744ad80771dc60f4c116954b135659b4a1d807d0032313c4f48ea7145204340858667185e076c7709302989f05740b1822d12b626acb3686db065616442c7880f0216313c1824ee399664f624add43b00fa01dc116801902ce0f4c7718233021a042c0f69847019e256cae2855d26f227a461793031dc223fa799c09f086530be6178bac9e574be41134f21b23a573a78cd6ed17e93c5e06080c300593c4e338945102293bee1c78bc49d4f5acc7539162985f2e346178b9a9dc708b477186709dd3156c2ae98a12dca562c13d4ee38466165cbb54ea9a2c6459c753c40522c138ee0ef83ca9c6b2b6c1c78bd897570e045d54dd78dc636ba661c7530e5932de27284dd24652e860a481430059279e6b589e7046a08bc65b49e99d4e2ed41988ba093cf35ac66182311a9524a64f388fe922b082c11289019ad65022375c5650ada1af43754313945e28ca0d5c7490ea619b200cc019062606ac2cb84af2ed523ee9aa8ebc91db30741c28afe895b49e49f08fb683570c4c00c88ed0356199ca1482cf8b5a2fd20d5c8fb11da0c4c256861d0c361dac16781ab000e00644808661021224a4a3f962d122a1b8c00889e8925355dcc0d892904fe446420a8ea89253426420a8e90920323b4c0a48fb862623b40d58ebf22e623ec47681ab00f123b618984ad0c3a1dac1678019021a240447689e11252197ca1485ab184324ecae749298ed6243633a863f0bcd23b61678901021a06ac8bc88ed22e61044c0d48fb8cce24a2256c019095a0c4c9aa942891db0c4c33381ab22e645e465988fa895b0b3c4768c21121a12b4ad64c21859e0c4c47681ab00f227849aa8ee32b592436c0a88ed859e0c4c08688ec92030b3c08681ab062655dc093943a859f60ec18981ab09e2006448682cf062618743b581ab09e217bc47180191c6a19840858dd700b6308437189e91201308661093e69baf06ac278831311c60b3c3b58e35021617bca1d8dd6859f0c4c0d584f1003224342579907059d2436333890c9c6b0c4c2f7944f1c692436486943b1c75271e0be850a8577135c15d40a3839e028c4e34ee786fe0e2c5794ee3862628cc20183fd2b1e630c0bc961c86df0dbc09582d084df09bc0464eaf8dda3aba770c17d319525b61e2896c8c6f5d9431b431188ae0c42761c2c52e813af620095ac87370e6cad34c95b13a1ab20d5cc95035612bcc0a4eb580823ce2757d3ff0a213a96c26921b08a63e7a720c6413089329e8548281224932561898c950cc206acc254c95895e06acc444c4f80fa4e2472088fe9453427c878822f22cd06ae0d583130b1e00649bb4869a74e3b020d5c3130cca0064653831310d228a40d580a500321994046887694530c4c3338665003228a44b18876945321a41898667189e5d1c71c958f0e4a02943328019020e28a432285a710ee190c64a8d9a9d3b3e0c84c8281223121a6189866710d2199400c8876862712bc18986709d2704dc00283e523ad2af601a95c293ab13844ea4abb958a2aec1998abc9d173ba4745841708264822747c55b0aca5e0c0674e8b9dca10447764e8985060a3c7bb4e4180ee279c31a83ac9bf3156c2b386ac9baf09e4610c09d11fd2bc62b0944a900b056c0ed4313803212bc720939f15e220141894b05905e4d42189c3132cb6104c6eb480582ce0f4c57880191c824e7c6fc84af2ebe2014582967c900b2bc400c8e41273e12bc1898b05268a5a5440284051bad2c167208019273e4bc46fc84af28fe0c3402289ab0e964de44c780cd0c86025c23b4af18032552c720939128f1242e022890a954f17dc13b438798422a9c578838716093a161438f709cc7014c02891009c9317dc3ae4e41895e0454b368fdb00324e4471dd54b1c6b5cc40884e339eae0a248484e3199d236ec1478d489c5f0ff41ff8e2d8ab65942715c9df00560a244aa4e27882a3b3a03cd17f00f23afa711d11522de0a1c8af4e1b9efe45bc148915e9c1f4bd4bfe93ec9baf60148c844ad812a042425698ab1bae09e40088565080137fe84b917f047e3afa6fdc8051c5260142048ec29bf335e46dd82831a9135a62d586bc943f1024762417b813a09ec13c817b0c82287a57dd8a104ed2a9e1bf838d15f5006625780832ece54fc4b18f1700322a9c2cb8df90c4e17b4c618d69302937e600c84af01065b9a553c019095e020c33885cd154e2fd26f8cf83050a) (ReplayFast.packedGroup 6 0x298e05b80b114c50ad632582b49cbb004406542b581e20ad272ace5d1caa090411a8f649f9716bcc6a4fc98eba28bc35e4fc78d720c9a7e2d19122e60a447c14fc19d823b4473a829d1d753e86bb493f69ebf3b3c748828f1cb139767d08e5d04723d7a7dfd6dd18711a9eb8182d08d430614032454f8d4e153c3504a598c121d8452c4ea58c12195a615d6d72d31115e22b8ea5240530764fc8488964f30ac5938c49071230727cccf9908053ed67eb899f933e3ed2615cb27071e0e046154fb5a42a4a2c22c8fb69f5719b49db979e9ef73fc485a401980323dea7d4c17d1e6522fe45f8bd117620e3c5694d65ad4a35927cecf9d1f6e064479f4f9d832606348224f9b9ba6080a7ccd3cf145d3de669a93289e9b17b4b194c518bb2536a288c17d0a2126be387967c887306940ed417b82f610e427189ae909f4c1c4278f4d08863e6a4d0cc511ef126764ce89a1089a117c81f4f91a022134c80c4b6ba2662dac2e18b6c9eab262421b46d19eaa3e0c368918c9eab3d5422d845d1f213d568e1845f1f1935968598d651ea93c4626d81f69b3f5b447888d9e931317c44c44f95b07a13e49d54f8789f2132a71cce39008200f479d4f4f9e9e292a7bdcf892346112c8d84f4da60e3e5a6e9c0431e9931462e48dd318a13de66e98b609e235b4478884e125d93dde23c96272d2924e6ac189389eb7376469a41fb842e3d340fd48979eb6463c8e4901d112e45627b9cd1d1b323dbe272829c9edb13f4267436b86d659841684f6ba8b64fbc8474f698d7652827adc2371eaf43a48778ff7112e43ea7a7d5830ced2bb61828aed06013ad601e8eb49e9b00ec01f8f3e9e93405c27191b69e8f150cc1e4f439a6a3764b174f39a306403c27291729e43292c7ed4f13a2e2403427291609dd33ba477582372f493bae7fb90ef09b643ca774d161201a136c8b44b2795ea2c741c18afe8bab163c2ea85652779083e1078b270b922b0a771c30531e60bea770c9db056538e67c18039202138b67c790a5051645fa6e9c5c70b862d8a6cfd29109c64a222e2cb0f0b8a2c4215dd1691efe45948b582bb201931d65878c75071e30e26c1c56d2db129468c78393214929261c58a50893312645244a21800e288200cc49300310d4e1a5835292d700444b542958b0e0a5251cc0071471225e272889693871d944e14a2babae28aa14bc391052d35fe24d986a939b1394c4247918d9e2732349c7911b350e660a9839886df1a4c1b746cf8d9e005a673c61d0c36004400b85769203082c48049f583ba27d264bc033192d324e26e95c899030efcb6749678716259a610c5192ea12d3e1478c80942b001c50a4b358236424a140cfed20020a0479d4b2b97c2324c5ae4441987630f434d8c32887710ec22091a3088e3e22578ce3517692a4e84c9191051e3e0a530cfed203e0a3c79d431b8022005c18d41e383c62ff419a8c46949b01140de80c694770c041b28304837b004c0de49e7867e0bf24e8c6630cd626b24e7c45b23610c4600389dd036500661888018935f135c4e8928692b7256c7c894711f11256e4ad918908be46d24adc45908a64642256c4ad22cd24de00d822683e70c9419581f30d7112b68b7845122c1115e75284ad08ae3e5a485cb7b169e2d7a44ac445242d201677081da8f2335ac1178d488ee736ec22f8ce88c33001c4f1456196060cd457344afa1da08dc8bf44ad9d4a481a1e6c08d12250d9e2b685f71ad21d7218dc9d319cd092e1258e65088a39ba125c45f088e3c72118cecb21ea08c4851417ba21e273ca19843880ff2fec5f08c35188230c200cc4ad27c22982008c4af00fe0c6c008801906ce2d043b584af1ba6092c0bd8d7e86cf006403f83d300222cc41d8895d0ec612bc9c8877104962caca4c8b3f166e2ce40a98b351afe1a6c29f86b10c7216ecaa5889515261b643c8424b8022006403f83d3166260d4257824a86a7020cbb98d9e849701fc125831b81065dcc13ec11301c2038c58094ca849712bc00880190ee2092c03f94992d8a2aa48b1424b895e06863b8890c824f3bac90340e5880e489a066c10b03b501fe257807f041635ac18d80cd049609341a281132a7e19c44d780e52f22645486140cd80fe0c6c1058d6b024e16bc30c949f0ac20334a3f86412d12024caa5890b2c59049e03f831b024e1dacc8081a0824f01fc13e8671041635ac1a9947f01ca044c088812706ce20121a9c07f06360cfc111427d80fe1dcc18d827d049609141268a3b29c254fc1ab94ea8637082c6b5805b2a7e4be213ed5030ee601fc0f781a1126e51fc32080e5289e0c6c1e641a1841635aca25949f135e502203fc77f095e06843b5943b0022006419f834b04fa01fc6c18b2d16562cc459f86b30ece2ccca4c9429166a16ac31c8dc3165e573cc6085132ff22cea0d0c4af034216ec197801100320cfc1a58b2d16822cfc3af86b30ee2526459c90b12c4a2cd20d0c34b0ee252646bf417b803200444ae954b077a01fc3b5827d26361ae46104011845a05ec526835312b6279c57885af002261c42b081a12d411586c7392f90ac2089a578c17b06a608b4526895b07a60064c1489e902a60cac36d87570b1e49b2066c20b1ad654fc5784011949a05ec11698a327ee004400d80e328fe043c0668ee928410d4e19f8352989f1dac3964353949a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60fc7c1844f1f1141b60e881b2a0d7427c8d9823f1d8d41a685191c1047e3b2a829c09b1a7128f60758a3c81531d3405444718e9611c26f0d43f1bc14146b19906c89f713ec7e0831309fa5eb20d1c1a303b5411e2d5991c9feb162cb0682029fcf59f49fa4fdd93961caa7eac6e12dd13ef67288ee71f3a1054837818d1fc53e8e4a7858b0b024a4279ac68d28093b9e77c9235082a495272ad2e71ca924fe8ec9137250224fc9374e55a50613549484b258a42148c28a8b248d234bb494484d925bd0de686d8f0709aa3c3a1bac37909a20dd41b986912df52efe096978c973702bc07f4b3b86f214ea577c5ed319515d62ba9606900b17b423e88049487111c22f92cc93670b14761875106e917d62fa938e925727740b445f7834e5cd21e9d3d11e1a1184730436d9fea50c483584d9208d0b0679a92b324d2103c94841ab8bee0db4160972e81fb06ac1e980fd0756051ca098a43125618744d9985292570f4c0d583ab01fa24aa55dcb9b177a2e944358bbe83570f4c0a3816901fa2aec0d58ca32ce656b255dd3552da656b20d5c8bd02d2054407e87710a8606aa4d9c261273926a64d4890b93665ddc7de45618ac22aea0f1c1e312150f4e59d8e5d01fa004400b83d31dce187430d8f2115de0984c188e550c86242c7d1905115753f060e881d906253b9e07e8b3b1dce03f4bf04ee78ed6004400b978f0cde285c9b74eaf9dce5fac57e4e8f830637641658eae967703f413083d31cba004457784a90a863954c188b3b20fe1b4272ac2611d1a395484690531d1e0f945348fd495df03f4c0a45618ac20cdc1988aee8d433e6400d801d0d413e8e4f48a6d015a2aea59dcb5d16de2afc59d86429d1f190c834987096770e3ca0d987106560b7425e4b2f8bca178c8964a7988f2118a4d7d55d2f290f76240833a859f26bca3d4205a31a3b2c204919a81fb03f4be781d7059e19ac3318667039e3f5c1e995972f9e075c1cc814f040a0e7cb9783ab039e3f5c0a381510a86294c82a81b5165e4eac180890b1412021c04b8a1f07ba3f02102d7cf028e150ca0840fd840a2cec16783d30cce050c0a48a2b1cba03f417982dd04b2506caa589e902b23f6c718909081fb29e472e82cf040a2cec1e986670022150c747941b05c203f412c8a6b15722cdcbb88b329d1f1b4463c4d8987ca31e253cce5d059e08140a1814914562cec1e9866700223f9c74785cd14f2284e25483fc86d351e49794205859e532c9a188bd16760f4c33386630cd6004472e8369040a0bd416d941b0952150c5548169029e294c0bd90ab14d23e1436898a4840b0044167866b0cce0f4c59d94cb268639741b48593117a198c00b8fa31d1e1734102857730e205a47ee8367142529e67e28a791b113a3e2c986db0bae27a47478e0e86d322f412c954b215a0da42c883012e4a3f6cc3889e886d31b6c2eb89e92cfa0da47ed50ad86460c144f485910db52cee59d82ce9e9b01940ed833b01d600b2167c2cf0b9a42b4008801717ea42c432f8665215e42cc8218f4d0a9142ce487833b00ca03ac58050b197ea1dc49a28aa8a15b0b3c2e68bf52da605a24bbc76b142a19ca3f1c76b12ed0b3e3f18593059e175a790c6b926f11f8e7908143029228ac0a3825901fa004406587e29e43532c9a1825901fa42b43f1c7e30cbe1994c8b8bf48fc70f4c4ad880f16664de479087e2a15b004406597cf02a242b2857cda31b5a104c65e50adabce2fd2855cb9f179e0ccc5d85097828e290a7eec8bd1f463f720fec61526da07f2597cb2f03c54246b988aa4a1135c1ca5b507fa6aa0ff4ad64bdf880628cc00d8184893f25544ef846108be48fa234c3fd07fe15945ef4463893e118c234507b89be1bdc46a4b3b89522cea4bbc011002e25da83ccb7b14e62d7cbec8b74a0eb39f44ad4a1f9c521cec8c38a1f232939f62a186d096772aa4acb4b39880a39f2597d02f1d0608d47fd46b7965a2d045978b3716761adc59c506d88fa076a60ec48d183a03bc2014a7190de4c4a531ca63157e02b4538505fa306460437b917ca06726249c04f1b880a3c6a05ec0bd1ee940b62f2905e992f3e3c20a8e589813024460448d5a0da23521eec3dd053a43bc8c58c9720210a76204901323420a748a94ee59cba3f6a4cdd01f20020a2479d4999933640b44cc90329c9357fc724962c893f482424f8ee4a0e717946e74997813610da0d5c1ab1e024edc4cb40bd9942104c05e40a3864e0c9435c81d50bda028a833c09b03b53e8e347989d05fd3e7e484870b145e339a7cbcf971f3e117422f92289f3f3e8c22d8f9e992f047464b4895a0e6419c22d8894a0e7482c9148443243141b69ab81b8935726ac18250698c860b84a0d5067a40e11249005061ae0e031a7cbd20b240e11847cb505f8b0e58c410150598d1a132282ad89d10c50bf617e96450609414e760823521dd28ae3208a2aa097508436d5043b0222aa280cd60103fd27a64f498369ffb171c5ea4b09ad5e2cf2534cb09016e02c45344b09961202b454f4ff7888646aa795c9011e553fc60d680ca86574ebc1954fe7a5e64cf41914fe1880661e4b4847e38fc6327c3214fdd8aee35a44c44a6d94da29da7ebc5ad14653f565e7833717613f4e1f28b329f9f123c077949e9f9b427c763823b22cd3d96b3e857686570ff4b3985b50655) (ReplayFast.packedGroup 6 0x1b448298dca927f176418781e322d9141e248809f0a0e26b245ecb4d1685180e89091c922b2463c8e3901d09ca0092186d2931e6e102495a41d9899a0c02089c1ef06190336008811301061764066815d0c0607440ec90eb29b522566aa8fda8c07044c00880830bb20334301976b0ab6610a301c0cd02220294089816302ba01f47fe430fb05a5ed2186c1ed04662572066c11301060334c238473021a058c00896bb0a863122066c113010600442ec8113021a059c04180112d7637741868735061e07bcaf08011021a150cb5d815d00fa01dc0668fa91b964652187c2332d8a4672186c11302160434b5d8ddd0a86059c0b1815d010601f403b80110be60334186823303de27c47d497ad1b965fdc5b591ff21664702186cb75210e60f41ef97a521662dac1f2901084fb32b41314113861a2c0413e811312c65d9ca65804b12c909f6580801104fa1764ac784ab191d0c36186827d00221764c0a430d802209f42ec8b01065e563c25583ff004d09f61a5977304fa0d2c9f28e4900220c342c985d10b5a332458081090492636c36794790c460d2cbb98f210c060c3c0ac814305e60b84bdc8a090126025cb8383731b46150c5188d8911290c3e5808e4906960044c6d830d0492164c66497731e42188c08486cf28f217442d68603009a22f4a0a8a190956151c2a180971b1e142c51891f705ea0b8c187889518f20f94318893f0a2a148c56b4895912a3abc4b74a31977642ac44a4603809a5dcc301815902860bccbdc8a092e0e36146ce46038212004445e9415143212ac2a180971b1e142cbfb90b523fe225430196ea861b0d2c9f2834b04b2082c6b58b01061a268e0258c04861b3924008834b04b216bc2e885912c8e3324c6d8b01014a05a458d830d0602053cb6989ab31d2150c26682d102f643245188dfb134539261a58cdb04c135168bd917d22e635148bb4cdb9b9256b2580c10f01ce038c0088b010bb2323e1ff95ac9603043c07180e12d7a0d2c0b4977316013126c1e86d123fd304e38687171f912f4638587151f910dc64d683711c912f2e6248c130666323a4d1cbd117622f2c4d18ad29807300c632833318652dd65ba8b7b16f235fc5b84c1198224ea2620ccdb26912da60f7806700592d365b28b4d18822da28ffcc5718c6317c6bf8c64a063481c3f49030a3ef05a445e817b029e47da8fec09f0869141e2838436a3ef363cbb68a52a3eb1b84b8550cf81da433a6c9cd9323ea4a442c1928ea3eb15ec2be92928f174264760878b21dd413e204904ea3e31d3caa051e9a03a105473a51e18b06185c9ab9350a3af09fc146913aa39f59bcad651bf88b623ca8d5d1ab1dba104476a51ab882e104c8ed4ffd811a259239ad6a90e6a3ff28d2d5a922dd450e96d914325b24794012924ca33714047994fe983da35027f1c25d03de350271ace351f723fa422d8fe29c6b38d4947845d25d538d6230845f25112ca671a838d07162ca2374d58b05a606dc0b9833f05a11426ae093ef04f61ba42844e9f8b861d02744c6252c963f72719ce9f1c663a2474f5195977a2f0c5e08d7f1771460e0ba9305137e3d52098c1d5026228f28c0c44f2321453e9558e0e9f771bac2bb4e859d0a3eea8a6cf3708b63cc28a4cedf08b63b6a82dc45b088a416a3b7cf0d1e06113473045818ede42642c0918ea28f5b2485249e193c2367289ec21d2ab943d68b990f5223144ce02588f087e30fc4285512f89be134c8df512da8ba280415751279d8203e47c1512381ae037c5404a2396622cb455c8b4114462cfa88fc5eb1f91446e3468fc8a0f35fdc85a9078a22f165464a511587ae0f6492e511189ae4812887d1b3213e08f48b34ee1920208aa72ad1b909b24712348ce550d213096c7c830498030e24612430d861a30021b5c09d06d51b3e3678ee0804b0a1c0124fa380be3e8a718c763312517ce4718e30855317cc154497d83e225f2502c3bd140944363a58a5a911707bc445510583ba52921b3c5f306cd303638c8c0c980322f460043a38b220e8a013c0272b59291604b8a44895f12bc8af510180225442817c62d0c5e223a7fdc8a50a9d0a2e145909886db40bc1b682371ff52bd61bf8af4851745cc1458f82a1b306448bc5067a60248327f2cfe52f8d3abe75790d89ef302bc54142b59ef20ad248bc76d0a66245a66fd8fd14950aa6154973095df2bbc8338cde96370d14c38494d929a45e257fcaeb16360ccc57f437986f24f4a508c1530d731ae45084a91866e0cd4548475b83b21d6c24650b9891a122c32384029e933d248d840efa65239b40774c718a3231c27d1c2a50445253e7d1894f217a15f485c4aab894212542518aaaa1fb170c1b650fb947a123a87ad099230e4044bfd9150a1e716c4b0850eda34261ec76850ebacd227da64bcc971f0543a683f961ea1cb137c0fb50e3a47649142048efea0ff516c83f40edb0f203b407883fea0c7410483184151d014386be191c0a0ff41fc9d7855b2ddd257e4af82aea1bf1c2c38a987ca1bb14dc15650db8a8605ea86bd18b232613548c650cfa8b634d484750b7afee42d6bcc90b389ae6142739c037008239ca858d099231e08fc76050ad899a3cd41814575860615d49d54905920a39b2848c543036903be245848901de603a83fd45b275e1e44c2b82aca0df41bca3b91b0a0df)) (q (ReplayFast.packedGroup 6 0xccc08fce9f129102ce56d811f159201ac5698771009e29940398ab9131e01b403880b315ba25ac1de834b30e23cd40a9892f0d720cac3ed8543065a0b9417b951929750cb63b885430e4e04fc348432b877a054c027806b30e242243b8896b0b76103c20a866d0952150c567832b12a6277c2309262823f2b54358804f14ca01cc55c95d5159a1d9c0f08333029a0f2c40e886d118a13ac207832c81672b6c5698ad50a7e575456687630de2013c53281e1076224c4496869b0d620d2c3508ad101b2047c1f78ac90a6e2b1c989863910ae217442c886f10da23143f9874709ce1b1405986d50da612e42df85c131a51a8656a8771009e29944b5892f095215243508ac906665f62350c3bd30e2050c0a48a3d21f6243cc668dc90a02506c16286a08a6f0d1410e898b02aa158c04085368d73186c30e86b8934f564456649578cfa046c4ab498f931e004453284a3159d25ae4b58ad90c822b1c31f8ad1002229944d38adb0c561d5c56a86b107de27fcb5f885710ba2b2443687f30f4213ac47081bf04164ed46cb89c580e62ae24b5c9a715b6013c532896b1afe2b524d3c96915a218fc4c7cad912ff12845674969893a126c4b4496d81b24ed447e879692d72b443258ac701ae192c56383b70c7e2b643b2862b0eae2b54b8085c3054614fc35888ab266e082c462864d065e4de4564832d159a56bcac88acb0db22b724b4cad9002229924b0c5ed2cc52576881907d220d09ce2f2827292b3374c75a492992fe53da48fd757134d23ee27281f6912b458447990948f175ecc394441b97c230c420d8c34873b16441ce46fda32623cc85446378e9a330a042c04f010918662d698d08c0731e4754457b8492095407e4571807607fa054c33b015211c60b38dee86df3abc6ce40a981520cee33388f88357005400e80848153059c05440f380ae03ca054c1ab01520bc417580cb162a587407d85470a8606dc0e8820f0cc212a419d88fa841f03ec2ca84b12c965d34201849083570d2c05482eb05e2150c2a382ef0356083c330833b9f3e56b2107c1bb0ade083c7668e2d157201cc53241ab81521654312887b0d5902a60b280a9019603ec0b883ab0c4a4d542548ebc82e3032c2a1929f0a8e37cc07d8017036e28740268303067e0b441b7872b292902a62bd81c50af605942b8833d048a02a42a3862502e2592c38986bd2d961d72054c5470a860c0c00b86252c9612c474480a90e5611c42ae81ab067508fe8ac8ebb047e424a2bdc34b02ca150c2bd82e7280e60f45b38b3714e602c464b457b8af612a419786031c5e009a301c1650af6150c0dd86610cd2501c85690db0ade2b022bdc571002e150c2a3825d05ce165c744457182ca150c7a3830f239240747c791c1231e25844ba43c5a03a08fc73a43539e96396411f8f8e86770974a2d90e90456430c02f850686230de44e28690838b12a46b040e79f7e183407341a398562c220a2d225232105068c98ed1082a472208aceff2476105492d41139c4e4642088cf9308be464a085cbcd0b862f3a084c51b19122c5a083cb2918aa0e4458140f5a3564752073c60b18a5038e64d8c770c1231ca070c6fb0dfa472a066d1c30df24712061d1e9202103065d18bb68107160c2bd91c880fb168410d40779cb6635c76f404f819a051c02781d3019a01dc0d980a52bfe01f46ce8083021a36b46d1808d0aa259b423998470822180a041c04f019a074c03b81b300fa0294046939f1bdd01f602781d706964ac203bc04f002201dc041816713e101de02781d702d22c0405282e70119013e066814700fa033403b80c10186013c003898f1431013e03b80cd034a3294066807700fa013c06080c300222864abd81c480fb013c008988c80ef004403b85d9009d01de041804f019a004408796bd01c2038c03b81450282068c4ee8571277a63dc48f4077819a020cb5090910229013e066804f00ee041c4c78007034a23fa03bc04f02c6013c03b80cd00fa28841d5810b01ea020c0089689021206d407382df0c6e14d4c3440e781ea042c008804f010601dc066807d14420e9408883ab0212278c0738301058e04bc9d5893e81cf013c00880830216044407396892ed6156c19d8c50821703340a3804f021603d4041807d00ee03340088a21075624a4084c1f103da225408940f582ce013ec0a80cd0622030c06095ad028e0f14188804f019a030c1a998e32b5a0e6498c94070182042400880f505d6057cac585812d021864979862502e2165438a862312d6447a30cc78b1fa62cda1e2ca19282a15ac519404f809e0c4408480cd0182030c008815f02ca344cad6958b0872246c0b98b6912b25b041cc834b069260f418790e100f2463c8d490f708862cac5dd837f1845013e18880cd0182030c02781472f9e286451c896d036260f20d1c1af0c32068a188c3c512ba043c073831092bb0f140ac8a1a8e531d343a98728878b0334b509090862303340a08145021e5a846a080e101c60c441e28969035e2572027c0cd2ee6098c4f6804f0282286c5a681511e2d286e0668141028a286c5a6cfe91fc528c61928f69297528260e897c5309d1dbe2c3948b2289092e125876e93e3368c6cd83bd077227c41f2864293e317641de83b9061e078c6ef49ada2ce46cc11b90f092df3dcc6df496398ca0cdc619495d821e) (q (ReplayFast.packedGroup 6 0x238e0b885cd0b1e199c00880171b46023447189ed0aee17b43ad8e191b5a5c7c53f49ed82e2238c0468da30cce08b44f6868913e235244798a01acce34724f6c9ed02ce42ba4f6cda3011a27b463e89f188a636b24f6cda31a46352c67796f11bc9278e0fb89cb880a426a4e2d18d03ee428a4d3c6670cca15224c8c1bb0165263e0ea8329140125fe0668b4092e34a2c7978409255903860a380ca819b417c07080cc82af055c192496b88b63fda4b4c96920ce48aa4b4c969244213649034969a60213549024755a8c62f9a3a7d1d30dee4742111c0ab0096051c60240ab809e3fc405289691a920bcc05595ff0aa2368c111874f0eaa1cac3128d9d1b7e36646d98d791b76137c012496983ea368c1118d6b0416058c6668cbd0bb229ba0d6c1ad0d27013c06541619322058434942239ad6082c0b1816501f902ae17c896b12d2088c19780ab028e0bdc1728d6b07760ef41dc8d991b3a0c245a48b4a92d70bc46cd422392d21d543a783bf02c6088c2ec496985e235ac105816304b1254e57c8d9c92a3428c7c6828f238508861108f209263046c497c191125b1384495c041027a4f541f5491b8b2a0d8486f49158b1e593c2e848fdaf66164434489d291ef1224154848a917b4a1494984dd2091222e0e781d3154921be2c486a490bb1d9c19b8e4490b344f457048578e3e5254b2145eb8bd6254241fc6650b1e59f42eb483ba6a23fec415483984925072414c23b027120562c885d08fe71764a1080fc8fbf162c01a823b04010c9ec8983268fb708bcb4747a18b5a6364a0244ab819612ac3124747849e1cb602d8637808a0212318c4f91a6915ee2c9825328ad15c6129939e82b7056c48d454d813e23fa1eec3dd087114e602296cd00b1119697c98a284ff164413f8862872b57cc1a887df102a0e5220dcf55004664621f3c08b0536545ca8043ab8e9611921b8c7170e1a59f42e9427f8e2e1c34c4e8f6484470ef4178891501f90706baf8dae82e3094c2bd402f82e214e4c54802f0a72526c0a384ab0022005c0b883ab037650448f880fb2e0e5a74495402f805e14e4a4d814709560dc41f3897102e2124c3b683ab05de2c540dd8a452be20704318827f179e2f245e98ba9147e2e4a0e0d2f31785067e13f8630805f1d1c0a3802f0faa12ac00881470a72073431b402f895625c40a3853900221a84b1093210a2a1d1c0b8802f039a059c64f97df033d00be0a385390c6e12ac4b881470a72526c00886a12c424c8428a874706e20f9c0b884930eda061c07d95f10ae254cc11180fd02be0b644789735005e06940e080bf0e5a15342c690f483831a5cb7a81c108351d1e29c83ab13f5070632188bd0b92354c365986d038206fc4608aa111fa2a7220dca9718762d7403985c90835067e321916522d25fdc0cf916a86e312ac3208171028e1db429c83ab037606dca8c81d106e25172396c7370c6202fc13f82030f921ea474946d58b0e4062350c017002a00746f98a4e8957051c29c84ab0c6f0eac0dd44ab895615c60b885390d4247c2255d49b0daa12ac6f9814707562c5429c876d02e21cb436e84cf0c6e29140db81d109225044478804d2e0e5a742b88697002e1aac4e5965f0b5a5bd44fd97cf280e0cbc83c457182e215c230dd62d0c351cde838905b208a112481f4731a04a1114811427f817e475c398827f051a110c8a046ff8a7e14f463446d5a9361b4e02784b08d73011408688f68d4305c40a3876d0a721d5452e82f50e4d05c61d581708c3733d40da420f802228b4b9a815f01f905c60a3949b0a7206eca0881b703a605d4b4e820f0022186c478804d02e2222c05480fc841f013ca4d84b10297051ca4d8539075606dc0e981d10376504425589710296083c478804d02e305c4182414b828e14e42f693050295170641483ea8ae314e4c544521a1ae44bc72a403b8076585c2b84515a7363ccc0da44e79ef22eea25ac4f1083b15bc059441983ba02b4a2043e9809e02a21d8c71f222d0d863b585910e16186c32f89091ec904fe2c8875d027e3252196c4a926890cae0b7945e81672b3c1968ad115a625a4059832b06c21062195c32d15a20cac1b0c3ef15a90cae41f87a11072214c0278a65065a2b4406c832b15b225a40599313158e5e0456681e102050cb60278a65159e128c569832b15b22b3c1f287710952152428980b3009e29944b5832d0cea3c149c48cb3159a560c4128ac6865b0f943cd87991076213420c841d07da16ec244866d083e0fa2195cad30166013c532896b12fe2b3c1958acd15b60f942e1811f083a51549ee832f066e0ccc41c883b15a22b1c55c8ac9101222ac07885a7043a5614b80816b2836099439e82b7058a0d84565432b959e2b4c19587370e7a564456e85210c0e0cb445488b90dfe1a6c56d432d959e564456e860712fe195c2e18ada86572b6c2e1876515a62b3c4bf80b30cb622ac41d971481672b540598ad915a6263c1958adb0b862b7434d89c3119222b456786070cad0cae0278a65138a1db40598ad9131e01ac0278a6512d60cac1de8b1b068a2b6c56a8f35065a2b5c2998b211aae57040e893ef2b0a2b1c06b94f305461a5c105891705ba506a196c06b15a6263c0598ad906560ef44b5876d16363cd456a84b515a62b3c1f2851524ee150c940432b934e2b2456d804f14ca) (ReplayFast.packedGroup 6 0x40842c183d90df20b54079867d1e7a635c30b88a1105a19ec8138679020a25d4b1e9028820b03cc17782ed20420f6437c8a650b0617f416a899d020a155c33c867d0cf6185c79e9025204e226c0458831085213b4264410585da17f4079899d05de40841ec86f914ca160c08286a5117622dc416889d0c2e178c7a088e5207d041617685fd01e62674177902107b21be417385bf03d204140f390570826059c73f41e7820a0f5c17682ef05ce40842fe83d90df203cc4ce85bf03d229942c185e3053622740b381e720c6104c3f5410585da0bbc17390210bfa0f6437c80f3133a16fc0f48a650b063cfc81f9041020a22843c9936b02ce39ea2dfc51309be06ec3978f9d162507a617681e9207e16fc82e8167082a39fa2dfc1670af639fc204904c83d30bb480882ef05da40842c183d90df217f4079899d14ca178c30b889d07b60b540f381e90b7e150c6cf41e98a8640a20f3c2d505da094c2c985d72842167444881e703d63fe20adc2532a5503ce2b88aa105de0bb481083d914ca0b54079843f0e6226dc33e86f90b06056c81f900511320d4455381e9113622d4680985a82b7111480a40f38e6e2a8417782ed20420f6437c8a650b060b544db86d7113e30b455c889b1a42408c9998831082a39dc81288cf2c52013c483829908da55cc079815a913f400c80390050b7f0f5c33e81eb0df2160c2f1829b26ce227c45285bf0d3d2ae637c85830bca30b444d8aa7a6661fd455346d7a056417480483510dad2a9e33e8d4c8e6f0b9c1778aa105da0f6453285fd0e5e408437c873717892a8604b804d009e0322537c5f91eb658b21ecc16714dd0c2e1ec830a94df0bb4173903505ce0bb473c8415207210242bd903694cb0bb41738a65201d29ae0b38e7494cb0bb41488a651e7626de02789b694cb0b9c176900f050e4002531ceef050e3ab21e9c3d312e23c2422f8e6a8eab308c6338c630eaa2eea42acb7d16aa2d14a318b7887e702c442a83f284370844004821a94bb007400a8084949f026c51e8434948b0fe42aa931c947f08ecaf64a11abda002455e443f94221114224843f251128e608d867d1c7910fe21f8a108fbb046c33e87dc887f111421f854324f52846c7d92bb24e2116c2a192c68d5f161c357488b83a2222a4d1c0ab1345184e2c28612936b26d4508432b8a320caa4d3c0ab22651f8e09187e286d71db44d3432d8ee20cb2095c12b06d528b61ed9114818b012c06280ab26b51d663ac910c859f1c641674a1b8cea645a4f8c76b1f3d27b622d907a93cf16b482149e3a98e3a3a4d3c6e12fa919d633a81230ce5260633a80a90cdd244ea6282788af319042bc912c91f709dc13d8cff2989238e0658fda91b3298c05996f314d521ce84f81f7231120fe091865f2bf650a441f85af0dc6260455348399d9a03e48d947eb9d0e104473d47c3987231cc1998c068f731db4c8e85488eb7129c54f44898ab6191c9e4848907f6123407585b50b5a1d6c99485650f725a6c3e186231fa25a6c2b58ba10b6a16e462585650ab616b43e186230ace1fac3b685451bf260f486247eb8f86152427d87eb18261ab23f5c7eb1eea38cc2088ca08fd72f045e190fd17751f0e3b8866d127615223dcc6470aca292cb98848c8253584c27c856d31ba04a426747b78b2620e20a5c6250962052c06546af889a022c8a287c30bc61134147803b0a3e1dba351c04d0b2605c4067461981f6186225ac05b010911be02d824701090f3602296e2876f032c7c043b19d3a451c20387b88517163ca8d85d1208e593a140c1d1260a42e2107c1bb096907ee00881af805e032a091c123014a269c0b880111fe202342e6858f0cbe199c3328017035e069c0fd801b012259dcc5d85eb0b4e23fc10741fb934e048c052817100223fc404685cd0b1e197c33281fb127603240228b1b0d7907ee0528ff12d6e0f320d7ce5d024705c40fd81231ad6082c6664123934e07ec0b885cd0b1e197c3328011002e06bc347812312fa339c49d85eb05020b44c4182dd16750a061908ccc835f197c33289a703f60ec40b885cd0b1e004400b82810aee25f4673893b076e06bc4f38d68835f06bc14543b7a6760dec9b042818cbe19944d381fb076205c414088d8851757541d64281aca6269a0fdc1fb11c605c42e6858f0cbe199c3328011002e10ec2f68577313a1a3c69841fb934e05c42c7828103f63a746ad828a83f70a0447181710cbe19941db9099045a07ec3e388a5313a1a3411693ab0dfa19e42c586a30d490a064d38171045a0a0423743b791c6269c0b885cd0b1e197c3338665002225f44f683b688df215c79d8f4b11f63e4a140c8e3134e05c42e6865f0cce199400882810f6e0ede2c7846f10e61c9482a80171276189ca4a8bc50bda34c45e1875f0d5e0b4c35e9543058a30745de8b8d174a2ee429f83b70fd521ce42b834b06091ede2c789a702e2238c2e6865f0cca25f46ad891288df1edc6ad88728503238c4d381710b9a163c32f86670cca08b4008801713e217ac42b89e30aee25f42f68281194e4d44413882f10621f2c3f6909d210a58a423790432135278e2b6868d292a4eac39289e309e23f047f049f191c605c42e6865f0cca08b400889ed0d1a627453f80f927560e4c4f196111d2127b62e6858f0cbe199c00880170aee29fc2f68c1d2e3d)))) (q (q (ReplayFast.packedGroup 6 0x116c4974097812e0b9c1778167022a0bbc173809702ce15ec871409781e601dc173809702b6092c8b9415b8252059c1ec82e72472056c92c409785ce0f6404b816724b20b9c1ec80970ae23eb20adc4090af6490a04bc2e701e601dc33e829b025207a42bd818706ea094c2c985830066046c0f5815b284217642ce8e630022013439880c7010e025c5978a2d27f9056e0ad829a86eb3e942048fa6853701dc33e80f3025200cc0b382e70536007cc0385431dcd0a6e173816703d2061c25e8fa50536601c17385e5009a160c17683b485373e94398912a83d307a42f2826505360dd21dac3b5245e0fd602783f4876b0b9c0b384bd246e01dc33e80f3025200cc08d81eb076a372487f43f5812e11e40638b1508650ed61ed808f2a8d0dd617391728537160c03b867d01e604a401981eb07b20b9c16a82ef07ae139400f887d0f461054209888f0b3a056c92a8543228507a62c180770cfa03cc094803302360b9c197829b09ca51344958409076a11140f482bf1b0237b4b0a8dea85370b9c7d289b7225507a62c1867d0066046c0f583d709ca273443e944d12561bd437987a30f4e1ea420a86010fea156445d96930d6a578c10986cd0b4623044008809279504a607980770236059c1ec82e705aa0bbc4dc81e91dfe1b5c77784e50252092c72f8a6f0e623bcc0c384451255092e08d845f03f104a60b382e703d23bbc1778eff01e601dc08d81f913720b9c0f481671d56179477782ef1dfe03cc02080770cfa007c77c83d90dae114422f84451dea397c779804d02523bdca398eff1dde13941eb867d198a07ac0c381a710fa1e8c42f888f098616741fa8a331de104a60b381e905ce3bbc4dc82ef1dfe03cc02080770cfa007c77c8cc5025107a64dc80f300ee046c0b383d905ce0b5417782ed03d21e3c66c8f0f05363ae402082870bca1d3c1258f1f06ea114422f8f251ce214c409e87a326661fd46a681290ae514c6787845f1ce214c4741437582ce0bbc17682e701e601dc4dc81e90f1e3c3c1ec811b1d720b543a78351050e16144958e8306ea2e92125c351050e111446787832666226c125474f8f1e06347388eb906a2046c14d8f0f030e0a1c026874e8f1f19f42c186f90f1e010427289cd004a03d443781871cae22ec026882d2dfa51cc758478f8df219f408d8ead14c600941a887dd09c63a0c6c388111e063c2427c8e61030e29920f4c9b901e601dc08d816707b20b9c17782ed03d20a6c37c878f139a227a3c7c1870e62394214dcf0f1e6245342c2892e83d326e407980770236059c17782ed03d23c3c2c289b71ce2063422f892b1d0618c478f845f0522022c648878f0f2a20c445184270497184c24d8d2c83d326e403b816707b203cc17782ed0cfa160c37c81e9116a1a942728e830c6226dc7818e610496241a0f4c9b900ee059c1ec80f30fea217cb4989b703d2398467d892d1e0d07a637c867d09ca21bc0f489cd116e0e1444e829b1cca34d431884ed164639a24dcc07702ce0f6407982e705de3cdc77e8f0d15423adc4dc89cd10fa1bec3d187a71e5e217c4159351136e092c69a863109da2c8c7944aa185de0f640b38f3701e63c3427280770cfa0b9c77e83510b7e5a4c73787fd0fea01343d488b510fa21bc0c383910fba51cc78e49b9830e06343988e6e925b18c412589071e05227e37c858300ee059c0798f0909c6227a3a7d74328e60dcc78f844517491cc602695a08a63336422884451e4a04a478f40f5807206344ab407782ce0b5439882ef07b20b9c769853101ea094c8ae80f31daa4e7c03b473185aa03d42bd91510812454a298c0f505aa059c1ec857b183101de27286f90e62396c03b861681eb03d42a182d505de45741ec80f305ce1cbc29891d30e9e474427191cd08b6319a298c2d501e60f640b382ef22ba14c449689b914d7452476a49b9937210548ee49b99372116c8a849b9882a4762496c2e707b20bbc39782d522ba03cc49691ef0df2319c27291d8925b0b54177915d05ce0f6439780f309c61bec6334531a3da47cc76e86fb0322160c01993ad23d6476c00f845b125a19e4298811709da133a07ac2d502ce26e407a4a65809a4e6c04b9823018d26e68d591e5082a46ac76b46819f0e008c340481190225a4a483c2910bc6022c9d99517192109161229318919f0a1c1a8808f04e510a627284288c2b1be433e86a5116a22dc3fa889d2d260e1430a48a1a30e178c63f87ab026d227e4e6895700663b0244cc11d1881224633e944c8fd700e401980411cc11cde4d4818d196e40ea398ce5b05223b7a36bc5830b1248e2328cfb3031a48c20b9c1730a0a5d3c982461783d2155c8f045bf831a00e408d867d06a2364409e4517804a1f7493944298b12046c33e865086df0eec1b743d987b20944c2343d987d260542bd8bf483cf605428b8bf4820b06346ce40f385da03cc08281e702ce26e20f3c04f02ce02a4c0a810584a603cc176810503ce1764333904883cf0bb40b3857b020a410481e840d1cf504162bd816701e60bb4082857b02ce094c2ec8667155904160828413209d041659c8e8081e710a40f382ef05da40841ec86f9020a03cc0f48f47202d10a617681e7082629aa0f4c5830d4a3ffc47240f385da03cc79d41e785da4042082c2ef05da408416a867d2046155c53282ef05da) (q (ReplayFast.packedGroup 6 0x58668e80b9014a02346cd803b1b4635ac1dd81d3077236fc36184e50586366416d81b312a5056e0468d9b007635ac1dd83bd07720b8417c82f31b3236fc6ce83090d862fdc1bf8bfe825304a40b18d1c825304cc05c808d1b3600ec6d18d6b02520bd416d8dbf01e63662094c0a503a604a205ccda3014a00ec6b5808d1b3608dc2dd820b077a352412d85f30172058c68e81391b6258246cc8309165902e601d85bb1bdd023601d85bb08e102260088980807702e46ce803b011236dc0ad81d719d202ac046800d1a19056e6d1844708a636acb2b8dac81130eec1df8089014a02acaf88551011a36146b583bb077a00346bc81731b31022601d87731b4500ee04480b91b4635ac1dd81d3077a0efc6ce8d792c5e36aca7795ff04ee09d46dd8ce90bba15b4011858505220b446cc815b0612366c094829107760ee417681611a9200ec3b7838f1745056e14883bb077a0ee45cb8b9907020e0c1f340898112056c6db800d03ae34320adc08904ca02e40e9808d13c2056a044c2650172368c1dc80ab03d205844f08d4919d21c1404487c90f2654040c3836e83d302e417080ab1ad60eec1de8d9d19d23664006828502e70d446cd8309172d056e0528129836602cc082c1051a3903d603d8081005902e605c8db7025234946d180a508a61dcc6d6866701e904a605c8d1d1b6e056c05281291b460eec1dc960905be36c47278dbf023a16249a8882b114a24acb0196c2825334746d181291a9217ccb7883932d0e36fc50096591b6504a60948da282b7368c2a8808d02530bd44b740f59b4611742238db31b561c9431040b99b4602e42098163197902e60558ce91b460bcc6a4858d02c200f42f981ff0f9220b46d680ab19d2368c17b8dbf12ea150c6d940878b1a00f40ff87c9105a239422f87c5113a1e4c3e093330172021c4c640979ad616846d18551012e35240468043111a02ac3e08d1119da1f34184821a81e71394161409784de02ac046408f823604da043c1dd08be4d741388cf1131a30b42928761141a568cae540778b5e3e82015c7691c75009651e848a801b003401283d9232100361ec800d04a6164c01281290812175c2d6919e804b003412980250c9e1762012c15b012e01dc01282870bca2a9c14d402581e601dc094815b0b06025c37c8033004a139451c402581e601dc094815b0b06025c37c8033005600342dd867d02360cbc012857b010e06341488cfb06ea20441d98355011e014c09b87a30f4a1ea43bc87f51026227445d95e9072e184434f87670aa6177c35982130a7e15041fc408fa4c649743189260810f003417682ef01e601dc04b815b0252160c37c85710af6368c019802b02363edc7d7808f030e255c4d480871f62178c09b85830cfa07ac3d187f5061657a47b083072871023e0068571012e056c03b80f302520f6417382d505de0bb42bd86f90b0600cc2a1808f12ae18547e889391e85023e37c84dd01ea18c40478fd10a7637641a48eae81eb1cdc48592770522346422c9838811f18c47e885451a121b8c1e88eae804b368c0798077025200cc04b815b00560f6417382ef226e00947b88cfb06ea44d489884f9010e14ec2a287290756106a043c2e705da41b40b98d12804b15c4006c07702b6025c0798087004a023c37c85830cfa0a1c1a885e52d262a9c3fc889b116a1e74308869f04e616f400688f4811f023c0948025082a4462047c9b701e90096012918e80571be42c184e30322255a012c09702b6021c37c80f5009a01dc0b380f305ce0bb427289cd1ede00940c3843f0e6200ac1fa8eb2810f03d4026815b00ee03cc04781e9010e0914b4987fd0f52307c43e424581ea01dc04b812907b20d444db8415229507a60ad80f3012e04a4019807702360f6420481e900a20e543fa95e92d260c1c1a889b7227e0914873439589ca00ccae341e987ae046c0f587770efa1e8c45a87fb0851023e1ec82ef01ea01dc0ad80f305da0ed4b4987fd03d2261445e808f0d0203cc094803300ee046c0f583d924e60f6c3c0805100a6441c6e49266811f0bb417783d9117a056c079898507b21a04939808f072907a6079815b00ee03d41da96930fea0f641778d93012e07a409443b5812e01dc1ec8351072b26dc89d41e9809a19f4019811b0f4622d409e86a5030e0e44398913b28e6145a07ac3d901ea03cc0b380770252025c0ad82ef1b2607a4947894b12aa105c93e83950a8626121cac0f3012e06340ad8129006601dc08d81eb07b216fc448813d22760c1c3d39615048a49cc88383db011601443be41e99296063408d84e5125616fc4aa84151fb2290cb0a914a81eb025c0ad86f907b20bbc6c9812900ee059c07982e705da07a41da818d052203d41ca8375139a50c46cf91390c6249c21dac6f902363ee408a89cd1f7a104c2a18e6683d3025c0ad86f907b20bbc6c98077025203cc17381e9076a10547b88e85004a0d442f28aa709c6204444d8fb730b6194c2a18650876b1be40c6829119f603d41ca89cd09c644d489b868122620dd6226890683d3025c0ad86f900ee03cc0f4818d052220441a793ef07b207a404b815b0df201dc079818d139a0a4409480330236327c450429b9136616a0f4c09702b60f641778d9300ee03cc09481e909ca3e0a0f4c6f9006628e20adc16705de05042bd90ec822b) (ReplayFast.packedGroup 6 0x1d240a38169299650540a896d32ce259cc2b2856721721a3428693808c6b3ed4300801886df0dbc9e78ee08bb701140d3805880ab26747a9870300a914760278017010201ec139450198663194631811f153d123e80e918f2d0e42920abc15717de123c5f8959f17c6013c5478be901b21d9c0178ae3093a29245c7448fab3e013c5478be302ae2fa406c849d0e9e2f9a0adc1e102b5055e247815717da12a431f877102ce13fe50d8bf4891f055c5f684a90ee22fbc0278a8f27ca2f8c3b3851d091e2fc401783a115c62e3c5ee80ad0bb64872247c37d17c62fb45f38b8f009e2a3c25181e1095218fc3b8860d2a2a56340688beb319a123c2a484ff0a020c4a28ecbef02ae2fb425493e517c618fc28e8bf10c6a0e345c7463597c62fb4254863f0ee2013c5478be7094647e419b8675168914765f68771005e14745f7867517c62d1419b915e8a3b2b8c5f1838b171d055e0278a8f02ae2f8ca6c8b4500e6193c2ec8bef0b864f940b38ecc82af013c54784a717de1d94380811f065e0cdc1998b4517b6054c39b97cf16362b8c0a48143147a169c28e821f02ae281c1fd82b7058a0b9416e855917ba24a448b8bf08a3b05ac0a4870102662b8c1e0804f151e18d40be941917d627d428e8be68e6f2fbc0278a8f094e047c19b8b4506662f6c0a98701010201ec39b802f04e62f9c5f880d10e9f54545c74737809e2a3c253806b0eca2b8cc2f8b8e8e630f045d3838b15e91ca63b094aa87a30f441ec46b98e42001c35c467f8b0e19fa2fdc9011dc215dc4ed85fa8c93192415846f5979e5f345d846f38166077c0ee8a7c8dcf0974482826289133774b088565091258cc24383f488a71b9c229845f22151b9e7b384511ec51b7e34b872e807700ec47d46a780761a9a36bc03b0f711ae601d891a851700ec14543dd80760f722a6c03b0a991ad601d94c48d4b00ec52f427f807609fa1b0c03b06c10dc601d8370827f00ec09f4539807614e234fc03b0d71119601d84648d1f00ec52d468d8076363a329c03b17a109f601d827c8ca300ec8c146218076446a30bc03b222d185601d8a0a8c0300ec57745f7807641822f9c03b1fcd13ee01d84fa8bd300ec79a45bf807620122dec03b20a1168e01d90588af700ec8194573807627c2167c03b059d15c601d90548ab300ec5ef4551807617da298c03b1e99145e01d8f2a89ef00ec7cc44e780763f22261c03b14a512be01d8fd6893700ec7aa4439807610e2245c03b13110d9e01d836688e300ec552445980763252189c03b0625113601d89f6887f00ec6064433807628ca214c03b12c9106e01d890e87eb00ec47f43e780762bda1efc03b10ed0f6e01d8a7a87b300ec4f243d7807624221e8c03b25f10efe01d893a874700ec1d14065807601921dec03b145d0eee01d86de877300ec43d43b5807617a21d9c03b32390eae01d8d12872f00eca69439580765cba1c3c03b2f590e0e01d9706870300ec346437f807662721bac03b31010dbe01d90c280b300ec02c436d8076554a1b4c03b2cf90d5601d868e86a300ec3ae41db8076076a185c03b13610c0e01d876b0dc259f217fd74b10c50bbebcc89c4859b02541668d2704f50b3602780950192011407d81f1019627746fc82cd253e150c27b42cd90c615b4166962c83a713840e940c1870e02cc5d580c085db312c32142e786d20c8a16ac7510dcd0a6e0ee81df050f013c54b4273807623aa138c4a709362a7211bc3230ade264210dc45b072504ae23c8468819f00ec1ef4057842626ec11682130092015c067804f035628aa067c0572aba013c258822d0426012402797f129b5015e01d8237025609cc138822d04260b8402480cf0aba05740d982853082015c02788f1095e383c10d4285899a4eaa10dc22d0e6a463c8e491c71f1e086c80e4271842604ac024816304e109ce109804905e60b6c13842458076013c02c412b845a11cc10940578426013c09580e1046e0124122827104e6015c34a836c84e708dc116812b28a2084c024804f2fe257149bc877f03c6009a122c22d0426013c024812b28a25fc411b95c526f20b8c1228027045a1dfc0f1412b845a084c024812b02c6638c138c22d0426013c44b97f1004d0916109823702c6091402b86891dd1091644b8f1280af00ec1098049045a013c0d5808500ae638c47f836d1eda60f2095c03b046e084c024822d009e0b8c170812b06da60f434a812f099e13f402c412b8076084c1168049010a015c171877f046e23fc12295c526f204ac16d84af1c1e27a48b891611efe403410d916e84df00ec4784245845a611c109423782ce084a10dc45f0df2185a109d4070436084c120823521ed086ea038ea31d9a08dc109c00d211907ae181800d05fd07a6ac18a4b11ed075e31f95831f9d074e26f9020836700ec489417380f605a20b0c63f13ce54ea0adc5c910b904a65618105815a2cf205cc735238e46cc7c7883908b229fa055c1673029029e53484e70165025e03d80810c6902360538776807735ac1dd81d3077a0ee46d1803b011a366c11b80b90aa233a404b8d99015657fc1848d1d1af203cc6df82f51b3a0d445f98b971b0a0e2c1c68ae517f21c7c0db40b9807616ec6f780b9014a02346cd8d6b0776074c1de83b90252056c0b082e305ea36640d98d9d020a0c24573837f15c9))) (q (ReplayFast.packedGroup 6 0x9d4255427989be139469d42758022073a109c4151b71027ec8d8479013e11320e7c021019506a6024846e834f1114211419f813615320bcc10d079905de87c845f1eb9053e229895c826316442e940f19d4242f2075c1630fe5026622d89bc804356c40104065a70215940a7402181320194254802f0c4a013c2a380eb0262150c2498021028e03c40da817702f2194484788e7216e1d520bcc02f028e02642a180f1037606d40bb81d12ce201942548625009e151c0758131092600843ea833f0a3a3dac3688a310eaa0b7c86d40f1813203c40a983832d3a0e62078c04f01f6019404c8179090603c40ae851d0c6d03c604c80650952013c010854701d603c409881470a8605e423d97f7216a03ecbd0819f009a09bc0af9761127d067e04c80650952013c010854701d603c409881470a8605e423d97f7216a03ecbd0819f04b224fa0cfc09900ca12a402780210a8e03ac0788131028e150c0bc847b2fee42d4baa8483005e1894249832f02be140421c819f17622f3c541811f179905e604c80650952013c010854701d603c407d802f0c4a051c2a181310926005c604969d019201340bc855b0aca159c6fc843704f2436c0d383690bf60974109929f10aa1ada0d3c02f253e4f3a0bcc04f0042019460480992d3a12a42a380eb005e18940a385430262053c24897f7299642d41978a1f0a01053e9c089870af503c6078908f1a6a4e042bd8649130d01960bc804f013212c40328641029e03ac2a385430042051c1589343034e054c2d3958b035225ecc7581ba8353013c0a780990962019432081470042150c2a380eb02f20ac49a181a702a6562c2d394452a9632a20d3c4b10c825e0428a8131005e069ca22846528425d2c0bb93cd1ad20d420d3c4b1005e199c30b90db03c64a7c4c098eb109e05d20bcc04f013212c4032814f0a8e150c0a38017131651740bc89fb253e186a0bcc55d0ada17bc1b38a2482eb62948b1406580ca059c0a380990a8605d40da8177037659c40a780eb0a2a013c2a38131005e02a43ea82eb069611c48a7817b178e2a0c35b80731d8901960a380990a8605d40dd837d2ce206d40a780eb0a2a013c2a38131282a1474ad88dcb05765fdc85a896300c905d60bc81a502ea05dc0e7814f0132150c07581470a2a013c25885470262008401780fb04de5a7413a804d2826540c02781a71bf20e8c05487d5069608a46a292f300ae5a9a0d3c32f0faa0d2c0f586a72e96009a0bcc14f0132150c0758147009e12c42a3802f07ea0eac2d381db01fa054494f836e829f02642a18147009e07440ea891d036a1a940a380990a8624740e881b503aa0e0c02784b10a8e1a7c0b487d5253e0d2c320804f130224842bc4131870e168c24184b10c8204c2075c0990a8e150c0a3804f02f25cec075814f02be0eac1c181a70d42130a0d3c50b08fa0fc20a7c099028e150cb9d80eb02f2151c010802f009e1a7c6f998710986143428595c10bea5b8c1ca84a9009a0c041ce95ac81d71d4c6a794968133051c02780eb02ba026429a86352e750266075815d009e18d404c802129b50266075815d0132051c017804f073a3324c6d85d909e61324116851d04aa265c64f93ab18c62a7c253887282635fa4b8e84ca81330264075c02117e902663bf87712cf253c4010804f02ba059c0d080eb024619d403d851d049e09549b99345101e5fb404c85511b2e3f6c23b860281d71dc4b3c94f1005e06f42ed954b086e24d43398c9f0f6a190c75440b98d86172c9eb406596e22ddc5b38a7316be126459b4021805e053c29a85430a8a0a0405c84330c8e286c05c814f0a8a00bc29a806509ee4c5c05c8433005e37e40a7854509f6051c9d5802f029e150c0758625065e14d42a282810042121c23b850081d702e40a78543005e14d42a28281004203ac0ea806509ee13ec0a3804f002e05a42448049005a0b2c0984021817210cc0a78545005e14d403284f71bf212bc6e484fb028e0eac1fa85a701fa00849d58261127d02e60a78535005e15140bb84f700ba02e41cc86508173051c0e7814f0a8a00bc29a817709ee01740b485431b920a0415a8a09034e06a40e884fb0a261234c668625193e5bd4312832f009e14049d58e0f2f662aec19e80b8850311341fe837502ee4f3a0a7c281029e0744240844c829f0a040958547028e00bc1d281db089a01940a7847f0986142c94f84f6874b0a042a3802f02ee05e41d283fd279e0dd21d2c147039e0a042a3802f02ee05e427b805d02d20cbc1c3812b09520e942b68d2702f60ffcb7a850087ff00bc312814711ce1ba427343a58502151c017817702f213dc1fd847f0952051c0e7805d02d20cbc1c3812b009e005c1ff85770c3e11641aa817b09ce06ec47383a50a01139e0a3843903d50ffe140847f0a8e00bc0bb817909ee01742af93cd0732139a140c3ff028e013c346815d00ba58446ee8565050206d431ac04504dd0ffea789551028e0cbc0af83ff037606d4b9d863503a20e1c28082eb02f50ffe0af85490e9a051c01783ff00ca01840d28703091a4c142b68d270e011c0e1ff806100ca06940af8147005e0ff42b38df90e031ba40f543ff87fe100c2b28281005e100c6fc856707fe057c19785490e9253c4aa8814703b6121ca4b84c902f61914280c04f0a021d6c631468d8a92) (q (ReplayFast.packedGroup 6 0x63c2958885105623941068215013e029470a4215811624940958e168387249404581c31b4a34ac23c8215196a10545548d3e848b33ac6d2808b0386249400183f1048a34fc0528d4311ca0ad4413424599d6369422e803d0a8214f429f818f0a56220444488850ef21eac4158e3f0a960fe4004813c842b249404584791bb906366d2818d09c20a04709821507e2390a10acda5031a138426d8e370502384c0018689124a022c67583a3005e1ae410a8367106e1f2c9b18d5f08120bd41718cd3146a012412a8bbf04890d9e00184090732334cb3f8d72831b070c6d28003050234ac1f88d3f031a220415ac77908120e6465a967f1a2d0a06045812b1249063600181c31b4a34ec675845d0116249429e85bb07461bc435c852f042a06343f082f5059e0e8468a822d27de0a3c0438d1a81170a0421181c3124a33ac6d280030a7a022c70f8d2f031e13842958885105608344728e21084a3892045c2810846070c4928ceb1b4a00f400198b9108e22141b3812501160ad4212c667070f1ae448a42b59b4a33ac15a857f0386390c1c38d3e86cf249414081c31b4a000c21c8d3b09a634dc1b38d3f082a32d420384251a550d9e140892506ce000a21cc281124a369400184e109b638dc21c8e4306cf0d9cc344439924a0a046d28003082a334c2038e13084b377424080ce86cf1a248fa83a2831b070c675818d032634ea10ac1c31b4a350c2708e4683931aac4fc41c386ce24940108215000610942a1877b1aae04cc00186970e7e07240e187390a7e1dec62f8dfd18de2adc60088dc884b249410a854308450d9e010804f06ce33aa211cda519d6111c22e8e1e842b0a0421284230872328c0018697042a1d143a187390a7e31ac63685c32d2e5c0221cc281084a108c2a0853f18b110ce2a0853d0a7e12a463d442580061dec0018281084a17b42ca8de10c4d1096492800309522582211cda519d6117c22e8e4687e3101c6d243a58e3e199432f86168117350c723808b1c490dd62c8866b06d2175a1b7c54312450d9e29e853f163e1bfc0578ab284f31a0c09084c6814b17b435c981c800702946e08281009e000c13c8cf71c02138c0708d2884f3000c0278281014a370426f827901c2341a19ec04b2dc5000e140836f06ce00dc2048375000637041d2833d1b790e9649280031c8e04940958e1e86eb000c6e08e13067a385a1b7c04f050202940018dc10a7a33dc7048e010dee0dbc440837486df029467b8dc1000638241408e010dee013c29e836f06eb333c296436f814a33dc0278887117603846e08779124a000c70482811c020dd46fb83671a520dbc0958df486df150429f805314890d9e0278281014a000c6e0836719ee38247008cc706de0dd41e68df686eb1124c58436f86ce331c1408e011b82138c0b18d2886cf0a046e0836709be09e40b18cd286cf0d9c027828106de334c1ba80e11a750dd600182811c8e013c0208125079a387a1b7c367000637041ba8041067a335c0018dc100820cf4027836f1c9a1d1c6bb858902ce378c6598e17073220dc3e587db2cda359a1b7c0451b82010419e8017124a000c2038e1700ba05741c1802d022e0dbc0fc4375809e0d9c0708d1e86cf37040278281014a000c6878d071962116c26f8cd11c220d9c440804100861de46708d8d19c60e6467c433d8b120cf21b7c443025638921b3cdc10b1202940018d0f1a0e0cf622d85c11c210cee669845b19ad0afe4198398824b069c42096fc814b0cec6e080030bfe029444986f7067a248a052c33b1b82000c2ff83670b4a0afc3c28923014a24cc09283f106e90afe19d8dc1000617fc15f8923014b0d9c2d280a50a7a14fc272836f09f2320a15fc33b1b82000c2ff83670b4a160c2a08933024a0bcc15f82910df22d6c1bacf870b650d9e491803d07490cee1ba8da51b820d9c2a1803d0b06117c1f5882b110a0cec41787cb104e1de415a8e1f26c604ac2a18e131abe10241cc8cd3035235ca1ffc9d10a190fc62a08427317e212a1d2c45f10c90e662a0853f2dfd0dd61ba85431b690dd66e084df1b490d9e00183671c11022e04585410a7a112cc59838686cf37042c4800306ce385c0958e25056a137c1ba43678006102466b836706eb150c72343678006370429e897508ba137c41588850a56063c0b18d4286771184708400380063692165ce05081e331a001c2cb1b82162400182b509be36d4140c5431249000e13a860f1b820b2c19d8cdd0006137c14040038c1e000c140c5431a0d000e29e84430006209c415885f110a383429483671a05000e22185890a8214f424283eb19c2000c179842519e6211c37d888505010b2e16585b31b8209d467e8df7067634bc1ba85431c3d0dd619e84df12ea209c42f8e0d1c3a0d9e378949528090cee16582751b8214f41b78ceb067637dc27285431c3e25d422e83748677370413a82cb19d60cec2be83671b490e1e29e844b316d0cee1b783870676342a1c3c399070e0cec710437586ea20aa1ccc4e509c63814700866705150e1e1c3858905690e1e19d8e0486eb063cc64436f8c1e16cc491858906cf139415a42cb8596249219ec53d12ea117426f8882859717b4b2a8db9059632fc6d285ed2caa084a165c19f1b4a3ddc2038da8856b111cc5c88411c9509d60278274850314f4221852884eb) (ReplayFast.packedGroup 6 0x954091822d002253c4043895b057d021e004963880ab00440c685cd0246173c3358663010201ec02c825502c634c412b824f06aa0c6c182836507ea0b5408b81b10022005c2bb95d5072a35a40c3848b00aa021a18dc15d00f6020400880171b2e14dc0aa82c50ea20e5c016819f06350e5600880170b9a173c2bb86eb1ad20eec1d642d58022005c1aa8577005a0e5416a9664810f05c4091822d0c9e0e6404383a31f06464484c8b4f00b2178c2f2983d2756461c3189118874705c427283a300b242a21d1c123075213940b8817f036208b4327858d2d1e1f1444e902d0746016489243a980b248921d1c22d0c9e07f430986f106c246b47ca8d34810f0e640d88171024608b432785bb2022407c7f68f3b169e016404385e3307a4eac800863120290e660b8817f0362093c0b88123045a193c1cc8f83232242645a7902d0bc6446466f91868733093c0b88123045a193c47990a71ba20d9e839909d19be42120d8c24f02e2048c116864f06ce05fc7ed8a611526337c64f805926124d44272882703ee20c47a5909d214e109c2f1846d13da5acc4a8909b0a8610140d84383b1de23921b3c01103190c0e806909522c25bc402c9170836308b40b881b102c60afe8c4909f202e07dc2728059236d06c60b8909f024646d41168011057e0a34c1088a701965a8c8bc804b0362619c43942bf9d8e048c8da8171213e08b432788c70bc617948d1911d065a19da0bad09f1e22405a062c6732f0a11da02fc22d0246093c2e7989b0492017c1b382bf0cc619ac32785e904364ebc368852102ea0c0c062436782460cb210dc3a305ee1f8a02fc01100bd031610d889480bf05641c180171346031402f89dc86071b446088f5f152625449848413264e0fac453882f0f961f7c8538d8b13da63842f1909c8437362c714820521da086c37b918b05723b0217dc45f11e50636022818c80b359fc0b380110b220d9c0b1947b2e9606f40d582ff0c7a16ac18186db059e370c16882fb004201240c2805886cf1dc41b382cb0ae10d9e1cc967f02ce1f8c16f83a90d0a0d9a1d4c5cd0022005c2c886a907750e663b88011002e150c33a8a1705950dbe004957286cf506c6b4436190c61a14008801705961dc409f42cb86960b2a19dc3a9213d0b2e31f85912c1658dc1d1812302e208b416582f7057e093cc818ea906c20cec23b978512b50d868a8918b21de1f3c8c2433b8676272c84f433b83ee1fdc77587c10f9a0cec20284bb0612455219dd19909b6404a165c63f0b220e8c0b88c2502c60afe6e280fc856b1dc42b84281af663324c6d827e84f31624c174273864216dc114801d0729091623f83fc844b004400b89d2842b1c2c38a83610be5084ea099411123a1472000c00127d50726000933683871c643878350836b407c27091c2835f1aa40e4417f835e05fc84c41af808600fc80841a7834e46d48c091c2834f069c8c484552319069e22889ce834b016c3ea82248137026c2d34179836a59c40e8851d282904b609188f8824b0aac28b40a582a609ca049d0b51f225e62045c247213d002e2c8837f0aed000e0d283dc800324942a1800b0002000c2c885ad0ba2004400b808b01260294513931f019502960058001000616442d684330ba1027e08e84d72bd9024e2a180030d12588409584c9003a04b4a378df9080500060008da880173694109808b124a1a7c65f4001800600040498125013e0e8c3788da50812150c00580a50676332c2c281a702f2210c15f8cba831b0024064417980061644b3f85af19961744327932a824b0004045869f02f1024e0008093014a17f409281798596101c2048cd4824b022c00183a3024a004421f8cc9134a4e02092c003074606bc04540a5800202947048cc7013e103c70240a58002101c2048cd5013e335a049c08b02f20002005c69f01150026048809307e9000600189230002164420388d2800300042d28923001623bc0048835108a101c05288d2821b1cb402b40a58006022c027960b0d7217fc0d383cd0b65002e20489228013248c0018399080e0432000c0090002002c6944001814a002408e98b510ce21843d58833073235b42a0853f024a38142cf800107f1049649180030b2259fc04f989b2842331c7048dd5049235442c38a3e814b00240058d2909ae0dbc700400b8446022a004c00909a6136c005827910ce21843e588330249002e204818d014a1f044188407001502960928835108a101c052418d811632d40d68cd2814b000c0e1800b8116058c4998d3f013e05e46a181a71a5d002600185410a7a14fc05298b504f2130425f800b0012155c2aa83f9081220d4422842b031a070e65a82e5198106360458163126605e469740a590ce21843e58833014a04962038399000604940c6967f02c6345a0c6c1631a7d04961cc8409197632d4092840719a9049600188ef0b22027c17c942119ae32e411680432ec5029643088330732102443387cb0006101c05288ef19aa32ec2c8809f0b5e508466b85d1045a05c42c2968f19710296203886110660e6400180a5021b1f94b3f88d2814b0104203886110660e6443387cb011604340528d751b1a016c6b186370b1a08b4b4740a58732022c3a3809f1aee04940bc8d6e813f1094001408b924a150c0c6808b124a33ac6d280030a7a36d422e82450386))))) (q (q (q (ReplayFast.packedGroup 6 0x25c5d0987082470b140278a6701ae516414f8b0704ca328c1bd89430a75026e0278a6701ba2c3c29b8ae101ae0784588876707822bcc75783c910324e5c404809b04160a7c13380b281371dc40a989411b2e0c940aa87510eae0adc9bd8b0d098603f4040807b0a2205f404d802c81bb013c5338b0b162235fc5838859094e170c0f083c101ae0a8c48f820b06fa1eec75740c58022299c24984a912da2c1a05fcb112baa02ee46d93e5161e013c5338343069a5b545748abf0d6601cc05d88cd0fb2090c10580568177170c62640a1a3221cec8c3409daaea02742f79731083602ec1f4802f0bde09dc3719575013a008c00d80131496013cabb81f107425c3c8418ee101426104c29850f0ade03742b082ba817717bcb2a40a1815217bcaba809d2e620fd4130409fa36609047634099a2ce3b1c80b9189105246ba043c4092025017e57d827a80ab08b409181710606027c0c5805500be028453089510da213840fb90a71e96063c1c1405f80aa062c02f830302e2048c175823680ab062c04f8303024608b404c8055010e02ec0da88f28177017c05d813a810f017c09d808701770ad4091874d0cc618fc062408780aa04ec0c5809900be08b432781fd0de20b2c15a4055827e01540b8809f031639cc09d824d01320c0c091864f010e203c05d8ff31ba20d9c22d84512199021e09f805502e2027c0c58e730132017c18185cf0246173400880170c9e19ac331800b03f617747f98dcf08b602fc74d812b010d04fe0b88123214d04ee0c580990143015407e818b00be027c18181710b9e048c2e6822d0022005c327817f0142163438287c5113a04ec76591c3203645ac41491b92c1623f4378876b00161774308413b813e0c0c02a81230276116c0d3896b31c238a209dc18b00be027c1818123045a193c47981b506c21bc40fe40a1a146429c7f6858508b613841f58dd120e620bc84e90850f56505c09d868b166902660918099101e02ec18181a7013e08b404981f7014102ee02f8011002e23f409f40a1813e05c404c8055213e104c748409980be027c18181710b9e048c2e6822d0022005c327866b0cc6086c005817f0bba026405090a71fda161422d84e107d6235441786f10f56582c6d390a08143193c11681230b9e05c4181809f00be086c2e68011002e198c335800b013217741bf80550fee074c3e281b5113a218c22d86f1037102662ee87ff2146470c2fc87f7234e1f14222889d05de06e4378960a80bf027c181817100aa048c116801100be02644a887ff2146470c146917d2bca60f44e28445034e0814b0a91a68133017c04f830302e20154091822d0022026416a86630142074cc1e80bb0a41074e3fb87c9105a010c0fb8d4712d6186471440a1845a4c2436890e48133048c00880170606027c0b880550b9e17343278e91214e42a401b89ed0bba178c2f28577213a421419d8a4b0c82028433583810a12637a02fc64f024601540b8809f00be074c74890a7215200dc22d809926ae09e20e9c05f060605c485141b188123a6a043c4092181017e04f822d0e0a1f24416805f031606c40e988e5013e08b4479830300aa173c09185cd0022005c3b8832d004215241fe86631636265404383af2bd607fc1aa8fbb05a107fe535840923bd074e181818b307906c60e991be83170c0c0b88394810f3f0c20483d280bf048c18191c3010e08b404f87050f8e22943e4882d0f82217c021830300aa06c413c8975089e07fc02f818b05ae03f20ffc09f00aa048c2e68aad142641920c5c09f0886113c26f830300aa048c02f80fd031607fc05d86630c7e5ec479141ff824600440ff418b993a0c340c5851b04d10c3617491d283ff3f7c19e92c28363048c8e540bb8ee217a2043c22d013e1c143e388a50f921ea418180550246275447980870362113c22181ff01764b720ffc443089e07fc8f191e7025630620ffc87d0a4e09a20d8c3af23dd02ee186812b259d021e04f822d02460c0c4ea88f302661c143e487a902e2304402a85cf0b9a02ec227845d03fe06c4043830d14264b72043c011010e597479481870812586c1968401254d07feba2863b074502ee4b88f2f0826284c96b409f860605c402a85cf024617341168011002e193c1cb8399013e0ea48c690991d821b447c181ff0b0e231c0c786af0bba179405d91870aee446407c86850d0e1a2469a83ff23110ea60919190874757b408b877109850ad618182b505d61f8a0fdd60b005e57ac261409f87320e5c18181710b9e048c116864f231a42648c8858703fe07ecb05809f231507fe84c8587026605fc0ff87c7114a464c37b931d0aae1b521ccc39702660c0c0b885cf024608b40088a930196463484c9191030e00bc2c3968f013e1f248c587a92c1660f40024397860605c4808839580be33321b2d0bf08123a6218dd27f24d2103478743038a860b56091832d00aa17341fe8bf4857f127462b413f8b9e004400b813f0ed6582a043c03f010d095e6cb88ae83633d647a28feb25ee3f7c043c7ed0f921ea43e0885f182e2c8c28f934c80ab048c02a880f049e365c02c825504ae01540b18087060a0df4aea81b104ae095409180110b760afc45784ad06050afe15f82d50cb212741968bae85ab12741968bc8857f12741968b9c810f058c02c825704aa0c140b1808100aa) (ReplayFast.packedGroup 6 0x163c0ba413d83ce007400a805503da04f48db859105e2619209ec1ed231246c426f8165027907b600a8218803b005404c81e717ea579c00e974b27fd04f604c801503da2fd2090c01517e900b601691b6813346bc00a8ec7005a46dc33d8247213e00d42c58121202e047426e80990f821f243e3885f0f522294262813d2d8613b40c3851f0de214ec8d840998242405c123909f005a46dc00a87ed013241aa0f3d1b3002a605c7634121802a3b1c123909f006a00b48db91af03ce4554090826721e20824108830902ca459a0f3d1af005a091c0f38267802a37245fa41e7a36e462426c909f002a3b1c10482d722ce21cc07e825905722de430381e72369094614782fa848f00540458219236502e604591b2805b0054c0c817117e900560b3918902c6405c05c91b3002a0124020802d045a12d44d6401584ce443c00a901683db07b443981391b92091cc0a801502c6405a123ccb30b1e03f412c971083db443c6598fcc827311dc34081a6813f164c09c8bf5013e07b209cc0b9027107b62c985ad025e026409cc2e1202d04be26897452c0e0ff416d842d13c5027e5fa85691015022e8c48ec70b7600dc0069167013e00b68c4857f0b7609e480b9815082a536c02e8299236e09448b380150d8607b40fa8049010a022c8788247018204e464991af0d2a04bcb0384cf005a377421789e2853316ec13c9017302a536c02e816722ce00540fa804905c6021404580c121e109e62dd826782c66052128c1671d8d091e7639189080e465c0b3880c8273462407982db22a902668d780b901322fd400680b9048e427c09c9188848f372410440998266026484f821997ea06462c981758b5a07c205cc133017246bc0ba91b72312136c08e804f0082087c0c881bd113207e427684370c8a10ec2ed8a4c832346248d7822d04aa04e484f4175809e005c8c4805905021764116825502ea0e1c0d340b982ce459c0278017026602e42c8813f00b215942d485ab2c160a042ec802f266a070c8d89867136a436457f40b9acda46248db8167213e02e41168a290e5a16bc13b895b114e5bc205cd09f231246dc272816722ce32cc8cb81330fee02e40fb87c10ab615942b385af0f9a43c40c884bb22aa0c1c097960713560c141cf862704cd02e684f91890fee1f2441687a9027e46dc9a884e5027246bca7481170236455434a8277034e633c23b4015b02a0054b0897fe802b46cc8b3909f23121fdc3e388a50f9220b42c680410b3a00548db86c301724d44272854f0c9e1bc4303964f2369005684f91892ffe01742dc825b010a005409c9621235d07f606090f122aa0cbc08d822d03fa098c84f80550b5e46242c695ed09ca20548db41fd818243c4124981481830cbc10580c104c259ec02a986081834554105832f045a030412d909f03230c248c487f70f821f3425d8cb3232d03068aa8255236603040c882f5236d03068aa80c1236e06460799188818316ec197820b04c2096c06091790b424554184811b045a46240208407232e0c9c5cf819104320a640fe87fd057a0d3c4a696b11b8d07f602087a9027a0e2c9e28bfc8323046c3e987d10f521fec09e8385057903062cc80c104a2462426d91af0d120bd4b059643005e420c51b826704f10306099986704a2459c12a91b3048e43c48aa82b523620c2409982f522f20644060802f210602cc57587bb03f9030617a9179048e43c4128916722aa0c2416187bb064a0a7ca0880c085870bd44fd8aea856b04cc8db8f49058503b607697311fc10acec1e940f0a41056e385815a853f0d049e340b1815e02c405942799d5e45e213bc58f03e109a638d871104d2163c0e442698a861c6c388920f1d160ef4b08426792b651d423b424da0621fa48884243a12a45a4af7917082df321c0b789668443078406c8a472969087e2b2855d03e1031606297d283930da40f841358d620722046c039026a023210dd62b0fd9063e0c7802683ff1dc4a9741fd8e6223b2083c10715e107ee4b982b282fb29b4548817c83e3175c02a85d083a71cbc4bf41b99b9209620c5c7cd0fea1e34ab8417d94ee2a6c1988a9482e316b409f415b8e2a0d420aac04f002e156c2b28220827f205402a947a8017002c1ba85af0dc6629a09dc0210165048e0e0861d107e5084ba5879081bb0744283403d807a00dc0218e52818b0c6c2098f1a817f13948c740bb8e1a1c5c1a8409b80aa19c2013c0971622009c55f8b0b0d620044533809b02b62bf204dc77f012f2c440138abf0b8a2c3c04b8b0b0d6231344668823013602ec57e409b812e25240278a66804f2c4405f8afd0ece025c58586b1009e299c0f083cb103a208443688c50f3e026c36680dd00d6009c574814d298252fc0628b0707da102cac1882515c1009e06e809b068a203404b8055004d037658880bf15fa1d9c04b8b0b0d62013c53381e107962074462809b0d9a015443680dd081e52fc09140dd962202fc57e809b00aa025c3b3804f14ce07841e5881d10da0374091cae9068a03f46e4846281bb2c2c0a694bf018a0fb4780409b812e02fc57e8b110ece013c53381e1079620744628b0b0c9a2c3a04bc09711b62bf204bc32f162225043b38333066e2ba455f804f02a6299c06e8b0f0a6e2b8404d8ec3058a1d44a0d820b043e048c9cb88192d5a0df44d983770d6a)) (q (ReplayFast.packedGroup 6 0x4407d86710d3e030201dc593001a1fca001d88d00160bac33385430022000c0e786d08007000c2a18165185d00ae22f96f08007002c10f8167000600ec67a80cd001a002c00886670056010c0b38003007626bc092854312a10496af296b719be60f48518231143e07da021ca932d6e4632015c00b043e059c001803b19ea199c008800d019a629c1b1802b213245445499193232221a433e95e504364042015c00b02ce000c01d821f19ea03344d786670c9e00340218e2921da00ac4f640cd854a3202021c03700863a4201dc667001a41fc6fd402b8aae007a001c00d0056199c0058fdb02ce00ec6fd85690b5a000a01dc6671dc900ae005821f19ea5cc41d5400b801a087c197802b00aa199c005803b05ce00442498543278a0cb439780cd03a62e545ec8a8b176e448c43f403b80560154ba586670cc60044003800d043e0bc413f81cf046d002e01580550cd6198c003821f0076002c2b8403b8056198c67f80552e96199c3358011001a087c01d92f3055e51747e581d1063a0c6409283730a861cbc09686ef134e2c54065403b8056198c67f803a825b1cbc06686d1178900ee01586670cc60044006821f0a860cb401d8677025a269caad80ca825b1cbc1918272805717640968543001a00ac10f81df28f2059411b41df809e1954ab7402b8caa077c015878b055d077e00692f331b6077c5eb854310c603320efc00d25e619542ec84930b760cbc0ef8bd90ec20a645c986330cb622cc4118347176a381c0108b2885335aacaae895f15122f247058bb483bf003497985d9068e150c1ce832f009e0334545811f176d00ae00692f30bb24cd419785bb092600bc05982ab00562ed414f8298805700ac0ef87410a0618cc5c942ab805e02cc2ec85bb065e2f5499a8bb303be354c14fc5430dbd0a6601780b309261b2c3b28741119200ac456865b0c664f145c54273993e03345e241d78e9609ca0b9c05503ad05460a88172839b013c0e6403992b200e2122c5b1048905561a28154852f02b40ee94228517001c744427987ae194a138c12d07bd090e3a887588467139441d422183aa033a0f7c04f0a7106ee162832482ff083c110804f0356058c0f78167308e06ec119817f13d65842119c243041e088402781ab02c607bc0b39847037605fc11993ff099660f42998d828487083c110804f0356058c0f78167308e06ec3b8988b1bba05fc11984c31e8e179a119c1e330b905fe0bf894f2756078c806917122da45a412185c91925083e2c7981f02c6013cc2385d9043e50a433285ab031a24d41ef83bf107e083a110c1670442163c8254221804205740f7816704421ed4c2381bb02c6013c00b8aed0c2a0c12110c167308e06ec0b1804f037a06ac0ae8625005e55cc110964b294200bc182830107421c74389832127ce0aaca2d818509622ad2110c02f009e611c1198271016d07be0b393e4837706ec01681ef042b37e4c2141ef8e3e1c542a441bb842a0ee40f7859503761ab210ac1ef037659320f7c59500b6059c0f782210d5907be0f78567042a08a2110c05b02c61cb40d4870b0e2a0f644808721000e1c7c2ca8167042a25f410742158ada1a2c69941bb809e059c2398721000e085438f8595031a058c13c82211b9606ea13ccd3d041d09c646c8267aef63dfa110c267044234e2133c19f01f9088631f84a931e90826b088dc901f9038e0718bc28233137444c40b7844202dcac88b88816f0084562804f14ee07745b68b3f02322e1405b8221041256bc5ac411996da2cfc0108ac5016e0884008978114ee2d1c0ee84a329ea035c3cc87af0fce213445c8267171218341c88527052e5ca4383819d220a11ac2c481192bd9099eac8822184e22d8c1108b850ed2099c0178ac503be0a641e4882116da0a2c289827885170a64133802f158a0a2c5bd852307ca48d214cc267005e2b145b1838b167d099e1108266851708845bd828b04cf0084133428b86fa09c45b18221170a00bc562948710422db4291827994ae013c53b4271844209c45c24221844200845624221967e2d8c5b68b7b0a46004413c8b8914ee128c1108b7309520052110c0ad07161264110942b1706107c5ac8533291109e60088a7716da07847188821015a0e2c29384a3270d099e5c48ac5009e099a138c4a116d9099e5c28b6314ee376c5b64109964a042458e413d804e04f46388c66823f129c08f424799b603f2108c56f042106ee01787210ade009a04bc56f0376025a108c1bb004d0826303872883fb013c1b741e79e02150c24f413d8a4a147c63041399872129c54b40199f6a581400c41219d8223cc748406180c21b42060d1cf302901864ad8061193d0096bdd8017004900f601e8b5310923a5205cc689141d00e66e98f5100723fba04fc6410c7a18fc49b979e813309c462d849d1545022e0c9802680c319dc2fc85bc805b01642ec4015802a0264016812103ce00766f384fd2bce018420d4015802a026480b801d0116459c26681fc8117405c045909f005a007411680992312079c02a87f70f9220b404f91b726a20a2c09c409f803a015401682eb000e0a02045c01d002a094c05c402d805a04f480b801d002a022c8d980550492094c8789167013e03020f6c26300aa1644c32402d805a04f480b91b109c600741168015303221cc0d38bf502eb) (q (ReplayFast.packedGroup 6 0x1fdc09d41d5860e075409881d90fee0b641ac41d99d32420467290d2826304c416c80fc83ab0c6485081b98fee3b2411d9168805b06cc02087ab026e045cb1081b301e21eac00284db0f9600b417190a0805b06e40bf802d02ce488ca6b92e48373085c146802d02ce0b7c8fd94d724a106ce3d5800502660a12078c0410f560014272808f026603c4142915c81e301043d58137022e001426d808f01e20b8c0d8d62122ad03c63e5822d0fee06c43d5800509b603c4869814b21a210442a190ca83631eac0208137022e58820b8c6b501e904ee74c841521a503c63d5814b000a1f2c11687f701e2013c12a801700aa13948548281214503c602087ab011e052c00284e509b61f2c11687f700aa03c41248253027610246f484e5026605c48ae91a10b2615a42d6880b025e4eaa0b8c17105020b8c8ef413b9bd23b4414082e31db503c60d8915d21aa1a5409d80f0836305c409f97b30aca159c2b5827f036243020a5c4e10009028665981b88103028446f40238bb2059c9f281df11f2013c03585bb04aa093c0ae80810366008c0cf86b5193e3f6c86e814a8367093c02788f903be087c0f1955d1966057412a816727ca01ac2dd81d90a861b440d981d483b3078caae81d883c712c421a81e283b307a40ec41e39fa204a20efc04f031907664ad81d59fb6052e0588bad171a4f7453f412981320052050c96b014104160828021158504160ec8b5702da02dc5bc804f14ea07545b0876703c608940ea80b716c21d9c0c381d9218e2d5c0278a7503ba2de40948b870a4a04141ad412983aa02dc0ef8b5122520cbc0ec8187009e1db4299854923ea176409486ab02964df44d2414b8e420bd405893ef11c504a60278a7506d6052c0948266844b02dc0ef818716f2013c53a86970d361b0c5c3876d044a14cc370836b0a9217cc0a581291f1d089605b8b7903aa2d843b381d916ae05b40278a7503c72e0428c89671679077e05b81d516c21d9c0c381d9218e2d5c5bf86b116f2013c53a81dd078e235c1368821170e1a5c41e81df11d22e020efc76d009e29d4299836b0a9202a40a581291efd07660ec8b8716fe02dc3588b7903aa2d8446b838f065e2d4461081531d8606ec5c087510b6e060c50241d9830e013c53a83a12b222d84058812907160eda0eac1d506fa4f120eacb79016e061c0278a7502520774ac88b870ebe149434d835b2b5e2d5a0e9cb67066e31920e0cab115320cdc539418b8382008457f804f1382300c05781d30316311c0ee81e300aa07540ab80d702021e5c42980cb03b230fc0ff84a92e32215ca7841d993fe310a0eac77103c6008457f804f1382300c05781d30316311c02a94450c82013c19780cb04ce35f42b9861683a7013c4e084a31805062e0f1832f03a601ac0c596eb00aa091a0e9d0ab0042013c065804f1382008457f80ad01fe1e5c404985f0ec62f2c3b3873303165bac0f18c03071602b40e98c2907423e020e9c055071602b41f9816d06be055c132907f1af90706b75818b8316013c4e090ab00422bfc601968b103e22b440d87e7104221443cf838b015a4cc43b4860b094a0f54aca94e528ce2e6c32b862d01a61054682935308cd062e855804f1382311c3b2802103162bfc0ab81dd01ae18cc24b8c028317013c4e084a72156062c3058c028317311c2e1804f138242ac0108aff015a07740c586f117fa1acc32b88ab116222a4462879f0fce03fc08080d9187e310c4e180cd0572558c149418ba1562f2c623804f1382008457f88bf094e170c6018ea5031622c20afcfb523363f4209dcadf2bcd04c62c883710261048e02a8e6d02e5002e00585bb024604ec0e981c08277197c09d86d68247003410f81d500421dfc00886f302be048c10f81b302ca0154006833f0b760bfc2ba88bf0dea2e7a0eac93503a9048e00580550b76074c091821f001624d4407975f195d07569798323043e000cbaf9479101e32ba0e9c1d303aa0764001897683b31dac2c8870f0391075602a82fe83a7074c0ef801103aa47048c781d9089e02a400a41d985d607620efc1d50c4a0e1c4b087212382463c8d4844303b30b6400681d505e247048c7917f22b240742c0893083ab1c7c312801101521c7c31283a50a8a24320e9c595043e1ae431341bfac420762084cc890211001e0038fdc826337e4098413b8b5609da058c0b1009e2a1c2518bc0816304ec0278a87030e06fc06580b10a863e220dfc1871782013c0658a8701625c4c5e6418b8a4e295a096c1a900ad02c605880ad178104961208239062d038e64d80e281c32694175836a817f472405f901c819b21c43cf84e9039606fc08040c98a4e5bdc1c79530814b1204258409182360c240c540438022032c02186a3128a00bc066804d0022005c334945126aa525427780fb01920ed404880a50d7903363519889008718ec3518e5d005e010c4bc8670808700440668e5d00861904baa80e1001a07ac092812d04264e72096c91d282200343a995870c82157c1038fe52825049600880e1019a010c0f587530c825d5472e9587009a09bc0ea81250abe054c353412580220134ba180e1019a010c0f5800d0c821a8c9ce822505920d5c34f8260819b3974021863b0d46004407085992a66003406686710a86084a066c02f0c4d010e02194510c76440427740438d46) (ReplayFast.packedGroup 6 0x1bc0788055309619b2078c0eb00264f943b8806f0c8605743da867281d7004c00a93e50ee201bc008818d276e18fc0758059305606f42a480450092087c24480f1243e422c6b28173086e053c29984a3045e27640e0418d8022063400a877100de327c4cf819f086a10c47d5855d0391004e25481d30ee201bc0eb8013008a075464f41d78952074c0ae87710042004403785f7193e067c0eac4352f3e087c33741d382c604dc7a3854302c604dc0e996210125074e3b884a90a86058c09b806f002206ac087971d019e024a0e7c06f26e506ee5118b3683730124bf841b380de18920d8c6d906b9065610f87b70b263c820c7c543002905d60dd8558821f0154a2240eb80de0154c57409b80de026a03bc53307422952037c011002e02243b8806f0b1e01540e4820f00ee17aa037c06f0926043a037c0eb095203ac0ba953b021e163c0b9806f1955043e0ba94da8147028c2f78fc681d706540ba80eb02fe0154a6d40eb832a1a7c2a1810f1b96150c34f816302fe199c0ba8089062a35f484380eb031d067678a979b082a48f20cac17507c200520bac08902ea4ebc0ca80fc83370154130419582ea0654481417582ea622a0cac0890c3a065407e80672cbe0f6a0cac1950c7e1dac02e8243076612a42a44195811206169d78ddd01f905e613480e482df1d2c26141618da204da0adc2b3026d055ebab865682970014582413f8006015a09ec5c30b8e02da084c109027904ee2a18e3481c7170c071412582b65f22075c14702f103967cb8457109e17b4b2a80eb1f2e213c087884f08ae11e4092802322c2039422e847481cb039490841258952115a087c19f1a7103ae4278457021e03ac07e98e108c5043e7cb884f0bda63dc08740eb94f212c206cc0930315032e126900c815f106c0a1818480b3013c05782eb00b20bd42c8802330c902be09f85af0b2202bc17880eb05f201640118258815f02bc09f85a90ad6087c2b3827f01b20e1c06586d1012d03660058058815f04fc0178df880b304fc2d7805880ef16bc07e405f80de16bc13b806f00be1dac33980551c823c62037c05f00aa01bc3b5813b0ce501be03b8055002200bc037816700be2fd431f97b080b3016407e40aba6da080a03bc07702ce022402f876b268a2aa45fa407780aa01dc30e817f0fe501de02f876b0ce6203c02a80fd0efe640c4ad82ed1d51017e02f807700aa0164167800b01f901de02f800300aa004407e816303565d2c333966d135602ac625405f802200bc06580550b5e04fc331974b0cce1dac064805f03ae0d4437085430da20acc06c405f80aa199c02f80030b5e04fc33180af015601da02fc6670b5e04fc064800300aa50842c9821f19524c2c02f841b060103261d08dd680bf01542d7821f04f6017c18f86b4815f0ac44c780ab8a864422037ca4d01f900a6064810500422c640278aaf191602ac646875f00521acc19a8c85029a052c622838f29ee20744108161100623143d99559179a02b4057921d033a01bc0928d950d8d052e64580c9020a00a419a80211632013c5578349278a02c405685d9061e01cc77681ef1f1d00a660780ab191a013c5578021163205bc5e680ad02ae00a208cd4652a424ed2014c021163200a4613816d015632341c4804f155e07740cd87ad101256dc15b97410e96052c08c416f981e0cfc64580ab191a1d7c0108b19009e2abc622838f29ee20843d9816102de09ac0ce81c702665274035987082df008458c804f155e02b45e641618042055c58c40abab2202ac62240af809e2abc622894710421e7c0108b1903ba4c440e380ae819302aca6c8c44815702ac0108b190192055e2938136819302ac0278aaf0162251c410802116320e4405680c9270d02ae64580b1191a5644622876700422c641c580ab00422c640278aaf0a2614cc0b740af815e04da0a5c04f01922aba08cc04f155e07740cd87b10c5203fc03994c3020902ae0278aaf00422c640558c8b190a1ac43b685490926008458c814b009e2abc0f080b11492617cb5681c7039601c440e882110da23143d980cd09d6065409b840f07aa0464ae6414b8ece322a064c4a3026d02be05780c8815702bc09b40a98e661cf432d40898696013c05480890baa02aa08bc0cb061e029c7c74089822e1dc404486611219045e3b88116826f04c406c8c632b3e30cc3b4804f153e129c0f08021004e2eec053985f026e5a2c524806b1042071c3d981950266140458d8c02826f567c6199077071a00bc63340d998ca04c40088a9f00aa00840a58011004e04c4aea8c330ece2a7c02a8bbb1492036409b414b893a04dec458c5682632d9c632813700222a7c098801500e612a462b80d90efe30cc0e98708826304dc0088a9f057e04c409b84930c7e0cb409dc17f09fd04de09b8c63009e1d6a09bc1372b3e30ca09bc04f153e008401381dd18ca318c3b2985916ce074c48c8e0b0c66315c0ab955d041601cc32e41318ee21dd461981d30a01045e138800a81e305840ff402d809e073a002c7ab000a1394020808f005a457409b811709b606c2016c0410f5604dc08b81b302661f2c002814b09b600b407882e305b258847938ff3206208ec3fb40f183660b8c0d980410f5604dc08b9621005a06cc07887ab000a136c3e5878703aa0b6409881b926320d92098c1311d1a)))) (q (q (ReplayFast.packedGroup 6 0x88c07281370042009c0b1896900b20bdc5208127032624f2007c00f0a26008402f8eaf1836009c61a8c3b0d62150c09b806d0a6630dc9bf886b02662fec19f87d5101a004401194da801f30d461d800f16ba172414380730042009c14d806d0eda15242498071049e12a408c8c3080e330ec09b806d0eda152424980711196003c5ae85c90042009c02f8c1b02da3abc1438073053630d4ae68bad015a1064271945280e330d4358805f050e003c5ae80730042009c14d87b310e2205c3cf972b0206072c27484d309b60952036c137186a30ec358800f16ba172402f8c1b0042009c61e84410ebe230c0d8405f8042009c0078b5d186a01b461b805f187a30ec2e486b10ebe04dc220946110f21b1202fc06d186e0a1c0078b5d00e6008401383a1187604dc2e4851900e2150c1d0876d00ee017c118822480ef04e400a40718dc608e4a8985d902fe3cb2036c07701ce04dc3b881830dda003c61a8c3b0d62012403880fd065e038403686c9187901c628b83d10ac6169a036c8cb0f3e003c5ae8183050e01cc0108027075603449888bac801f01fc01780270eda30d461d86b1050e2eb4056800f021e0154c458be11862035c1f7849d14e1003e03f802f004e0a1c5d680ad186a04dc14d8c3b13de27cc61c81390b8601b44e18697001e04043cb879f10ea22c432b80a90bfa0cac1b58c36801f30e461a807f026e30ec14389f313de00bc013829b175a02b409c806d1386170c35881c70396003c3cd87990f3e21b43d788b109d2195c26e84d5032d003e14380d301aa071c61d807f026e30e461a89f313de00bc013829b175a02b409c806d13861a7434c86970c9a170c358822d01fe01c406688b12e02195c054862d0c5e40bc2fe87bf100e0dac0078339186e12e428c84f507c5033605687b3019a137426a829680db170c35888cb11921e7c06688ad01fe040425c84b72e02195c036807101a61e04316862f0c0a1ef203fc28701ce1dc40878055311630c424e807f02aa0d141fe80112b59039e07382578042009a073cc39187a30d461d86b1050e061c09c85c3175a06cc34980e7072202b452c8ea51f5a005461b88b10a860eb425980cc84ab009c14d8c1b1d5e50d2129c771021d093e61c87651875032e07280cb026d073e0e794e683630e240d8412580de04920b8c15d02e100ee004803a849b01bc1f3424981126152123c08930a5090e03797e480cf01bc03340e1811203820b7c75702dd08e60378c4e846f01bcb25423380de4da2118c06f1429089e037861e844b01bc336421580de19ba087c06f021d0696037832c833301bc407418180de5e3a0b9c06f2ebd05ae037899282bf0694113414780de0a2a08ac5850229028e04480a28247051c11240ef899a3dea03dc06f00f502661188098810f39d4043901081d301bc47c40c984b6002413040c580b20c02033c05502c605940ac80fd018a03bc0b9812300ce03a410a40c5844601540b1816501fa16bc0a3813300b200540a1814913ae087cba593af083605ac0af91fd004e53c49f2829b0a2650140c080c9156e0dac75781990f5e206c062844103fa53dc24e8c5c8193051c05780c90a7506060c0805f0a75085eb1982170835065627c8de681e71b4c1188014809f013c0794017802e06520b8c01702e103d600b80f48273013c09c4231809e2aaa08bc04f022d029602780a4845f013c37941af802e06ba053c04f014d089600b8a18842f005c5274099809e0262051c0170145085600b8ba08427005c4e3420f802e43ea101c017147907fe00b85be82fb013c0be41fd809e24420f7c0170a6103ee02780fa83d3005c4e441e3802e216a0f0c04f2dc5076602796a283af005cc5e41d5802e28720e9c0172715072600b8a168383013cb5b41bd809e29f20dcc04f151106a60278a8c831b013c5404131809e2a72096c04f150904a60278a7e802f013c00b40ab850602ac14a4107a2c2426411d8ec08177182c09b409780de593202ec06f0c45004e03789448013004c02480092cda058c2a18545002a01ec10a805c80f700a4250813680bb4eac27d94da802700242a180bb001201ecb3680130e36025a009c1a9009e012408381df12b604a4aae80152cda05740b381630eda031ca6d97e70fde017463c82f50025031e35a953d03d264147e040978e221a3ca6d404982ce0042004c1670022013c024815d017601ec00480c702c604b417a8096818f005c83781310da1002609680bb02ce058c024804f05ea002410980c6825b077c0b180bb0092013c00b807b025a60f40ae813720de04c66e585bf096104b6c1e8160820f536405d4013854e004c9c240bb82ce004405d810502c6013c0dc817f2cda536c2a1813d062a463c8e391c108b6138409840bbacda04b202ec95b009201740278a21278e06e412a81a9031a584487985b5020e036c05d8eaf1e7204da083c95b002a06844fe810718ea170cbf384a71ab2095a0c6c18d037a09540d081a7012e063410981fc837b06340d5ccb31b92096a0c6c05d009e06e431b823682ef04f4082414f80de5712079d6e3010103c6361823281d74eac0c54045808a10a2009cfdb31ca266c16d8d71002603cc0bb8f6e8027456c7be82892225004607880eb0022004c02a974b0356058c02c900d27fe3b6409b401380260682078c0130ee2) (q (ReplayFast.packedGroup 6 0x6b402180110092136400e805500d2104c0c740699d92065476240559932063a00ecf8b1cb2102464b801d1f090126008907503ea07dc1c98f5f064608ec174959a8087088c368813700021a5c26f852121c21e84102401180463b3c0b1801080474644000806b0022104c20a8e29002a471c02c87a1239646f426c802320ea010c0c890a6808700dc02c91cb0b120fac41787cb0fbe000c8b7402384460046000801b1d9e00448c88023238e01640068145214e38a420985ad002a17640f8822d03ee2f942a180808047006c0894011800245bc00d8ecf203e464471481130826471c00a8011214e20a48de8aa9014a11fc2a3830a8023000480f801b0226471c02c91cb1c5215a42d691911d9e00442c987b703f23dbc405811d22b604bc8de401b8002002400d81670046469200dd1910012429c2c6901f2d1e1f24416801b03be41d201dc0010045006e8c8901f26a2472c02c91c7041a06d4208818e8027012c0f040118022150c368804d009d00468c8800b88260052000c04900220004001817303320054005800d005a01bc3b881a5195e0d440348fdb0552222c1d540118022010c02b40118342124c0c0814f00de004400d802d193e193c59981a5002632bc1e18b6516860f3c144806c8003012402a803b005a00449f2854300e2000409b80cb02d208844cc407180be190a02ac01b005a01bc64f403b802201dc3b8804900be073a00dc1a500760154001807100361dc402480c1042901c63b88011086a122caa5814e807700ec034801480ab01c4008804900a901c60388077809203f2038c0490022027c33b805f1f95015607e809f002500ee008807100aa00ec0d0407180aa0684016806f1fb601c402a86771e9e4fbc69a848703060eaa038c05500ee3d3c2d6820880ab01540088077007601c4024805501fa6384016806f1c5501de016806f1fb501c602a806f005a453a02ac4a90ced010e0d28d6080230044021809b00aa01c40e2825c80e3077c008c253002101b606f806d2e7e0fb43eb807680230154009809b3116124c0378071079e0f0c2a186d1002204c409480df05120a3c03683ed00ef56b40048d7a8023026c2a1807f002202b412b401180ee0044aea800e8023035c02a80130c56026c2498a03016a0cbc1058011033501fe02a809b002601ac12295ac80ef0154009806f178a0724add407180aa004c04d988b00de0f0c2a186d1171a06a4010972280db18e49899727054101a6b8f8129092a0632033c1790365017e0a98169004f05940004007893626fc21b400182c600840a4814302b200042a18545000e009c10b85650ada122c35e805f08d23c0202fc5650be2083c2168dc902e9009e00380010a86058c013988b030a3c02013c0010a86088c21d8021004e001c000854302c6017c0d995910e4a003c00a80250716601a02fc0010a8a150c111815902c6017c17980150132009499480c71c1d017e00a8099004a4ca406380bc800f00042a181430292087c0338217000d009605884a70251001e2ec8015013200940c880a08003001c074800700b2000411180198a420582003c0010446058c003801905e60bdc11b805f00d204dc1888dc901fa097c5b54069893e239c0958fb480bf1a4471a81368033001c2b2855b0002017c1118159028605240b18021278a01a46e485b503e6062c00c82f904b2158404582ec8033372407e818b00da156c39783790d22006420b801502561b4c1fd821280db16d42ad85670aca074c9aa812501b60de434882fd0482090c0bb40698aca12f44ef819d29b6064c2a38027093e01bc07982030c8e076c24880dd03fe16dc03440078002088c0b18021000e01b403b84bd13be06740c98027093e1654038407780da4f14003800100be088c0b180211b92082403b807f05ca0be412c941b03161584321808baee205f203fc59b040e148408b40778b2a165c12f8e8d016e04142e18691022d01b6000805f0446058c01082dd05ee01dc6e4941b27ca14840c540078002017c11181630042001c17982dd05ee01b403bc9df00e30c44053406d9b92082412f8e8d283602dc08285c30d2200f69f2818a800f00041118159028605240b18021278a00f40368dc907fa01c43b6800705ca06bc051827880e3008411398c702124382036c06f097a0674a6d85470da6080c0368071012e0c445934071800e1aa40d781d7092101b6ae081e90212180439581af092100f61118163004200f425e89df033a079c045403da78a00041118159028605240b1802103de100c10481d1003600f4057951300330424773806d193e04ac00c406d804e003c1c58efa807b57040f1812b1f6a3abcc03400180be088c0ac81430292058c01084cb02de5884a0284cd2e82159c2af81f100024f1448b8dd9292a00f40f782090a0a239c3e18eaf22fe038c92c403d897a079c7574001a80a159c2af81f10ada19e4b1084cb05e6017401e836b00da01c4160895513be067474b81e70d7e1b0436186f703fa007ca46802718de302c0ee8e031e16177c2f08189029a03dc0004071899607bc6e482090a0a097c74688e716d62dbc01381370a4a3732036c06d1b92097c74680b680db00f4160895513be067474b86f7051e3fd202fc14302c6017c265816f280a1334ba085670abe1b940f88e8b08c6151c122862080bf) (ReplayFast.packedGroup 6 0xd40bf800f039a0062014c069003b00d4766401982763f6200ac0051661001e0d980018002150c013802f000e1a4c002841c800f001403b800701124f94017822f0bfa0df40008493002a2ec40388156802b001c0008721004e3d1a003c00705d6001c174801902ce012c0008049005a007400a813680331db400382eb0e4e0ba4000800506963f5409f817b166d00567a38000800f0064003941b26f20b7c8844007805e00a43b6815d008a000402480270062005423e819f0616001c065836d01ea0e9c00289e8802b239c09b80150e1e02e40494031809206bcadd40298002012401481af004e50543b694cb019e4d04387831300be0004024837f0386124435e83a705ea34d4324827d00a601b2014c0270eda00bc393836b002a3f5409b80290d26239a014c02700be1db4032803d0195006600c836b0eda1c9c36e802f0d261b440ad401985ee1db43878901003200c4115870f00021db4014403180c6016c0b440298092192c1bf86bd06a100660a9802906520b7c1b584d1005e1a4c00c40298eae442435d8029006100ce02a916c806351ec17b815f05ea1f544938637000a1b4402a804280530874884869704160df41d3800500ee00bc1178029290a207440c88c5272e00c431988e10372270c096403180ee2e444e18b928053001403b8001092606f45c58bb501ae0a8a00ec8e708f2079a00ac7271faa05ea000c0050002001400a84a100ed0006000801480271bdc01f821b0aae19fa002c02d004e001400e8029002602849844013805201640098d271bf200b40028fdb002203b4053401380520014016802714c20074009872312a213845494029802600a439080968053004c126801d004e3d1cc1e93ab017e00542a284fb2dc1007600e93e5069200760028027003a027c0448249003f025c180401d803a00a40168013004e001416f82d3006200442668233003e4af46ae82ba803f00a400e801305be0b4c0188011005a009c002818b003e0b1c0bf81ab02e20ec2018c02d004e00142fe860b0c125674acd8a61261203c4549401d8026093404f4013800a004c01683228027009c002802d09e217bc00e80130eda027402e80490b2a245c8674013800a009c016801d048e004a00ec0891dc5004e8378210800b00140b1800505e600140098223003a004403c80a280270014111801d002259b40c882f30026029200ec0050132165c2a382f90a86022a002c005003a00c400682f51c36388c02695a1012a00240914031801a007400880051e26026a00ec005011240348b08009003a45c4789807b002a09d42a180670fe2052a00ec089000a0164c184005865e00149f28009003a532cc3880cf10ae036200fc32f27ca61c426680ea803b002419793e500163d1cc38818a800b002400e804d00620bd401b82db0022007c0e0983d0066161402083eb105e1eac002932d030e3aecac7829d082a579c8ac4033a3264544760918d0b0600cc37b8a38806f0704027401f85ea004473a90112042402c01b867d003e070480d403180120074026800b0a861a4c07d81d5036d007600e803101460044004807880630074008966d03223f14009c01308123e141489174803b00c4a8680590012007471c806b00a208d416d8f5680d7004416d806a80a341d4a86807505b6014203ac05905b610240c891531ede43b2028cf8322a243bc04880510f121e8c03a80ad011d00c6004801d00220cbc17a8031017e0b6c035808304c210542078dc92309020e120802480d701ac76040318062004404182db00d5020e01880110fd60b6c05188e5105e1eac996841522b101ae72c8ebb04963b42018c01101062a4c760918f1f06464c01882db0d864544af188bb05e61ea49969010803b007403580c30322021a053cd7b051e35f2052cfc522e605ac6f840a38012325a009c0131d7d01e61488078814329842728a92813f004404dc0bb005102660b1800a81170bcc0a34053812661a4c1e400bb02a014c5fa800b0ad205a2040ced11cea4d447604025827a01f2000c0010049005e000801680ff00040714029800200a203ec001020901de00080b080e30004085406f8002068a036c001127d01a600089a080ab000439a405380026232025c0010ca9012600086d28087123c8e040358002176200ec0091ce9002e11180e90432002c19d401385223962005c013003a004401a80431da2464c0a0811100160004024822d0bb1012600081f50dfa43b43d085430a41010e1788059302a07d402c839b003a39f40218ec102421dec76484d32a51010e00881f500b20e6c0218251082a1dec8dd84d30a864702021c011228a1f0402191870d5e150c8c6404380b2463c8b087cd081e4614c7090ef05ca014403e830922a100d67c98059192d0076008828f192e07d402c9309002707d40088583003a3b0401a8043231a1bdc0098081230e02ac99f9119051a2a4c60a91728027010c02480130da101260248011003a010c8c686f71d8200d40fa8583015644640258f8315264d8ca4687c10f8a154c2ab85e10bbe1de444e8ff5137a1d942498da10cee58542369185081e014c09a83f88093004400e8043231a1bdc760803503ea160c00a81a701564464024804b80960762024ca93224e04a2021c1ad0a86256c00e8ec1035a3e0c0fa8a93002a03e4094401d8086))) (q (ReplayFast.packedGroup 4 0xb346259097037500760fa80152f45006600c8025001f02240fa82d918220b5c1978015006a030cad693a100ae01f41a4813d001e007405b80bf023e2842012c025002a07d437395ac804b0064001c0150006002a00dc059005d006600393c7004e0064002800703ea0c1402c801b004727a4019401b802a1f5200cc01503ea098c009c05903ea00bc003c02705be00b4169800703ea304400280151f361f244168013020e41d41c9808104763c4a009c013002a0064002801507263d1c00540138026005400cce7d0015004e00281f50036008c00a91932022002c2a180130031006e7608015804e059c000803b004a07d40f281b303be42ec01c82010f820084002801b00ee02cc00a807f005206ac7c7901d233a29445de812913060fdc0464025804a016c1168085008e29740fa8167006e05fc0028031006a372401e8153037e07d4030803f047a617201fd7a514a100f6012805b045a02140238167000207d401b82291f46156c2b383f50d5a28ea01bc22d02fe059c116959f001e00140188011007601dc01b912122da3e3c19b88d1087a06e201bc22d00a900c6116803b021900560038014805f009c18240258076015a00ec025003900a68c7845f1f1d006685196f1231900560378010801f0054002800f00e606f2007c02900d2) (q (ReplayFast.packedGroup 3 0xc6bd400f80064292005c0032129001e00180ef0601000e00381f5011200040018027003d001e005800f000e07d400580150736004a005c0110032000c00a81f5003a009c0f58059047e37fc005801b023642c408a854320d100760088019000e00b417482eb006a001400a81f508420d4c00d802b2161006e00a83c48033001c009c011000201ba007c00303ea009c0624007804e0d2c0fa8015000607b41804003800e000c009822d001d004e00a81f500360e6a001c0190006004c00cc01d001e009c00e8019000e00540fa83050d16009475380270fa900969e3801512e600140fa86cf03f60ab42ca980b0eae) (ReplayFast.packedGroup 2 0x306920002001d3e50003000401a8001000a001c0068002800f001c0008027000a1f54011400780020014004800380aa003a000c34b00060164013800100420544af380070012005c5fa95971e8e062a003c00b000e2bb40c54003869603246e495ad0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36600 : (runProg 6 (evenMask 217) (s36600,get4 s36600 0) p36600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h86 h88 h90 h98 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7068 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z4534,(R Z7644 u98 98),(R Z888 u26 26)⟩,⟨(R Z1814 u100 100),Z5607,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,(R Z6555 u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z181 76),Z3742,Z7182,(R u76 Z181 76)⟩,⟨Z1082,(R Z4791 u86 86),(R Z7755 u98 98),Z1082⟩,⟨Z2010,(R Z5827 u107 107),Z2010,Z2010⟩,⟨(R u49 Z2930 49),Z6741,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3984,Z7344,(R Z377 u24 24)⟩,⟨(R u90 Z1338 90),(R Z5142 u107 107),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2330,Z6078,Z2330,Z2330⟩,⟨Z3199,(R Z6839 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4278 u86 86) u102 102),(R (R Z7520 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1503,Z5304,Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6307,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R (R Z6948 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7094 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z952,(R (R Z4616 u102 102) u124 124),Z7674,Z952⟩,⟨Z1873,Z5662,Z1873,Z1873⟩,⟨(R Z2801 u86 86),Z6619,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R (R Z7209 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z4870 u102 102) u107 107),Z7781,(R Z1153 u24 24)⟩,⟨(R u36 Z2042 36),Z5903,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2988 u26 26),Z6763,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4038,(R (R Z7408 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1382,(R Z5180 u107 107),Z1382,Z1382⟩,⟨Z2365,Z6118,Z2365,Z2365⟩,⟨Z3221,Z6866,Z3221,Z3221⟩⟩,⟨⟨Z702,Z4322,(R (R Z7538 u24 24) u88 88),Z702⟩,⟨(R u90 Z1533 90),(R (R Z5350 u86 86) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),(R (R (R Z6361 u24 24) u88 88) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z6979,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7130 u98 98),(R u1 Z44 1)⟩,⟨Z990,(R Z4676 u107 107),Z7702,Z990⟩,⟨Z1928,(R Z5726 u107 107),Z1928,Z1928⟩,⟨(R u127 Z2841 127),Z6690,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3858,Z7261,Z275⟩,⟨(R Z1259 u26 26),(R Z5066 u106 106),Z7804,(R Z1259 u26 26)⟩,⟨Z2105,Z5979,Z2105,Z2105⟩,⟨Z3084,(R (R (R Z6796 u24 24) u88 88) u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z486 76),(R Z4154 u102 102),Z7466,(R u76 Z486 76)⟩,⟨Z1425,(R Z5207 u86 86),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6162,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6893,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4426,(R (R Z7561 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1606,(R (R Z5387 u86 86) u102 102),Z1606,Z1606⟩,⟨(R u36 Z2661 36),(R (R Z6399 u24 24) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3488,Z7003,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7151,(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R Z4732 u124 124),(R Z7735 u98 98),(R Z1021 u88 88)⟩,⟨Z1944,(R (R Z5797 u102 102) u106 106),Z1944,Z1944⟩,⟨Z2888,(R Z6721 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z328 79),Z3881,Z7294,(R u79 Z328 79)⟩,⟨(R u90 Z1322 90),(R Z5093 u102 102),Z7838,(R u90 Z1322 90)⟩,⟨Z2154,Z6035,Z2154,Z2154⟩,⟨(R u127 Z3153 127),Z6817,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4202,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u76 Z605 76)⟩,⟨Z1473,Z5265,Z1473,Z1473⟩,⟨(R u113 Z2528 113),Z6222,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6922 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4494,Z7603,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),Z6486,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7079,(R u1 Z9 1)⟩,⟨(R Z913 u86 86),(R Z4548 u124 124),(R Z7649 u98 98),(R Z913 u86 86)⟩,⟨(R u36 Z1822 36),(R (R Z5623 u102 102) u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2768,(R Z6563 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z200 1),Z3749,Z7191,(R u1 Z200 1)⟩,⟨Z1086,(R (R Z4797 u86 86) u124 124),(R Z7763 u98 98),Z1086⟩,⟨(R Z2024 u111 111),(R Z5846 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2946 113),Z6746,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z383,Z3998,(R Z7361 u98 98),Z383⟩,⟨Z1343,(R (R Z5158 u102 102) u106 106),Z1343,Z1343⟩,⟨(R Z2342 u111 111),Z6090,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3203,(R Z6844 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z680,(R Z4284 u86 86),(R (R (R Z7524 u24 24) u88 88) u98 98),Z680⟩,⟨Z1510,(R Z5312 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6322,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R (R Z6952 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7103,(R u65 Z31 65)⟩,⟨Z967,(R Z4628 u107 107),Z7683,Z967⟩,⟨Z1896,(R (R Z5691 u106 106) u124 124),Z1896,Z1896⟩,⟨(R (R Z2805 u86 86) u102 102),Z6630,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z256,Z3827,(R (R Z7214 u24 24) u88 88),Z256⟩,⟨Z1171,(R Z4877 u107 107),Z7786,Z1171⟩,⟨(R u112 Z2064 112),Z5931,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u90 Z2998 90),(R (R Z6779 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,Z7432,(R u65 Z447 65)⟩,⟨Z1390,(R Z5192 u124 124),Z1390,Z1390⟩,⟨(R Z2369 u48 48),(R Z6131 u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3225,Z6872,Z3225,Z3225⟩⟩,⟨⟨Z707,(R Z4336 u102 102),(R (R Z7543 u24 24) u88 88),Z707⟩,⟨Z1542,(R (R Z5361 u86 86) u124 124),Z1542,Z1542⟩,⟨(R u113 Z2621 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6986,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R Z7135 u98 98),(R u65 Z64 65)⟩,⟨Z1000,(R Z4690 u107 107),Z7708,Z1000⟩,⟨Z1932,(R Z5737 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2850 127),Z6697,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3862,Z7270,(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R Z5075 u86 86),Z7813,(R u90 Z1265 90)⟩,⟨(R (R Z2130 u106 106) u107 107),Z5995,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R Z3094 u44 44),(R (R Z6800 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4164 u106 106),Z7485,(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5235,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R (R Z6178 u24 24) u88 88),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨(R u127 Z3248 127),Z6902,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4450,(R (R Z7565 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R (R Z5395 u86 86) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2667 36),Z6422,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3495,Z7009,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z7159,Z139⟩,⟨Z1027,(R Z4761 u106 106),(R Z7740 u98 98),Z1027⟩,⟨Z1948,(R (R Z5802 u102 102) u107 107),Z1948,Z1948⟩,⟨Z2899,Z6725,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R (R Z7307 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1326 90),(R Z5118 u102 102),Z7842,(R u90 Z1326 90)⟩,⟨(R Z2212 u44 44),(R (R Z6046 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z6822,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4218 u102 102),(R (R Z7506 u24 24) u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨Z1482,(R (R Z5279 u102 102) u107 107),Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z6235,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4506 u124 124),Z7617,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1730,(R Z5481 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2727 113),(R Z6495 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z7034,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R (R (R Z7085 u24 24) u88 88) u98 98),(R u65 Z19 65)⟩,⟨Z925,(R Z4592 u102 102),Z7656,Z925⟩,⟨(R u36 Z1830 36),(R (R Z5636 u106 106) u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2775,Z6579,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3769,Z7199,(R u65 Z221 65)⟩,⟨Z1096,Z4827,(R Z7767 u98 98),Z1096⟩,⟨(R Z2029 u111 111),(R Z5854 u107 107),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2955 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4014 u102 102),Z7394,(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,(R (R Z5163 u102 102) u124 124),Z1356,Z1356⟩,⟨(R Z2347 u111 111),Z6098,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3211,Z6849,Z3211,Z3211⟩⟩,⟨⟨Z690,(R (R Z4292 u86 86) u107 107),(R (R (R Z7529 u24 24) u88 88) u98 98),Z690⟩,⟨Z1520,(R (R Z5321 u86 86) u107 107),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6338,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R (R Z6957 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7114,(R u1 Z36 1)⟩,⟨Z973,(R Z4644 u124 124),(R Z7690 u98 98),Z973⟩,⟨(R Z1918 u102 102),(R Z5717 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6647,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z263,Z3831,(R Z7249 u98 98),Z263⟩,⟨(R Z1179 u88 88),(R (R Z4887 u106 106) u124 124),Z7794,(R Z1179 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5955,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),Z6785,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4127 u86 86),(R Z7445 u98 98),Z455⟩,⟨Z1399,(R Z5197 u86 86),Z1399,Z1399⟩,⟨Z2373,Z6142,Z2373,Z2373⟩,⟨Z3229,Z6880,Z3229,Z3229⟩⟩,⟨⟨Z717,(R Z4344 u106 106),(R (R Z7548 u24 24) u88 88),Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5366 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z6993 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,Z7139,(R u1 Z91 1)⟩,⟨Z1010,(R Z4704 u124 124),Z7720,Z1010⟩,⟨Z1936,(R Z5750 u124 124),Z1936,Z1936⟩,⟨Z2870,Z6713,Z2870,Z2870⟩⟩,⟨⟨Z300,Z3868,Z7279,Z300⟩,⟨Z1287,(R Z5080 u86 86),Z7820,Z1287⟩,⟨(R Z2135 u107 107),Z6007,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3124,(R (R Z6805 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4178,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,Z5244,Z1452,Z1452⟩,⟨(R u49 Z2512 49),(R Z6195 u98 98),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3253 127),(R Z6907 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,Z7584,(R u79 Z748 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5402 u86 86) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6446,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3503,Z7014,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3722,Z7168,(R u36 Z154 36)⟩,⟨Z1046,(R Z4775 u102 102),(R Z7745 u98 98),Z1046⟩,⟨Z1983,(R Z5810 u102 102),Z1983,Z1983⟩,⟨(R Z2908 u88 88),Z6730,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3927,(R (R Z7313 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1330 90),Z5127,Z7852,(R u90 Z1330 90)⟩,⟨Z2301,Z6058,Z2301,Z2301⟩,⟨Z3177,Z6830,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R (R Z7511 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1493,(R Z5285 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z6267,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6936 u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4518 u102 102),Z7629,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1771 36),(R Z5493 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2738 113),Z6519,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,Z7047,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7089 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z939,(R (R Z4600 u102 102) u107 107),Z7665,Z939⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5642 u107 107),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2779,Z6602,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R (R Z7205 u24 24) u88 88) u98 98),(R u65 Z232 65)⟩,⟨Z1129,(R Z4852 u106 106),Z7774,Z1129⟩,⟨Z2034,(R Z5861 u107 107),Z2034,Z2034⟩,⟨Z2968,Z6758,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z411 1),(R Z4024 u106 106),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u1 Z411 1)⟩,⟨Z1369,(R Z5175 u106 106),Z1369,Z1369⟩,⟨Z2355,Z6110,Z2355,Z2355⟩,⟨Z3216,Z6854,Z3216,Z3216⟩⟩,⟨⟨Z694,(R (R Z4306 u86 86) u124 124),(R (R Z7533 u24 24) u88 88),Z694⟩,⟨(R u90 Z1527 90),(R Z5341 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2576 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3393,Z6973,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z7125,(R u1 Z40 1)⟩,⟨Z980,(R Z4656 u106 106),(R Z7695 u98 98),Z980⟩,⟨Z1923,(R Z5722 u102 102),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6662,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z270,Z3847,(R Z7254 u98 98),Z270⟩,⟨Z1247,(R Z5057 u86 86),Z7799,Z1247⟩,⟨Z2087,Z5963,Z2087,Z2087⟩,⟨(R u127 Z3057 127),Z6792,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4138,(R Z7450 u98 98),(R (R Z482 u12 12) u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5202 u86 86) u107 107),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u112 Z2390 112),Z6154,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3235 63),Z6884,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4360,(R (R Z7553 u24 24) u88 88),(R Z721 u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5382 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R Z6998 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7146,(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),(R Z4724 u124 124),Z7730,(R Z1017 u88 88)⟩,⟨Z1940,(R (R Z5790 u102 102) u107 107),Z1940,Z1940⟩,⟨(R Z2883 u24 24),(R (R Z6717 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3876,Z7290,(R u15 Z309 15)⟩,⟨(R u90 Z1318 90),(R Z5085 u86 86),Z7830,(R u90 Z1318 90)⟩,⟨Z2144,Z6026,Z2144,Z2144⟩,⟨(R u63 Z3128 63),Z6812,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4186,(R (R Z7498 u24 24) u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1465,(R Z5256 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z6207,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6915,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4482,(R Z7593 u98 98),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5417 u86 86) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6466,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3515,Z7019,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z173,Z3737,Z7173,Z173⟩,⟨(R Z1072 u86 86),Z4783,(R Z7750 u98 98),(R Z1072 u86 86)⟩,⟨Z2004,(R (R Z5817 u106 106) u107 107),Z2004,Z2004⟩,⟨Z2912,Z6737,Z2912,Z2912⟩⟩,⟨⟨Z366,Z3971,(R (R Z7318 u24 24) u88 88),Z366⟩,⟨(R u90 Z1334 90),(R Z5136 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨Z3195,Z6835,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),(R (R Z7515 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1497,(R Z5295 u106 106),Z1497,Z1497⟩,⟨Z2541,(R (R Z6294 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3318,Z6944,Z3318,Z3318⟩⟩,⟨⟨Z877,Z4524,Z7636,Z877⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6543 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7055,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7069,(R u1 Z4 1)⟩,⟨(R Z889 u26 26),Z4536,(R Z7645 u98 98),(R Z889 u26 26)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5618 u102 102) u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2765,(R Z6557 u98 98),Z2765,Z2765⟩⟩,⟨⟨(R u76 Z184 76),Z3745,Z7185,(R u76 Z184 76)⟩,⟨Z1083,(R (R Z4792 u86 86) u106 106),(R Z7756 u98 98),Z1083⟩,⟨Z2013,(R (R Z5838 u106 106) u107 107),Z2013,Z2013⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3986 u86 86),(R Z7355 u98 98),(R Z378 u24 24)⟩,⟨(R u90 Z1339 90),(R Z5146 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2331,Z6079,Z2331,Z2331⟩,⟨Z3200,(R Z6840 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4279 u86 86) u102 102),(R (R Z7521 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1504,(R Z5305 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6310 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7097 u98 98),(R u65 Z28 65)⟩,⟨Z964,(R Z4618 u102 102),Z7676,Z964⟩,⟨Z1892,(R (R Z5673 u102 102) u106 106),Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u102 102),Z6622,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3817,(R (R Z7211 u24 24) u88 88),Z244⟩,⟨(R Z1154 u24 24),(R Z4873 u102 102),Z7783,(R Z1154 u24 24)⟩,⟨(R u36 Z2043 36),Z5907,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2989 u26 26),(R (R Z6765 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R (R Z7409 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1387,(R Z5182 u107 107),Z1387,Z1387⟩,⟨Z2366,Z6122,Z2366,Z2366⟩,⟨Z3222,Z6867,Z3222,Z3222⟩⟩,⟨⟨Z704,Z4326,(R (R Z7539 u24 24) u88 88),Z704⟩,⟨Z1536,(R Z5352 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2607 49),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,Z6980,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7131 u98 98),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),(R Z4682 u107 107),Z7703,(R Z995 u24 24)⟩,⟨Z1929,(R (R Z5732 u106 106) u107 107),Z1929,Z1929⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3859,Z7262,Z284⟩,⟨(R Z1260 u26 26),Z5070,Z7806,(R Z1260 u26 26)⟩,⟨Z2107,Z5982,Z2107,Z2107⟩,⟨Z3086,(R (R Z6797 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4156 u102 102),Z7471,(R u90 (R u76 Z488 76) 90)⟩,⟨(R u76 Z1426 76),(R Z5213 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6163,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3242 63),Z6895,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4428,(R (R Z7562 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5388 u86 86) u102 102) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2664 36),Z6402,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3489,Z7005,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7155,(R u65 Z128 65)⟩,⟨(R Z1022 u88 88),Z4751,(R Z7737 u98 98),(R Z1022 u88 88)⟩,⟨Z1945,(R (R Z5799 u102 102) u106 106),Z1945,Z1945⟩,⟨Z2891,Z6722,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z331 79),Z3882,Z7295,(R u79 Z331 79)⟩,⟨(R u90 Z1323 90),(R Z5095 u106 106),Z7839,(R u90 Z1323 90)⟩,⟨Z2155,Z6039,Z2155,Z2155⟩,⟨(R u127 Z3154 127),Z6818,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4206,(R (R Z7503 u24 24) u88 88),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1478,(R Z5266 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6223,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),Z6925,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z811,Z4496,Z7610,Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6487,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z7031,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7082 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z917,Z4550,(R Z7650 u98 98),Z917⟩,⟨(R u36 Z1824 36),(R Z5624 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2769,(R Z6566 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R Z7192 u98 98),(R u1 Z201 1)⟩,⟨Z1093,(R Z4798 u86 86),(R Z7764 u98 98),Z1093⟩,⟨(R Z2025 u111 111),(R (R Z5850 u106 106) u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z386,Z4002,Z7381,Z386⟩,⟨Z1344,(R (R Z5159 u102 102) u107 107),Z1344,Z1344⟩,⟨(R Z2343 u111 111),Z6091,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3208,(R Z6845 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z683,(R (R Z4286 u86 86) u106 106),(R (R (R Z7525 u24 24) u88 88) u98 98),Z683⟩,⟨Z1514,(R Z5316 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2550 49),Z6323,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R (R Z6953 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7104,(R u65 Z32 65)⟩,⟨Z969,Z4632,Z7684,Z969⟩,⟨Z1897,(R Z5692 u106 106),Z1897,Z1897⟩,⟨Z2806,Z6631,Z2806,Z2806⟩⟩,⟨⟨Z258,Z3828,Z7235,Z258⟩,⟨Z1174,Z4880,Z7791,Z1174⟩,⟨(R u112 Z2065 112),Z5939,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u90 Z3009 90),Z6782,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4122,(R Z7434 u98 98),(R u65 Z449 65)⟩,⟨Z1392,(R Z5193 u86 86),Z1392,Z1392⟩,⟨(R Z2370 u48 48),Z6135,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3226,Z6873,Z3226,Z3226⟩⟩,⟨⟨Z714,Z4338,(R (R Z7544 u24 24) u88 88),Z714⟩,⟨(R u90 Z1545 90),(R Z5362 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6988,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7136 u98 98),(R u65 Z66 65)⟩,⟨Z1004,(R Z4692 u107 107),Z7710,Z1004⟩,⟨Z1933,(R Z5738 u107 107),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z6698,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3863,Z7272,(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5076 u86 86),Z7814,(R u90 Z1267 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5999,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3095 u44 44),(R (R Z6802 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R Z4166 u107 107),Z7486,Z512⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5236,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u49 Z2509 49),Z6186,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4452,(R (R Z7566 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R (R Z5398 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2669,Z6434,Z2669,Z2669⟩,⟨Z3496,Z7010,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7160,Z141⟩,⟨Z1031,(R Z4768 u86 86),(R Z7741 u98 98),Z1031⟩,⟨Z1950,(R (R Z5804 u102 102) u107 107),Z1950,Z1950⟩,⟨Z2902,Z6727,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z341 79),Z3895,(R (R Z7308 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1327 90),(R Z5120 u106 106),Z7849,(R u90 Z1327 90)⟩,⟨(R Z2214 u44 44),(R (R Z6047 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),Z6825,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4222,(R (R Z7508 u24 24) u88 88),Z618⟩,⟨Z1490,(R Z5282 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z6933,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,Z7620,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1737,(R Z5489 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2731 113),Z6499,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z7036,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R (R Z7086 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4594 u102 102) u106 106),Z7657,Z926⟩,⟨(R u36 Z1831 36),(R Z5637 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2776,Z6587,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R (R Z7202 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z1099 u24 24),(R Z4831 u106 106),(R Z7768 u98 98),(R Z1099 u24 24)⟩,⟨Z2030,(R (R Z5855 u107 107) u124 124),Z2030,Z2030⟩,⟨(R u113 Z2956 113),Z6752,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4016 u102 102),(R (R Z7398 u24 24) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1361,(R Z5164 u102 102),Z1361,Z1361⟩,⟨Z2348,Z6102,Z2348,Z2348⟩,⟨Z3212,Z6850,Z3212,Z3212⟩⟩,⟨⟨Z691,(R Z4294 u86 86),(R (R (R Z7530 u24 24) u88 88) u98 98),Z691⟩,⟨(R Z1522 u26 26),(R (R Z5325 u86 86) u124 124),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2571 113),Z6339,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,(R (R Z6958 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7117,(R u1 Z37 1)⟩,⟨Z974,Z4646,(R Z7691 u98 98),Z974⟩,⟨(R Z1919 u102 102),(R (R Z5718 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6649,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z264,Z3832,(R Z7250 u98 98),Z264⟩,⟨(R Z1180 u88 88),(R Z4889 u107 107),Z7795,(R Z1180 u88 88)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6786,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4128 u86 86),(R Z7446 u98 98),Z459⟩,⟨Z1401,(R (R Z5199 u86 86) u102 102),Z1401,Z1401⟩,⟨(R u112 Z2377 112),Z6143,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3232 63),Z6881,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4348 u107 107),(R (R Z7549 u24 24) u88 88),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5370 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z6994 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7141,(R u1 Z92 1)⟩,⟨Z1011,Z4706,Z7722,Z1011⟩,⟨Z1937,Z5751,Z1937,Z1937⟩,⟨Z2871,Z6714,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z302 15),Z3873,Z7280,(R u15 Z302 15)⟩,⟨(R u90 Z1315 90),(R (R Z5081 u86 86) u106 106),Z7821,(R u90 Z1315 90)⟩,⟨Z2141,Z6015,Z2141,Z2141⟩,⟨(R u63 Z3125 63),Z6807,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4180,(R (R Z7492 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1453,Z5247,Z1453,Z1453⟩,⟨(R u49 Z2514 49),Z6198,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6909,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4472,Z7586,(R u79 Z749 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5410 u86 86) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2695 u124 124),(R Z6454 u98 98),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3505,Z7015,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3724,Z7169,(R u36 Z160 36)⟩,⟨Z1048,(R Z4777 u106 106),(R Z7746 u98 98),Z1048⟩,⟨Z1989,(R (R Z5814 u102 102) u124 124),Z1989,Z1989⟩,⟨(R Z2909 u88 88),Z6731,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z349,Z3930,(R (R Z7314 u24 24) u88 88),Z349⟩,⟨(R u90 Z1331 90),(R Z5129 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2303,Z6059,Z2303,Z2303⟩,⟨Z3182,Z6831,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),Z4250,(R (R (R Z7512 u24 24) u88 88) u98 98),(R u79 Z645 79)⟩,⟨Z1494,(R Z5290 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6279,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),Z6937,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4519 u102 102),Z7630,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1772 36),Z5587,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2739 113),Z6522,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z7049,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7091 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z941,(R Z4602 u102 102),Z7669,Z941⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5654 u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2781,Z6603,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R (R Z7206 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1141,(R Z4857 u124 124),Z7776,Z1141⟩,⟨(R u36 Z2036 36),(R Z5872 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2977,Z6760,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4026 u107 107),(R (R Z7402 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5176 u106 106) u124 124),Z1375,Z1375⟩,⟨Z2356,Z6111,Z2356,Z2356⟩,⟨Z3217,Z6855,Z3217,Z3217⟩⟩,⟨⟨Z695,(R (R Z4308 u86 86) u124 124),(R (R Z7535 u24 24) u88 88),Z695⟩,⟨Z1529,(R (R Z5343 u86 86) u102 102),Z1529,Z1529⟩,⟨(R Z2593 u98 98),(R (R Z6354 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3394,Z6974,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7127,(R u1 Z41 1)⟩,⟨Z984,(R Z4664 u106 106),(R Z7696 u98 98),Z984⟩,⟨Z1925,(R (R Z5723 u102 102) u124 124),Z1925,Z1925⟩,⟨(R u127 Z2834 127),Z6663,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z271,Z3848,(R Z7255 u98 98),Z271⟩,⟨Z1248,Z5060,Z7800,Z1248⟩,⟨Z2089,Z5967,Z2089,Z2089⟩,⟨(R u127 Z3062 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4142,(R Z7451 u98 98),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R Z5203 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6155,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4362 u124 124),(R (R Z7554 u24 24) u88 88),(R Z723 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R (R Z6394 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3464,(R Z6999 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,Z7148,(R u65 Z117 65)⟩,⟨(R Z1018 u88 88),Z4726,Z7731,(R Z1018 u88 88)⟩,⟨Z1941,(R Z5793 u102 102),Z1941,Z1941⟩,⟨(R Z2884 u24 24),Z6718,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3878,Z7291,(R u15 Z314 15)⟩,⟨(R u90 Z1319 90),(R (R Z5086 u86 86) u124 124),Z7831,(R u90 Z1319 90)⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u63 Z3140 63),Z6814,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4188,(R (R Z7499 u24 24) u88 88),(R u76 Z599 76)⟩,⟨Z1468,Z5257,Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6210,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z6917,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4484,(R Z7594 u98 98),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6470,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3517,Z7020,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3738,(R (R Z7174 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R Z1074 u86 86),(R Z4786 u86 86),(R Z7751 u98 98),(R Z1074 u86 86)⟩,⟨Z2006,(R Z5823 u107 107),Z2006,Z2006⟩,⟨(R u49 Z2920 49),(R Z6738 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3978,(R (R Z7319 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u90 Z1335 90),Z5137,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2327,Z6070,Z2327,Z2327⟩,⟨Z3196,Z6836,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R Z4266 u86 86),(R (R Z7516 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5296 u106 106) u124 124),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6945,Z3320,Z3320⟩⟩,⟨⟨(R Z885 u26 26),(R Z4526 u106 106),Z7637,(R Z885 u26 26)⟩,⟨Z1810,(R Z5599 u102 102),Z1810,Z1810⟩,⟨Z2750,(R Z6546 u98 98),Z2750,Z2750⟩,⟨Z3559,(R Z7058 u98 98),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7072 u98 98),(R u1 Z5 1)⟩,⟨(R u90 Z904 90),Z4542,(R Z7646 u98 98),(R u90 Z904 90)⟩,⟨(R u36 Z1819 36),(R (R Z5619 u102 102) u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2766,(R Z6559 u98 98),Z2766,Z2766⟩⟩,⟨⟨(R Z190 u100 100),Z3746,(R (R Z7188 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1084,(R (R Z4793 u86 86) u107 107),(R Z7757 u98 98),Z1084⟩,⟨Z2015,(R (R Z5840 u106 106) u107 107),Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z6744,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3990,(R Z7356 u98 98),(R Z379 u24 24)⟩,⟨(R u90 Z1340 90),Z5147,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2339,Z6086,Z2339,Z2339⟩,⟨Z3201,(R Z6841 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z669,(R (R Z4280 u86 86) u102 102),(R (R (R Z7522 u24 24) u88 88) u98 98),Z669⟩,⟨Z1508,(R Z5310 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2547 49),(R Z6311 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R (R Z6950 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7099,(R u65 Z29 65)⟩,⟨Z965,(R Z4620 u102 102),Z7677,Z965⟩,⟨Z1893,(R (R Z5674 u102 102) u107 107),Z1893,Z1893⟩,⟨(R (R Z2803 u86 86) u102 102),Z6623,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3823,(R (R Z7212 u24 24) u88 88),Z247⟩,⟨Z1167,(R (R Z4874 u102 102) u124 124),Z7784,Z1167⟩,⟨Z2046,Z5911,Z2046,Z2046⟩,⟨(R Z2990 u26 26),Z6767,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u124 124),(R (R Z7410 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨Z2367,Z6127,Z2367,Z2367⟩,⟨Z3223,Z6868,Z3223,Z3223⟩⟩,⟨⟨Z705,Z4328,(R (R Z7540 u24 24) u88 88),Z705⟩,⟨(R u90 Z1538 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2609 49),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3415,(R Z6982 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7133 u98 98),(R u65 Z62 65)⟩,⟨Z998,(R Z4684 u107 107),Z7704,Z998⟩,⟨Z1930,(R Z5735 u106 106),Z1930,Z1930⟩,⟨(R u127 Z2847 127),Z6694,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,Z7264,(R Z294 u86 86)⟩,⟨(R u90 Z1262 90),(R Z5071 u124 124),Z7807,(R u90 Z1262 90)⟩,⟨Z2108,Z5986,Z2108,Z2108⟩,⟨(R Z3092 u44 44),(R (R Z6798 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z496 76),Z4158,Z7472,(R u76 Z496 76)⟩,⟨(R u76 Z1428 76),(R Z5215 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6166,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4434 u102 102),(R (R Z7563 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R Z5389 u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,(R Z6411 u98 98),Z2665,Z2665⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7156,(R u65 Z129 65)⟩,⟨Z1023,(R Z4752 u86 86),(R Z7738 u98 98),Z1023⟩,⟨Z1946,(R (R (R Z5800 u102 102) u106 106) u124 124),Z1946,Z1946⟩,⟨Z2896,Z6723,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z3883,Z7296,(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),Z5115,Z7840,(R u90 Z1324 90)⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z6819 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4210,(R (R Z7504 u24 24) u88 88),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1479,(R Z5277 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2530 113),Z6226,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z6929,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4502,Z7615,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1723 36),Z5463,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2707 49),Z6490,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3527,Z7032,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R (R Z7083 u24 24) u88 88),(R u1 Z14 1)⟩,⟨Z922,Z4552,(R Z7651 u98 98),Z922⟩,⟨(R u36 Z1825 36),(R Z5626 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2773,Z6571,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z211 1),Z3763,Z7195,(R u1 Z211 1)⟩,⟨Z1094,(R Z4804 u102 102),(R Z7765 u98 98),Z1094⟩,⟨(R Z2027 u111 111),(R Z5851 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2952 113),Z6748,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z392,Z4006,Z7382,Z392⟩,⟨Z1349,(R Z5160 u102 102),Z1349,Z1349⟩,⟨(R Z2344 u111 111),Z6094,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3209,(R Z6846 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z688,(R (R Z4288 u86 86) u106 106),(R (R (R Z7527 u24 24) u88 88) u98 98),Z688⟩,⟨Z1515,(R (R Z5318 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2551 49),Z6326,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R (R Z6955 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7108 u98 98),(R u65 Z34 65)⟩,⟨Z970,Z4638,(R Z7688 u98 98),Z970⟩,⟨Z1911,(R Z5693 u107 107),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6639,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z261,Z3829,Z7236,Z261⟩,⟨(R Z1176 u88 88),(R (R Z4883 u106 106) u107 107),Z7792,(R Z1176 u88 88)⟩,⟨Z2066,Z5943,Z2066,Z2066⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6783 u98 98),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4125 u86 86),Z7436,(R u65 Z450 65)⟩,⟨Z1393,(R Z5195 u86 86),Z1393,Z1393⟩,⟨(R Z2371 u48 48),Z6138,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3227,Z6878,Z3227,Z3227⟩⟩,⟨⟨Z715,Z4340,(R (R Z7545 u24 24) u88 88),Z715⟩,⟨(R Z1550 u86 86),(R (R Z5364 u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z6990,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7137,(R u65 Z67 65)⟩,⟨Z1005,Z4698,Z7715,Z1005⟩,⟨Z1934,(R Z5740 u107 107),Z1934,Z1934⟩,⟨Z2855,Z6703,Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3864,Z7274,(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R Z5077 u86 86),Z7815,(R u90 Z1268 90)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6003,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R Z3096 u44 44),(R (R Z6803 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4168 u107 107),(R (R Z7489 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),(R Z5238 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2510 49),Z6190,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6905,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4458,(R Z7578 u98 98),(R u15 Z741 15)⟩,⟨Z1645,(R (R Z5400 u86 86) u106 106),Z1645,Z1645⟩,⟨Z2680,Z6439,Z2680,Z2680⟩,⟨Z3498,Z7012,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3719,Z7162,(R u36 Z148 36)⟩,⟨Z1032,Z4771,(R Z7742 u98 98),Z1032⟩,⟨Z1977,(R (R (R Z5805 u102 102) u107 107) u124 124),Z1977,Z1977⟩,⟨Z2906,Z6728,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z343 79),Z3903,(R (R Z7309 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1328 90),(R Z5121 u107 107),Z7850,(R u90 Z1328 90)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6826,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4226 u106 106),(R (R Z7509 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z5283 u102 102) u124 124),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6255 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6934,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4512,Z7627,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6503,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R (R Z7039 u24 24) u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z7087 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z934,(R (R Z4596 u102 102) u106 106),Z7660,Z934⟩,⟨(R u36 Z1834 36),(R Z5638 u107 107),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2777,Z6591,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R (R Z7203 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1100 u24 24),(R Z4836 u124 124),Z7769,(R Z1100 u24 24)⟩,⟨(R u36 Z2031 36),(R Z5856 u107 107),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2958 113),(R Z6754 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4018,(R (R Z7399 u24 24) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1364,(R Z5166 u107 107),Z1364,Z1364⟩,⟨Z2353,Z6103,Z2353,Z2353⟩,⟨Z3214,Z6852,Z3214,Z3214⟩⟩,⟨⟨Z692,(R Z4296 u86 86),(R (R Z7531 u24 24) u88 88),Z692⟩,⟨(R Z1525 u26 26),(R Z5326 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2572 113),Z6342,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z6961 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7118 u98 98),(R u1 Z38 1)⟩,⟨Z978,Z4648,(R Z7693 u98 98),Z978⟩,⟨(R Z1920 u102 102),(R (R Z5719 u102 102) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6658,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z265,Z3842,(R Z7251 u98 98),Z265⟩,⟨Z1181,(R (R Z4892 u107 107) u124 124),Z7796,Z1181⟩,⟨Z2084,Z5959,Z2084,Z2084⟩,⟨(R u63 Z3036 63),Z6790,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z466,Z4130,(R Z7447 u98 98),Z466⟩,⟨Z1403,(R Z5200 u86 86),Z1403,Z1403⟩,⟨(R u112 Z2378 112),Z6146,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3233 63),Z6882,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4352,(R (R Z7550 u24 24) u88 88),(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5371 u86 86) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z6995 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7143,(R u1 Z104 1)⟩,⟨Z1012,Z4708,Z7727,Z1012⟩,⟨Z1938,(R Z5752 u124 124),Z1938,Z1938⟩,⟨Z2880,Z6715,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z305 15),Z3874,Z7282,(R u15 Z305 15)⟩,⟨(R u90 Z1316 90),(R (R Z5082 u86 86) u107 107),Z7822,(R u90 Z1316 90)⟩,⟨Z2142,Z6019,Z2142,Z2142⟩,⟨(R u63 Z3126 63),(R Z6808 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4182 u124 124),(R (R Z7494 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1454,(R Z5251 u106 106),Z1454,Z1454⟩,⟨(R u49 Z2515 49),Z6199,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6910,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4478 u102 102),(R Z7590 u98 98),(R u79 Z751 79)⟩,⟨Z1659,(R (R Z5415 u86 86) u124 124),Z1659,Z1659⟩,⟨(R Z2696 u100 100),(R Z6455 u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3506,Z7016,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,Z7170,(R Z162 u12 12)⟩,⟨(R Z1070 u86 86),Z4781,(R Z7747 u98 98),(R Z1070 u86 86)⟩,⟨Z2001,(R Z5815 u102 102),Z2001,Z2001⟩,⟨(R Z2910 u88 88),(R (R Z6734 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z353,Z3931,(R (R Z7316 u24 24) u88 88),Z353⟩,⟨(R u90 Z1332 90),(R Z5131 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2318,(R Z6062 u98 98),Z2318,Z2318⟩,⟨Z3188,Z6832,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),(R Z4254 u86 86),(R (R Z7513 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1495,(R (R Z5292 u106 106) u107 107),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6283,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6939,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z864,(R Z4520 u102 102),(R Z7633 u98 98),Z864⟩,⟨(R u36 Z1773 36),(R Z5591 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2743 113),(R Z6535 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7052,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7092 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z948,(R Z4604 u102 102),Z7670,Z948⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5656 u106 106),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2790,Z6607,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R (R Z7207 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1142,(R Z4868 u102 102),Z7779,Z1142⟩,⟨(R u36 Z2037 36),Z5875,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2979,Z6761,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),Z4030,(R (R Z7404 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1376,(R Z5177 u106 106),Z1376,Z1376⟩,⟨Z2357,(R (R Z6114 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3218,Z6861,Z3218,Z3218⟩⟩,⟨⟨Z696,(R Z4310 u86 86),(R (R Z7536 u24 24) u88 88),Z696⟩,⟨Z1530,(R Z5344 u86 86),Z1530,Z1530⟩,⟨Z2594,(R (R Z6358 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3395,Z6975,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z7128 u98 98),(R u1 Z42 1)⟩,⟨Z985,(R (R Z4668 u106 106) u124 124),Z7699,Z985⟩,⟨Z1926,(R Z5724 u102 102),Z1926,Z1926⟩,⟨(R u127 Z2837 127),Z6666,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z272,Z3849,(R Z7256 u98 98),Z272⟩,⟨(R Z1256 u26 26),Z5062,Z7801,(R Z1256 u26 26)⟩,⟨Z2090,(R (R Z5974 u24 24) u88 88),Z2090,Z2090⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z6794 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z484 u26 26),Z4146,Z7458,(R Z484 u26 26)⟩,⟨(R u90 Z1422 90),(R Z5205 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6158,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z6888,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4366,(R (R Z7555 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5384 u86 86) u102 102) u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R (R Z6395 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3465,(R Z7000 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,Z7149,(R u65 Z118 65)⟩,⟨(R Z1019 u88 88),Z4728,(R Z7733 u98 98),(R Z1019 u88 88)⟩,⟨Z1942,(R Z5795 u102 102),Z1942,Z1942⟩,⟨(R Z2885 u24 24),Z6719,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z3879,Z7292,(R u15 Z317 15)⟩,⟨(R u90 Z1320 90),(R Z5087 u86 86),Z7832,(R u90 Z1320 90)⟩,⟨Z2146,Z6031,Z2146,Z2146⟩,⟨(R u127 Z3151 127),Z6815,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4190 u86 86),(R (R Z7500 u24 24) u88 88),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1470,(R Z5259 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6218,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6918 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4488 u106 106),(R Z7595 u98 98),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6478,Z2700,Z2700⟩,⟨Z3521,Z7021,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3739,Z7176,(R u76 Z178 76)⟩,⟨Z1075,(R Z4788 u86 86),(R Z7752 u98 98),Z1075⟩,⟨Z2007,(R Z5825 u107 107),Z2007,Z2007⟩,⟨(R u49 Z2921 49),Z6739,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,Z3980,Z7340,Z375⟩,⟨(R u90 Z1336 90),(R Z5139 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2328,Z6071,Z2328,Z2328⟩,⟨Z3197,Z6837,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),(R Z4270 u86 86),(R (R Z7518 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1500,(R Z5297 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6299,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R Z6946 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z886 u26 26),(R Z4528 u106 106),Z7639,(R Z886 u26 26)⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5601 u106 106),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2753,(R Z6547 u98 98),Z2753,Z2753⟩,⟨Z3560,Z7062,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z7074,(R u1 Z6 1)⟩,⟨(R u90 Z905 90),Z4544,(R Z7648 u98 98),(R u90 Z905 90)⟩,⟨(R u36 Z1821 36),(R Z5622 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2767,(R Z6562 u98 98),Z2767,Z2767⟩⟩,⟨⟨Z194,Z3747,Z7190,Z194⟩,⟨Z1085,(R Z4796 u86 86),(R Z7758 u98 98),Z1085⟩,⟨Z2016,(R Z5844 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6745,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z380,Z3992,(R Z7360 u98 98),Z380⟩,⟨Z1341,(R Z5157 u102 102),Z1341,Z1341⟩,⟨Z2341,Z6087,Z2341,Z2341⟩,⟨Z3202,(R Z6842 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z671,(R Z4282 u86 86),(R (R (R Z7523 u24 24) u88 88) u98 98),Z671⟩,⟨Z1509,Z5311,Z1509,Z1509⟩,⟨(R u49 Z2548 49),Z6318,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R (R Z6951 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7101,(R u65 Z30 65)⟩,⟨Z966,(R Z4624 u106 106),Z7682,Z966⟩,⟨Z1894,(R Z5690 u106 106),Z1894,Z1894⟩,⟨(R (R Z2804 u86 86) u102 102),Z6626,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z249,Z3826,(R (R Z7213 u24 24) u88 88),Z249⟩,⟨Z1168,(R Z4875 u102 102),Z7785,Z1168⟩,⟨(R u36 Z2049 36),(R Z5915 u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u26 26),Z6776,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,Z7411,(R u65 Z446 65)⟩,⟨Z1389,(R Z5190 u124 124),Z1389,Z1389⟩,⟨Z2368,(R Z6130 u98 98),Z2368,Z2368⟩,⟨Z3224,Z6870,Z3224,Z3224⟩⟩,⟨⟨Z706,(R Z4334 u102 102),(R (R Z7542 u24 24) u88 88),Z706⟩,⟨(R u90 Z1539 90),(R (R Z5356 u86 86) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z7134 u98 98),(R u65 Z63 65)⟩,⟨Z999,(R (R Z4688 u107 107) u124 124),Z7706,Z999⟩,⟨Z1931,(R (R Z5736 u106 106) u124 124),Z1931,Z1931⟩,⟨(R u127 Z2849 127),Z6695,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7268,(R Z295 u102 102)⟩,⟨(R u90 Z1264 90),(R Z5073 u86 86),Z7812,(R u90 Z1264 90)⟩,⟨Z2109,(R Z5991 u98 98),Z2109,Z2109⟩,⟨Z3093,(R (R Z6799 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4160,Z7484,(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1431 90),(R Z5220 u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6174,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4448 u107 107),(R (R Z7564 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5390 u86 86) u106 106),Z1629,Z1629⟩,⟨(R u36 Z2666 36),Z6418,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3493,Z7008,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z7157,(R u65 Z130 65)⟩,⟨Z1025,(R Z4759 u102 102),(R Z7739 u98 98),Z1025⟩,⟨Z1947,(R (R Z5801 u102 102) u106 106),Z1947,Z1947⟩,⟨Z2897,Z6724,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),Z3884,Z7305,(R u79 Z335 79)⟩,⟨(R u90 Z1325 90),Z5116,Z7841,(R u90 Z1325 90)⟩,⟨(R Z2210 u44 44),Z6043,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3163 127),Z6820,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4212,(R (R Z7505 u24 24) u88 88),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1481,(R (R Z5278 u102 102) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6227,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z6930,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4504,Z7616,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1729,(R (R Z5474 u102 102) u106 106),Z1729,Z1729⟩,⟨(R u49 Z2719 49),(R Z6494 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7033,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z7084 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z924,(R Z4590 u102 102),Z7653,Z924⟩,⟨(R u36 Z1828 36),(R Z5635 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2774,Z6577,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7198,(R u1 Z213 1)⟩,⟨Z1095,(R Z4806 u106 106),(R Z7766 u98 98),Z1095⟩,⟨(R Z2028 u111 111),(R (R Z5852 u106 106) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2953 113),Z6749,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4008,Z7387,(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,(R Z5162 u102 102),Z1355,Z1355⟩,⟨(R Z2345 u111 111),Z6095,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3210,(R Z6847 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z689,(R (R Z4290 u86 86) u107 107),(R (R (R Z7528 u24 24) u88 88) u98 98),Z689⟩,⟨Z1516,(R (R Z5320 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z6334,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,(R (R Z6956 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7112,Z35⟩,⟨Z972,Z4640,(R Z7689 u98 98),Z972⟩,⟨Z1912,(R Z5697 u107 107),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6643,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,Z3830,(R Z7248 u98 98),Z262⟩,⟨(R Z1177 u88 88),(R Z4886 u106 106),Z7793,(R Z1177 u88 88)⟩,⟨(R u112 Z2076 112),Z5947,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z6784,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4126 u86 86),(R Z7444 u98 98),(R u65 Z452 65)⟩,⟨Z1394,(R Z5196 u86 86),Z1394,Z1394⟩,⟨(R Z2372 u48 48),Z6139,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3228,Z6879,Z3228,Z3228⟩⟩,⟨⟨Z716,(R Z4342 u106 106),(R (R Z7546 u24 24) u88 88),Z716⟩,⟨Z1553,(R Z5365 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2624 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z6992 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7138,(R u65 Z69 65)⟩,⟨Z1006,Z4700,Z7716,Z1006⟩,⟨Z1935,(R Z5742 u107 107),Z1935,Z1935⟩,⟨Z2859,Z6706,Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3866,Z7276,(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,(R (R Z5079 u86 86) u102 102),Z7817,Z1273⟩,⟨(R Z2134 u106 106),Z6006,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3097 u44 44),(R (R Z6804 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4172,(R (R Z7490 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5240 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6194 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6906,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4466,Z7582,(R u79 Z747 79)⟩,⟨(R Z1655 u80 80),(R (R (R Z5401 u86 86) u106 106) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2686,Z6442,Z2686,Z2686⟩,⟨Z3500,Z7013,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z153,Z3721,Z7167,Z153⟩,⟨Z1045,Z4773,(R Z7744 u98 98),Z1045⟩,⟨Z1978,(R (R Z5806 u102 102) u107 107),Z1978,Z1978⟩,⟨(R Z2907 u88 88),Z6729,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3911 u86 86),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u79 Z344 79)⟩,⟨(R u90 Z1329 90),(R Z5125 u124 124),Z7851,(R u90 Z1329 90)⟩,⟨Z2300,Z6054,Z2300,Z2300⟩,⟨Z3175,(R Z6829 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4234,(R (R Z7510 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1492,(R Z5284 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2535 113),Z6263,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z6935,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4517 u102 102),Z7628,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),(R (R Z5492 u106 106) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2733 113),Z6507,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R Z7043 u98 98),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7088 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z935,(R (R Z4598 u102 102) u107 107),Z7663,Z935⟩,⟨(R u36 Z1837 36),(R Z5640 u107 107),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2778,Z6595,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R (R Z7204 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1102 u24 24),(R Z4850 u102 102),Z7770,(R Z1102 u24 24)⟩,⟨Z2033,(R (R Z5860 u107 107) u124 124),Z2033,Z2033⟩,⟨Z2965,Z6755,Z2965,Z2965⟩⟩,⟨⟨Z406,Z4020,(R (R Z7400 u24 24) u88 88),Z406⟩,⟨Z1366,(R Z5173 u106 106),Z1366,Z1366⟩,⟨Z2354,Z6107,Z2354,Z2354⟩,⟨Z3215,Z6853,Z3215,Z3215⟩⟩,⟨⟨Z693,(R Z4302 u86 86),(R (R Z7532 u24 24) u88 88),Z693⟩,⟨(R Z1526 u26 26),(R Z5340 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2574 113),Z6346,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3392,(R Z6972 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7119,(R u1 Z39 1)⟩,⟨Z979,(R (R Z4652 u106 106) u107 107),(R Z7694 u98 98),Z979⟩,⟨(R Z1922 u102 102),(R Z5720 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2823 63),Z6659,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z267,Z3845,(R Z7253 u98 98),Z267⟩,⟨Z1235,(R Z4893 u107 107),Z7797,Z1235⟩,⟨Z2086,Z5962,Z2086,Z2086⟩,⟨(R u63 Z3037 63),Z6791,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4132,(R Z7449 u98 98),(R (R Z480 u12 12) u26 26)⟩,⟨Z1412,(R (R Z5201 u86 86) u106 106),Z1412,Z1412⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6883,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4358,(R (R Z7551 u24 24) u88 88),(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5372 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z6997 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,Z7145,(R u65 Z115 65)⟩,⟨Z1016,(R Z4722 u124 124),Z7728,Z1016⟩,⟨Z1939,(R (R Z5789 u102 102) u106 106),Z1939,Z1939⟩,⟨(R Z2882 u24 24),Z6716,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7288,(R u15 Z308 15)⟩,⟨(R u90 Z1317 90),(R Z5083 u86 86),Z7828,(R u90 Z1317 90)⟩,⟨Z2143,Z6023,Z2143,Z2143⟩,⟨(R u63 Z3127 63),Z6811,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4184 u124 124),(R (R Z7495 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1464,Z5255,Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6202,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z6914,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4480 u102 102),(R Z7591 u98 98),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6462,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3510,Z7018,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3735,Z7171,(R u76 Z172 76)⟩,⟨(R Z1071 u86 86),(R Z4782 u124 124),(R Z7748 u98 98),(R Z1071 u86 86)⟩,⟨Z2002,(R (R Z5816 u102 102) u124 124),Z2002,Z2002⟩,⟨(R Z2911 u88 88),Z6735,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z354,Z3955,(R (R Z7317 u24 24) u88 88),Z354⟩,⟨(R u90 Z1333 90),(R Z5132 u107 107),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2319,(R Z6063 u98 98),Z2319,Z2319⟩,⟨Z3194,Z6833,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),(R Z4256 u86 86),(R (R Z7514 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1496,(R Z5293 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6287,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6943,Z3317,Z3317⟩⟩,⟨⟨Z876,Z4522,Z7634,Z876⟩,⟨(R u36 Z1774 36),(R Z5596 u124 124),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2744 113),(R Z6539 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R (R Z7054 u24 24) u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7093 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z951,(R Z4612 u102 102),Z7671,Z951⟩,⟨Z1871,(R Z5661 u124 124),Z1871,Z1871⟩,⟨(R Z2800 u102 102),Z6615,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3814,(R (R Z7208 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R Z4869 u102 102) u106 106),Z7780,(R Z1150 u24 24)⟩,⟨Z2040,Z5879,Z2040,Z2040⟩,⟨(R Z2987 u26 26),Z6762,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),Z4032,(R (R Z7407 u24 24) u88 88),(R u1 Z423 1)⟩,⟨Z1381,(R Z5178 u107 107),Z1381,Z1381⟩,⟨Z2358,(R (R Z6115 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3220,Z6862,Z3220,Z3220⟩⟩,⟨⟨Z697,Z4318,(R (R Z7537 u24 24) u88 88),Z697⟩,⟨(R u90 Z1532 90),(R (R Z5345 u86 86) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z6978,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R Z7129 u98 98),(R u1 Z43 1)⟩,⟨Z986,(R Z4672 u106 106),Z7701,Z986⟩,⟨Z1927,(R Z5725 u106 106),Z1927,Z1927⟩,⟨(R u127 Z2840 127),Z6670,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z273,Z3854,Z7259,Z273⟩,⟨(R Z1257 u26 26),(R Z5064 u102 102),Z7802,(R Z1257 u26 26)⟩,⟨Z2104,(R (R Z5975 u24 24) u88 88),Z2104,Z2104⟩,⟨Z3075,(R (R Z6795 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4148,Z7459,(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5206 u86 86) u124 124),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6891 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R (R Z7556 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5385 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2655 36),(R (R Z6398 u24 24) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3467,Z7001,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7150,(R u65 Z126 65)⟩,⟨Z1020,(R Z4730 u124 124),(R Z7734 u98 98),Z1020⟩,⟨Z1943,(R (R (R Z5796 u102 102) u106 106) u107 107),Z1943,Z1943⟩,⟨Z2886,Z6720,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R (R Z7293 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),Z5091,Z7837,(R u90 Z1321 90)⟩,⟨Z2153,Z6034,Z2153,Z2153⟩,⟨(R u127 Z3152 127),Z6816,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4192 u86 86),(R (R Z7501 u24 24) u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1471,(R Z5261 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6219,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6920,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4490 u107 107),Z7601,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5452 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6482,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3522,Z7025,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z179,Z3741,Z7177,Z179⟩,⟨Z1081,(R (R Z4790 u86 86) u102 102),(R Z7753 u98 98),Z1081⟩,⟨Z2009,(R (R Z5826 u107 107) u124 124),Z2009,Z2009⟩,⟨(R u49 Z2927 49),Z6740,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3982,(R Z7343 u98 98),(R Z376 u24 24)⟩,⟨(R u90 Z1337 90),(R Z5141 u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2329,Z6075,Z2329,Z2329⟩,⟨Z3198,Z6838,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4272 u86 86),(R (R Z7519 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1502,(R Z5300 u107 107),Z1502,Z1502⟩,⟨(R u49 Z2544 49),Z6303,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R (R Z6947 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z887,(R Z4532 u107 107),(R Z7643 u98 98),Z887⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5606 u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2756,(R Z6554 u98 98),Z2756,Z2756⟩,⟨Z3561,Z7067,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36600 ok36600)
