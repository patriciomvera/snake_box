import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 8560235080896750436360) (lf 90117)) (node (lf 1237135) (lf 6715299469142098378768) (lf 13959397436) (lf 1237135)) (node (lf 14027432133) (lf 138553498501216) (lf 14027432133) (lf 14027432133)) (node (lf 7852679251) (lf 1044940126843371540) (lf 7852679251) (lf 7852679251))) (node (node (lf 684626317392527492) (lf 3219847) (lf 828743699055018004) (lf 684626317392527492)) (node (lf 1581231) (lf 138548666662936) (lf 1581231) (lf 1581231)) (node (lf 14430036119) (lf 1116992771199664182) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 13960208426) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 864780749122306076) (lf 101159096746020) (lf 5570256915)) (node (lf 106115288719513) (lf 9150404801462079504412) (lf 106115288719513) (lf 106115288719513)) (node (lf 942181) (lf 8265123242996786741326) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 107764958068804) (lf 2056415) (lf 2056415))) (node (node (lf 101715094446217) (lf 123158390014048) (lf 945866977925742634) (lf 101715094446217)) (node (lf 11953940561512800755778) (lf 15033860192) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 131957033582820) (lf 12818087948) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522841) (lf 882780298318807048) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3473751) (lf 111055640756236) (lf 1597579)) (node (lf 10805813401) (lf 9664266256) (lf 8560199085085080240196) (lf 10805813401)) (node (lf 8781650092566125297806) (lf 9298077843139431333934) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 14965768228) (lf 2007157) (lf 2007157))) (node (node (lf 42332338626571) (lf 878285499884830736) (lf 1098959680723828756) (lf 42332338626571)) (node (lf 133602945179827) (lf 7600923333064909127704) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 918839882200711232) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 1044940128856637490) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1243008891927830546) (lf 13087653934) (lf 107758314094628) (lf 1243008891927830546)) (node (lf 67624059232299) (lf 981870486714122268) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 122608700391487) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 108858027245638) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 107214866546746) (lf 8560172053591711318066) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 12482838586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517099) (lf 107758515421196) (lf 16980517099) (lf 16980517099)) (node (lf 3162411) (lf 74769609555976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 101161244229644) (lf 13221666949)) (node (lf 1466531) (lf 7084387473004291375120) (lf 9002956972751445442630) (lf 1466531)) (node (lf 1080987069898670224) (lf 1135009372759359546) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980582645) (lf 127550328922148) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 81370034962452) (lf 5301985295)) (node (lf 1098979476296319124) (lf 9298167903037351002136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 8265123235300205346880) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 1044940129259290680) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 13691805772) (lf 115454895603748) (lf 12147990677)) (node (lf 1423205656265465884) (lf 8043744272225569259548) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16443580645) (lf 105012487602184) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 1044957722653294666) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 123158389325896) (lf 9002893914660080746552) (lf 33537050976269)) (node (lf 1477220814650114056) (lf 13690830920) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449960527) (lf 6376095756) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 801715506637062152) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 114362765885452) (lf 11208417415)) (node (lf 1035927981531652258) (lf 8264843990133075312664) (lf 1044950569250947154) (lf 1035927981531652258)) (node (lf 2007251) (lf 981896881033134156) (lf 2007251) (lf 2007251)) (node (lf 16712130743) (lf 945860936248999974) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 918841536568459288) (lf 9002920916466635718676) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 7527055294175667142684) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 1135026961187029064) (lf 1843423) (lf 1843423)) (node (lf 140754468946164) (lf 127556167467068) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159239) (lf 16913031292) (lf 882806686598234154) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 112161863598126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 122609506254856) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 122609640112210) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 1008923977362178134) (lf 1044936275599786040) (lf 221207)) (node (lf 129207314800843) (lf 119860592590926) (lf 129207314800843) (lf 129207314800843)) (node (lf 202318730371182) (lf 122605479100436) (lf 202318730371182) (lf 202318730371182)) (node (lf 3195205) (lf 882780299929878536) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 81366276538380) (lf 155659)) (node (lf 8191210140627507527822) (lf 85771570872336) (lf 1044950569250865212) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 864790096179101742) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1099000914557960212) (lf 8255332403) (lf 8255332403))) (node (node (lf 83572548509828) (lf 3506557) (lf 945837291111481364) (lf 83572548509828)) (node (lf 1581201) (lf 98966247637016) (lf 1581201) (lf 1581201)) (node (lf 1761433) (lf 8265006138411358617658) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 127556167467050) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 114361557778468) (lf 12013707411)) (node (lf 136902151184565) (lf 8855274910680699322396) (lf 136902151184565) (lf 136902151184565)) (node (lf 843811) (lf 9150593984532266614870) (lf 843811) (lf 843811)) (node (lf 2023615) (lf 1044942872669577284) (lf 2023615) (lf 2023615))) (node (node (lf 12416458905) (lf 107214598111286) (lf 13959397418) (lf 12416458905)) (node (lf 11953940561512599404548) (lf 102266795671606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 122606686879756) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 74772964802568) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3391835) (lf 127550328438796) (lf 872488965)) (node (lf 10805780625) (lf 123154966773776) (lf 1098992671441977412) (lf 10805780625)) (node (lf 132505178595533) (lf 837769598329110582) (lf 132505178595533) (lf 132505178595533)) (node (lf 13724936103172250681444) (lf 108864469516324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 7231952420594004721684) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 9298023787849274884120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 1135012667535720512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 101161445589048) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 1597620) (lf 945864778902454308) (lf 99516071190675)) (node (lf 138001260109979) (lf 1134992876326420508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 13960208479) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1044957722384859206) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 1080966176089964602) (lf 1044932977064902706) (lf 14698373275)) (node (lf 118211393151111) (lf 131953878499386) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974501) (lf 122608834625548) (lf 1974501) (lf 1974501)) (node (lf 3326251) (lf 891787497707962376) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 13959135244) (lf 2617319431)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 945870284513755210) (lf 1315106069256880132)) (node (lf 50033618214931) (lf 963875885453852736) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 134155384815652) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 7453367392674450538516) (lf 13892722831)) (node (lf 31339772796967) (lf 102265050841116) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 122608700391484) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1677910023) (lf 14362001475) (lf 1099005860212703268) (lf 1677910023)) (node (lf 516151) (lf 8855419025868775440412) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1004403881100640264) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 115462680338514) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 927853686511222860) (lf 8560181064089500958776) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 15033172040) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 127558314950668) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 828737104401334280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3195253) (lf 1098989367538040844) (lf 1122313)) (node (lf 58827831894059) (lf 12080840728) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007189) (lf 1008919578309034062) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 1044957720237375526) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940559) (lf 981891931351760920) (lf 1098992668220751892) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 837768497206870044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1135043453861691464) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 891820484734795844) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 927848737299611694) (lf 107756703416362) (lf 1253401)) (node (lf 1597507) (lf 123156980039726) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 105012488011784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1099000918718709842) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 1008926176385433690) (lf 909834881834975292) (lf 778263)) (node (lf 8634058123378647646346) (lf 138552290541646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974511) (lf 891817739512496148) (lf 1974511) (lf 1974511)) (node (lf 3162439) (lf 936857583271591944) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 114359141564428) (lf 1204357)) (node (lf 4362346525) (lf 702640711539064848) (lf 7453376426261984362564) (lf 4362346525)) (node (lf 114912858300615) (lf 1008905284255219758) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 6375686180) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 3441023) (lf 747678906030800916) (lf 5033271307)) (node (lf 131954281660560) (lf 1008905282778824728) (lf 131954281660560) (lf 131954281660560)) (node (lf 2040033) (lf 1135009369000837178) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 1004403883919212594) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 111055640952868) (lf 14161240211)) (node (lf 1116998273120780468) (lf 7600923335263932383260) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 9298239996915272777818) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1099000917779185732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 981891933365026870) (lf 936849889508655154) (lf 3959660571)) (node (lf 47834058006599) (lf 113261912113206) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 122607492284428) (lf 8255266859) (lf 8255266859)) (node (lf 3195173) (lf 666607515668217864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 111055640805388) (lf 1409392645)) (node (lf 15100813457) (lf 819754097892048912) (lf 1098986069003305028) (lf 15100813457)) (node (lf 132505178595473) (lf 981884786405228598) (lf 132505178595473) (lf 132505178595473)) (node (lf 1675407239156768868) (lf 122609103093796) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 9887797112474236461060) (lf 837759150552727568) (lf 828743701471100948) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 8265105198911463276568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 9298077853035035983936) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 891817741928415288) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 13087752250) (lf 945866977925742628) (lf 12147925139)) (node (lf 137451705688218) (lf 8265060165114212745244) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876069) (lf 74773166129160) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 114362766843978) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537051025429) (lf 1008911880586788928) (lf 1044936275599523896) (lf 33537051025429)) (node (lf 1035941177349128326) (lf 112163071557696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2072805) (lf 13960208396) (lf 2072805) (lf 2072805)) (node (lf 3506479) (lf 1044909887320260616) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 891820483057057804) (lf 4764917767)) (node (lf 56628540203047) (lf 9150503874056812068880) (lf 8560235117180634153034) (lf 56628540203047)) (node (lf 12470512453668770955282) (lf 1116998272784728128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 1004403883113906214) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706439) (lf 13087473688) (lf 9002893894868871446548) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 113260167282716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 1080976068271767624) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 13960208444) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659603) (lf 15033720928) (lf 882796790993616934) (lf 5838659603)) (node (lf 1564855) (lf 9298167905236374257692) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 882780300131205128) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 14966980700) (lf 3178761) (lf 3178761))) (node (node (lf 87971467575444) (lf 1135019269370642508) (lf 909828285973217336) (lf 87971467575444)) (node (lf 58829979639883) (lf 113263388508236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 105013292859412) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 891787497708158984) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 134154378182668) (lf 13745036271621)) (node (lf 1433647) (lf 10201137176) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1080987067951743072) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 101161445556266) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 936836693155233928) (lf 1116999920173121560) (lf 9003056024455457079316) (lf 936836693155233928)) (node (lf 66524816023607) (lf 963869286773473308) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 8265105227498765598796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 1004413780731969604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 1116999921649516590) (lf 114362363183146) (lf 31337759285257)) (node (lf 680003) (lf 12215287862) (lf 680003) (lf 680003)) (node (lf 66527500738633) (lf 1044909887320743944) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195157) (lf 134155384815708) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 1117015865977405536) (lf 1044942872669356092) (lf 1319063)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 1004413777510744084) (lf 1974505) (lf 1974505)) (node (lf 3424585) (lf 909801897694150664) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1098959680723648524) (lf 1204359)) (node (lf 6509830169) (lf 12080775184) (lf 9002902928456405270596) (lf 6509830169)) (node (lf 114912858267791) (lf 8855301942174068244526) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 101161445556260) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 1335363) (lf 81367887331348) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 8855256894083166552088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354475983000) (lf 8855446063959214129210) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114409) (lf 891817741525762098) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 134148203708452) (lf 15944596496403)) (node (lf 1116998273120764056) (lf 9150449837458353291292) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1876131) (lf 122604673818632) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 114362497622086) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 7453367409167124955186) (lf 10537361555)) (node (lf 47834057990151) (lf 131953610063926) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 12818284556) (lf 2056427) (lf 2056427)) (node (lf 3326245) (lf 936830095480487944) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342685) (lf 891813885987192844) (lf 4630683653)) (node (lf 319523) (lf 1008905282241953808) (lf 114362497597510) (lf 319523)) (node (lf 132506252353681) (lf 1135007173736103990) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549875) (lf 122609640030244) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 918841536031588368) (lf 891794094777925652) (lf 3154255887)) (node (lf 134702591025301) (lf 9150566928849641881624) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331868826) (lf 9298086860234290741312) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 114361558097976) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876933) (lf 1335368) (lf 115462680231972) (lf 10268876933)) (node (lf 68723839311901) (lf 7896134290838605381660) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 105012487553032) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 111063492952138) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477269) (lf 112163272884296) (lf 936856486981173304) (lf 33537319477269)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 115455096930316) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 909801896485928968) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1044942872669356044) (lf 11208302727)) (node (lf 127005875364007) (lf 7084252369413516525592) (lf 1098993771758911570) (lf 127005875364007)) (node (lf 16309248211) (lf 119858847760456) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 1004411579695415334) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 878304192119652376) (lf 8560181044298291658772) (lf 9346855575561)) (node (lf 135802102669491) (lf 131951865233436) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 981902372551442504) (lf 794719) (lf 794719)) (node (lf 14020102025499227422780) (lf 122609640030268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10268893319) (lf 16107724912) (lf 936857585284857894) (lf 10268893319)) (node (lf 11806208975238779568160) (lf 100067235512366) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 909832137216704520) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 134154378797172) (lf 3326217) (lf 3326217))) (node (node (lf 10738704532) (lf 1080977173353726030) (lf 1044949475108126776) (lf 10738704532)) (node (lf 99740291233317385788735498) (lf 131955086458956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1004400583371014164) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 1044909887320457224) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 127550328897548) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 119856968712216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 8265006136212335362102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 108864469516330) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 91265639432228) (lf 3422724115)) (node (lf 1405189058732695606) (lf 1135006072613863452) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101206689) (lf 9298167931624653324364) (lf 15101206689) (lf 15101206689)) (node (lf 2105567) (lf 122609506746436) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 13087703112) (lf 1098986069003108394) (lf 10330428900450345598984)) (node (lf 1728707) (lf 13691682892) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 1099000913752653832) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375385) (lf 666607512983797768) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 1135039060579942512) (lf 114362765885500) (lf 1269911)) (node (lf 1495245658989871116) (lf 136354072559706) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 17248952553) (lf 1004418175557320724) (lf 17248952553) (lf 17248952553)) (node (lf 3244363) (lf 114358336847880) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 1044909887320719368) (lf 155653)) (node (lf 1564823) (lf 7084234350616960499728) (lf 127557308317756) (lf 1564823)) (node (lf 114362968260804) (lf 136355548954736) (lf 114362968260804) (lf 114362968260804)) (node (lf 7852679219) (lf 1044916484390510612) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174032212100) (lf 3391869) (lf 81367887282196) (lf 79174032212100)) (node (lf 1433745) (lf 7084333434206809341976) (lf 1433745) (lf 1433745)) (node (lf 9076798001593970114710) (lf 7896125297933001785398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 13959421994) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 107212853280796) (lf 882806686598234148) (lf 5570453523)) (node (lf 136902151184567) (lf 837755297430192156) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 8265123247394833252438) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 107758515617860) (lf 2056383) (lf 2056383))) (node (node (lf 10268876937) (lf 131953476264048) (lf 111056849027114) (lf 10268876937)) (node (lf 11953832472922519257092) (lf 16107602032) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093924) (lf 6375637004) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391773) (lf 891787497707765768) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490135) (lf 13958938636) (lf 1597587)) (node (lf 10805813393) (lf 112159850332176) (lf 9002920942854914785348) (lf 10805813393)) (node (lf 8781650092566125265038) (lf 8265069182209072152622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867123) (lf 107764957872164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143932939) (lf 734172510832263184) (lf 801722101559345172) (lf 42333143932939)) (node (lf 102816485367955) (lf 7896071238244798824472) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398212635) (lf 1008911876090298432) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018041) (lf 1044957721042681906) (lf 17249018041) (lf 17249018041))) (node (node (lf 1243006692703223812) (lf 1474595) (lf 1044942872669356068) (lf 1243006692703223812)) (node (lf 67623924949019) (lf 1008892084880998428) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990891) (lf 107764958093380) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 122608834805830) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 9002893911361545863218) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974507) (lf 122608700391436) (lf 1974507) (lf 1974507)) (node (lf 3195179) (lf 828737101985251336) (lf 3195179) (lf 3195179)))) (node (node (node (lf 107762072748165) (lf 3473761) (lf 1044936275599491084) (lf 107762072748165)) (node (lf 160531180961796) (lf 9297996761853464100880) (lf 1044943972181180486) (lf 160531180961796)) (node (lf 1080987069898653840) (lf 105565196451904) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 139104933028021) (lf 127558314950692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 1044916484390223892) (lf 9731956875)) (node (lf 134152566751380) (lf 95667980976156) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555816989) (lf 8855446067257749012544) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1099000916973879352) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 13825761358) (lf 1044950569250865188) (lf 12147925125)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 860285394489851912) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1098989367538212938) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 131954482479176) (lf 936857586492817464) (lf 51129237020685)) (node (lf 12101532526851584983048) (lf 13825065032) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449731119) (lf 14966030348) (lf 7449731119) (lf 7449731119)) (node (lf 3211577) (lf 7231952413996934955016) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 945866977925742604) (lf 13355901063)) (node (lf 1035923583015338118) (lf 9150287705672744402968) (lf 1098993765584699474) (lf 1035923583015338118)) (node (lf 1728661) (lf 1008918478797406284) (lf 1728661) (lf 1728661)) (node (lf 16577880279) (lf 1004418176765280294) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 927848735823216664) (lf 945870280889876500) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 7600842270470639566876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1117015860944044104) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 127558314950716) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 909828284765110314) (lf 14429642887)) (node (lf 12953526433) (lf 113261375242286) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 945860934235734024) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 1044957723190165586) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1080981571400237142) (lf 1098979471933538360) (lf 221199)) (node (lf 120410416439435) (lf 123159127523406) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 882810540257738772) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260741) (lf 8560172030501967134728) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 828743699054886924) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 810733704497561616) (lf 127550328897596) (lf 1318945)) (node (lf 12322920488879339945998) (lf 98967724032046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 105014500835364) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 3539325) (lf 81370034765844) (lf 1138699)) (node (lf 1974465) (lf 918833290231250968) (lf 1974465) (lf 1974465)) (node (lf 16711950551) (lf 8855301948771138011194) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 127558314950698) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 101161244229668) (lf 12013723795)) (node (lf 136901614280857) (lf 9150422815860589019164) (lf 136901614280857) (lf 136901614280857)) (node (lf 942187) (lf 9298167937122211463254) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1044957722250641476) (lf 1958111) (lf 1958111))) (node (node (lf 12416393353) (lf 918841538581725238) (lf 127557308317738) (lf 12416393353)) (node (lf 13758931077) (lf 105565330604086) (lf 13758931077) (lf 13758931077)) (node (lf 7449960523) (lf 12818137100) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 1044909887320064008) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 134148203511820) (lf 1409359877)) (node (lf 12953329817) (lf 131951059927056) (lf 945863680062013508) (lf 12953329817)) (node (lf 114912858316945) (lf 864791196093382710) (lf 114912858316945) (lf 114912858316945)) (node (lf 1675407239156768882) (lf 108858027065380) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9887797105876965343236) (lf 878297594512916496) (lf 7305739396888977145876) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 1008889885857742872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 8265060184905422045248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 882810542673657912) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 12215148598) (lf 108857825738788) (lf 10268876947)) (node (lf 104466155454618) (lf 7600977378459460927516) (lf 104466155454618) (lf 104466155454618)) (node (lf 1990819) (lf 122609640030271) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 1098987173548294214) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 882806686598266936) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 136351925076026) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517069) (lf 111063492804620) (lf 16980517069) (lf 16980517069)) (node (lf 3359023) (lf 909801896485879816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 115454224334860) (lf 4764803079)) (node (lf 1315106069256880132) (lf 1008885487811231760) (lf 114362766032970) (lf 1315106069256880132)) (node (lf 12470512453668972421186) (lf 981890283963367488) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 122606686912550) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 936856484565254164) (lf 11745222795)) (node (lf 31339772698647) (lf 105563585773596) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 927853678659469384) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084797) (lf 108864469516348) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 14362894422) (lf 909818389160345638) (lf 3691192343)) (node (lf 516143) (lf 9298140883638609985564) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 105012487749640) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 122609641062482) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 963882483530252364) (lf 9002902921859335503928) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 16107044936) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 134153237331980) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 8560117987306438590472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 115462680231948) (lf 13745036271623)) (node (lf 10994520702000933650442) (lf 100065759117336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443285653) (lf 981902378591273046) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 1098983323579875366) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 1008913529116033048) (lf 945837291782946836) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 864790094971142172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313249) (lf 8043708269816829296716) (lf 70925010313249) (lf 70925010313249)) (node (lf 974943) (lf 1004411581708681284) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 13959135274) (lf 13745439023113)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 74773166784520) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 127550328922204) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 1117012567442522202) (lf 114362363183164) (lf 778255)) (node (lf 8634058124478159274122) (lf 119861129461846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 891794096455729172) (lf 16175194345) (lf 16175194345)) (node (lf 3211591) (lf 891787499184635912) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 945837291111350284) (lf 1335429)) (node (lf 6509830173) (lf 7526974222785304559632) (lf 936857587298123844) (lf 6509830173)) (node (lf 131405666967755) (lf 7527109347266800336942) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 105015306240036) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 3473791) (lf 747678908178284564) (lf 2885804043)) (node (lf 1466419) (lf 1080962876816883736) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 8855355991966666555450) (lf 1843353) (lf 1843353)) (node (lf 141303956283625) (lf 122607492366386) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 13959135268) (lf 14161436819)) (node (lf 9150449853405433594008) (lf 7896071240443822080028) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1925349) (lf 9150666047623862812768) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 909835989198389318) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 828760194145517618) (lf 6107144219)) (node (lf 56630687899719) (lf 117659958689846) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181262891) (lf 105015708942348) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 7231790284410349322248) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3244381) (lf 945853783786012684) (lf 2483134469)) (node (lf 15101075617) (lf 864790094165835792) (lf 9003056050843736145988) (lf 15101075617)) (node (lf 132506252353741) (lf 1008906384169500726) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104933028083) (lf 13960208420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 864780748316999696) (lf 8560117993903508357140) (lf 1171471)) (node (lf 101716973740181) (lf 8855401009271242670104) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 7896134310629814681664) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 1004411580903374904) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339658901) (lf 12886237248) (lf 111056849027108) (lf 99516339658901)) (node (lf 35738222026781) (lf 8855355975473992138780) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 122604673400840) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 122609506795594) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069845) (lf 1080969474624847936) (lf 1098979471933276216) (lf 51129237069845)) (node (lf 1035945575395639430) (lf 113262583201856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876173) (lf 13959421964) (lf 1876173) (lf 1876173)) (node (lf 3162419) (lf 1098953083654012936) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 114362363183116) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 85772107743256) (lf 1044946171204436042) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 1135012671294242880) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 105014501015590) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 878297595049787416) (lf 936857584076898324) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406604316) (lf 1135019264605519944) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 14020102025499227619420) (lf 13959422012) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659591) (lf 15033172035) (lf 114360349851686) (lf 5838659591)) (node (lf 1564847) (lf 9298239962830412316700) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 1004410478170505224) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 127557309030504) (lf 3211529) (lf 3211529))) (node (node (lf 87971467575444) (lf 963883583041880142) (lf 8560199078488010473528) (lf 87971467575444)) (node (lf 99739700883462732043010058) (lf 117661435084876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 122605478903828) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 114358336585736) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 115454895603724) (lf 40133852274697)) (node (lf 25841409253391) (lf 112160387203096) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 1135030263480287328) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393785) (lf 6375833642) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 828753594659684388) (lf 1204243)) (node (lf 66524279136281) (lf 981883685282988060) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 8265123241897275113548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 114362363183167) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 1135014320159031342) (lf 945863679390810154) (lf 10330320810210796666888)) (node (lf 1614019) (lf 12483723322) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1044957718224109576) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 1099005865245966440) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 1135030264486920288) (lf 1098986069003108412) (lf 1319055)) (node (lf 51132458688525) (lf 138552827412566) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952529) (lf 114362028294164) (lf 17248952529) (lf 17248952529)) (node (lf 3490121) (lf 8560199052099731406856) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 101158828146700) (lf 1335431)) (node (lf 4362346513) (lf 100065222246416) (lf 936859786321412164) (lf 4362346513)) (node (lf 131405532717255) (lf 9298023799943902789678) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 122607894986788) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 107214061027363) (lf 882786895388819476) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 7084387477402337886232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 9298167921729048674362) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1004411580500721714) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944596496389) (lf 1134996726765027356) (lf 891820483057057828) (lf 15944596496389)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 12818571276) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 122609506762822) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1116999922186387510) (lf 936856486578520114) (lf 10537361547)) (node (lf 56630687883271) (lf 136351656640566) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925323) (lf 6375833612) (lf 1925323) (lf 1925323)) (node (lf 3162407) (lf 666607517815701512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 909828284765110284) (lf 4630814725)) (node (lf 352291) (lf 1135006071808557072) (lf 1044949476047650886) (lf 352291)) (node (lf 1080987069898670284) (lf 102266661568570) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104664576181) (lf 6376095780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301739535) (lf 927831143100301328) (lf 909808493555843092) (lf 5301739535)) (node (lf 101167217918100) (lf 9298140881439586730008) (lf 101167217918100) (lf 101167217918100)) (node (lf 1126021967331803290) (lf 8265105220901695832128) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 105015709237304) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147957909) (lf 589891) (lf 13959397412) (lf 12147957909)) (node (lf 1423172670715281436) (lf 8043708243428550230044) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564517) (lf 74773166325768) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 111057050501194) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51129505521685) (lf 113262784528456) (lf 7748515317645549535288) (lf 51129505521685)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 122609640030220) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 114358336438280) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 1098986069003108364) (lf 13355786375)) (node (lf 127005338427527) (lf 702645109585575960) (lf 127557308317788) (lf 127005338427527)) (node (lf 14698569875) (lf 123157382692936) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 1004413778718703654) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 878307490654584856) (lf 9002902902068126203924) (lf 18143082815497)) (node (lf 101717107859607) (lf 136349911810076) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1008923970718318664) (lf 778331) (lf 778331)) (node (lf 14020102025498824769596) (lf 12818546748) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12282175639) (lf 16644333688) (lf 114360350113830) (lf 12282175639)) (node (lf 11806492703664705601592) (lf 102266258800686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 1004413776705437704) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 134154378182751) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 1117005970372755534) (lf 1098992670636671032) (lf 270359)) (node (lf 120410416455883) (lf 136353133035596) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723048) (lf 1004403881905946644) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522881) (lf 1098953083654209544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 134148203970572) (lf 84122371432583)) (node (lf 11745419407) (lf 123155503644696) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248573974) (lf 9298023804341949300790) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621024313) (lf 122608834625578) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 111055640805412) (lf 5570207763)) (node (lf 106115288719541) (lf 7084369465202851627036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564843680) (lf 9298239989218691383372) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105535) (lf 945863686705791044) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345582600) (lf 113262785364046) (lf 909835981346619434) (lf 10330428900450345582600)) (node (lf 1613893) (lf 13825900622) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 105013292728332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424537) (lf 74769206706184) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 1135043458626453624) (lf 945866977925742652) (lf 1269903)) (node (lf 114912724082885) (lf 138553095848026) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145169) (lf 81370034987028) (lf 16175145169) (lf 16175145169)) (node (lf 3260747) (lf 1044949471886901256) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 1098953083654471688) (lf 90119)) (node (lf 1826967) (lf 7526956208386795044880) (lf 134154378182716) (lf 1826967)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 1044957719029415956) (lf 7986896979) (lf 7986896979))) (node (node (lf 83572078723204) (lf 3416479) (lf 909808493555646484) (lf 83572078723204)) (node (lf 1974447) (lf 819754098428919832) (lf 1974447) (lf 1974447)) (node (lf 1843415) (lf 8265060179407863906358) (lf 1843415) (lf 1843415)) (node (lf 13872528070710125199416) (lf 122609640030250) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 918823944650850332) (lf 891813885987192868) (lf 10134659219)) (node (lf 136901614297241) (lf 7527109337371195686940) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 9298140915524447191126) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 122608700588100) (lf 2023663) (lf 2023663))) (node (node (lf 12416393365) (lf 131954483036272) (lf 1044946171204288554) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 16644472952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355549880550) (lf 14965571596) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490077) (lf 114358336192520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 115454224138252) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 113259361976336) (lf 114362363379780) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 107758515421220) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 42333143965709) (lf 878287698908119056) (lf 801722103706828820) (lf 42333143965709)) (node (lf 133603213615283) (lf 8265006119719660945432) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626072694859) (lf 1080969471201968192) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712016057) (lf 1099000916571226162) (lf 16712016057) (lf 16712016057))) (node (node (lf 1243008891726479364) (lf 1474723) (lf 1098986069003108388) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 1080949679992668188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 122608834625599) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1044943978019749958) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 891810588928819250) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 113262180548666) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2072811) (lf 108864469516300) (lf 2072811) (lf 2072811)) (node (lf 3244331) (lf 74770817515528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1098979471933243404) (lf 1105927)) (node (lf 160535408844834) (lf 7527136352371890192400) (lf 1098987168514932806) (lf 160535408844834)) (node (lf 1728595) (lf 918839889180065856) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 134153237332004) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 1098959680723976212) (lf 9731956871)) (node (lf 134152768102548) (lf 12080873500) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718605901) (lf 9298167925027583557696) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 107764957872188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6641530511650192507012) (lf 13826023502) (lf 127550328897572) (lf 6641530511650192507012)) (node (lf 532543) (lf 9298122869240100470812) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 1004400582565707784) (lf 2007269) (lf 2007269)) (node (lf 3285391) (lf 1099000918181838922) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 136352529055816) (lf 7748524324844804292664) (lf 51131384569877)) (node (lf 1477237857281687560) (lf 14362001480) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194347) (lf 127556167467020) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 7305739390291907379208) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 111056849027084) (lf 13356032135)) (node (lf 1035927981061849222) (lf 9297861658262689251352) (lf 1099005860212703324) (lf 1035927981061849222)) (node (lf 2007237) (lf 1080976072835465292) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 105014501277734) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 963859940656201752) (lf 114359142154260) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1135030259721961544) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 134155384815676) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 878304193596047406) (lf 101161244229674) (lf 14429905047)) (node (lf 17248559289) (lf 117659421818926) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 1004418174752014344) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1098993770618060882) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 1117010368419266646) (lf 9003056044246666379320) (lf 188431)) (node (lf 8634058124478226456770) (lf 131955220676686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371176) (lf 882786897200971796) (lf 202318730371176) (lf 202318730371176)) (node (lf 3293509) (lf 9002893888271801679880) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 81367887151116) (lf 1106053)) (node (lf 2214830105) (lf 6862891436130552741904) (lf 134148203970620) (lf 2214830105)) (node (lf 12322920488879339913230) (lf 918833291707645998) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 122606686879780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812045835) (lf 3359103) (lf 1044916484390027284) (lf 1812045835)) (node (lf 1974417) (lf 963869286505037848) (lf 1974417) (lf 1974417)) (node (lf 15101255833) (lf 9150449853951027707962) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 134148203995178) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 1044936275599491108) (lf 14161207443)) (node (lf 136902151184537) (lf 864776895194464284) (lf 136902151184537) (lf 136902151184537)) (node (lf 876579) (lf 8855446081551400173658) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 1098986074036666436) (lf 1958079) (lf 1958079))) (node (node (lf 6789122479188201341064) (lf 927848737836482614) (lf 134154378182698) (lf 6789122479188201341064)) (node (lf 1026932878448541828) (lf 12214403126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960491) (lf 6375686156) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 666607514057605128) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 114360349671436) (lf 2483101701)) (node (lf 15100813465) (lf 136349106503696) (lf 9002956971651933814852) (lf 15100813465)) (node (lf 132506252353743) (lf 100067638313014) (lf 132506252353743) (lf 132506252353743)) (node (lf 1675405039932162148) (lf 122608834625572) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9887797112474236461066) (lf 107214464483344) (lf 7453313349478921994260) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 8265060162915189489688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 8855355995265201438784) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 882806688410271800) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 13087719478) (lf 1044943972181000228) (lf 99516339626131)) (node (lf 137451705688242) (lf 7896125283639350624284) (lf 137451705688242) (lf 137451705688242)) (node (lf 1597603) (lf 127558314950719) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 1098987168514957382) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 114361557811256) (lf 1286173)) (node (lf 1035945575865442498) (lf 138550948364346) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2072817) (lf 111057050353676) (lf 2072817) (lf 2072817)) (node (lf 3440943) (lf 114358336389128) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 127550328635404) (lf 2617368583)) (node (lf 1368103) (lf 7896125277042280857616) (lf 1044949476316086346) (lf 1368103)) (node (lf 12470404365078690807826) (lf 1008911881727639616) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549813) (lf 860285396503117862) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 878287699444989976) (lf 882786896999645204) (lf 13892706443)) (node (lf 65424767508519) (lf 10469572636) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555702301) (lf 981896874993221704) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558109) (lf 122608834625596) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 14631067738) (lf 7231952430489609371686) (lf 5838675991)) (node (lf 1581247) (lf 8855446047466539712540) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 122604673794056) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 13960208476) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1008918479804039244) (lf 936859785516105784) (lf 85837127663781805736280076)) (node (lf 58829979623499) (lf 16643981384) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 134148203995148) (lf 16040943823) (lf 16040943823)) (node (lf 3277117) (lf 9002839845076273135624) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133315338247) (lf 3309941) (lf 13959397388) (lf 40133315338247)) (node (lf 10994736874783047434250) (lf 102264782405656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134154513055892) (lf 1008926175378800730) (lf 134154513055892) (lf 134154513055892)) (node (lf 9150697582724241866934) (lf 1098969576328912934) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026940553) (lf 1080953530968047640) (lf 1044916484390486036) (lf 14026940553)) (node (lf 1515577) (lf 98966516072476) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922204) (lf 8265069198701746569292) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 909407) (lf 909834889686761540) (lf 909407) (lf 909407))) (node (node (lf 31337759301653) (lf 1008913530592428078) (lf 891820483057057834) (lf 31337759301653)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 122604674056200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522833) (lf 127558314950748) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 1135026965952036954) (lf 945863679390810172) (lf 86441664369572614215221262)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 1004411578487455764) (lf 17248952553) (lf 17248952553)) (node (lf 3342663) (lf 9002902895471056437256) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 81370034634764) (lf 1597573)) (node (lf 2214797329) (lf 9297861653864642740240) (lf 7748524331441874059332) (lf 2214797329)) (node (lf 114912858300559) (lf 7527136368864564609070) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 122607492284452) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 3506559) (lf 9002758786880050085908) (lf 5033287691)) (node (lf 11289668611578869858322) (lf 1116991673835913240) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2039961) (lf 9150503897146556252218) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 882810542271004722) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 6174507044) (lf 7748434236364146507923)) (node (lf 1116994424628740248) (lf 8265006121918684200988) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 1004413780866187334) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107127819) (lf 1008913531129298998) (lf 882803388063383602) (lf 6107127819)) (node (lf 47833655336967) (lf 119858981978166) (lf 47833655336967) (lf 47833655336967)) (node (lf 13355992209000575352874) (lf 101161445556236) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3260709) (lf 7305577260705321746440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 101159096745996) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 98965710766096) (lf 909835982554611782) (lf 8265006124671490523280)) (node (lf 123709085556881) (lf 1080963978207559734) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712114419) (lf 13959421988) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973579) (lf 107212047974416) (lf 9002839851673342902292) (lf 1140973579)) (node (lf 134702591025331) (lf 9298122867041077215256) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331868874) (lf 8265069192104676802624) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 909828286174543928) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537345173) (lf 13087801408) (lf 1044946171204288548) (lf 10537345173)) (node (lf 68723839311931) (lf 9150503880653881835548) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 860268901815189512) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 945866978798223434) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 7305793459875714990136) (lf 33537051025421)) (node (lf 8486466157489704943750) (lf 117660629778496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072781) (lf 14966980620) (lf 2072781) (lf 2072781)) (node (lf 3195187) (lf 882780298319052808) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 945863679390810124) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 6715317487938654404632) (lf 115462680313938) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 112162266251336) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 882810541465698342) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 107214464548888) (lf 7748524305053594992660) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 119857237147676) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 963883575726948424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619388) (lf 14966980668) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5838921751) (lf 15033983072) (lf 91265639612454) (lf 5838921751)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 891817738707189768) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 127557308317791) (lf 3260681) (lf 3260681))) (node (node (lf 10738704538) (lf 981897981551394894) (lf 9002920936257845018680) (lf 10738704538)) (node (lf 99740291179273090748661770) (lf 119860458373196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 860278798225293332) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 945830694041911304) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 1044950569250865164) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 113259898847256) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672326) (lf 864791188845625398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70926621122665) (lf 107764957872170) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1543675923) (lf 10940022812) (lf 91263491948580) (lf 1543675923)) (node (lf 66524816023577) (lf 1008905283047260188) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 9298140910026889052236) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 114362364190788) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 102266662314042) (lf 107758314094634) (lf 10330428900450345598996)) (node (lf 1630403) (lf 12886376512) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 1098983321566609416) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293461) (lf 1099005860212703327) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 1117024659922944112) (lf 114362497417276) (lf 1564833)) (node (lf 51132458639373) (lf 123159932829786) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105585) (lf 114359142178836) (lf 2105585) (lf 2105585)) (node (lf 3162443) (lf 9002920909869565952008) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 4026826764) (lf 1597575)) (node (lf 6509830161) (lf 102264245534736) (lf 7748542345840383574084) (lf 6509830161)) (node (lf 8781650092566125297862) (lf 918829986596061230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 12818284580) (lf 16309182643) (lf 16309182643))) (node (node (lf 111061010333835) (lf 107214597963811) (lf 909808493555695636) (lf 111061010333835)) (node (lf 102816619602099) (lf 9297996766251510611992) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 9298239979323086733370) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 114362028539954) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182728842672787832836) (lf 1135014318951071772) (lf 909834881834975268) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 918820090991411228) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 122605479125012) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 945864786217418822) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 7748515314347014651954) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 138550679928886) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 14965768204) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 8559955857719852957704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 114361557778444) (lf 10000343173)) (node (lf 417827) (lf 7084369458605781860368) (lf 1098992671576195142) (lf 417827)) (node (lf 1008921229322190992) (lf 1008908583192756282) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443662517) (lf 14966030372) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723147) (lf 927848735286345744) (lf 114359141892116) (lf 5301723147)) (node (lf 134152768102578) (lf 8855446045267516456984) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 8855401031261475225664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 101161445851192) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1597512) (lf 127557308317732) (lf 99516339626117)) (node (lf 1423205656265465914) (lf 8265069172313467502620) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6778560549) (lf 122604673597448) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 122609103241290) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 117660831105096) (lf 882806688208945208) (lf 33537319477261)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 6174531596) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 74772965048328) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 945864778902454284) (lf 11208351879)) (node (lf 127005875298439) (lf 7526974227183351070744) (lf 134154378182748) (lf 127005875298439)) (node (lf 8929206034056095482002) (lf 131953475846216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 114360350138406) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 107212584845336) (lf 7748542319452104507412) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1008926169741606984) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 6376095804) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 16644595832) (lf 1044949473900167206) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 105564793733166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 114362028195848) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 134155385569396) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 1135020368882270286) (lf 945857082992246840) (lf 270351)) (node (lf 113813212455051) (lf 138552156323916) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723048) (lf 81368088805396) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 1099005860212703244) (lf 84122371432581)) (node (lf 16040452263) (lf 131951596797976) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 963870381587365942) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 111055640977450) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570224147) (lf 837759151358033948) (lf 13958987812) (lf 5570224147)) (node (lf 101717107974297) (lf 7527091322972686172188) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 945863680263340100) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 117660831875158) (lf 1044943972181000234) (lf 10268893321)) (node (lf 55530505183301) (lf 14362771542) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664621465828) (lf 81370235961356) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473689) (lf 828737101985054728) (lf 3473689) (lf 3473689))) (node (node (lf 1564827) (lf 5756068777307456864272) (lf 1044946171204288572) (lf 1564827)) (node (lf 14027432139) (lf 131956428636256) (lf 14027432139) (lf 14027432139)) (node (lf 1990771) (lf 81370236551188) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 1098992667415445512) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 9003056017858387312648) (lf 155655)) (node (lf 1564815) (lf 9150269686876188377104) (lf 115454895603772) (lf 1564815)) (node (lf 61028197556295) (lf 138555109113976) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 1098983322371915796) (lf 7986896947) (lf 7986896947))) (node (node (lf 83572548509830) (lf 3441021) (lf 114359141695508) (lf 83572548509830)) (node (lf 16174669969) (lf 864790094702706712) (lf 16174669969) (lf 16174669969)) (node (lf 2040023) (lf 7527136375461634375738) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 6376095786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 918841536836894748) (lf 909828284765110308) (lf 10403094675)) (node (lf 106115288703129) (lf 8264979100320919928860) (lf 106115288703129) (lf 106115288703129)) (node (lf 843843) (lf 8855446079352376918102) (lf 843843) (lf 843843)) (node (lf 2023647) (lf 1044942878508122180) (lf 2023647) (lf 2023647))) (node (node (lf 10805780617) (lf 878307492667850806) (lf 1098989367538040874) (lf 10805780617)) (node (lf 11953940559313576148996) (lf 16912908412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880548) (lf 105014500835340) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359007) (lf 945830694041518088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3359067) (lf 6174310412) (lf 1089541)) (node (lf 15100813469) (lf 119856431841296) (lf 1044949475913433156) (lf 15100813469)) (node (lf 123709085573325) (lf 9298167915131978907694) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724936103172250681444) (lf 122608700391460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 828743699323617300) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 8855301930079440338968) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072629275) (lf 1116998268757803072) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812360888) (lf 105015708975160) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243008891927830532) (lf 1474627) (lf 114362497417252) (lf 1243008891927830532)) (node (lf 94905178124558541550600218) (lf 1116978477548503068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 122609103093823) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1044943972181205062) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 1008913531397734458) (lf 945853784457363506) (lf 14698111115)) (node (lf 127008023109831) (lf 123157785346106) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925325) (lf 108858027065356) (lf 1925325) (lf 1925325)) (node (lf 3260715) (lf 882780298319003656) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 107756703416332) (lf 1006706695)) (node (lf 1315106069256880132) (lf 9150449830861283524624) (lf 9003056051943247773766) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 927847088434823232) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 134148203995172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 7305793440084505690132) (lf 11745239183)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 9298239982621621616704) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 107758515421244) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 14362632278) (lf 134148203970596) (lf 1237015)) (node (lf 516155) (lf 8265123215508996046876) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 860288693024784392) (lf 1876165) (lf 1876165)) (node (lf 3293443) (lf 115462681124946) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 138551552344136) (lf 891813887463702584) (lf 51131384569869)) (node (lf 1477237857281671176) (lf 14630469704) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194343) (lf 127550328922124) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 936849886690082824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 1044946171204288524) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613973) (lf 1135019268364009548) (lf 1613973) (lf 1613973)) (node (lf 16577781975) (lf 122606687322150) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 963877532842246168) (lf 1044949472692207636) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 819754098697355292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1135039055815114824) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 891820491177246788) (lf 1007727) (lf 1007727))) (node (node (lf 7896026202252887867526) (lf 107214061240366) (lf 1044936275599491114) (lf 7896026202252887867526)) (node (lf 1153027620231119008) (lf 119858445107246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 74772965220360) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 1098993765584724050) (lf 3440913) (lf 3440913))) (node (node (lf 516119) (lf 1135024766928781398) (lf 891820483057057852) (lf 516119)) (node (lf 8634004080183119200394) (lf 136353267253326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194345) (lf 1004410478975811604) (lf 16175194345) (lf 16175194345)) (node (lf 3342661) (lf 7453376393276635529224) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 882786895388639244) (lf 1138821)) (node (lf 2214830097) (lf 7084252365015470014480) (lf 1099005860212703292) (lf 2214830097)) (node (lf 100949364644899552838074382) (lf 981883686490947630) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 12818137124) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 3383707) (lf 1098959680723779604) (lf 2885787659)) (node (lf 16174817425) (lf 981883685014552600) (lf 16174817425) (lf 16174817425)) (node (lf 16711868569) (lf 918836583665827898) (lf 16711868569) (lf 16711868569)) (node (lf 136905775456441) (lf 134155384815658) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 981870486713819164) (lf 107756703416356) (lf 12013756563)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 106994141370981130044981282) (lf 9298167939321234718810) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 1098986069003329604) (lf 1827007) (lf 1827007))) (node (node (lf 1269787) (lf 963877534855512118) (lf 127550328897578) (lf 1269787)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 105015306240012) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 6789068426640514777096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 91265639432204) (lf 4630585349)) (node (lf 12953329809) (lf 138548129792016) (lf 1044942872669552708) (lf 12953329809)) (node (lf 123709085573265) (lf 918834391621926966) (lf 123709085573265) (lf 123709085573265)) (node (lf 1675407238955417700) (lf 111057050353700) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9887797112474035109892) (lf 878301992559493136) (lf 936849887495389204) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 8043744270026546003992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 9150503900445091135552) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 1004410481391730744) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 12483584058) (lf 114362765885476) (lf 10537312403)) (node (lf 1126004372998078618) (lf 8043699236229295472668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 105012487356424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1099000917913403462) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944730714125) (lf 918839888039215168) (lf 101161244262456) (lf 15944730714125)) (node (lf 963883583311200390) (lf 12885491776) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974477) (lf 122609103093772) (lf 1974477) (lf 1974477)) (node (lf 3457327) (lf 74772964999176) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 134148203708428) (lf 4764852231)) (node (lf 30239724199943) (lf 8265060158517142978576) (lf 1098992671844630602) (lf 30239724199943)) (node (lf 12470512451469747699730) (lf 1080969475765698624) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 1004400584578973734) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 10939990040) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 65424633258023) (lf 112160655638556) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 1008918473160097864) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 111057050353724) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175955) (lf 14631329882) (lf 936849888703348774) (lf 3691175955)) (node (lf 1564859) (lf 9150593952646429409308) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 882810539452432392) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 13959422044) (lf 3482023) (lf 3482023))) (node (node (lf 87971467575444) (lf 1117004870861127756) (lf 7748542339243313807416) (lf 87971467575444)) (node (lf 50032947060747) (lf 16912449608) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943791) (lf 134155384815628) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 882780298319200264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3342709) (lf 127557308317708) (lf 40133852209159)) (node (lf 10994736881380117200906) (lf 105563317338136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1080983769416859738) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 1080971123154092056) (lf 1098959680724238356) (lf 14027071633)) (node (lf 35737953558553) (lf 918833290499686428) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 8043744298613848326220) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 909375) (lf 909834883244310596) (lf 909375) (lf 909375))) (node (node (lf 18143619751945) (lf 1080971124630487086) (lf 909834881834975274) (lf 18143619751945)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 1044940126038065160) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 134148203995228) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 1080987068958376032) (lf 107758314094652) (lf 1319067)) (node (lf 51132458688581) (lf 131955757547606) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145169) (lf 909808494965243924) (lf 16175145169) (lf 16175145169)) (node (lf 3375433) (lf 7748542312855034740744) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 1044916484389896204) (lf 1138823)) (node (lf 4362346521) (lf 95667175669776) (lf 891820484533469252) (lf 4362346521)) (node (lf 131405666967751) (lf 8265006131814288850990) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 105015708942372) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 3539327) (lf 828743699055067156) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 7084369463003828371480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711950489) (lf 9298077849736501100602) (lf 16711950489) (lf 16711950489)) (node (lf 141303956283577) (lf 1004410480989077554) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 127550328635428) (lf 1220629)) (node (lf 1116998273120780440) (lf 8855301932278463594524) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 114362498408518) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 1044932977064640562) (lf 6107389979)) (node (lf 56630687948871) (lf 123157516910646) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958123) (lf 122607894986764) (lf 1958123) (lf 1958123)) (node (lf 3309861) (lf 7453151213295266594824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3293533) (lf 882806686598234124) (lf 2483200005)) (node (lf 303139) (lf 918833289694380048) (lf 8560199086184591867974) (lf 303139)) (node (lf 132505178579089) (lf 1116992775226589238) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905641320629) (lf 14966980644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973575) (lf 918823943845543952) (lf 882786895388966932) (lf 1140973575)) (node (lf 134702322573461) (lf 8265123213309972791320) (lf 134702322573461) (lf 134702322573461)) (node (lf 999919527894007962) (lf 8855365002464456196160) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 114362028589112) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516071190661) (lf 589859) (lf 1098989367538040868) (lf 99516071190661)) (node (lf 68723570860061) (lf 9298077833243826683932) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1004384089891045384) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 1004418179181199434) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 1135012670153392192) (lf 7453367412465659838520) (lf 18143888187405)) (node (lf 57729259987013) (lf 119859653066816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063198040268) (lf 115461539381260) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3227955) (lf 891787497708011528) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3506539) (lf 107758314094604) (lf 10134560903)) (node (lf 100617059360903) (lf 6862891440528599253016) (lf 1044950576230367314) (lf 100617059360903)) (node (lf 14430134419) (lf 113261777895496) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1004410480183771174) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 878301993096364056) (lf 891794096254402580) (lf 1187857)) (node (lf 101717107957911) (lf 123155772080156) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 981897974504865864) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 115461539381308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 16107462768) (lf 936856485773213734) (lf 10268893331)) (node (lf 70922862567481) (lf 12081020974) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040927463) (lf 1004411577682149384) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 127558315802728) (lf 3293449) (lf 3293449))) (node (node (lf 10537353364) (lf 1008919579315667022) (lf 114361558073400) (lf 10537353364)) (node (lf 99740291233316286277107722) (lf 123158993305676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 1004393986301149204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 74772965195784) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 1098993765584617484) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 117657945423896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 7896071254737473241142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122617) (lf 107758515421226) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1812111379) (lf 13087506460) (lf 114360349671460) (lf 1812111379)) (node (lf 1405158271937331224) (lf 1080962877085319196) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17248821457) (lf 8855446073854818779212) (lf 17248821457) (lf 17248821457)) (node (lf 2105583) (lf 114362363404356) (lf 2105583) (lf 2105583))) (node (node (lf 10330428896601853558792) (lf 107215270084672) (lf 1044942872669356074) (lf 10330428896601853558792)) (node (lf 1663171) (lf 1474632) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1098953083654496264) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 1099005867393450088) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 1117024662070427760) (lf 1044943972181000252) (lf 1826977)) (node (lf 1495245658989871172) (lf 131956025983066) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1974481) (lf 122609506353172) (lf 1974481) (lf 1974481)) (node (lf 3195211) (lf 945870280084570120) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 107756703219724) (lf 1204363)) (node (lf 6510092321) (lf 105562780467216) (lf 909834883042984004) (lf 6510092321)) (node (lf 8191291231262545068174) (lf 8265060175009817395246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 6375833636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 113262784528419) (lf 81370034814996) (lf 15944059559947)) (node (lf 100617462112403) (lf 864774696171208728) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278171) (lf 9298276008120105762874) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018089) (lf 122607492628530) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182728842672787832836) (lf 11678277678) (lf 114362363183140) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 927827290380369948) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 122606687084582) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 1004418178912763974) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 882803389674061874) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 105565599039546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 107764957872140) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 9002677715489687502856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 945857082320945164) (lf 13221568645)) (node (lf 1368227) (lf 9150404794865009737744) (lf 945864779573641286) (lf 1368227)) (node (lf 1080978823360118928) (lf 1080966177230815290) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104933028069) (lf 127556167467044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 945837291111677972) (lf 5301723143)) (node (lf 1098979476296319124) (lf 9150593950447406153752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 9298122889031309770816) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 122607895281720) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 13691543628) (lf 134154378182692) (lf 10537312389)) (node (lf 1423205656064114716) (lf 9298086840443081441308) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1908965) (lf 1004393985495842824) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 1044946177043005514) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 119859854393416) (lf 8560172056890246201400) (lf 51129505521677)) (node (lf 1477237857281687620) (lf 138551351017536) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584210991) (lf 12818546700) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 1044909887320309768) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 1044943972181000204) (lf 13355835527)) (node (lf 819750800901554310) (lf 8043483061248158040088) (lf 1099005866386817128) (lf 819750800901554310)) (node (lf 1728709) (lf 138550545711176) (lf 1728709) (lf 1728709)) (node (lf 16712130775) (lf 122609506500646) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224988445433233416) (lf 918823944382414872) (lf 909808494763917332) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1117012562409111624) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 14966030396) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642899) (lf 16912769148) (lf 909824986230177834) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 11677532206) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 114358336872456) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 115455097012306) (lf 3260685) (lf 3260685))) (node (node (lf 778273) (lf 981902379597906006) (lf 8560235107285029503032) (lf 778273)) (node (lf 120410282221707) (lf 117661569302606) (lf 120410282221707) (lf 120410282221707)) (node (lf 202317723713640) (lf 105013293056020) (lf 202317723713640) (lf 202317723713640)) (node (lf 3178821) (lf 936856483759947784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 81366679322644) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 136349643374616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650887) (lf 1008906378532159542) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 111057050353706) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422773267) (lf 878304192388087836) (lf 97860561813540) (lf 3422773267)) (node (lf 136901614297269) (lf 8264961085922410414108) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 8855401038958056620110) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1004418178778546244) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 123157383241824) (lf 114362765885482) (lf 12416393367)) (node (lf 42336097181701) (lf 14631207002) (lf 42336097181701) (lf 42336097181701)) (node (lf 1117024664621465828) (lf 122605478772748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490073) (lf 74770817318920) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 83572547584016) (lf 115462680231996) (lf 1826971)) (node (lf 13758980293) (lf 136354475212896) (lf 13758980293) (lf 13758980293)) (node (lf 7986913395) (lf 122605479362580) (lf 7986913395) (lf 7986913395)) (node (lf 3342667) (lf 945830694713180168) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p32919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1076273841c8847139c21142e586a20b92174c35105d10bae1a882ea865b0d3c196432b869e0caa132c23f04c9098611f826084cf08fc13342a984820aa2156c241055911761bc845c84bf08fc12f43b386ea0eca241c4e509050b8e1a882e285cf0d4417342b184820ac2155c24105550abe12082ae87630dd41d843ad86ea0eb21d7c375075d0f9e1bb83e687d30ddc1f444bd89c612f225cc4e3097112de27184b68977138c25d526f86ee49ba27dc4e109f50ed61ba83b4a66714b499941d984820762953c351254d4de60ba937790821dee43b877a84c7159c131537580720e1a9b9d2c1070d4dc628e8650a6df1efc411c84710451ef643b87bca6db4d94316536b833a073a9b4c62d26cf0e1c9b2c7e510d94d8e07c9334a6c31dd4436535f834e02221dac0650ace0ed29aec2410d721acc15840cb819e032c012438786d60e1a9adc51f003a4b529acc4d90e4e13c29abcbaf14e20bbc5c653558d6e1b829a9c211066606440e553518a7e160a9a7c21f22a94d36114818ca6971ae419644f589b213d29a4c55d0b054d1e2e385c50a5d4d161a8815b05c54d0e33e9341908221d643b8874a67f4cfc53782f114d54cfe17a82f317154cf646882f512694ce699c933d038a071c7bc533d9f3607047c4533b8aba15fa99ccf911efe070c7eb5337807a01fa99ac36b0072048c9608386a65f4cbc53f515589b21c9c27892c706bd40be849902f03824552999c51f003a0992197c34f065d4cc60f781f903191ea63e787a8a65f2ef41778b9aa65b07dc102818ca657005400e807ea653006403f532780b20992992c5650ac21c4214cc23d05314c8e110818c995f1ae41974c95995e2cd41998c9486cf1cbc1b3485590aa1d5e41d8756a64300f40c18084a63f0ba40ad816101094c7611f855d04c14a161a6822b06cd1eae94287aa8c0f02e413c45538aa6181c167850f04aa1d344274331869e0cc298dc34f0d720cc298cc19d03a94c5e29a857aa62b08ec047826a89e713cc53d4c518ba6173c2974c378476023c1374a95877a14d41c34a85950a2a5461582f5186d2a5617782f318a12a1654a8a8505e22a1a989c34f0c1e184c19653118476025c13747e590761f92987c0fb006e4a7c94b81228eeb20ec3ba530d86d60fd40e192a325724b063f387778f9e1dda422c51b0a3a1b123c1c727066608440cb8347107a20fc422888f110a211c3e387830fb24b040e592670526045c17682bea4ef159c93b530b8a7e157435a53098e061bfc37e825905d6080413f425b8e061bfc12d827ea60f0d3439c823306cd13ce1408a67051227fc1458a7d09b21c8c10e930509e64c1c0ce81a914a6130c53c530789b20a244ff821d051629f4391834d0502299c98284f306621ae43618a81098229e2982c7230b7e1d3a981c5bf069602e413b53018e360d7297fc4d90e4613ca97ec7a10f1d4bee35a87290e211a861ba84e709ca0ed2347c68f0d421c4297cc27f0132034c1f352f7812e09b23d9c87f0f654bd611492f3819203c2978c52f0c6616da977d2250a724972976c11308b90b461a482d0a5d71d4c3f052e9805e00a482952c3868a4b0a973c02f0709098e11f806504fa098a972c2d524ed4b8e44787aaa5c307d410380f0a5bf136427981c925bb20fc96dc8850f054b6694288048d6b1ad4359852ea5af16742eb52d5847e098a93bc23f24ed4b4e1a68366a5a3150434d857ea59f078c07052cd832612aa965c5bf0bc5108627380d308414b2635d845909714b1e3ec92c5908e2112961c21f06c14b06358819706494afe271834f0d861c4295ec04107194aee32086e083b3187408982ac83af075c0f781d8a57303e409242498a6e092295bc55500a60e8a95ad269256701dc958c7910ea722043a952af82d201e2956c6b90e214aae40d888f0ef14aa639f87de87030dac1c04245846e0912125c2370066092a1c4c36b07114a9e335816505cd1fd63fa887f0fbd4a963fa887f0f1d091e01a823b0a7a091a951c53900720e222f6c5ed0bce1c42950c0fb02494a7e29d824aa53b084c0f684f10f0e223c41e529b86e2180407d8450a533049494bc7950ee721643b952958fea21fc3ad46878d0e1a4c3885293829a19540bc92918d064a3e3bf884710f51eee3dd888f10e5022635b84b8810f02240068086a51b1a3434f8710902b1b0419641078a5e175c3078710820b041c08282088f3720543cd44218baa1082945c4e70baa1092939c241056e49ca944c15b05fa06323cfc4e708411d363a6879ea50f1bc42f1888d250b223c42d47e990fe1fd239fc73f0fd121463f4881590fe21423d0c87f0f411d163a2881490a715ec3a0c74110a51ee63a287b88fd71d043f5479d91021e723fec5fb0b011d263a487fc8f471e7444087a28f6f21fc3cd47a58f6e21c43d2528390861da64308768a503057c0b18024a4ff05840ae8024a4fb05640ab8024a4f71adc0cf84b8a4f302e4071527780ca09921afc34506bd1d3e421874f10be178293ac2b302120ab2939c1090c260ab2938c1f103f207528dbd1b7237a0fc48e851b787e60fd48db526f8336067c1f4526d8a6619e4313526b83e607ec0ea5269846e091a153c23f0a3a0a9c133438386d60e0a7bdcf7b24d200a40169008a4d33dec7c680331ef13dee0158031006e3dea933c21f06b9) (ReplayFast.packedGroup 6 0x2024421547590c61782a39c10905514cf6278933d0dad51c61bc8377096d51be32c82d0a8db00640a2546587b65192a07d40f100d51ae3c4880ca8d3055432c92f8a8cf4e3407154658de61bdc25d81fb0f3d518e02485512615518605587630fcd517e02d9320a8bb1b04198545b807a4c340125459a67a13c2a2bc77b0faa0d82a2ac2330e7213eaa29c23128a31cb427d544f81661d2a414c829107d505e1139416a89b0d7c0e687850fb1512e05d80e0a89317641485447a7fe0e1a9e5c72d279551161e48420a88702948245441903620f427a543f8332066c012543d829605e2a1dc19f03a950e616f82aca86f216c2f0412f833204bc0e9543589ea4ddc0bd5433a76e0d82a18c493010d50be3318710a85b0f2ca15c5c30815185e30b871084ef170c13b54298af61d043c85427806a02baa12c73d28471e3c93452f7817216fc97b53cd86724f32a10c769283d4fa619b93e8a83f02e4070541d8e3213c2a0dc33927b150660c886ad064d505e39b84faa82b1c6ca09c35f0db221ac3e95411909a503e40f847aa81b01cc071540ba7361782a04c4f526ee05e2a03c13f03a14df6391937d26214f7639293dca80b1cb49dd54038ef61d9a0f1c1e327c1500693493ff8f321f9a9cec07327394ff69718764a7f708040c653f986ba4e640bc53f7a4fe0ba29fac0c108194f6610893d8a7e71b0c25e53f18b5214ba9f7c39127db19649f5c15508f54fa635684cf0e324df29f3c15b05cd4e9e2de93a6a7cb02ec20683bb0bc54f8e05c93e186be4eac07053df8b7e4f769d793dba73e17829dec71709a2064c35583cb0db24ef425553d9899e45529ebc19709554f560ad82e8a7a7016496a52cfa59e07329e8c55d25a94f3e0c58086a79b1c6c1af53cb844e13ea9e4c19f09754f1e2de840aa78b159c1d953c383f603c29e0c19309924efe35584aaa77b1fcc44453bb846210d427d53b986be4ede3ec93b5a58a13d29d9c221026a07429d8c3dd013917960d486c30975177e2f286e50bbd4ebe10893ad8e4a0d7a9d5c76b0fb14ea6393835ea74f02ec20553a58ed2038a9d1c5410b054e8642f85e2a5bb073496e84f0a73f1f6c432539d81ca1da442184f4a7374e4c27a53998efe1f621e2c39107894e5e9868082a72b13c49c9d2c510c54e46965938f8eda038a9c6c8050ec94e2e1448086a71303b404353878b8609e29c2c55d264d4e0e3a287e2a7031aac254537f824a0024057537d8db24cf6435883ea65f4c4494180e2a63f21ac36c47a98f521e32987c74b10794c3602a805704114c2e3a3878a8aff14fc2bf5301822e063297cc1ed109d4bde07085e10edb1db443252f18b92108a03fc01700fd4b9e29c9368a5bf1aac43b52cd8176038a95dc7192573133c27852b582261874157478389861e0a94fc54525e14a7626c929ca4f30d4498f45538472154a933c21325bd2a561bb92f8912f00b495a4895805e2a52449d33d12b9181e1a5860691234cfc997488f847e4c2a446c3452601221611b930e91070dac973488180724c3243fc59325ed21de26d92cc90e300dc94f48618a7649a2124c2370491211e01c92b890771ca495d4295847a0a52121c23704850d861a2836084ef0d2c13b426f847609ba136c23b04d90f661b783d8905b086c93c439d86da0e721d1c36d07450b4e1a482d284ab08e412a42538472094a13cc34b04f10f561b783d484d708ec135429b847a0a6a14bc23d052d1f761a2926686bb0d141ae435b868a0d6a1acc34506b10e161b58384889f0dc4227439f86da0e7a1d0c36d07410e961b683a488970dc4225444d86e21132255c4db0955102e26f840a8f131f743c447db8fba1f6a3e5c7dd0f951f063ee87c08f031f743c0476d8fba1db20f6c84703d91e1642387849007211c401480b908e202a3f9c84710591dae423876a8f9f211c3f9477f908e1dfa005c7cf00151e663e787988ec71f3c3b147598f9e1d623a3c83b0e8d20de41d88368ec320ec3b048179076205a42fc86110bd202643088088f5f21843d7481f90ee207a3f8c8770fe121ae4428882905322144144801910a20023e4c8850f91212e447884a8e97223c3a54827911e209a40dc88f1035201644788048f8f223c3e3485990b221aa41ac85910691f3642c87cc8f8b21643e2483390e220ca3fcc8710ff11d76438875c8f8722043e1450f90fe143a39ec87f0e79203e43f880e8de3224c3784857912e1bc2427c8950de1213644886f090972234378459590ae1652287c84b0a1d1e36427850e8f17213428741ed8f1607b23c4c78d03d91e1e3c481ec8e971e1c0f6400b8e96002a3a3c74700151d0e3a1800a8e7b1cf40054325868e0c92193c347064d12a626d84a888eb137423a447989ba11e223bc4dd08ed11ee26e847a881f137c207440d89be10321e9c36f07a50f5e1b783d688a30dc422844f189b213c2276c4d909d913be26c84eea6bf138c9af5359843e4d629a5c34f26950226271808886cf0d341b35327847e4c9a657c34f195d4dee1839284a5cb159c9725311843a4bfa961c7272585096e2c99310819f033c12d52ed8c3a4bb2951c36b25454ade1b692b6a57b0dcc95e52c989c64b2240ac34f102909fe1a9827e884b139c212438d86e60e3225ac4e309690fae1bb83ea87cb0ddc1f25275848249d220fc4e7083d)) (q (ReplayFast.packedGroup 6 0x361ca928c3b055254f4a928f0d0a8a19346c38e652a4a3b9c2a7823706a20d4c122878f0f2e1e443d087570e8215ec2bc85d90e3a16dc28d859b04ce3bb473a804500b221fc6a785bf005a380403b4ecb805a550a722c34f06a238a608482b09c274a3c0ba4e01a9aa1eac3034c3b8552388c71f8c3b1cca38a41db8dd1aa9e3744709816902763b2a6e8c351069a224418b8e16987739947148e3f076e19bca6c8d392a9e00bc7098649070e39143f1860329e130b637d87090c921a9a154cc3b1c46380415484951876388c70082a90d3a30ec7118e651c5238fc1db8c2d1c2d0c4ea708b7085530d441a682a9150a0c4c70b42a99cca38a47118e3f076e0aa4709816926c611a46e84e019cca38a471f83b70552384c1a8834d1c8a38045c286791c2e0c4c0b481851d974d8c6e84e018552384c7328e291c7e0edc37d83510e120d3435394db061e54ec6e84c3b9cca30ec7008f251dce0dac01d94d928023552700c35106a6555c7658f731c0253b40b4825f29b201146b783b9298153b61a8834d150a0c4c7604e019d960aa475086fb0e121a9ca6c8d6f07720d441a694ed061e3804a9dc16926c53b2e1a8834d1d96537ca9d553f8076554c934553b86a20d341884f2b809601e2765c03b06da1bec38486a7170a5364a008d750cf2351a73cc03702e252fa61dc6212ab23caca9f8e79077254ec7448c3b1dc139e63108f2b1cca3c941de8e791cca3b2c61dc34f063a30eaa9fce652ab65504a9f555ba9b235baaa0d5412ab3399477395579e0e550c2a78351069a00b41dd804b24d21e5c3c887570e8201e42bd81692aab19bc54283131d553cae1548e651e5655047504d43a9b2350aa76c351069a53b2aa9c7912aa31d04a7b554f869e0d441a9954f04bd550601d9540aa9f0064158851d04c10aa61a7835106a60aac154851d0032099aaa6c34f06a23c34a7f8e949e570d3c1a88e9929fe3caaaa4d5491dce552e1dd9542aa933994aa3c3b7077a54faaa2c08f0155550ea6c8d4eaa830edca88553fa9b23552a9ec03b2a2154ee016836d2803500444a55399046213a40bc817089d54de0168248aa4b361ca92835306a2144413055359c9a361aa99c00d071954c62c983d4aa5f146c1f353b5a9324ed43df552d9e9a070c6f9552b893a2cbaa92cd872a4a0e32a94c53728520922a93c4df018207b2500ca0105e2280a94bc0f9252d54961a88353001a097aa91c53b1ee554863c787970e7a1dd40518124902f205c3cb551f8e8e1e5aa8ec70303fa117c25c4e6586a20d4c72ac56700ca099a726c35106a64c72705c03702e24a5a6eac6c70c5d361e7268dd51b0e119c72a4d879cca382c1fa8d869c17382ca8dc03b0a7a5466a008388aa2f0244a8ac7970ec202baa89c0ed01015446a239268873b153c1ce4e6b80b60eca729c091015d39367328e0b046e544473588711c16393401b8e530f2d5446705803708ca395429e95109ca71dd47295511a4d21e5c3ba8e4d1ca7394c092550f83820492730c185062d394e0e28e529c9b03ec07c8e612a163932a86c169062d542e1a783510227044c30e82b0aa13166c2db5507807e0e32a82c2430eba02aaa81c001000609bc3d2829aaa03048c9b0862ca9ff184c1554c41866631023c9c08f015d1d763ae8792a6df4dbca544ae995d62ba419a8af8a52f048c94b8248a9fb0eec2a7804b074553ee01b94eaa9f31bec38484650d4d53de1db854f262d528e01d94a2a9eb156c1d954f38c16040c2274c2d86a20d346168a8905de310aa78c8590c5953be42c8794a9db536c18854eb82461dcc3ca9268a9d314ec30194e78c5a5396437879924d1538e9b7847aa9c329a41778b74a9bf125418754dd85e22dd2a6dc6fb06a21c241a686a7030a0c3aa6cc35106a6535e02c825ea9ab16fc2f052f188624bc2a69c3470d5a212aa68cc43066a30ea9f0c72504364f82a67caed18be0cdc61d54cd807650041c046178c36185aa65c6ad0db1532601b824288731cdc118843909f5531e31c864b18a1531632a867ca8570304a1554c384460752a60c02d0a7652fe03c92b1a56249a2a5ec049005e01e49758382a9770864a5cc1750ef6210427a54b783521b0c25c533d8e324cf2a1ac21900e650d2a5ac0c3018a0092a59c07d00f60092a58d3ab06c10c960c886ad064952be33482eaa95b1c9ca55544b843a512aa55c21d09e952a632c815505a5529e0a6865508f1529614986210585528e29e8386a9432104421949f90ea217c341949d8dd2176a3e0c7c11091526e109819309864b72088c2f302215266179814b0cae0b4aa4bc573180d52560b28482a92713045325491843205e2a46c6550cfd04460a5948c821b044408682089697132c26684bf1695523e212843a9907052c0a68c82a91b1c7ca04c2192811522e183818ca9130d3c0ce8208a87b0674198543980e650f2153c2a7287104bea03812f004951be2ea80d308454ec606693b08f930554a374327864e1f243e953a9843e4ea2a43c2272631521605292f68b0f212ca1b45858b0a14442c352cf841e1dac3c292cea9074a0c070413982aa19640f687bf05a104ae095813900494c3e26c814d261e13d2a3cd47903460aa2a40c5450ca151fe0248254a8fb01cc0bc547983b251e415552bb84264aeaa3dc6ab0db151e630d84b8a8ef) (ReplayFast.packedGroup 6 0x1cf20bfc18902fe082240bc6010206205ca9b55658a9e0eec02583a0aac71544a3f55618a9e0eec2bd555f903255763bb8122aab719aca4a55598a26144420883b12aaf005c1f3553d806600b47c05503834a0caa6dfc103053654f493447b98f721404122878f0f421ecc6df47b9852e540c3dc879504851e9e01b831d01f209bc3d387a10f721e3c14d850124d14e0e9c183889b7f0a5c14a850b001209ba6c0cd810ffa367c01d853d1b1e35ec6cc80f924d21e5c3ba8dbf0249554e29e954f807649a2aa5c53b0c0649a414c953d8f661e3aa6dc1030c161142a6cd527109d21f63ed887ca8eb0d441a6830e9ee7085c1b04f658e4219fc43e87db06c1024e3908360809b08e4049804d00152b9e1a78351069a30a4615833315cd3c9624e84509e03060c043474d8e9a1f9a776c73d0edd36fe0e28dbe9b4b05c46d24e0f8f6e094a6d2c3bd26691ff66c082930ffa14f429d954d1e1a0adc7628de3006e3c04a6487970eea36940924d398f3221c268dc5150a3a160a3fec7fd1af6346c7078d391dd93c060798f649ddb00ec93487970f2a21643ba950b06a20d346e28db701f6048c0b48eed1b96180499f862c9ddb05a41a8834d0d32224268dce0f00761ff469c950b1a3636dc6bd8d931dda3c046e54f178a7e536a780c34f06a2184c15a82aa9c1f1ff47078de29ddb49a430080fb06e20aa411c83430f1e1e5c3ca880f0eea216422784512542048c316862f0caa053435584c90326083438a8683252621ec02487f303da1cf404a84aa9dcf01240b880749c1f3b1401b950b1df649a43cb8775254236960e28f008ffb34e43fe8d9e9b0f0cd43144d55851a16023fec03b29ca0d4472285150bfa14749398d550c5a3dcc3fe8f589aab0d441a794730566391428a851d0cde160c7608351069a04ec99f4d39869e0d446cf803b1a7249cc72294730bfa0acc124879510b2372c6c98d438cf218b269ccd7b1b3e00ec1b582a90aa2542c124878f0f2e1f9469c92a3112a0e1c1db880f055208e46db8d2f1b62369407d860100b6143c227845108de0f341d784111b5534e601d82490f2e1f943ba836b2a160d3c1a88db71b9603ec309889502460ac469781690022006404080ed1b610aa669c8f250a6e350c01694d9055209243cb87e51aaa367a154cf170552361c1fe94d91a72350c0168f250a6e0aa41f68eed077a220c3f38dd18f3209226c3c09106de536469c8d43005a01a4a9e8f250a6e08dc6c38e65068609243c787970f221cfc3ab87e50e82355474a8ee71a46383c6e8950b0a9e0e8c1d08f2b0e7a01dc2bc857b1df605442de8409042a040438e81ed28e9552624e83d6aa6b070c3c94f17aa7a34e479285370552361c1a883531d023a7412287970ec254d478b8d5d00b2099c28e8e4507da36c4a9687929e2f34e479285371b0e09143c7873f2a6a1e443a087970fca1d5c3d08e651e2e153c740823705520eec0258d550af215ec1d080771dea1c742de83ff1c0221fc7984d439b0e54f46a1954f1b0d551e3cc8244aa870d4c1a68290aa7b54f4a6cc2a90802361ca6c92e106a60d34aa0c5af052154f6a9a8d391e4a14dc11b8d871cca0d0ca9e806924d21e3c3cb87910e7e1d5c3f287411aaa348c7738d9f1c1e37441b6854f1e5653b41d180770af608540a6873d01b203fc0818789104a529aa9ed5352a7a54d469c8f250a6e0aa41f68d871cca1e5c3f295412a86361aaa0d547070954f669c82491e4954d669c80330076367c69c8033055210046d84f259b0e5364a9e953505523c9461d553daa6a34e46b7802d24d254d415487970fca35547838f2588023d4a6aacd39005a0aa41f68f25070934e66c394d91aaa34e40148d80a983153c2bc4e0f9a9e012c7734d559aaa0aa471184011c6537466a783bb1dcd3556a9a8e3f06a6361c1a8826104be1524022853505520fb473294d91aaa0e143f087410fce1d8c1a68d391c1e530470b953d0bb215d43378dd1062154f61f68353069a0a4406b95451b0153063f087410fce1d641a8834d298201e498b82f517153c96a9a8d871cca0ef41dc8f249c9b03ec0914ca787723c5a154cd871c9a0aa263acc7505e6329aa9dc6990af93d9607d834f06a2542c15886131ec9549624c86010cde18b2a76c08f1ce95386017838725d601daa6dc5ef0af91ea62c987a904b5530601787e70fc21d643a0807905e64c5a6aac3b7077a3552744c7571e550aa6a9282a9187730ec29b85351c4530ee783853d1c7d0aa6a928d8718760aa4a6c8e889d431ef43c34e899cca3c947838d6f0772012c01d835106a6097c130954f002e146c2a48ea11d1249a4770878f063a1e8439f825b07423cfc20283e6a85303ec947c1c502490aa66c3952518764a3c15454018a3616da947cd872a4a19bc732835106a653641308549251e3b9c6a783bb285254da947ce65007649a4a9f87911aaa1d04765c3bd262d0aa66c3952518760aa4765836b007649a43cb87e5112a4a3a404c80910414a3e61d94d9007649a43cb87e51cca35541db83869d97361ca92928f1d9649a2947cd871cca5494773854f0f221d04947954b0af14a3e3c887411b0e3994a928ee70a9e4a3caa5857aa6c70b1472282bca51f1e5c3ab8d871cca3b9c1a8834d0cf215cc75594d91a9e00b4a868f2a8553361ca928e652a92))) (q (q (ReplayFast.packedGroup 6 0xe8208fc601156a4a82026c04d1b9201bc7a083f31ed901be1f69004809b0134785806f14be3ca46e484e503ee07fc27184e708be119c7b68f631c0a07440e1811f1e82127459d8b4107222c8208fc4e309ce0ffc1f285132a0d01be0268f0b00de3d047b68dc903ee07fc2338e0503a2070c7ab84e509ce0fec5958b2d15822c741c88f2880df37246b98029009a3c2c7bb811f03ee07fc271836f01223db422f84671ec638140e88601093a03ec0e1890f1642114403787438e8a1d0a026c04d006a3722415d3410d05013602684e109ca047c3e5c169151901367bb804d0c022ac429c83890fc621643f387630c4e3db427184e7093a13247a0859b07d6372404580ae809b2ac47bb853907121f8c42c87df0f661f9c08f8d2d09ca135c2718f6306f24bb475195770c061ddc29c836b108e03e4317862d041a064c665829b053213242548337029620ac41787bd0f961e24a4c804d28312ac67bb853907121f8c42c87e70eee1f7c3d9836b023e34b427284e315623d8c1bc92ed1d4608f43018f6d08c6381442380f90c5a08340d982991a02133c3174d0189c2139426b84e309ce340c6808155294e02fc9bcc81f0f0d2ac65588f6c9a0b053410c871926f213c2558cf770a720e2430087e310b22ac43174a8d8cde126252fc4e509ce3eca08fc11f1b911d7e6318aef0986318208fc75f023e11847b1411f88ca11a47b68d051e82127452f81ff27663c2c01a809106de2a3427284e309ce38140e180fb121e2cec08f8b210ede0e4439e8f29008a0eba3afc75f1ed93b8e1f883888ebf34147a0809107e654647718e05038602bc3af87732af53b8ea8c8d051e820fcc7bb809108ce3c2c29c8ab70fce1d8c05781c71dc5546601880352a323812abec0fb023d55ee01881c3024d55de2318e04aabb55743f3551988ce3c2a9b0c613055d341680283fd1ead11c623984710812101c97c40bf817a02fc39e4a5f9eda297c27084e3073631ae0fb81ff03a92bc627284e327892b0627284e309ce0eb41d7851b002e0faa55dc03b2a312ade1fa838894bf297c38086f91a09297e7718f6d09c207dc0ff84e31c0a074c0e28a6114be12fc2da8a5c956b4d843174ab18da23b8a1cdc39b15622adc2678aba9563130c2648ac0955f05040e94a8d89c213942718af1155e2ac47b684c1156a31ac3268a8c98d71c0437c86e0968b40147a04277818209da578c4e109ca3db46358e0515e22d145a181c51dc52d160ff93b295e307dc63581ff03a63db45a28af12ae71c0437c956d8c9a1b82685d3c508d931ae7b684e509c604d46858ad309862faa578c4e509c631ac2618af0968b548427284e31689342e09a8f6d0e021be427084e509c6340c5a184c91a16341623486e0968b34142618b44aa43139427184c1099e2d02a49d2c1023d51363939423843e50caa09c7250b7a086c9d0cd9d06c14a3e9c985e29b3b4e843eb4d339b9234cc29a8d9d282635fc01c83870fce1ddc6c8928f1b85364627284e301e603ec07c8dbb1b22187422e54139b923674699853508d2118c6e18dcf1b761b443009413070e1f8c42c862ea82700ec6c253c586f24bb29e1c28906314ab66d483b51b11401627184e71feb166c1f24d3389ca139c1de83b71a6636a47d9c05b075d1b6e38c86da83c71344052820f0e2e0ce40f1944c9f5719540a6872105ea0d843ea877b103e21d40bc8fa188f60eec3414f978d8606a41984a9b86720cdc54d4f8d8e361aaca094d678866505a665c6090d5a0a6a443c06527890e6e52f949314c10e5e39592ac836f07bc9e141af8e664eea027cfb3072e013c01f80411f1a03ec300838b004e003c0db8fab07d2126c22888190eee06ba0dbc03f00823e340138ff4835f55ac7d2404f804e0e6c7d9853b1996559c11b8601007e0dc443888850f1e1e5c3ca880f0eea2164228844f254218bc31684db029a06dc0d781c30e2a1aac32a86d9110e222440f87f308f612ac0488747009e359c0f64d3980a6094a665c00f008200fc1cb839b1f6614ec300838b004e49a43c7880f08a2126c1f48f97093a3e6a1cdcfb3008200fc07d853b0c02009c934879510b218bc1cd86d11f350e6e020803f01f63e421cbcfb3007e010401385890b360e5c07d8f8d1f2e21843c787e92a923e6a1cbcfb30b36180401f8041004e00341cb8f8d1f2e08dc29d80912846146c2c48371101e143c39e844f08de0e6cab647f98c5a19bc2c143979f6600fc7d087f91a721fe429d803f1f42166c28d85890c020e2c013800d06e22064437878d089e18b4237866f076640142a7839b072e0e4c438851b0f1e548439e8ccb0122173420e8f171fe54016006851b08de0ecc2cd803f004e3f9cabb8fea8ff300fc2cd85890c023eac80288130ff23ebcaa4c09107e65522802c03f08a212747d74fa1846e08ec7d04ff5aaee3eba7d9c03f200a3fd47d980411f3e03ec1c58027001e166c1f4849b2ae6203c22885012ace3f6aab9c03f00823e7c07d80270ede55cc09255798ab24d42802c03f00823e7c01390052aef024407d81c307e61274092876f0fd2203c1eb95758a161142347c5ef0b6e146c2cc85970d1e3c5aab9c1c3200955c62ad83b0aadf04943b9875eaadb0ecc7ca556b83824a82ab4c6b70969559e0e09299a53249a20c4c59b07cd02361b88101011a) (ReplayFast.packedGroup 6 0x394255ac4e509ce4ab23a8c7b70ea12a36317803b26cd101e27284e7080d213623484a08f031d643f64749809252fa2cacd331b4513ae16a82aa894304046bf44098b2a2d4a080c101081240141ff84a1200a0ffc1f683fd009a1d243b187e709d63be23a4c4e309ce166c1f5808b200a0fb41fe8f51121e3b52366c6010c591abe02488968b2b34442618d148813040480283ed07fa00cc02685370d5e1f9c20485948d5f00cc6e8804c8b2b138c08084e70b360fac045900507fe00cc02685371e0a1654313c7610f2e49a22cac3ed006602bc0e38ec88b1f2ad41c4458b8f660a5a2bac3bd110514362a8804904a513ae29a8408894300d47134409870a0ef41db8f1b14be3582203c5510a9e0f5e70683b51c590f4610f872706c24b1c9ac43a189c213941ccc18b0931040602684e503ee07fc26b84e7167604046ff8df11a3a0744704836f01220fcc29984071bce00d455b87df0fce1f843db87e90eb21d8c3a085c107420f5c286858b0b1e0e646f683b514be375c69b8049077a2a3439e931700f209540a786710cf219d43c08174873338246ff8de70a6600d455b87df0fd20fcc04881f703fe07441d083d70b1e162c286850b07a60dbc27284e3076e10242508cd90a6600d455b87df07320f4439e44a1888a11b21e8c1510a6600d455b87e3106a216468e84e509ae138c6fc837925da376407f83d10caa15d21e8c479104a207c3c4884d037e13ac26943a18b8214cc01a8ab70fc621643ef873f06de347427284d709c612742508df906f24bb46ec823d0c06165433886750a1e162c1e8884f1046189c23a8479076e01441d0462789c213942738cfd09862ce22e0c4e509ce15442a78dd7076a37b22cac6030aeb189c251c6d11bc1112e59384c319c5101e1f984e509c6139c22f8df9093a37dc2038ded080233bc67583911999101e27284e7075a0ebc288800d074710041c6410188ce15d459d804d08c6112c1b58535006a0fd408083a31e6e3d1430083890fbe101c28782371c61101e27284e70aa2153c72d83b51e290e8e1fa8035009a14d41b5846309ca135c27380910d9a34ac7b486af077a22542ca87df0fce1f8439f87b70fd21d643b1874107ae0f5454684a107463c7c1da8e630aa20124ab18253297a15ec2bc86570b7e052c33a84a28747153c02584070b820e8a366c3f5006a55243fa83888d5f118c6b2818327123d2a080c46302023cdc2c98e848b8315ec03c86710cea54e4a534595806a14d41c487e70ec63402080c50b0aea2cec22583f5006a013429a84d707121f7c3f3880f0ec61b346938f450e92356c1de859508a2002407e81010d5e17045468cd71a0303640554cd7a8d6102a546c3f5006a06fc06d80a88d5f138c2738cd68b2b0ef469383f5006a14d41c487e10e821f7c3db873f0a06139426b84e70d5e127c2ca95651e2a0ed472d80492ac6094ca5e857b29c215e432b85bf029619d406c80db25f1165635783bd1a4e0fd401a853507121f7c3f3850d06d6135c6808d21089216545464d2189c2139466d4a8d89ca139c2248a8d00163c5402483b51cb534062e086af07ea00d429a83890fc6216428584c10c4e19c433a884b109e20f468081dd09e91d2659d86cd1e8a15d4225804d0a161d222cac0bf011e17042ca4d019016102a3c0c78110ad2a3622483990e791d261fa80350a6a0e243f188590e911b3659d85931d1e142c59d857508960fd401a804d0a6a0e243ef880f093a114400387e10e821f8c42c85030e921b3431386d11d963532366c53507121f9c3ac86790d9a05a40c28d49077a01e2434c4e10f17139424c474989c213940c18a8d0c591b3627084e51519112e02684e109ca3bc4788844b0cde19e46808eae8d93139427385510a9e395c1da8eea88973c442318eff0c0201342998d2109ae35b471382370896140c702885310d1112e24e86010a660dbcaa487fb0e9221643a2878b0c4e112c228854b0a9a153c36486cd02a25042702c6271b931b447644d6d88c63bfc02680910df21c1c6b686a71c0a3bac1dd8d530302395c11c80531b923a5c6b980331c4d372601e818503ee07fc0848dc89c0b06142318eff012213940fb81ff09ce0ed41d78e57001a011400c805b0472354c0148d731d2e372615981d5028935ce1b78b2b02061d0a6b6c4e109ca126409d8b848947128c25092f8830300f40c08d2d80b20212665c4e509ce39bc1da8f2e968b042415745759e7a2cec0268f71168a119c78283f10a660e243f087410fce1d8c5a08ccb0cde15d46b683bd0af515d679e8f0507e2024427084e71a5a100c2ba85d901da11022bacb410aea0edca2f8f229a5b13842738f51087a035c0554ccb96763cf40268f71168a119c78283f10a660e243f0874109c2139466586791d7e34060c28498999701347828ccb168214cc2bd4ccb89c213941de8499030635b25a2c03508ce3c125a0c4e509ce15442a78e67076a3c8a2cac40b1016165259dc04d08d237c46ff809107e6374c0198b2d0f2e1d8405781c71bc12cb629b824a96571274a6d4ab18c26042415b82ae921f071c057404d921e3c2c721853d1b9200d47b68ab7009a3db470287e70ec62ac4745404d88d2013255ac7e70ec602ba558cab11b92243c78580352a692ac64878f0b07da0fbc5a2490f88ca0132417c0530aaa)) (q (ReplayFast.packedGroup 6 0x8549ce4d438a66350a6d2cda5244d243e047890e9eaf00dc94b4e018b7e38027a8c5352a7d0a9e03082a69e830854a1c4f298e4a4f7a792c21b27c52a561a98a949c63155c7184d6d9b4a35b269fc10f1a7d239e10988e699b3087466c4f23806e49a2771c0351dc51b2629a86c8872f0d3c1cb4f1b806255aa55bc035156d3c561a595269e1708aca454ec9818250b275fc21d22a934863358d209d4700eca9e4325866e0c92745c211279939a6113943a912b0dac44a487f847621fa438c23710e11f7639387dc99d7109c67549b781924bc24d6c72f26f5246e271927a87af0f5c73448fd936e23f44d68333123523f619a833911f926de4cf89b7066e24022bac5350ae93a162a08699269139e62ab85590e21399e2a195069cbf133c9be4e5b8cae0b42728c51f0a2e15f2727c57312ad392e03183ae9c8707e40f881d09c63165c29f852e9c43017c1044e0b844603141044e059c0a382c6d283bb244d382e6b68fde9c0b38146b68fdc9c0b36949094df985fe09826f8c3b7224d378691e83b724bd37462a882529b4b0ef41dc923a9adb3fec1db8fe89ab74ac403a4d3f83fe07f4699c617055d34ae27380c90411349e10b81749a4b08fc1ba85670d693486230949491cf130c27848e591ca239c29749fd8422086c10b89fc9a3f20cc4094d1d86662bd2680c5bd01761f643eb876b1016217c9f280e299df17342974ceb87b6519427d81ef03e612ec37f879e99b302e4a419310999b02ec2de840c999708949694c698426072a5a0c71f29192ad601b811e9293180c14c47cb89c2138c66e8b21099e33823dfc71f04325104a5346c9876e4dd2328c0fb1e49184627284e30c2211722a6c6130ca1141e01b9298880f101c2328e270a6e336401b92690f2e1dd401b84611dfe03ec7648125038a3c12203c56b08d2128401c80bd076e14d41c387e70f321ddc203954f01f600e46c2950f1c41101e05e83b70a6a11842b58dbb020200c41c387e70f3214d4230954f1c710f5e2b583d7020236221ebce67017a141c72b83b7080e398c1eb854d200a396a2a6c4e3093a0fbc66643d7817a141c72b83b707ae14d41c387e70ec60fb46c481c30a99187624e95752a9115363c98e4a8a0f397c20084e109ce11de2fb843a880f02f422f8e570a6a0f5c1db845f1cae1394271837925da393c20384e108c239bc30193350f964da2203c4e509c603ec07c8e63278a393a1ebc03b1c190ed611b887125fa21fa05ec0bd09ca139c1eb40bd8ad63404283854d19d600b429b84e509ce49a43c787970f2a1ecc40787750fca216470594eb024a1b2459d816b076a101c05e861d1a3a1efc23b954b08c2332a3dfc4e51292225422f8eea88ef4dbc23b461d8c160a6422794a90cb2538a203c4e709ca0ed42a68ceb15e20b5468e933306e2225477584651996101c317845109923c8a283c0fb01f2141c68e861d01791b2672c83750a9a33ac016853724d21e5442c84e109ca382ca758b3b02d21264337869d1996101c31646a185aa0c422e0c5371c16001c73c454d94be3c6c0768a5f1e36138427385f70881142601b95668a0f139427180f301f6117468e440789ca138c30086031a3a4bb405ec4e509ce2ad2022c54f0aa215242b585c1008a1b246778e5905a633ac05e83a188ce1282169c18b007e34b205ec02b0a9e154402286c908be34742a8854f0a9233bc76680bd199613f45a082ad838a1b4408f40bd808a119436440459a4e00e42a785510b820bb468f854d09fa141428385090a92139426b84e7080e332c34e83a1070e1f7c3f3880f0eee0ab41da86a114be011467582d31c9e2bc415a8d1d01f611442279335024a1cf40c9814d08f605bc63480bd26f10ab6693803909fa17042a78551080e332c34e83a1070e1f7c3d982ed0a9a14142a48e591a424c9c67582d31d36184c15a82ad00320992169c039070e1f7c40787b301f24cd414c816b05a61efc23088231a3a11ec2274d21858e0b5474d80f905310e862a785510b820ef41d08cea880f349c01c8d21080d347e27284e71a4a0ed468f4d2189fa3482693c54f0aa213f42b584a1080e11a401d8ccb1a43544427e85050ada539a3a9c7530ee1344601b8122956b3a6c1da8e4e8b8315442a78b3b1a222bc42e08ceb156a00ac68e80fb1a41347627284e71cc60ed478f4ab5956a33662b5884c956b15442a78b3b0df21c1c2b58ccb0d4e19e45c28ab5094204ec66c4ab58df21c1c2b586a70b8213842728117265a12622e0c6f909c21394383856b1a56335c6958d111a3a170423286c915e2153c52f8ab51e3d31a627084e718d2130c5a04ab59a4e03ec2a8854f09c2139424c86410c922d04699812503862ad2699c4fd0a0a1dbc3b9880f0fc611441c484bf098a31ca695cd1115e2153c52f8f1f1a3a170469380fb09fa05a409187730f2a49a42034d27806e101a68ec18319b134462a8854f0a92081438382e71a22170468e8e591a4e00ac9938d569a4f15442a78d1d1cb2081438382e70a924c9c68885c10a9e154459d8d1d1d3603e46758d2182e2153c2a884fd0a0a369409186c90eea11944368d43199534762a48cee9a2315442a7856b022e34060808ab499df139427383ac99d713942738d57076a34fa66cc4690ad61be427084e50e0e335e3538498967713942738eb3076a) (q (ReplayFast.packedGroup 6 0x4e7460155ed97722b5c1998ba69f8f46e47e383bd23b15616ac28fbaabd73f4c90183bd23d54b5e20d92d6aa0b023ca8255e98eba090a8acc42b25e92a96025804922b129865308aa49b3b1c946ce93aea8ef51dca154b0182764cc252aca551601579e39182192815579610b82f52b892a96ada8aa494ab0bd452a48f18ae6178a46dc8db11e1578e0c984c318d1578629b93deab8b1c941b054cd8a7a533246dd5c505ea236aaefc7250bc15776a6d9393a726177a3e7c7cf0bbd576e10b8172a0bf0ee482f55d982820b12aebc7232815575610f93b98e4e4ee264fc6430d4d177639285dd19374e7c9d64b5583e208040784a61ab6a085c1088a60960f2d5419a8339160d2d5664d833316a12c0658082ef14c51c2e38582b0936b0ac416148f1936a23c2585cb55066a0ce45854b5596aa0ccc64f454d8a8a15328e6c3f123994a5e38f9297168129265068a48aba707e4100809d24f94b7610e80a5099a4b72ae8c05304a9573e0a081d6a5731c5495c533380e615cc32a814d2665290626e865525f1283e08b8174941b283450783371481573631d82c2984702ec05c8c22941b0cd419c8a0cab97085c1068a0eab4f109ca2a54398b2e16da98bc21f09e9291e2d8852e947f21ac36940b18e3e19540584a3194662e141788a30947b0a74ad3832e940f014ca1c4a01940e280417a82f31479281e5238a0705de28fa51dc721262d282e51d833914150ea60f784fa80cf0ea403355c9825a073aae3c3b72981295652c82f114a9571646d82f111ad26d64da82ef1335570e1f795c187ea419aa32c29d2a05325e31d82a105791c2e386870b02165192644c72106b92c5658a8c89066e3312582cc97166e0cd45824c978fba0ccc64b55bf8dfe1bdcab64b03866a2c0aadec7b72ac556ee064841e987f30fc6274cc38e3e1c84661487d8e4221f2adcc04b112d56de19c8d14ab6b087c109821914b156ce62f8c5b09823162ad8c55f0759322e28895b0962f331c58b83371915261e3828483130e0de46774c7d829a052c63e497792ee2e1417a88d4954b2a941068b1495130bd454455b18a26175aad7c4d1099233ca61fcaf7066630faad6c5732b57400cad4d243077248baa54c655072252a423d5327a64e2092ad3c1f905cd223617a888cab4b132c2608c60ab47130451355a18986064c94e53b5a4f61a02709c655029a384c341498788aa120a3a8c2192b12210443a871f02964ed43a8811091b7236c17989868f770e443dd84f4a66b155c2c047bba8ee4fd2056c7bb015921ce17e88729f43147429185d6911b053432a82170e420ce444693350faa207c43a8fa082c30b9c172816125a94ede9db8786ab3f0bacacec1f9065d566e22c83db0969566614e832eab2f08fc12082e4a56700b4959953699df174467744a7894e102aac6c2152b195656152832ea6ef4ddc0b9559382aa4c3a342c6852a7144b62b9912c8ea31d44056523785420b9a896c2f1015921ce15093e68dc744b41dc91228d0b195440d88730d051a0634286e30d0148467f39237077a4842ac8c19f03a1563e060940f82aa503a976c2f525d9503e1c88659281d502638c9408a38747648e183b72371563603992aaab17384c33f55898e3e13d2ac3c29d254d56168c583bd22e1560e0b282eaa8b3083438a84cf28b21b6aac0c15508f11d463a894b8aaff0c0c35355778432085451455758e3e300a3c0c04b29fa1e0403b556ba0de19e483845db8ae6176aab3cf8520de0ef4829554f853a0b0aa07d40f081937c66f8913ca5570534a9c92ab02f11f7626783390fb9552e10c946aaa7f045c2364de19bc248a26f8cdf1223d54f60a59408aa730534a8c5535853a32baa93c14b1cb554661c895118caa11eaa87c219276953ae39184f4a9c7052c0ba54db8e4613b2a5fc57328d552a60f2840ca2370ef41dd911aa92b3eb488f83bd2279153e2a79528a91b00ec1c4548b820a059aa41c65705e61a0aa35c723251e13d2a32c10f041151062298498a87315541d2542d88ce117c87680fb24c1506601695370776012c959541182ca0ba2707ce0f0f1d1f3e1e387cf10c54fe638f821d09ea4a0c06e4d398aaa34e29f2c21127c70ce444653df8066189caa253cd8066189c000417b8d4a16120bbc17b03b605da9dbc7bd1cb54e765dd82f117314df63909334a6f70184132537994fa2eec1778b98a66b085c9fc529180ca4b52803c65725223d023cdc5510a1a1e6c2bc487d90fa0d727f6cfad266a447a43ec87d0d053f967f69007076e3f929bac06309020eca3a8c02b0ea14dbe007801701094da632b936782964be29a4c05900ae0baa9a0c71f0f47086427a42538f46094a03fc00f00fd4cd61dc9126a6670e441e2847b0fdf206c3f7532d88be556a2edc71d0bb54bb610b92eca64f1f6c1ae5317843e02c2987c39108f54bf610f92eca5e304140a247dda6b24b1c3ee52ed8e4e4edc3ee485590aa01da975c49108814ac6086845c905704ec16240b1905613d2056c6570d050006058800101594a660179298a55b016cab8529980ee4bac4415297a68213d22edc6570bb61a0c93dc87510b93bb677681248ea30124286875100ed48f611181cea2ab016c1d84f7781f225226adc02d1ab535ce11e8d729b7f182c6df47a986de1ea209cc4dd02713db610c930e9ec7) (ReplayFast.packedGroup 6 0x29c19d86cf04364be2167c34f06a22e22001c0031c460a540198d9e852b090c71140039c460aa43c787b300060b3c75540038592162c0018294859f1e3c16787b30f422dcc61b826f1b02002415c8f0505350b3e3c787b30552142c2c68591052e0b3c1a6834f173e348c1a19473175217dc77a54738e4a161a5b9c34f16e651cc762831d1ce951ce711834f06a20d3474a954d02261ff4a3982ab1df600cc6f185fd110a05a4aaa94e6a7470cd417886289ee300c40e080ae9e7b15442bc4f058c063c3276fc69927453a7e0ad83510e224f5417582fd065234fa71ec5c32b1d37fe09d849880df01bc71e4dc389ca139cb70406f80de3c146e1853b08ca3dc26e1cdc300de3c1474f84671bfd3a7e74f85091dbd01be6e180330a7a49a43cb87e51dc63cf40378388a8c3518444154e58bf611027b0c53b29ca57da74fc0fb01f23a7c5788f60add7151ca8456e983460452129d6e909fe13f4129826cadd349a4707878f0a061e841364e0f9c1e49a2b73c22503a55b96267821326794b1eb4992c72b895b8e0cf8645844e074a31ac6450c6a14ba2e9c3530ba61c42b70c55b07595b360d396cc9dfb113477e56dfad8a108ab6ec5450b6d5b6e17d9306adb306a4b6bc6c3065d5b561869284ada7156c73556d185da4b4ab67c5d1074e108ab58c3770a8a5ac2b66c1a300495b2e2e49334ad930bcc80356c7883a107c38296c58402120a25ec1fb09794fce0d493f2ad871aec35f852ead8317243cf56bf8a761b44afb56bd8a722adab5dc0c908455ae624385828cc71564331852ead6f0a0c94856b581ae0202b59c5990b3612d2b58c59b0a5d1fd601a93f10fea0e12b57c5e90e215ab60198860ad57137c26d80970b260f62b54c05b0109598601f966099ab137c26e8cd4a7e3137c26d93f0873b137c26e839ca7e302441e94d1f8386113468f84d2a76f070c269444d89b6137407d844ca2ef0f4c3f488308747151c1d147b98c160a622c5c2c904861ee43c7850b0b1503d607b80f501f24eda8b6c5a327e13ea60328fa8a237197c3534fb58e6e172427d81f308453e9e8b6917707763ed2371cfa722361b8a7d8ca1900e629a27d4c56707613e9e7d88fa7076e3ea2b53c3ef2a355a9628d85130b05539e29d94e68c2b186430a8710ad471574132460d8c1e1834388559b8d76566a9c3c0c1270d578e19c95e2ad4315cc47886e90d055a7e3929422ad3b197432d852ead370d840f287d52d331deca3e4f4184360bbca2b8f40948f169452356978e6a0c2466556958b7a1782a58c21b2962038aa88c14d2a214e6e9cd92caa8fb0854a3e5399a7325712b49c7232955527638e94ab1082210c43a885f293a19f2b48c59b07d55a3e1d695b12d1b158c388568b9cf215f2b44c42728dd5a1e2b98b82ad0b08fc13f5683886a0a42b40c05f075d59fe2df88f0acfb086c1af567b8ae64b2ab3cc13303ad59de3ae87928f57086c3928d0106bd09e62df82790f5623c2b3ac5bf0bc21eac13c48f18e3a23c2b36c5bd0e3a15cc2f1885d10c6207cb3653b5a76a178ab39d4b101c159c60ad818cacdf109c2104fd5a3da48241de8fd4ac9f593c873566d901652a2b31d663083959ae2b98682acd316f4b0b56678106015402d8422accb0eb4b31c3b300be1e7ab30c05b0105597e0f981fb247a572409e94b4acbb167c1f2565b860e332ab2cc6410d4d595e1158366a8671c9ca19542b8e42508a9a9c11726a54f6e0ad831884ef09dca15880b0f61101e203804c86b71c949ed835aacab14f4093c0fb29f5048609380030241594e11b80492a3f547c121519d81f603e48ce4ac9866a2b22b28c547080216dab27d0cb076e434ab1fc3752c7d59365d08acd06662ebab25cacb177e0cdc5cf4b15866a2d4a583cb07162959263918719198d591e6868d1509922d32b22cc0109922b5ab21cce519460ce45914ab58a762ad2773c02b1dcd0a9e08582a6ab970854ae54cc38e3a330a91bc665246d549e1799526a7eb170c9fa48738cca21ca9e4c6b7279150463359410a523159c948447189be11c2347c53f0d1d590632682c4abeb179cafa563f8abe14bab1ec23109f54dde10c9376ac770fd481e56398022006404256378aae150c2c05635ac6a2b3a649ccad19260ccc599563597460ccc5d856338026006c0424359a9de18c20bcc17927320d62b18c55f08364552b17c0592bfd41861f79060895f12bc0d5560dac1a4072b16c1a5066102a60e18125001202a2b15cad707a22b2aa6dc211273d4bce118842f25e51d3e391874f29b558a62b0826098ef053463b53958e464e542f05627975e2f341788b8cac4b2ebc5e682f514e14e7e9cf95c4ac470a749a556218286010ab0fc6ff0dee1b82af8d5f117755876301803525cd586e5d783d1179158665ed8bb105e22e3a20bc55f082e175ab0bd39f275958565dc8b9705e22ffab09c21f04262b2a7c1cf83076e3e2a923c3bd0772491a7d5c2171f5558462b9871d0d09583e24383aca73f4e7caef5531812e54c2b06d10f07e24442b05d35f031158261178366a88f554c29e803b288d5806b008316ac0f14e48a4560594e62f6c17a8bb0ac070b14b00c2d5058557fe2b092d4abfb1544a9455fb8c0618baafcc6791ea157de300862eabeb155caf9c53f0b0157c65d4833315b157be0248d5aa73b))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac25a89eb12225164474533d8da6377608b81d68da7573c23486d2922b5b9499e821911991b4e38c84e906ea0ddc1bc86d3217642e46ee90bf2182133c48a88cd28e212d410c818f03f207ec37e86a90dfe120c212890d08e2242a369c7190c4213a4ac5970d0da6233448882190d5628fe2788a3f107d1b4e38c8621042613c441f886b0da61aac4a7558b8e320dd41bb837927e651c425a81ef03f21bf437984832da20cdc19a88cd1232243449a814d0432195496982ed2b155b4638c89ab11b223fc4d18655029a086419c958b2da224d2305c2891269040e3058102aec30dd41bb975f8876110cbaec0c908495d6e38d94b0aeb30d141a5971112d95d5e1c893f48bc71c942f157558b7a16fcba9c9d72dfe25b2ba8c13b060e0aea66cc0a519b15d0e3ef9742ae9f0f2c96f574185da5d0236bc6ab0e361b5aba6c0910b2609baa33c03328cd5d2e1438082a70707fc3884b2b807614f41f7938316555d2633082e48207040c3d2c31d05361e9412d57478fd21f7c7715745833a0caaba1c53d1dc50bde1a4834505ed509611b803301225092ba0d2d311b555263ad87e92a915bd6145893498835bd4620573f8e325682b9ed71112cd5cee4a583911289567614e82e505c61bf4ace57398a7a49a2ae8c5552ba15cdeaad89e4ae6b2674aad89e6ae67234c0888962ae630d241a58962ae5f5c240108373059d5b16b628424ae5b0874070572b86ea0ddcb7c474f8b7e1d3ab94c5bf27295c9e21595baae4b0dd41bb85c9085a1072b86c9152e1a2472b91c21d27295c8647493f311b126861bb837913424fcc4df571f86ea0de40a5814d132a5c76aad89e0ae37213c32b8655115e556c45f571983de4b4a91dc8c7116a15cc45e801d06e600541ba8441247638141c88081091222fab8bc9f913ba27ec47989e72666271ab8ac21d2bad5c4e1128366ae230a0449a570dae1a27cab87c8fb2ab62432b86c4c313d95c2e1849306ae130ddc1bc9568ae0f16f4aeb53e9a7d24aea48ac9150992133c4f44915922a130448841cd814a0732b82c14108d95c0e14e82bca78f02ec1f893c725b25a52a65c33729955c0624e9000adff17541ba837701a61092b7ed1e1077a3f22b7dc37506ee172421256f98b921072b7bc19f28e1485e1dd9216856f32bc35c82b70dc14a2e069928a849f0a7412747c184324ae43e09526addb5bb45eb56f586722ba2620cc4115d156461109590ade7075c0d556f1882206221eac4ff07a95bbe3ee8accaddb2b3c3ee8bdcadab0a7418c56b588fa11b2b35c5630cd639aab2cc3012689581e19a94caab2b1ca4b2c547387f651ca79cc3f507e23ce2256c4ad08d9563e5ae93f5176556262cb85990e2152460a582f3292132763ee8a08986b16cc2d3852e962f2ef45d58335180d2c5615c8318961348048f583f520912a4e58b8a9316120ce464e4a9386662c5231fcc3515260bbc62746338c6618fc297465f8cbe19ac18a5583812202aaaaaca1f05e2286aaa6c1b101ee0492aa3d02903864232218c0c90b9210c43cf53eb879219649f58479071e129421285b910954e6e391939aaa030874ac448098caa05342de80bb0816202423c5373a6e60482a76c66b2b055386aad8316a93f005c0078082a917147428a857ca90b17ec2c25473aab210441c6800d001e54bc1d854678c02539aa2bc411076150be3ba8120a757028439e4e899d121e5a9d1c4052ac94e4e9d580dea6231954b354ea182963a84a93528f841e52128e6c333275d3c3617985da9e0f0bbc9cf41cd83220cdc0e64f058e6a5b5277dd54710dd3bd604881c707e602ba762c0d705213aae29f85ef0b6d3a56272942e9ceb185c158445b8a2a16da0eec60101f654020d1c1a308b612da072c53d156d037e06f81dd01c9388e38e87d5293e1f5a6f1c34902961e22414c21b0176519c66644ab89e220a4255432786664ebc0c883269b3f1af4aca4d878e2e532a6a7c0490a6a0ef4a704d23a7264c425cfd2d91d910a5e301831d052d2e262df88e18e464a3cb4948df91c2237c012417782ee2dce10b945692fb25e45c2897b2a7225f23dcc3ed04a11d7608187b88e8f14dc12246cf8e0a58bc174458b8b360fa21a1d48b04110cf681e91cd23710b3eb488402859714f429b91be852b14d4b034275806649a43ae80a684d7149c28c85b684a3149428b85b6849f1984173411da87e073a046c42d282d000e7628e751c460aa41a7835100060c7474a81130ffa3beca76803306e202347868ab10c26378c15881c101f6004400c82432ca61e5c6a787750ec2047405381692d690236001831d1d2a1ff4711803306a20d3c0898efb16e614ec43086010f2e1e543ba88590f8a3c6c6f182b31c8a3aac28e808d049e19bc33c93511e0d093e6c382f8811b388c001831d1d2a1ff41a8834f02263bec01988610f2e1dd478d8de316e60acc75582a90f2a21643c787a10c0214ec1b894ed04724e8c046850f04a209b2046c353069a09a45ae400396e6388c1a7835100063a5408987fd1df600cc04682b3052a378c3cb87751e3502361a8834f00063a540898efb06e2388c3fe803329da0aa411c8d2306863aac121878f0f2e1e543d087610f9a09ac137827504e61644167824f059a0b2c3a3808d01e60ac43098f0d0b1606f40f6884f06ae1b3c19e458b867e) (ReplayFast.packedGroup 6 0xddc0d889032dee359c4df89b90796131490f9447226506c61b9837506ee01cc0d8839102da3fa47ee8fe708663fac1f789ce836312141bb890d2dee359c4ef89cb079613147f8416d80e602ec10a814d2a324e94410411b816e00741b9801506ea0ddc1bc88f313f62474b7b814113da11b43108485138e279c08d89f92e4a10e46b389dd119602044e8839100e60f2c7f3411b8caa1c742b9867d10f621e4411885f2a722774b7f92cb12e502de005837306ea046c4f988f313f608340b689d1016e24d417a87210362232c21c89f9090a271c72889e70ae64a4c3428da5085e27720d8c9d10f725c944ee88f3138e563424289e682db27ec4798149119616bc0b68427090a5c5a0b6c1490b5e27e446586d328aa24d417a95c50faa5a644e34149886a10a208dc00b0236052447589f1139a05b446181cb12da07344eb80c10b8606c20e6c37506ee5c9a0e5c16d11861c541ba837706f25bfcb8889d70672072c26f87d10fa621ac14389ef2eaa07344f493f3096a269ca3886fd29a607e4241865513c110a61b9837708050736264947a82db5c7c0b681b12eaa27bc0e689d70b8625b4b88833905ea4df403989c0839b10a4b9541cb85ea4f920d8c715041a5c7cbac837506ee0de40d889e928e212d40c781f90dfa1aa42418a4113c106c638a820d2e3e5d641ba837909b61aac0c981ed26d2213c4ca86552e3905b605d80b92ea5052608d837306ee12144a08403086a109c27c84f7086605b41088339029206c4b3489f711de22344f141b1acd2270a0b6c48509c214a4011801d0042149428f9711126a175c06a834d25a60bb417d973102ce19b41048711031e1aa40b688dd138a26f466a89bb12ce31f4106871528b105b60b689e513b625c471e899a82db1c544a5816d11de59b4471416d841a05b4463958d13b105b62b9966d252601cc45e414991c6274c4dd888d13b5046e005811b016e24d424281490672084426881b11f1a05b20d8c37706f2072c4d081b127e626ac44689a283970ce438d84d128f6222444587f30fb61ee4ba793e52e4a0bd44ed41b19342277c44689ea82db0ddc1bc9720829302dc49a871b09a2532c44587db11264f9208dc0b7126a0ce438d821109a223ac4f882f506ba1f643e9878510d6046c4d381cd1b0e230c14689ee82370ddc1bc93f328f627a205bc28b0f71002e46989610c4606c400580b7126a253c2678719042613c441f92db06e60dd41bb837927e611b4a3884b5022e063c0f781f90dfa1bcc0e58483066e268c96982ed1a0902de2678719042613c441f92db06e60ddc1bc87dd05ea27ac9f989ab26a611b2005c4cf0e32084c27888490fb6002c745893480170d54b8886ef022e046c08c84cf0d561c6410984f1107a209c0c984a925be210440f84d906d222ac464816d2e62052405981e5012a02e405d80b71136258c4b4800b0f824fac40c94f282db133c38c821309e220f43e382fb057e0a4c14e83251261052610984cf0e3213c442484d91bc6046c08c884110ea0da4b98889d253a05340a4816d02d61814227881927f2024400548c9851222a2455c3552e2225c41a588ab01720a2446448ab842613c442484d906ea0de494e8de3029a5cdc4cd46ef899e1c6410984f1107e4b6caf19711126a1bbc4b89305051627da377c4cf0e32084c278883f25b6578c49a971110821dec37788ab02960bcc0ba48ab842613c44b1930505162662377c719099e064c10984f1107e4b6caf197110d5624d445581c910821dec1ba8379058e556c14588d9029a05cc06c929d06961bbc9ca896e91b3278c9828910915722ac144828b118d22ae38c84f1258a13641ba8379051222ac1a585bf2e35234e4b08623099e1c6410984f1107e4b6c0d888d911a623a246cc37306ee0de49f988d908da0cdc0c881170395234e2678719042613c441f92db0d5625ac95c95e32e2224d44699305051623ba95cc4cf0e32084c278883f10d6070436c496b899e1c6410984f1107e4b6c0c9849b035a526c0e483392e22507c49a49158ef621049a046d7aa7e05d2311c1b111ee0dcc1bc97048c0b1814311867e8da70dd41bc814d02965cd20d8c9610c421c6499e81b12e221b4c36b88cd29b20bd433f887b258a4c5a36bc37706f20ce43ee84cf122a0bd435486ab096a23a2369c37706f2246419c84cf122a1aa435584b513d506c6369933d0e321884274837706f24ae425a970d036224d4ada9359108220fc424887510d61f6c4b5891913d60ce436b496b92d62334a6c82f50cfd25ae19c93e30dae0bd4474491186ea0de44b1955b12d506c647b837906ee12d43108911283e1c640d8828926565084454892101720d2c94e5421822e05ac99c541f8e3223a446688d311ce084c0e082891086508445052b98e32188427486a9257251c4b8689152da223a446688d311ce084c19c81c1108624d43b48289283e2282b68c6a90e32188410c8a3eab170dd41bc894b2ab624b2a6cc37506f2195432b970ea5731bfc35486fd0e3213641ba837706f2063c0fc81fb0906109495c84cf119a246447c890d121608641a5814d28b31954a2c52b986ea1bf41bc81f909061aa43108915257224d49ac83391082233448c890d10ea0bd45a052b98516257446888f71242086495c930512b151662e194d892230ddc1bc89150d52)) (q (ReplayFast.packedGroup 6 0x4d0441e8805003a02dc06b8431086e008c0409341108221d43de871f06e60dd41bc82f30cae520ca93867f0ae20eec1de86030c5e4854433880f29e502de9a0884110ea0dd41bc955b0e3e0dcc05b814b05e652ec08b865704a102de4c48073115d007600580d9039625541ba8379068a556c010801511a24d0442187690222007445780b72dfe5ccc41696f4816f16ac21e401dae1204444c89341107a20141bb8431086e0072040c991003b26344c58ec90506244200ac5170a3e160c0e58375068a0ddc1bc96c7001600842d585d92ab6255438f80d92e1200741b98015016e02042788e05108220f446e89bf131226ec4dc8875100a0bcc32b950f29060444764867f0a661e6a05bc01d06e600541ba80d702da008e46e837d268100861ba8379068a556c0e5895501b2002cb8483771ca20d1cb63836901ae1c7cb848023003a008400a80b7268213b447484bf2e5e237a05bc71f09b25c241b9837506ee0de4420883d0ef60df47028069036223a446b80b711de238c1a485730b7a495c92684a5109506c6b84837706f252444c881b124ae493424e925a86fb20f4402884110ea1c7c46e89891376052c1799483022252ec01587510f024fd21b4c71f09b200741b9801506ea0204278923b1c0a20f410e88dd138626fc1be8989137620140a586570b7a02ec3a584a710950d1e1ba8379068a556c0e589550e3e002c21c89350e5e0d1c2208471095213c4420887506d21884370837506ee0de437e86ff2d8913c69a09501114112a6397974088e314b428b837506ee07c40f98987084910e61ba8379068a556c0e5895506aa236c1ba83792ab61c7c1b99317108221d41b4862108da045c21c88d711de44b446e4439843e0dd41bc955b0e3e52e40a3814b090606c43298a3a86d319fc340865703610d1e1ba8379068a556c0e589550e3e0a2449a88db28450d1624c81cb801616b4292851f01b2002c24985170a52121447289bd2e12277c4f18e510ae60d14a2881cb003a0dcc00a83770102501421789cb13a60f2c92995c12441072e0058493090a26f4728834528a25c244ef837306ee0d1ca02842f1396274c1e581cb1fe60ee4910434786ee22fc1b480731fe50d1600e8373002a0dd411884f909510d0e1768b4081b30364005892906e60de4326813b08d90366468800b01b25c244a742b7901e073643395f681b30364494843900160d143bc877b0faa073415b860b0e423dca0e6c1cd06861c8417a836086870734326814d09ba11bcb848023003a00841b983792e2224d41a6872f12aa1384119930708da1b8417d86b92e6206ac4988343032e513a1a2c0d9001624a4326814d08720dcc1bc8347039a0d1449a8955260e11b41768a0e868b19341b9837905ea0d121a3c00b125219340a6837306f20adc3058345aa7e349a06cc00b125219340a6837306f2086406c89150dae0ade17682f52c1224d206cc9290872002c10c871f0c9a053426e837506ee13c408b93410f7e52e4420883d068a0bb417a877b103e209c0c984c324ce5c4449a81732a221cbc1b381ef03e61b8415b86a90dfe21dc21283472b4211c406c88bc868f0d1c1a5896489e319341b9837908d90d1642087bd107a22941a284f10e9602ec05c890b2dfe23e2278c18f032e23fc65795350526549c47d4345868a0d2cb8888f88873002c30288d509e20534005860508de188c4c093cb12f21b3ca3e88ad087210bc4c2961112f51b3e4bc87790efa1dfc40d885f10f625f4b9289850e3a5a82311c14d06e60de438f8219252e52e4310953e8c0b0dcc1bc864d2e0913c6176971312ed0946128867e8953020470242518c4211b20e6c20d042a22920d8c9890ae626620b6c0851c09002e0058928816f14a428b85250a3e0dd41bc86550cae2394aad88d68017002c24980b682930a7415d40b7816e258208dc5c30f7502de4aa800b091204ec00e80150e32046c11096f712ba253c35584c1127a052404188a9251252ac496884310be02dc178942a829324f44a58655044205b40a4883d09d9052649e894b0caa136400e8015100a206c0a4892d02b60bf40d889452e7652a49fa85bd12425d2c4ac41b186ea0ddcb7f8431039a56ec36797608293206c1ba8377069205220b6c4d906ea0ddc944892d09da0d24420883d103e052642595930b725d744a2411b91ee255438c8213099e13c4421885f02360ce449e80b712b9046e4ae8955099e1c6410984f11086217c49e934f016f5c4449a8921051659ec4ac400b8016255405b811b036205b40a4825082db02dc08d81b1003a0dcc00a837506ee394404084850952573c4668903114a245c486816d1c0a15cc039890b20063f8c7f9842707de241a254c0b72b9e2462224c76501b910a62b996c886fb0d141a5973c86d314a428b852506e6147c1ba837911ca279445f89e313be01cc2b997012b59072e1b9837506ee48420d8c37506ee5c940d88439114a22d445e96f71ace121446088b9039622fa0d8d7250a52008c00e85170042149428f801506ea0ddc0d888cd11ba238c24296f71ace239447488df03970e441e584c5246906c606b9725003a0da41b9801506ea0ddc1bc8081090a06c448589d3113e26ec2d796f7028201cc4e489d5098a3fc47ff8feb1f363f841e783cd0892111c1c9839500720df498541b186e6) (q (ReplayFast.packedGroup 6 0x16d400d44ed8482006c9a5892e864f193415e4051805a594a00dc4f10b96031c028893312be24bc276828d0d5a255c794895f0b9624cc00d8951064e087ca0a432588be12d2134c13503ad014602885cb018e09c4aa040518b9624cc28c85270b6e09a402884f1051a257c49784ed127e229c38d87790fa621acb0383f3209109a62fb826a80a313c42e5805104d224cc276895f125e0c9400dc2310b96031c138801b0a32149c009828d11ea16dc93584931042021407843258b96031c138829111ea1ab438d85af1cd22534453893f2cfa13143ec87f327ad09a62788269064a13b64af8335125d103e0cf94c284d309a4192c5cb126509a64af85cb00a20c943e9886b04d20c9e063827111ea25442658829127e088caa04325a7522542134c71b09e21b64356934f1349014627885cb035a23f44af805104d206444cf93d9134909a62e584f1035a23f44af805104d21f644448e8b133e26c4356871909d909a696285cb09e206b447e895f00a209a495d89b084d31e141208e8b0fa621ac13489a5099e31a408b86db0c420b0c4ba4269909e133c4a8405192be172c27881ad11fa21440638899126624bc4ab871b04223a2c35681910b7e0c9c42787d90fa21f4c13484d10992202c97187c710d624fc4a6832519d6250c26f80c11e2a103c9c385dd0daa534c02885330aa5214649785cb1266213c26885af127d213e74587d310d61c6cb03482188665a0a278c95f04820cac0ce85cb09e224cc19c88f489e3172c120832b033a0cb435484f11266253447a8211099250522e5c2890b951eee112943a8b970a2c2e58951018e229c4ab895f043a16fc3dd892f104223d4112939510531304a1d894c90431ab419b8e5e8f77031c1209745260a4aec47a4781848208fcb2c45cb8b96257a3a8c80b27e9172e98382ed0516124449296db1256172c4ad89570e2e229c46786ef9272393c80345cb84825d42205c2410612172a1e5c2ed048204cc15e86431121031e48f80c70506229a063c0c7123e0a0449940c7818e08749dc891f0ea202ec3c0891f0f760ccc19a85bd12be23d41e5840b100a216c37743cb87924f244a683cb103716d449f47bb850a255a3c0c781123d1d463a889428f031eec49740c7818e25422e5c6490579031e48f87810b96031cb4286f7277510c610d87250861172e48f82810b95206610d95c48b971e0448f85cb048208fc40c94ed0926124448f87810b961d444ab8943114e24e4467895b2666251a40cc49312ae229c4998939119e24ac3928f408f770904195832d03f61bfcb4245cb847e172c39b843304fe07cc27d4781923e24fc142828105061d4412085190a4e16dc9a587bb0f02206447a80a5118a22cc45885bd06664f7240cc8bb014a24223c0c2410a32149c2db934b0f011efe2de94da8f03255c453893311ea24bc19987808f771d4421f93ca8f73124409a83188f37086cb34478184364f8405996170b725a123bcc3352cf91d4606985d52d091bbe2de95de8daf067c16746d3899a4d3a278c1a909e1173e2e7827e8d9f0bec665467f8dfa1bd4b8c832e881b0e44402881b081a1ba4987436986d252b2311c65702961dec3de887502ea549c305c67f022e5292302c47d110d16ae6728b2309923372296c8872cd64f52294c65d0ad1149601c80fb29260e1a28fc03f0105145e8249201038642f2278c2412dad13b626786d889531c949d044a78a7e16da0e5c1cb1f9e0eec8f841cb87720edc7ec400b801612440e5895488633404ae2442980e652c20e5c42903965c4449a892900160c24782843111a11296392817688e3085c9cc8d26887b14e41c3430d861a5c4a21cc3bb236910a630581cb839651321becfc5076e3f2a1bcc3b9077a47221bac1f125a50a3e2128440850f16fc5cf95de8397072c46884950015072e1bc892903960df4214860a83970a1c2ec837d03960bb400585170a3e19841478935042e25542c08931086e10e44b0428786fa0bb4147828712a90a3e1aa843c850f08641ba828f058e0df449a872712b2562c49e89b7128a046c1438920851f0a3c2148934851f0df41478958887b002c49a822f8e6a08bc9694439866a4ee221bc729193d10a6177892c86fb0df41768429126a10c614588a9127a24844ac821500e602e4071876910865a4c983895488530df49ad82ed00160d5417782912b1622a449e8921125a11bc039834704025bec4a2973b27ea4e34416437dadfe5c4417789452b1622a449e839100e620a4142895886f312440054377905a4ff43034373877a45f2127c7351995072e0e582ef049e24b21b4d28310590d1619c934e849f002c1768929049e0a740fc832a83970bb40059711126a1cd4969822f068a072c45480b912410d16005873525a607c49ad834683970bb4b8889350396002c39a8ccb06f20ddc9f9930711ee5cc41a2814b12aa0de41bb93f312c25cfc4a74345868a26521a3c66105d10d16005899d13225cfc243814d131d0946126959c8397002c49a87350d724b4c0f78330836311e40f0938082db195c178867e8223082c1b340d9a36e410205bc6fd0dc10206917905907e64882011c71d0851008610b95c4803b2144ab040159fc23fac1db90028017257406c800b0912252a005c1cb12aa036400597090d8e0dd41bb8379068a556c010801511a2) (ReplayFast.packedGroup 6 0x37b47758d571cf6012401b80fb0a7a52343ef873d011e36a248cc905009a240c07b89170d36521477c83b91ac1245e23280f6922b139427184e717c20e445f5490581ee119448249118386368a482c9110a6e03dc27084e508c21a7424c8169120a049c77f49058a6e2412488c56b109a03da225c44b19bd24362608ad4921700e409292c107051f2e27084e30b561f2c26184c11651242601994e6920f1a9473049038316240627084e50d4a126207bc0f711db17c40bd48e98a7657ea1ebc6010c06240471c40f787ae013447488ed01ee0e8629384011c6d03de07b8dcf0202117c7b480fb0a123b9207bc2ed01ee0e8409cc0371b2249a4a7d879502d2216422f84e109ca54946dd40f7809a011429383ed09c213940fb81ff09ae04040e18033022e07442839269000e03e407b878f0f2e1e543db87750ec221646e88255024202a41a580b9042a04e407a8b432a4218c2476c04d11d2240c4838da30202070c08b846d0a0e2bc447649079206013447489058a4e0fb455d49039c92389c6c28101022e2204236890195e2385247fc57315b5237e46f8b2891fb537c18848fb8a6a00e41c448f5a54600e4aae48ef877a52f2469c53926da5232293c8d30e021be42d684e309ce3fd4370852709c231ac2348461087637dc76a8f3311de3d2a469c8d303ee07fcab98aaf11e923e65ee84c117a923de0a694ba91eb149c27084e311e633e467984c9166123ce4788b3709822cba478c4c3099e33d2469c52709c2138c4698c6691df0714a9548eb838a3b62293c527200a23aa293c52709c2139c1f9843b1b6923ae29384e109ce10ec799452791d6139c271852707ca17dc79948ed81f23a5a475c3f30bee36d2293c51b0a46149c44948e98a6614dc72448e595e23a5a471c34f09c21cb435c86328893085422448df96062c3233fca9b14ae0cd452c46598cb256021bac2fb0cfe28f417386f306e923762fa96ae8c8f0c24b0446378c8e18dc29748db80720fbc1c148d98b26552477a401d803a53f20eec17103b9235e29e8a8c91ab3e5c15848d3ab4a318c2628c6c91a32bd42648c6c919f4f6c17548cd8e2e53522f6c0b90bd9232e2668cd89193067c91e406380c63882463c0a5259d23160d486c32b31230e397956c9183088499881ce917f0934992855d080d22f606880249177067c9d94663a52210847d445ed843a4cba20dc3ff0b36151c2ad838d001a003c1d883b307d2106c33188a30bda1c442be872909e122e629d8efb1a8522de65a8c1718f238f465d48b595be2bec5888e3d162522ce38b947a90971aac260884b107a5072458c7050dee1a9a457c2372a3d112605d814d00e6103422448ad842a01cc455d38f11e122a62ae85808c67157cb46400b801618ca453c00b186922960058a468c6b002c31a48a380165b0a331c00b0cc5228600596cc823b002c08e489f801650fa44ec00b2cbd226e005969c9133002c9fb4893801645b2447c00b2ba522360058cee9117002c71848898016531a43bc00b2965219e00594b48257002c095412f801604ba428c00b18a1213e005945a9053002c9a3481b8016223a3fac00b25f51f46005929e8d6b002c35a41078016041a3e3c00b24fd1ea6005927c8f0b002c940402580160092297c00b0a5d1e06120823f05fe5d223bcc49106311bbe244866c864b0c942014179842e05e236dc4b9059d1b660fe93828dab086c1b046d38e361de22f1c5bf0bc51b3e1aa8c408d631c74988462387e21fd22eec21f258d172e3939316852b14f414a45198a6e3c8a278c3ff2dd513b62168fb488171c9cb2440cb801609c406380ca815300c405443cb8066541218fc35514a9066617a937c832f08ec3d44139869204e20c8c1992b910326064879e803706440cb828d0512031c4ab89330b7e249400d939f042e59e4467401b8322006c120823f05da0aec1e5927105c5065e00d85ad09da006c0c8831f0e5e0894a1d89252cb61b3c20589571256031c2df834b114e256c4a688cf01721c7432b84f1032e1ac410a936689e3136c4a64327a6820bcc3118840832323d40c888a7051a0a24063832712663ca44ab43278512006c120934b125e0ccc499422d845a13ea18fc0c704e20a420c8c01b0b5a1e04492840b12b60644b6d892b03224c1c176831f0516255c38e86ee863f006c4d688ce8323254428c86d309b2172c14484f1064e06442ee824100364d2c063834b1352231418f831d0172260c20589ad13ea3a8447645198e46031c2df86d30b960d540c8801b0b6a4e5436a8519120a071c97b46d58da6031c2df9395099a23d2278c1910482006c9a586d50db223d2193c01b064e16b436d432789e2264c4d8832712fd1b6e27886db132e26cc4c1832785f60c9a36dc4f10db624ca3c0c0c704e23b1236dc1910bba090400d934b051224ac120823f29da1e044538723018e0d2c05c892f128e233c18f8f6c8db30ccc49741918482006c9a58191125d14664d78289116d06464a8851900360a2414588f512ae229c0c8872325ba206a36ac28b12651b4e10f821d0426240414488a28d5b16fcb0b4519803624cc2da8518864f006c12083268bbb172c14585cb018e25444ab82890b7e1c8c453930325c650da2e5c93309e313b4278833311e9154e393821f281513c64a884f10a3323d4369893e89e3)))) (q (q (ReplayFast.packedGroup 6 0x139e05e8e1b00a6013437c84e10e0e138c3538e490cf20f5c66f8ce3098249b226bca5f1d65128e05e8e1b00a6013429a852707da0e243f087410fce1ddc022857b0cf2392423084d6847b014c11e84a1009a02f429383ed08ce128c75783bd112a00bca5e87e709ce2cea251c053047a128427082b709ca126409d846708d2128a273c7591e55128e029804d170a19e47888e4907430ef4a2342b780a602f437c870708d21a9a11ec1f7040a01a405e8117031a014c27081ff0e0e138c15b959504790ade0fb820500d202f40c68868847b07441cd40538a4e014c22f84011e9608f41d0852700a610042338df700a6149c20083ff08ca0adc0e18ab51eb90ade6e78daf0c0214ec15b865087430e8402942d38fd2203c30e423d80a607fc23381f703a2119405e82c509c2138c14c405389c2014c169818309ca12643378469047a3c442318eff0c02389c29d862d10de1e64b568da285a708f46a9805308d23c442318eff05a6389c225c02d1ec10b4e11e805308d23724788429991a2133c2608af2847b014c14c81830a4e138c273808726de08f214cc91d053234f429c891d05a6149c1f684e109ce012c1dc929901ae539471b4299923a014c2348e48847b03b41674053817a112c2368af100a608f425182991d863a444408d968533128c01c8205017a1c1c57882e7270a149c1f6851f1d4a39bc1648299071214f4724429981f2139427187df0fce1ecc3bb8299024617f40b4963908b9147e578852707da1394271853925461f8c42c851f01e6117428e85fd0a2a1fe228fc52707da147c95187e70eee00e409281c51d25147e95187df0f6603e42aa44a3840a02f43838af105ce4e1429383ed1bb638246ec8dd70a720b24251948d1ba5128e30184e509c61f7c3f187b310b2252431680f30cde346c22e423d80a6081405e844b08da2bc4169852707da07dc0c6870f047a38246ec85390c060e243f18859094618ba11ecaf1017a08f46a48ec31d220ee429c851e847b2bc429383ed09c21394271823d01e603e422e8d451d4a17f41dc81710a724a8c9b987e3035a21646ea839a847b149c1f687550f0e1ecc2aa8d79009608f23c3c52707da1dbc3ef8123254605c46bc47558a4e0fb46a28ea502e223d211ec7b306da149c1f684e309ce08f439e808b2d221d542aac6030aaa3dda3aacd791e8a0ee40b8955d11b5155629c92a311ea1f8c17994f080a7081405e8707089611b457882e705a60db427184e71d5e379c7888e97047a03e43c380531aa6012c0b881230ede1cf404596911de202446d1405381f202f475782d3270a395c2aa8053059225243da879d04a9112e22587550f0f379c01b8e268eab00d401c8d7e8e1f1c3c01c802f1a6d1c3e6f3802b1aa5112e2258e270896379c2308eff01f61a6427084e5093205a4380cd110b2b1dcc3ca94c888971a6427084e509321a64230816908961f9c3bb87992e72135a292cd11024203ec47544d79c7239346e9444b8a4e0fb41c4853d290a38da169c2d30d32149c2d7858486d71384272816909310b4e6e18eeb017a3acc29383ed1e5e14e4169846d1bda2bc49518e9b0fbe1f8c07c86030f66216447a8f7705e618b2169c5391b86149c1f684631e3e0b4c1c487e310b257dc3688ecc85a7370c01a8da881ef0a3404340bf8a364f4a05ec0bf09c213940fb81ff09c603dc1b580bd05a601640c5818109320214b1c84a108da501c22e851d04ca0bfc2ca81c3158902f605f824d06d6013405e80f70896119c29283bb03ee07fc0e884d68a4b149c2008d6089af1c0437c870e889702fc126836b009a02f407b844b09ae14d42928d790eaa045c28f846d15e235123aac0bf01ee0dac026824d017a112c26b85251af2149c1f6853507021f8c42c84a108c634f46b296bf1a99149629383ed06d6013429a83810fc21d0402280bf01ee138427285250942061424c866f1d951496026852707da14d41c087e70f32045c2368af10a4a54dc70a470f8dc21f2a292c04d017e093405e852707da14d41c087df005e012c1b684e309ce08f407c873d0116147c29296911e89149604b8e8e8a3f149c1f683810fc621643f387770c06211c31781ad0d8e1f2a26bc36b009a02fc12680bd0896354c0258e27009a00b402284e109ca0924a9487970cde1d5c957849888970eec1db8d5286d702fc352855d26a103de126870f0e021be445f8edf080d02fe27084e501ee02fc34e8398817f02fc69e8e0d01ee149c1f684e109ca119434e84991c4e05a40dd88ef009906ee2f88584817f03dc482804d1b86245405f81bb08d2119423089011bce3bac6a98eff02d200dc07d8f2b0eaa1dcc68841bb920a240c02641b3851a147a05fc905009a240c482804d017e05a448040bf922e245407b8905009a1a6c176853d0c4211a423080bf1cc6375c29281c31b1102fe29383ed0a7a0e043f387770fbe1cfc01d836b046e138426b84e3256e20bca5e8d191a6e359448f80fb08e606b40d981bb017e1e1c43a86810895245e48a8905009a370c29383ed1cb2240c4808d5702d252f248ac91701ee2414026891908c2370c48e8eff1dd6127448a491f9a6e55f46b2491d8a4e0fb4a8d491981ee247448f8ac101ee118448c8f1e923f118479b491d920a01344818dc301ee11a41b88917046e149c1f689191cb2) (ReplayFast.packedGroup 6 0x417a4afcbaf179e5bbc5e4495d8cc20bfc21b495992b227fa4adc2fd27cd25661778a1a92af0bbc5ce49558426083c5144951a0a241641dd8f80929f166435e852e929b3a54333852e9297133c57746118c2211b24a4c00b1161007633c801c928f405c7bc83bd201d25164a290cf1f3a0ee486c4945928a0ef41db8f94928b3e4c1dd90c68cd319a4332852e8b3f167c2034943a6ee1e8a4a0c01f02cd0436086846c927f1a44351840691eb413447a90468feb07cc10087f5031924f67be9037077240e249cd411093124c64989048926b000c6a583bd1dc124ce8f59203076e47d21b9cfa712660dcc7db4933876e0ee47df492f9fa624bc9014931a40247e485e88db23fd240644d86a68397072c48091e6925f0eec8fa492daad640f2495c79f1f523812494c6e10dfa24962b486b49243026c0c4491f8cc21a9a48ec24d0552139c17089198d1e14ba48bc487110d245637e86f30d4d2446b008318920b059c104490381f6141a480d1f7077a3f4247ac3bd1efd23ce31e82c491df151c200950691cb47d47e983b923d5234644d84a291931b7c306448189020eba437d117077a3e923e7c2d51ca91f2e0be8187041118fe084802487d7228c1f545f98bf21e5a313c8a3096917e601887750ec24dfa2bed515048515661a382e90ab215f22f5d2952a6110ce01986270066560a1e1c6d1038e2b720d9c0312ade000202bc1bb10de0a342fc81b310de03ac02b84e1069e0d442a180190b02147415883c302f6119c15f43c390de03ac0d9805709c20d3c1a9834d0bf2121c33784330df658f4733846708be07442da85eb078517e60d98487086621bc075805709c21becb1e834f06a60d3423586490c82074414685eb1da1015e23280568bd72a4c58386cf15d21c8c468405788ce015a08dcc19196e32f408d8ca48787444c8ff904928ce48120cbc601032d015e0fe85430786015c37e85590d0e1f2a1e1c5eb2669015e0fe80570de617e4343858480af21bc07581b300f610cc02c805700324ab42a1803f06f601a4b1e845f0906126433786a524f20f0c14481fd080e17c42c088c9108a0ca42b582c511ca4d5c3e7863e91cb239481e43eb8b3e0faa464c019002e1ae4b7943c383fa101c2b588c90d764afc35b82b125a60b0456285170786533a258c4b10db121be2f8886e91d71254043486f90de021a472d10923b646441b594e88867399c9c480ed0bf610cc22044bb914612ea46ec6b7035510ce21984970b09236e07d81c300620b4c3b7812491af4ad42f293c491a331346248c43188e3024109811a917f406c88581c321010f7e1ef84b6836700fc04281b310df12542c247ef899e130459046bf834a068401243c38d9e30ac62383c318910fee2a196cb1cce00fc35f83fb08561094068808287870e449f787ef078521a604d83e8909f51dc95d484d90ce03c2423c1f327f51fe61a8815b04111fd6094813701951afeb5d9666897b0f8435f84bd08490dd614e83748f97150c2c147b590a21e76065827e80c3018402e82088f170a2418b47878062070c9504755807a1be23a4c6b90dc11c46330957e8e1f082444f86f880c72dc4a6e8b84808b01140314633808a18ca20dc04508351c1e02288dc8df30114978468f808a5622343c045251905fe022817e8ca3011473a45d3808a174a30ec0451d3d185e0228d328c2b0114b454611808a1852306c0450c191556022968e8a4f01149cb4525808a382a28fc0451cf10e5e02283968a33011434744e7808a185a272c04529110436022810c89c7011442744e1808a4c3226bc0452649128e02287f4894301143434107808a041a082c0450209101e02287108413011410443d7808a18549584387808a018c1d84381969623ca1b5c0330062420215bc2f528990a6602c93d0847b070413a42058a3a14542c041ff8c02235a09cc7910e825302080c0091ee102f607c890a80df00b43a44053806a0e1a026c00d28d901160378045056e0dac0804045820205a427080530e0e02f437c80450d4e1e2a022c10100a612840228171009a1194230813905e607fc52f82051c4e3bfc29b80fb1222141a102c053009a149c1f6853511f62aec3f095511c5907fe029804d0a4e0fb46a98d3d0a6a2aea0fbcc4b189a1304629413983ee07fc0e980bd0e0e08140298407049a0ba4080816909c2139427184990c92190414c8c38808b04040b484e109ca149c1f680530942013405e81391d5e23ec3f08741093219bc05e81391d5e014c02680451d963524a7b84d6827304040b48053017a1be427084e50e0e08f2080c053027221340298139009a040429b8f2329f61e5c07987750c22149209cc053009a040429b852707da04e41c081171eae11b455d88e48703014c2508053009a04041c081390e0e02f437c86a70a6e149c1f684e109c62aec7888679170a04ec0a08a631572130c55f43818272014c02681010a6e02f429383ed1d5e3b0c01d948d0fce1e64430413980a6119c250804d020214dc28c87970eea04840e181391b9d08f62328cd6820308f4029804d017a386c71384651c920f5c6c281010386350ca17886c847b08f4029804d0a4e0fb429a84a3007234f428f8a5f1c5a0edc1c0936509cd147e029884c8947014c0268535047a149c1f683890fc6216469e8a5f1c5a0edc27384690945)) (q (ReplayFast.packedGroup 6 0x7148074d0596162c6267dc1c70382433205ed01d21fe420c88780bd222933d660f926899e70a84ae64845908a18ca677d44720460fd489d4ced8dbe1b744b04ce5adba1cec3474ce387ea4182670c9b3148d337e288937099bb2e145b882f314d129961578fa10c2d042e0858a6499031c2437d86a681b346dc06c8c8107de40ea66cd083288e42da05ec1c301790f962ce83e499af2dd4a268b8099ab316ca268c42997f223421d4cbd970a5a1c5bb4cbb97822f642b98bda8edb4b343b6969493d71cbc4f54cb98c825b722cfcfa10c1916762ce859e996f316c1e88c42996b493c1f890709963414c1f9921a8c6b18d44584c6ba44e31ac9264caf9382015a654cfb31cd617440644c9f94d22dd4648c2f51709321e1a886610d1d1a5e28894008d171a5c3454c85883e108cadf84f0990346dc81b4c1f8076307a63ec513094d2cbe5978bba98f71ca44804c79882254bc8aa4c778e521b824b0c35112c131d6900906d03824392635c3f120dd31a6adf943898a31c749474c4987222e4c5da82ef14ed255e4ab8bbe98832e8c5d8833517b92cee53e8b3b1775144e28d85130b0130f65da9539176530d69b78d2d11313086a8d89c3806a270a60fc033006e403a251d5bf0ad2128a1f5c93f0a525aec1f54c1b96b20bbc533445988b2189a60cc08f1ae5305e53a8b9105de2eca5d3c335174d304e536833515012e3e5b08bb117b229cc5318b8e975b16fcaf348ff91fe2b625cfcad9180a2ff49f48ba8969322342114b3b85ea300a59bc54707fe541a597c57317791f765998cad19ee1f7467d432f853a0cbc37e89b2962748dc453445b8a46116a588c01126512c3e2b382ea960b0b54273882896071bf44144aff95fe2c0c89083f3203d2c0e1f783f1204d2bfe810911d07ea44ca345c68b0d1e18d256fc29d0659102627484088f7305043dc4a63842e2b7a08ec01b023923c626688f091671314459416d8e4205b24b9c61311a912f635e8a6287f71c744b943df8b9a12f202bc3fb00ad069e0d383de8e931cbc3a449d98c36276226bc24d09ad2bc626e946895d300bca304ae586de5092570c71d29412b7e2df8f0681eb0d2407a48298b52006c44988290ad12b266108ae1066e304a560cf9727892afe17e93d493a74d244e94abb98e6313419c8af495732ed41c88bb2930b0b9cacb87c685c7261411f82e2956b492c83683f124492abe17a8aca95472ddc550ca4712652a7e5dc8bff05ea29ea54dd109288e46e244cd59711312a5e30088b8951b46f48e383b91f912a0e4e8820894cb043c1044a3b94762c1a531c2a50659297e5668bcf06722eba52ac7310d4d28ee5828a3a948f2954523495792ae2a0252bcc4d1a3a30f252ad64b06720ccc5d64a4795ba2b24565498b9316333a520caff167a2904a078b4294832b940608b3c8227044c1614a3fa49644ec912906d07e2546a46fc8df06720ccc648410d821a009251dcc87161e0cdc6584a0f976a2ecc5c58e3d16b927ee5768c430672317a367c6cf2c9527e60018f391b0125ae38c8a3e8a4b25ac2928719281254f463b49f79ff248941de925a93eb5bf48de494d929a101a4f9c2190e3e0c9a4f8c49913df118caad4969833e25a24f6c21106c127ae35b8406825b04b409e802492d307f436c819d12d127a60db94c293cf1a641624129826e04a401249e588ce1194b0148778ff2026c43b46bf869e1afa26bc2a909ad278e7259291295e0eb23f7c3bb1f5916ae2d587ef1652130c67049e1979e2f242678acc8f9708c407846bf810a1afc3e548a1914212da4efc1f9013a1f1a4eec1f913aa186c17549db897e133456a49c78996271a4ecc329021e0ac24ebc4691b0127560d381a50d89274e1a887c7004a082408782ea83ff411c827904b03fe40724e8c8a110d1273e161936b056125ae6548cb918f632fc71e8c1a8a4b25ac54f412f84464b845aa81b701e2149409749cd836e48f20bcc14b02f1272e53d8bb905de2e5a482c4e11209256e14e895a93932fd42638ad6938f134456b49c587ea3d324e1c0392011270601f96a8937f4eec24c46678cce15a24ded63b23ad26ee2a39506934f29c44d3814d178906660a6819893735bb45d849b795b62b1c1788aca93670ba4b6a82ea93631f1c3d4831683bb00ac0ee49af975e57545e449ab975e51345e449a998b64d3c62149a7975e05e453849a58c9224524d1cb7d16e22d5c71e8b7a93433004aea8bbe933f2f5caea8bb0890301142408208933b245488d855493370c6449c4999875a0ebc2889532932f119c1624995999e334c58e84cf199e4d3c650499394e62f5c5ed82b71761264633f8a64931f183427382c2931b186c15e498b990a33c460f8e3d19d9262663a82ef05ea32024c3cca1289a333a4c2c66905cd260e33493e6930313ec24c497f941201cc566497d945a01cc5e640d58032106406a497b8cd20baa4bcc71f268652aa308c60d0c21080e0fa8203031925de28f92d08df3003c37c49758e3a1a0a4b9c71f0e2a34524b8c1712ca904be061812e8813102426784c1169125be098802492db46e433c922880ff1f2c03f496b952e2a8c5418e3d1541044e089846c92d31a3c36249678c1a52024a0c01712811c4639a871092cb01141d9496380c2097a4b0c669080d18de17f86370d4d25464a88f83077a) (q (ReplayFast.packedGroup 6 0xdf61d683af0a36555a1bcc43906f20df21cbc21d09de20fc42188010ed20fe458a972d079202cc3cf415d8cb617c449c87310b8a0d44ba483470cc207e40f8815d0d4e4b4c9b08621072e17a42d78707257e1aa40ea8b8114c20e044b58b868b8b31a432d828b06250e5e1cb801b0b8a171c4a44893959a2f245d093e9179d196e2f8893900361cc44ac86a70cb619744494b27945e287c19a8a1c92b3192449c416392b2287a033c16300cd277e100962113bd26364c68aa89513310c5448b84864f286c5178a2d13fe28a438a8219064d2c665148a09145e4fa450e4327864e2862519ca1f14523274517406781a2019a505ca0b14652bee50f8a09067228ba18fc31f15f629641798b18887346fc21c8fc294b7296c5868b23056e2c9a49cc28b18d224e44484c698be217dc7e38c598bb24764884853718b23a8c9344ba397ae2f7456793e91745317610089de98b31e443a085790aa2453a60dc0990411304e600944d177d2436267890c98170a14948464b8c72192c2974b8f982e563c9fa8c1a962b5cb4a2580b916c52c1e5e48baf159a2c1c5e34b0b97ae2ec45678bd5160f130c1e84ac9982629ba555d74906252aa615e8e2905892a76032889893231924189467f8cfe26445548333153912be58584ae954702944a84a4194422ebc5e1879b1795274e5e793bd178d269e7d489a6938b221cace49c1a88e46aa4dfd555145926f688694cd237d26c628f852e935319a417449a7a8220eb4725856305d1262e51589ff14522894abb970692df175449fc0d304fd24164ff8a2d05ea287a46fd35d1185235620386330cd918c60fd827e8c5706ac02245018c62140431547538ea60482469d69525b233321eec3dd028625ba462c5bf2bad16062ad8580908b042c15747dd8e6a4b4a3e3c9bd23711d562cd89608daf33ec8f78cd90386411a327c8df175d0d86ae283611986344a257cd05191a0cdc66441b3812245fa08dc1b3010e26ec076828d0236000c25784e1938a36c2257c35106a62e3a0d9c0870b6a046c0768ed1069e07d40fe81d5148d046e9c4811a83031d5436b84e282374dbcb19811b062e0c640c082b50c7a193c0d9803f2a0e26c469694af114d0b5e6698ca106722c720d9c08702360c640c082d72b9e193432782b5162a188418b828d0506035c9b7963305da06cca7684af2dba1a5ca8488151cd62ad42c28cbb1a36324c64a8ac90e3a16fc9da44af81ae0fb49dd86f50de6567c52384ad05bb546c88941b3ab9e1934327863d056a0a342c2828301ce035c94893d316921a5c1f682cf08c223145508a47017a511c85b91ef233a411c0e181b285af046c18c8181056a0c5c16b94ed09310b5e08d831903021934043828d0e760c5c14182dd2522339469089be8303046c18c8317010e03ac073936f2c660b5c01e82b30302274ca7686f52c7a126216bc11b06320b5c1614325a45e546c8a242d782360c6418b954f010e03ac07382d905420b5c16a8209095e2704043828d0b0a58e49b7963313760ffc45395cf0ad206ac37f8324895f046c18b831905ae021c07380eb0412553c043828d0b0a03ac06b963926de1384ae79451090a11b42578ab51952291c68d44e183ae1382292c335193113860d5944108d912b668c910e89472f3c5d7833517410fae42283b286b32f3c19c8acc82371a7408d419fa6ba1b8208dc11b00b6021401e89c1010e03ac07386a3090e32a41d996310c6612b41eb846c82f3534462f411b833e00fc9b796332c720094243808713760ffcadd85470b4e226c07584e1092216d4141828d05da119c351845f03ae29840bc830f26922994194893f0b7224c455d840b289a575c08d417994c2021c075936f2c6658e401284e1051a0bb403482ff0586276449f83250b7205e41f5835912610fae29288b686b351349cf95b7148105e62d58d4918fe328c555964302f1067e248819e850f316462a8c43181631741438c56833f021c07380eb07d60bfc3518487190e1a94330866f051a58e49b7963305da0d6401e875509c606043e3819d033e0bac69f8b450dfe17f428a883b0b6e0fb42518de11be2234c6a244a398be56cca6889a886b319bc25186c70cde26ac6f08df10a760d6467a44a3810e58e40eb80d726de23543ee84a30b162ad246ac08701ae58e41f684a30fbb3e5c55144a3894637846f8853b183e546c67a94e70f2e17f4300876108ba4154aa29172894716ac65b43eb8d4a121c248808701d6039cb1c89050d461a44347830f0506535c146936f2c660bb41f588d50586050453084a30b621f7420f96bb07d216e4b6c898b160e24ca4c5c069148e269a3eec087051a4dbc0348189156a1f744c5969f0a49128e14684a30b6d235614689d9127e31a428a8c8b11aa162c20f43eb810e03ac0739639120a0c3c14194d70cde0a3406b936f2c660fb42da85b32b9e29846a6840307d616e437f832d160e24cc68e4d4dab9e276449f8d4d1f42566c25e81aa9a9b223446a82ce9a3724cc68d4d4987a21492671d113288e47aa658cbb1289a2f5a55acab519c632c26a2d0532452242488f4d3d8d1e129a68dcd1b22252c1e54995d7160d34de0e3827495c716fc2de8ae29a673114577833918cd347668d90ff221e4074b0e91189a37533468c496992d2073a68cd1690796411a67dccfb20ae) (ReplayFast.packedGroup 6 0x4f0c21f80f308da0c5468d86c70e1e106420a86f90b1510665ca8b7881e7118c1eb845d083203cc37181cb12a2251459a85089943546c4374b95994233643ca87cd10b22bfc42688cf038e0fcc1fa833f23320c748b748cf98d20fbc83196bf20d1230627f84f70dc21adc24281ff0566118cae786ff1a3602dc24984f9003e05ec2da86c7162a233c21f80d506aa0a0417d88c10ad210445ca8a131976344c65181c716563f52651d0292a3641625cacac1172a328665b8c9311e92e5666c87950f9a0d04263884c9583289c67a8b9481ab035418b48cf8b6a035c14192f30f161e9c4f181cb12a213ac0e3884d9992341465144ff803e16942da85b1162a006c2218289109a0c4433483190912061406b81d708da13fc56092b489ff0c640c288cf0c0a13fa426c5b5003e110c06b843b02f61b1c58a884d082218ac37181cb12a213acb568b35038e07043ca894510b2118c15995f711d2469a426c5b5088656fc074843b109a109258ed51b1c7d042e0858650909b2c742da843b0b4a16c400d861f114a21341d38dff08d906ae17689aa803f06ac0bd85b519420d341b1828906ca0a0466884931a36007c18a8d570e1f006c0eb927124d604fca57825d0e1d33462da8ca1195b0a2422149c993b62722650c1ab194232ae2498318994306ac1768cd4982b32b460a88c519553236a268c71191a3042647cd532039307661f8a57289a575c2df8c0883572c740d58289050216d4ae78d56963b16d47cb934b26361ae4b1682b303f6162c37081ff08da1bdc27b847d291d06ae0d5861f8d6602dc30f8cf30225187e23182b30c3d06ae6d1848509ee1b8435b81ff0926006c45281ab062d07fe68582c2835713dc37086b70e06573c27c817b0b6a1b1c58a801b0262118c15993090522035c07492f30f4e277c10481ab0116323c0ff8ca9192633446508b1d1e523072647cd91191e32826d1c01b114a16942da85b1109a11b409d843b09320e9ca704d978dee15a205bc6f5016d364666c8aff0f2a2cd4a238859193234dc634484d82f6006c23181132c060bf433495bf0ad211f424c411596aa06dc08a884c943b28745044d4586a63512467c8cf062136262b186330ba635122cfc34d0502167a6c3c5452dba54244a489f90d1d36164fe939e8f4f582c7fa44ff8b0a072c4a883730dc6251404781c1047a23fc27f853d0f4e46826bfc3a70ccd2d8e2df85bd16c535e626b88a49ae716fc1ad430f85020c3a6a2c34d1a89359629f85809ac30a044d54d57978228845e58acd179a31445af4d53a88e411a44ecb5525c206dc111889d04113536864900f2e9a426a6a4ccbb014a23fa081d22d2446468c081917884c749dc13189609a8b4b841484d3fa33236fc90e4d1d8aa2383a647cb1d0666323a68dc01b0b62346635a86e0986731346198c111522298c6384925803616c44924d13996e328c1928d05877a3262194c20906522112492c6e10dfe2492663c1c120f13316711802087530cb419586f3075131a6823905b2d7e415259ac2950a7614dc9194b3387da0fcc1fa96f123d12bf60e589510e922a4c25781c72b59297652e8cc52bae331a52ed44d18d1284e58e8b3514ba2ccc509802315f9299653282ea99eb2fe453c802317ed336657f8ea32aa649a429b80808e932544371862b06e63a8cb3b96ac89d72544371862b06e6023c29d827481ab4c24148401f869a006c2d887490dc21bf437f86b30d6a185c27588450ad2007c06a4cd3a5e633364b78290928f07140e389469993321c1924b2ba3fa465c8f88b2b222d32de7eb91ef077a482a654d115288e47ba651cfff1f823f5c7de81031fe13276a4b8c049933467c8ba922b0206487a64ad1a9200648bc8c79243063a0ee45d049b7936e0a42649c3f307ea47a25d3cc01174e2ee2646c5bf273d321e917907907e2494a4c5c29112de1e742dc898b289a0874aeb8bba98ff2e5c53d8bfd1772052c2384c69a73e3452147c3fd051d316600d84bd0656214431847b585461ed25a2c1d726322d12629d5771189311e5c18b8114322d5c621c5bf2e29287651783371439037e05280de80a70a5402948898a8a16944448cec984318e436e863311492f769c5811a962b4f3c485c2890707062c08d410198420e0c3f38777020240248129429204d04061c187e70ec62c540e0810112152c5683f890f21152b7e161846d1582044a4acccfb299a30841c187e70ec6256484290091dea422a541c03520451c1637e87050e122532434c59b10d126de4b79277251526562cd84151505256e88a9083038640724acc1c1038a409a4a4c2d7132924e609a932291bb0a744ad86fd06591b063608ade9183098426b86b9049a0aa4130825f12c6135c00b801911b918ae7f2924724320eec919415d8c5612540ae462b82ba18ac09a815d118218aa427c13511811fd656580a5143d18ae2f8815d051a006c2fb85af0c563f1c14585a30b52171cb0c89b7137e0294ab3462b8bee17c40ae801b0516168c2d485c72c4e31621f5c3eb002e0064315473197622f5c5ee941b159d1c1e6268c5315d6311c4278c088cb701141048387019a00922e3c66927a904ce09988c08b8b1fd413f42e98212185a0aec15d092217dc2d485a318d2057439b801b0516224433482e903e213ea21cc0cf075d0fe633c853303b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc9e1812f25ea05fc24480c5075e022a0c8d22722ae558c7ef4107834a13fa079c067003e2c5400d869708b615fc0798107069a0d8c144836505020bec0c896dd2d621a3c3368ab508fe38145e041918226355caf5956719a20f0c4fb411382820642083c107062e041c00f8351022633943358498822703cc1a88107003e1cec34b857f00ce2c5400d82ed09320594335868f02260a0c0db889d13de53b419782b3053e010c2928a472bd5044e14884990036573c11a825d1c0a044a12ec16506a211f423681310566050ca76865b0cc6095c4e841139292338c52d8cef2c8613349124107962a03cc0338d4505fa007c34b845b020e1bbc672410785fa2302079ccb109fd022e702895e80cf007c58a801b01e6019c1f685b30b4e0ff4ae7808b05060a24215873b02261e2c1a8866913be126412e82b5020e2c3c690425d8932161417689ef05d626cc159846d08fa2bf44af411381161614033842b05120a0c06b80f32b9e0ff41f6801f162a0bb409d82fd09122b7c15a846112be344c0868947116a51345a18b4f169a59b459e410d994212b2045c0f300ce0ff42d385b3003611040868365060e022c31e88a7111a12642308705074e5b12045c10d0b0a03cc183828106c60d34045844100ce0ff42d9801f162a006c24c8113114e22341d38d7f084a07ec4b141138b0a573c1f682ed097a566c22a8113022e0acc4498d1307360974b228ac084bb0feca5d94350296286a086c08b0882019c1fe89b68117110407980672b9e0ff42d385b307da007c58a801b06a20bec334873b0b0a0a444b785d525160b5412c8407110e229c30786190d7a1aec237808b1a26291c7ea8ca11656443c8f99195102e3f3a045c5ab148e32a2033c01f08860a2439d80e901de0a0c06b86970afe10ec0798b1500360bb4ae7825d0f1629841a8849902ca19ac6958ce50d1e27bc2db94ed00ce14c4159804308da2654086847d0116277421285b9117a2bfc4af861112a208f44a2425dab9e1cec22d869700360bb409d82fd091219b456f96dd056a3394b588d87102a24d44fc8a3a81e732c407941a58502311a079c1a50b4e16cc1f6801f162a006c176873b01e6035c141842b01de03a49e182690b0a0c443fc895f06a219a42eb8cdf04ba187420b895106e60f2c37140f3863206941fe80f28c23072c49a828684bb14743fc835109ae09744ea812b008604322ebc5a70036229c2eb81850c2103ce220829112de03cc94541a5803e2c541768697088615fc14480ef01d24f0c18887f904d2257c0d28cb70d6a267a0d2ca4716f22e047cb81a516960f442c58b2f190d262e18b8d450ace18cc1758b5501a9149600d8ce3148e2b2444e95770522262c609879d177216e429249a188c6235c0218c5d05d514969cf8524917b3054a26939f19ed1be652e8c270b7e345235ac9c7134106460c889ce8c97294c54084f327d229b21fdc3fb0e321c8c68b461f8d8a540c2c543d7819a22f2143c68f082e101a00fc01f0922007c352864b05120a0c00f8b1505da125414381b7263626acaf594c314c257b4af8969f05b7575c2df8b5c850f007c00d85a50b62226c24a87290c82121c325828905060a1c2da86c7162a0bb421d80ef01d226ac41d86ff0e061ae435b86b507ae24941d5846d08220b6c58589c9196e187c37c464b803e1a943254889a9de1402325c01f003616942d8889b0e52190424382870c961ad4492843905220c24623443992de10e2325c83b003d0c0e1848290850f16c400f8b1505da22a4243888706060a241438e0513550a1e14185b5087603bc07482868607007c2d888a9090e221c2da8b15088638141818bc917821adc4f584bf178d0c0e39482ed09ae358413083030521187e1598b9485b7006ca61813f113d0a1e00d87290c8216d412692910552346c26b85d10d6e10942c5800f002e265416d825e803f16d42d88b150036007c30f864d0c721b7436f864b28a2124ca2a81ef03e607d418a846102f6308444484b91c0a2d24143464b8c3e1b7c00d864d003e16d43258cf5062a0d446108d059a421262325c01b0b4a187c32586df0dba007c58a89779a8a25dc6c48e0499eb27ac5e48bc1097e13345e388bb1599334692f9229077a3ff2664d11f07ea408a65fd269288e1e3c8f891512b7a3f3a4f5d225288e44ea37cca611839187e00f861f28a2124c39694550dc2346c1188319090a1adc06a82b303fd187e58a801f1a8a187c1448365050232fc17d830702f6006c2d885a509321c142da95cf2c3e230c37c89eb2cba2ad451f8d571976284c90181c72acd32fe30f8cb185020a2462346f98b6a587c68d89eb2d9e0e9c066858b0839199e10e97068c3f13fc656801f162a1be40db931b09fe56fc00d828305fa187c452817b093227bca76866705665ad24f7d29113de580a37cc4ff0df232b618b88c18276122456f46f98b6a169400f84ff2c460a4400d82ed0c3e587c4528259152a2ad465844ff85da335a079c489110d007e00f86390c9a16942da85b1003603cc2498315278633b4446843e81e7007c2d285b50b62006c65686390c9a0c4465f8cec803f16d458a817b003e13fc27c84f70926121437086ff0e061ae435b86b311824f0c21f80f308da0ba427f8b1502f6007c27c84f7090a1b8437f87030d6e1acc2da84931182) (ReplayFast.packedGroup 6 0x354702888719a6392c67040d580ce124c2488b15003e05ec0128485009a017c06795cf086a291c18b801b097a0a7406a832c819f57ac0e5893509ee10d421383ad0aaa0ebc067829083233e5ca8183e8825f2bfc66c8b950f2a1b4442c810307ea233a083c45b090a124434b866d2bd6072c49a84f709f210fc4b2868f050e1044b6e89d9020e118c56f405f803e1a5c033804d2b9e124c2428491162a05ec012805f039604bc15a96dd102a291a097c6e31d4625441b9808f062e0b1c3158b3510c21e3c3d087b3052e04bc14880d7047a13ac4a281c70566467c8d483b7234904be13893150636291a02fc88719a60eb2026c067092612142488b15003e05ec0128315009a06b4734822703ae07542318469033606441b2828128aa04bc1f695a700be1d22097c45b0b162d140978cbd109a10645bc80810da20fd483e412f839623d465b8b33197604ba0afc5730bbe49ec4ba410791ea32dc08381451f9d0136033849309220c542428b15003e05ec012801b03220d8c1b2828103420fb42d985a728aa569c334815f009a017c4a886e30e92546c65e81c7245d017e1a883ad13c6155472583af0a3a017c194404d83964a4402641a18322019c249849127862c540bd8025197a2de4a2a843f0342254483c905908220fbc83341a1958a029450c419180ce1244655404d86a2124c2428491003657ac0e584f707fa109c20b89a1075e259c026846c82eb1ee40eb405396a62c6c2188b3e804b014c033801f004a05d4ae7822724d649c4272945502f105d6012806728aa007c029806713f6193c01281018926124418b808b853a0ea2012c0252b9e2dda012c06700a6007c01282890502022c2a2846908c22b3467d944702020fb4a848afe8117124c242849116ee0bec56f82b3179e2b3419b8ba1065a0cac354818f179a28845e58b5f14e22e345e2871503490096033849300a6007c58a801b05da193c4fd81750322151423482b500860cb41959503102a253c0d080252dba033c1f683fd084e10d44ac808b161906460298067003e27ec32784bd1f2e124c2428491162a006c0ff846305660cb40c8843501ab035445341a5869602e42df821515e106463278815065a27ec25e8f9706360b5c2db861f0a622bfc66c8ea3288e1e5464c8d3f10b20fcc634417f869a0d3c3674175994a339c19c8b24822b1d4443140bd89221612029cce302f6019c029846903ae1514654849309ee124400f815f056a04540ba83ed017a511c36b8acc82eb32eca848c931aa658320afd4810632116c213859e828b00a48a89169232a47a48f680491831014e0338ca909261214248801f05da014cae78c8f179a2f2c5e78bc514e22b3438e814d038613440df8bc102ea109c3be8bc310be5a52029cb1500ce124c248831527860c641638281179a2f2c510805316be1c741268e00825f2cac9044115a22e0436a2391f080a7323c086911721ea443c7d295630e9a014a086cea3166a32fa083c29510de554c9ff8ab681172b8c6c2406780ce041c03386a503562c540458d4500ce007c1768e052bd6043408a8291036e1a7424394c3148e0cac66b82ff05662b7a08ac96f090e1a8c2aa84390759043648b8e048117019c0458107861232c2045c0670d4a2c5400f8067020e022c14180d705da04bc1f683fd08560454324830b05fe573c0868a61090e2b7c523811708c60acc7cb884d0736051445b86f906722b5a0a2c40b289a23dc5da411591fa006c033812f0b66169c44d8107011610ac1fe83ed162a007c141811501d203bc06b8351060a1a7424386a3134211b40828145263249c45324145809a0ebc4a883730dc62cd49ef412f85da007c0838067011613fc185864901de116c17f8113162a035c0978487148e3e5c56f811724ea118c19688150c3e21341c08c7e825f10ec0e588f5021a10446498cb6822b045429f88a8822b4a4406b801b039625441b986e31d46045434b83ed2a8a1d843cb88610d3a18aa08ad29112a20934154826125aa1a2c6fc8305001a006427581ad038205144a2408b8116110a083c06703560a241408f0516be29c45e58c53179103ce948825f2c520174212408b87fa1104148896f122e4a2a033c12f0116161407985a70b660fb4033801f162a006c0bf82b5057218f402188a7022a041c702949524ee546c0af8307292a489c7ef919b21960c9c0398f5682bf18f400d85851c0a58fc15c82b50e760a444bb879d18b210e4362815f08ae5ba208ac289062e08a4230811482ff161458a8067020e525459a808b1d4649a43cb876101e60fb4a8d812f2b0a573c00f8cad060e525475195671fbe5514039864b14f5041e04595cf003e041c1408b5f179627843a78bc8820f041c045412f81e6022c2d385b300ce007c58a801b05f60bf4334873b025e0ad431e88a713163412097c01b01e6169c2d9866901160bf417d95cf0b0a0fb4033801f162a04bc70295eb292a3a8c59a92692a361e3c3db817f05062d549488ce082ff0b1c14881910036580c12b8fa907ba198a097c08b05f6041eae7801f05da257a045c58501e6019c00f8b1501160c54134810729024c4c2448311069a0d8c1b2859f2b360fac7028b76820f03cc2c283ed00ce2c545bb94951d462cd493487970fca0e2465e922681170d44033801f162a006c17681070512)) (q (ReplayFast.packedGroup 6 0x2e045ba925b03fe57523a9c4891f651d46233818c8e93119c11486c508ca59c4249849505120b140318cd68d8b09a436247058a76225a37ccaf9099a31ca377cc4f07a231c2340c9c9161510e621c86810ebd1b1624a849309120bb414682890d891b5e2b98e228d8b0a0c35dc6bb13551af635e944d141d1af65b48bed172e38f45f146bb8d76584ca2682db17751aee5ff8bed17fa19540af46b593462dda354c01b1b3e4c6ca2e86970a5d1a865e18bcb159a274c5e0468b8a861a2a34ec34f148e3b6a336c5ab193a19b447f468b8b02015a340c65b098e31b233fca990cb22aca336c4c9099e2fd227ac71909e919a64c7866d123119964fe8a588ba7136426e84df19f9002e005889b0ba5198e36f86dd0b4a15144c185c70c2635e232dc43915e9192e37a8d968c6f271c31b8adc80bf017c1c08b3116a213145a3417f86a205fc0318ea68c7f132c2688af48c77101c2b488a28c6f1334600462b9136295230fc6390dba1b7c6bc45318f0214c202fc8f100bd019e11f80668c3b17446bf46198bf605ea30ac3fd2de118460168029005e407c811802707451796120863e8baf0c2c4f345b989b6212a2cfc55b2c1d15f6640899c8ac708a443b45318cc218da292c2411239145e33c8be6897b2fe42618bfe896331744d444af929e50f2256c455038e071480542a5854a1ed20d9c08f036511f6019857c88af47aca6691128337066c0ea432f865e31d222ad0a7235e070c81a443b8e5a1b8220fc4171282162a20cc72d26a9105e4348c1b0b15058628e866502c104be6468c09025e3132205c5bf2e450fbe37a8704854744ec92e906d28ce4952130d13f288e48a212bc9c12201065e4a7833082eb25b4913405fab5e095a029c05f02ea017c248805f09260c6400f854704c20ffc200841f08be0e2c5ee858505da24c41618f7b0b6a006c1f7831b097a0a8c4538549032e07fc02986d1249e496483888d923190fbe32784af0cfe2a4c1ee80730ae63fea151c4bd05460faa1eeca49141a290c1998a1484c3017c00f8547257a541c0bd845f0922124c13084f10b6e0c64b008cd3087e0c5c36083dd12610ed67c2804f1fed098602f801f0a8e124c248848502f60e34a8392bd00361cb4370961f0d661ae418c872d001a007c196960104c2334c1d7439b951630bc6228c0d14c63192196c011008226d202fc05f083e075a187c54703ef16d40d0d2bd03ad0346103870d0f3d017e02f841f003e105c17680d109e2117c49886cf14162aec7cb821d0816513427a8c4f03ee4c1419640d1803e117c00f85470b6a0e34008961f0d8e105c20f83c300be0bb466a839b01a21ca424a883b1a36298438186b9183a185c984830e81a30bb40688b8503420ed21cdc3c3240a47fc85e91130a2e14ec08f41a1ac3e1b1c98d934b1f2e07ec350827f034210641cd43b59986295c61f857315c252ac50c405f883e007c20b82ed00be13c41488271065a0cbc1f74197a4b6497492591892276065c92a4235877648e202fc41f0586007c20b85470b6a0e34008817b08be08d402f82ff26ba20ea11ad61f003e151c2da838d001e169416184170f4e0fa404481fb190a0a44972893e80bf0b0c176829104e21084196832f046a0bf49ae84b500be23fc92f918b249a439c1da913c80bf261c02f8b22846b0bb452d88ff046a2b2a04ec19b013910e620c875e8863231c3ec441f88ce007a20cc4bf099a2bca20bc40108850fee6378c4b18622a3c5318c0e87df28cc56b8ad90bba2b2a079d277251603ca026c421252201320cbc537032d0fae1eb888d0f3d0f7632784af152615cc92b90e724b641bc46d924c80a7014c59443c3878600c401b90228787421c019901087531cb468c439ba4ba49547b0913a865f07fc28b432da49644ec8c4925d076a4392193d61f28710c4627b873a860f116c1574295966a0a54892853322450c168f7951b222905de38e817685d741b489d83cb23110b7616e91ea85af444c0e39022857314dc28442b58dbe308203ac02d00e90a5e0018ca71ab9014e0298a14850f11b424288d684c316942d8866919da249212ec7770241095e67c84c71a1d08d65048ad928262b420ffc1c5038e40420dfc6dd0dbe185203cc75300f106ae6038bff099e2b6a0d2c71d0bc106865c28c1115ea31c46318c511471051656d80a5145904be4628c4e820730045df8c07056e2a0206aca4715ae2b742f2890c81a3319451b8c450bba318a067c45b0d2e1514b5894390849019e36e86df0c7635e202fc4bf099a2c82026c41f083a0344aff402583f607cc0e7401f85da2c5400f806702f600942488485009a573c02f834d06c60d9414082fb019e0fb42d394552b4e0ff406a81030c4211a423082b5109a251c56d88ff0d0221e442f81078bbe2b62081cadf08c60acc426810719460f0c081951b2291041e47f81c7193a1b44081951b205503560e588f5196e32844438417075a0ebc2aa8fcf0a3a158c00c804513b20514258845c819f013402f82fb05020d94144834d00ce12142488b15003e05ec012869708b60984336868f2dba16dc08394552b9e124c242849115be118c15980cf2ab206444a8862b078628746a48c94819f21340978cbb1426071c651405f962a007c033817b004a12442428493009a017c06785a70b66573c00d83170cd2) (ReplayFast.packedGroup 6 0x3cac9d388070f7a52645c648b5aa6e1e3c3d9853728321abc8bd914b24ee0b1c16a915f0eba228e3029180903717c46b24781880a10fa09cc615002e1e02042c5372a6e0eec09c4083810601ec0424819a532001457445eb81ce3c021c0c5af003d015eb30805680ff026c03f42e9958a0ce45ba406180c25a8a078d3931031002e005936f0b6a021c207858b050616b4187801f2e2616942d8801b027e075c01e8d2d0962050418983fa801704fc2d685b501e20c3c0fb801f2e2616942d8801b05d21ca463d86dd00160a42174c4432b9e327c1c040f183ae0504111813f0b6a075c2d6830f03ee007cb8985a50b62006c93594c301e249bc23b840505d211a463d42e9993e036465d91e123a6410c8d88fcb22ce18442f58ef483ef075cae7826903ee04fc45187290c8220ecb0f87030d72206c3af82e92e26042c66b48a38b5a16120fbc54303ed2276043815c8f3b060c9c4472b80e6288a387c27f251511c62a188a8827f04fc0eb419b85923a6209fc13f08c6246c9e584f903aa0ff4434413f84d204fc2da93cb08ce16b427c81d503fa49ac938814109221cacb8981170e5a1214234843b016e346c35983290e1e066c6228a8b18ca1e7464184708e57119c3af419b833603644c28a848bcf00cca8b824a827b1bec38186e0823f04f40214039807214e408f45a18e56150436e85a10bce23244d8489383b252dca3c488f892e110a43cc6d7103121de36895dc90df210c0f293a490ab0534a3e484d842e195417a8f64902f02e42df88ac8ecb0bd466244fb842a01cc39082f52d3652c2206c0bb259a10343b244e3842a01cc9c843e787ce1c8caba43e797fa1c745ff439b91de007a073c28d01ce5b4c24385848533565c17286130a5d06061a68990820b0d341a8889081cf0a342898105094e0a342c2869902f6081403d9633020a039c076853f05122d240c0835126c621520c0c28d0a2601ec9b783e701da0a0c29f88a92bea0a242c2868d0d3205ec65786870d722ad40c0803d24f226341cd418183ae0b141978aee820b16d414685850d3e1a3434c817b00f64dbc0828817195e03ac07695f503ae0a2414182c5080613ec16783c9257e1c1c36795d51701042e5558c9e820b205c08281fd0e0601ec65780ed26de118c36d4105851203ac0738105030200f440b807b051a046c14182992c6616149b7810b0d321a3434384e324f2276415e4181902e01ec65780eb01ce03b400d884d03020d341a8947510ab0c4c75b4181820a0602426c07b26dd212e60f89c2902f03b407395f508451f2e64d85e28f7314ec29e91c08f6b364c1fa8eba8f3b0bbc617474b806657a405345ed943229a45ab8b8117062ddc03985ec893f021c5c08a19043a2dc4034874b16ae02e4071849f0ed22df44219501091e2e123a5c0870502335c24a806289eb0a145ab449f82aa13641a4821d01c61d9c3b28769103e1d2c4218659031e13bc27a8445093e2e1c0448b7e8f1714fc468857e8f03156ca2b43278bee1aec193834d08ca014a3bec19708851dde008801901051d7e2d6801e833f067c16147518bee110a193c32708ca1aea03cc02b00f11c2ea8d8fe08df3124424983168ddf2c945088b1f0f362c3235fc61d11450c9e35f85f7064d19a67ff804f1f110c9e0cb801b00a6007c31f844305f60c2439c83a3064e0b0c008848511be1a5c33446d9979229c45e689f317191b1602083a28d7f119c35dc5f7003d072610780a50391065e2d781968d532eec1e88bfc89d73eac5f743fb80f60a34275839b186612fc1fd457b80f60a34097857b1522085c626469d886a1f2a331c543071918fe2a3801e8abf157c96b44eb851a13ac377457b8432087c5434563890a2662275c07b051a30cc1e88a8718120864b9444e190aa15ea25ec633076512ce25e8ada845308a45e04081990e570c04044838826030e04d80c30db108a65ed8bd917a659b45e84197803e169c2da965082af23fc566412b8dba1b7c46a411daabe4a6a087c01b032d042e6459334818b1a642c240c389660fa205fc3ef090501ee134807a80fb01f431f86f880fb319c4a58c6280f71b1400d807b0402030c062812b01ce4d3203dc6c5017e0a24146849502ae01f400d807b0d7e060c249811d045203b447982c505761184326810b0ac62ad42018ba282171cec2c2870b0562042c087870300061a7427084b90cda2c7205fc157003605f40c184950d8a047414680ed05060a2427586a90a8a198c2a680be8d530a342c280d7052a2e1465e8381227a462cab5920321ce023c11e44eb80c60e062c28cbd23b1055e00d86c5023a08a414680f1070204ec944934d2662055c47982c50576010c2a282b1111e0ff43544381845203c424a849309121b1408e828305121aecb38846908c61d441c08b77051a161406b8951197a13ac0e395aa87030a342c289a7110e456420893d50dfa02dc5c084b516f20e0465e8c868d770a3424a84930912018c35d4751851a16144d781cb196e23d44d38411192645645bc46bdaa3644f213fc88704fe25bcad842e38d7a26aa08ec2e3026a1b14114874900f601f408e4749826a390c3a842e38d8a119423382c505c5158e14f856285c71d24249849508ce03b4171468ba3c242cc0e1904285c70a24146868b051a1d7a05fd345017e0b8a3afccbd158a))) (q (q (ReplayFast.packedGroup 6 0xe3400783c121d2110c23b84090a36155c2ad975d07d216142ab83c11c0e1a1c35b869688130da41e7854321d20f046aa8442879f0da41e080bc878f50c422143c58926110a1b4d0e906d223bc7cf4369a1e2423ca9b87970ec24064014836921d10f062fb90e8877f0a2c1c1439587ea43ba1c9c39321d1015e0738056872717ec2c2837f81ce23aa1b4d0ef0746003c2a384010bee4284862808f1dea071c87080a72a12162c06b841908850d0e3349261077648fa191c6bf12990c065288a05148a3eac52642f7aa8e451216ad2a70a4a5042168c54500ca159c1d9847f0762399411f86950d1e14bc3078e950baa4a4213fc88712de5a0413f42a18b56054205fc785017d0956204964684074c1c22141ed955e2b6a0f3c2a9049a0d441a685eb08ce241c0ae41e1948e352a0eec0350b1d06fe2a285a1037d06c60d88c01098a2f5a0d8c4bf11f106560ca8fa3221a440c6a790f2832b0b2ca238fc30d5e45320a9c2a91c2e351c61d86ae82a3496c7fc913b07424892050c07b051a0284537414ba35a480c33c920481bb00ccaa240b1857611ac15e40a197762ee45d982192e0d01861508160807300e42498b80807300e40d6816900c204843b9879516f20774058845f08ca45044389262807300e424a8b84807301840a580fb035a05a4090876f101e00e4168844e80732de403d8a1903ba01840a58927124606540a981e103ca1c7c07d81ad02d204843ba886d0ede087427788430ed220f4413884110ea05441bf873d01420f3c06e93bf077a00e4a62415188e6051c32a871f09de210443a87f1077e0f042b8806902a257dc1a18938832b195438f806101f611140d6816902421dcc3f187710f861dbc5bc807b143208740ee84ef108221d440f8849026a1364493892308f60e540d8891b16fe0654191830f08d906c60d6816900c204843b7880f03624a6c0f641b1970e2de403d8a19043a07742778841103e195423d8393072a1c7c03080fb035a05a409087730fc61dc43e1876f107e200443a884909b2249c4918447032a07b431282d4832b0dfc364873d0d0602d40ca82f70f1105462778841103e20f441381b1088e1aac3f881e103ce11cc25585b9077e0f342a5850e816306b40b4806102421dcc3ca876f16f2124c5c081dd026a0884058815108c20c8c9154151835a05a409087730f2a48c44389120816312245be8495170a195403d8a19043a13bc4208875103e249c491837f2aa602c40a8846c81631c7c5be8621298a2d041db82ed27da2dc4b38852d225501865bc807b1432124c5c0821d03ba13bc4208875103e04d424a848900c22e145be862108ca1c7ca628b41219a0edc1de82ed21ae4fb47cd852d16e1018609a807b1432124c24a848917022e145be871f2a021954420881f10ea095403082ed03161a0c2b58945071e4fb45b8830119ad018612a807b1432124c5c08495170a5404420881f09122df432a813500c201a40588203071e14b49f68b7084072e0450c964f08860a2c5ba836909e902c603d8a19170a01a4a8088410fe208745be82210ad61614b5296d301620f141458b7b16ea018c1b48b5701a64a2c93787f880c304d411089392ce2080c998814708f60e3c4a2858500c2057212acb7900f628642498b81092a2e14a80884110ea207c3f8871f03ba12245be813504420dec84590ef04aa42c433c83c700d21d2212ac65505da062c3418f9b0ada0eeca9b806d27da435c3c788870f6e09548494323826a2de40ee832308ca4332191c621088a2de403d8a19043a0774277883f1002210443a8169035a249c491812101f61dbc40781ed0c82246c5c28b7f0e3e0b4422794c50ada15c416ac50f079a0fda0f6c1ad02d204843b780fb16f201ec50c81dd043a2e1c0f688bb16fe0b46223848916f907b640784510d5625aa0a8c44508f211d40f2815102a60ee49d593f883bb12fc0a5c8bb16fd01de03b90fa81ff0a340bd407781fe01dc7dc40ff921603fa03bc0772296052cb5b917a829703fc03b914b01ae50640a540ff83ba461403b914b01fe45bc146847083bb458c0f6909d01fe45bc03b914b01ae0b447dc81dd08ca461a168c059007e020a0eec6790a6e50640ee88a322f507b607f81ec82970b548c240ffa062546c1fa918280ef18141268fb9005a03fc168918708ca45bc03b87590fce40c4072918280ef012414680d700ee0ee41de917b230a156c2a0953a81ff03fc146814b02f646120a5cfb902960ef48b78467213a40c4a9b87970eea0c8a0a5d1870a763ee406b86ae81ff3ee4304918501fe0ef40a54609851a1a6c2c2460581da45fa191d18308be1e1c8c042d5851a1574968918701ce3ee4141931d058e0b548af90fb05361e3c3d98f770eba4274231918085a3458c06b829b0f2e1d5c8a58ee7213a1f94233916f20625af48c1429b8a7600b493441ed88ce45ba0a5c46522dd03fea9b87910e821e3c3d987b7005a14dc1768e7f1cfa22d4302914b0aa201bca3f95fd0a1a15e40a582150cae1c742df80b926061eb43d887af0f7a07b437882d101fe1824191829a8c0b22d4a9b87910e821e5c3ab878f0f661cfc0168537100e0b1c16a915f0eba4604404860522f52026ab094c12aca53f44048f2a900f093445a95370f221d043cb87570f1e1cfc016853724ee45ecab094c12aca) (ReplayFast.packedGroup 6 0x79c1d8804903363cfc0428f1283372b9407d8f46820b04141a8834d0df104160e882bf03360cb40828442857f0afc35f8608812f164c04b41cf8006010401f802703020aa411c8d2f1b9637146bd8dab1b1636dc29981cf0b26180404b432d80060104a968db0857f066c0018703069e0d4463b845b06590746176800300820d3c0fa81fd069a0afc2da81d1148e181215fc003008207d40fe834d2a3a0744340962a83370e2c001418183020a340bd819b04931194001419b8302066c970824909225212124c1810006150c6aa851d03c20d3c1a88249058a0aaa124c1e103fa0d340c0807b0e06092425c819b25c2000c1a88353057e0c4c20083fa8493117c00141e78006013c6b141e188ce000a0e7c0f901f6363ca858db6830317c4aa1415382e255ea082c07b28e901be22a95cb0cc9000e037810500d2060427080d700f6073c03482a900060d441a683bd005e4cfc0a941cf80f60d441a68ec103ce30b4189418180de060435d8f528303041400183a10d7638ca082c06f000604140c0801f0bee3574001806f020a06041df801e8303385c7608d93007609243cb87e501ca3aea082c2ed0302035c2708105039e060c1768351069a078414bc2bb00c507861768351069a018c1a78351058a184c3bb82b0839f060424a810585da035c03782a9049a0d340e7810503c20aec08541e188d232020e7c2ed09c201bc082834f06a232043098b110561060603782ed069e1c3437d81f506a21c241a68181039e0a5c64094ff0c26190c1588011003249cc4b481e107ba544c76843dd869e0d34523429786a20d340f38a00839f01bc176800303ea07f41a8834d02d201ec2708183039e26fca85834f06a20d3464094ff0c860f7470e8ddf2caa3b5a0c0c06f05da0d441a68181052e13840c182bb092a28c2270c2a9049a0d4c1a68524852f0d441a6816283030bb40f38c8100f60d440c041e780f60412017c049005e14d42a883bd09c101be03786f11c2e0d441a9834d03ce0c4c03d82910bf638ca0f3c2970de20aa412681e70bae081434c93628baf0a3444e41e7852e0d4c1a6807b0bae079c148429780de1bc470b8353069a0a5c08246f186a20d4c1a686a50de101be154834f06a20d3403789d71b321ff46c7870f1b260af41648ae7185630a419a81f718711c3e0378d8106a20d3448346f1862e0a5e03d85f1052101be03780030336554c3cb87e50a7a2adc6b4419b8be21bc2037c06900de0d3c0fa81fd06a20d3430c89071a8a3b440e7813d8b5a291a037c13d05520934034815d00061a640cd857f0ab60a5c037419b8d3214f401d92690f1e1edc78b948b0ab601bc1dc8eb10336542c7228f1d12e237a2037c2a90a7a0d441a694cd00de26243da413d80060aa4aa987970fca0934034815d0a7a07d40fe951b156e0754387834f069a04f43678eda8e1f0fb49b1813d08b5066e15485490ab6066ca3f46f186a60d3407382908d7f01ecaa1469b8e4a27b2341c6792ac119ee22195ea8c7f1b4457c462586e203ec776461f811e077230dc28d00f629f204bc36f012e518a304c34d06a20c5a302cad725fa2b2a2f6cc9d179d17ae2f581c5038641322f5ccc7241516e624482e2823b03ec08e45a1a89a0d022c7d053038247aa2b8c1c5038241ea2b6c1d707330cbc567402b8732421c0158fac8a972d8caeb4521ac6a267a21cc5850b6a16942a5853f257a05ecb20813d0cc6004400788a903ee1ca424a84912c3e1b8435c86b70c2e162c21c856d0216478c85891af22ca464c29091d08adb0a2414085ec8a9732e42c2452da57a0b12293c51d10e60992292c15d0521148607c86030f49143e069870e89eb08fc30f44598a3a1162194c703065112b62da8bc089570dec425447f81ce021a1b0c5a90c7d0b6616c8b04854b4b0c1b0424184820a92131c23f04c5033e13580ce88b3145422c4191902a0642194c61b065111d62a28cec88e70d2438a86570de111ae38e871719d11156106820f0422280a223d13d0fde449a056c0ad2a4d10765ab8ac514d22e0c5c085bf041a575a174c2e9170d0fbe25684552082070485843c187de226c24c4399805a00dc7cc412b825644f429a911e825714dc29e922681a303442e880c911d503461e085d10f3e08040f981fb083a0e9c2ad85670192034421085210a3a146c28883991352149c0439661007a111c145965702561a5c16283ed197a2e1489e951b02e9111e14885ad0b5e111c19e81d71371111e55a9618825704ac20196dc87330f042e8841d074e0e62095cced025510261628129266d0f062e880c928610e561dc8d390e9a220a1c9c3bd0a6a20621b4c36921a2423c1c980d7203242841ca83ca872740641c98f9f211e1024874836921a214f401d846b0a7e4284934878f0e7e1fa41b490d1078210fc4548405088e425486d83b9105d11ae1c98f9f211e0da486883a121e11026874901907fa438404890ef07da423c862839b838e11f21c9c39321e243a41b490d1211e14f41e0839b216a406485082c504961e3c3c8873f0fd21d04204909508d6436c1db8f512b8e20bca668a350cf64f1a235c3c1088e3ecc2428440888f0da48688405082243841f8953088130e4c878836921a20f040438b77197a0edc86d848f110d0da61b4840121d10f3ea98929501b90da61e783690a86)) (q (ReplayFast.packedGroup 6 0xe8400e8e4102fe3c221d0c2950136137c1df8245005e1e5c1d087e51e42369cb5e8ee8877f137c71a8e2b074310444d38c16805f026c29d8db31d063b4c77b8eb91eaa023c11e86791bea3d4478c92911cba00bca2f8d5e86db0fd4073c1c703b9026e6e68e471d1a023c11b80e71e86026c6bb836d1e1e0e84796839f048f1fb43cc82468743026c6bb8f5b0c2a104400b957107423dd21b6c0e71e86026c6bb80291eb61b14a3983691e5a0db4025851f089a03ec3a140e781ce0fcc7b740e781ce3c3c7ad86c506d2026c6bb802927e21ffc3b18e8d0f26070c7b740e7813635dc7ad83f127e21fdc3f485f70fd61f7c1cf85751e5a35947ba409b9eb623bc7878e4701363d0c07383ed1b9a4fc43f4974281cf3d6c04d8f4311de3c3c26e84d91b9a0fc4076808717a612345eb409b81ce3d6c04cc3fd0c2a104404c809b077e11da073ce471e5a3d6c4778f0f09be137407383ed07fa37347a193f10a4a1fdc1db87eb1eea14fc2f788a9140e39b2073cf5b0b023dd407385ef0a3116067968f5b11de3c3c1db839d0e7e1f7ca514555a54a5aaa292c53d0c450e7e26f84dd00960ee41cf451f88be3d9a28cc47f111e5212286cc7900ff026403f43298dfa0ca417344ff80e607f4a01817280ef023c04880768903190c05b8436882b17bc073853f07fa166ca84843f08861054209872d00fe12042c586b70659139e20b8ab489c3086cb394045808a0eba260c5bd27b90f7615486b707b906fe00d81be877f13e41df44bda056070c8a344ab8c5e14cc29d9145205242343c39142894345040e19088864754dc0168e8881a3034473596f8840717dc21f8ccd0516080a001c003064506fe00181be80ff000c03f448180061e2a22ac0030979107e001863a882f000c20b441b8006107a15ac0030569101e0018d3c87f7000c42243e5800616721eec00307c90b6600182d8877f000c24043958006258a1c3c003070d011600180448707000c319437d80061a3a1b7c0030d0d0d4e001865086a3000c30b434f800618321a6c0030aa90cb6001851e8593000c27342bf80061282154c003080d0826001820884c700f469642219a4a098a09acbc9179e2f2c09a82211442087415f82c905524bfa164c4c10f762f1a15fc13517962f3c5e4815725760aa6140930516bd0886144813597922ebc09a807b2c4a513209acbaf179a2f3c5e48a2128360adc0ab8a7104422e8419a8ebf026a1304ac88bc684432ebc5e682b714e2088498c4207aa3642a20fec215281906862fb941703ae07f40d0828b0bee0a142f88141051a021c1038b768493586c5e78bc109962f22103ce05252213fc0ae41fd8442075c0fe81d4834316a42d781a083fb16a42d792bd0b4649bc2fb8ab5282e04d42d781fb0b4649bc2fb828d0bd217c42d492bd010e07f40ae892b178107f614680870b5e17dc2f885a9257a0a2c0d682ed130e5614a4a9567011e11f20facb2f175d079e10694e283c30d842db41d98a6e34720e9c2f51911073e208837c834b124c220417f877256e206ec5430b0102160bf90c32106073c7c895370f2e1f940e9817f2186420c0e78f912a6e1e5c3b0878f0fd2403484c90bd0bee1004860808507e60374a9880d70f010216a9b87910e821e3c39f8537217651cc85c95652ac20214a0c85bd274e4b640d241d3912a42da0e7d0bd11de420c806803302fe430c29b92690f2e1f9485b8ab7218105fe0bf90b7210614f425585f124d21e5c3f2900d216e161434c83692d7a43020cdc5390729060600185f1080210e428c417f80ae17c42a3846511524034848817b218205fc1f990bb087213c20bfd0a71f22420c1b482c505361e3c3db87e902fe43040eb90b92ba20b1c16490bd214610040ec889315de42fc63084c9089505fe00185f10ab615fc00d841b2176167c2029531213103e632495d881eb000c00d895d0d6e222c34340db86aa0ba204bc215273251f2020cd332401000e020800308ca119c16280970006119c23280410e061bec0fa81fd069a074c370817e812f01040c094f9000501061248041012e000c1d18f58812f010404b818100060e8c7a94097869a0e0c04b804101b634bc0f08d3510e21e5c3b080330006151c1c68d4107da1e4c0e18d6881b7025c02080db055215440e780032a6e1e443a0857701ea0e8c97040f58bb2550a06dc0f9012e0aa42b986750336079ca9b878f0f6e558c28682ed012e0aa402481cf1ab602e410385f71a5236c406d80f50e01081e17688850d7e0d441a68aa728561b5455e87d5103e121433f41e7833619d407c85730776025c1548049039e0bb41a881e7057e50ac1038a99157a356c36a87d5103e4fb42428ab2840f0d3410342bf8ae60d34553820780f6014a0f3c00308ce17dc6f9419b8cde0d441a6950c820b2dcc69340f9812e00b41548049039e0d4c1a69269112e1e4406b874128923cf204bc04100060e8c7194041820a01042fb8e3280830414001800f0bee01041ff951d0b15010600180410bb237cc10396c1039e000c01f8027055208e40cd8e9d01f249a43cc81e70aa2025c6ba8d591a82180c1b785930f19025e15482391eb23a047988603012d079e001803f03020aa46e28d6f1e7e07460248ae4839f060429b95228337000c01f8011001a0604154834f06a2542c15881cf0a3a) (q (ReplayFast.packedGroup 6 0x7aa134cb8303d71d3c5ab401985c21594132801906a507a6134800a818f09c406388508007000c23941df80064be20dfc0030b0d060600192868273000c6f1412780061e2207ac00310ad039e394864305fe067a05bc91518ed026e1c6815c806b05e4ba289fa805f05c4093401d803a00bc00d888a803b09ac34b801c805f06fc36e82be803b222c2a0857f073a14ba002c2ef0851000e05b809b07720f4c00e84db09b2000c1fa8005005e070c26988350fc623ec1fe80991e4e1a641df402f813602dc1e780991bd500161dc83d307ea02dc1e7809b003a00bc0028e030d320ff41df400587720f4c1fa84df09b6137426c81c309a620c441c88350e7e1d8c3f18ab709fa0e940029426800702dc1e7809b07a637f401a80031e420e847b5801b0829000e04d8003016e10442428fb2806b0f3c6fe80b701360f4c00e8d6b08c23d7c22688110e8a1fac3f1839f112a3c8409c8f6a805f0f4c29a83b9006a0edc0178384816f0fc41e783b9003a02dc23083dc816f0fc404d83b9003a4fc43fd8835016e1a64a4240b787a60ee40738535079e3dac07a8e028007136c26c8bf50a1a026c1e983b909b2000c146818103d2077c59880b7164507a604d83b9051a0f4c26c8a4f149602de1fa83f1016e17bc7b541df8772060426c80a5199e137426c83b9014a33c40ef81e903d61224556851f038613fa0c0c5af0007143404d801d09ba13640c082950a2e2cc45a1891307e20f84209843d0a8a1414b6e84f50005145e0c084d90a2e14645eb451f8a2e3b7228cc3d307720fd476e429588ee026a0c0c295013610ac1f680d7079e0ee41e9803507fa01dc055875b03021fa49f883dc852b146404d844107b6143426c82950a2e2b5a14ac3cf07723b3c04282951db91466221809a8a2f0f3c1dc81c1038e37f2286c3cf03ad0fc61e983b907e20fd479d45058a8a1b7c2f985b68137026c1e78df48137007404d84611e91026e1e9844d102620cc1bd83b909b6136404d93b71e9d0f7626d84d91e7637bc68f8f3487a7007423283b91e060f7478485051dde0fcc1e987ff0ec638940198e77121e3b1a282cef70bf6007400d843d8a820ff42cd83bf2a121a4c3e886dd06590f761dc83dd0f2a2cb471243dd8e8a007423484611dfa37921e9c3f327e10f3e234801c877300741dc84691af90ee600e83b90e8a11342308db887730ee46d087951b0614f479143bf8b3606fc75543b988ca00721d0c3b7005e1b221cec599057d0a5604884df09b60fcc8bb80f48303114c2e940f589b613641f993b681cf0fc4ba393f0817f14e421e92e70fc2141442940b7876e0ef4790850d1ad5026e6d98f4f07ea3bda030c3e3017d00be954839c803b007404d802f0136060405b8547071a4af401380e71b1a360c0308dac81cf039c7088e1f1c7638bcb5592951de9039e04d80e70136136c26c80f507e63b3c43086d1038e1e5c41b84d481eb026c07a8ecf1bde21840e385f881eb137c26d809107a61ffc3b187991dea21c404240b781ea38946d08033016d03d607a83a1077e071c6c196a71b5903d66e08e3b1e760fc407a41818036026c0c082950bee10fc20883b91b8238ec7818f212d5a1e3c39f839f1ad6511c1db84151ed50ee600d83a1077e071c6d08d831b4e511c1db83b91b8e105469843bf9d8e366c70f83f52a350e861d08ec71b3639cc29c83f50c3d0e8626d84d90da2135441c88350f321f8c1d08d832d7a38921d0d6ad2aa6368214acdb31d0638d47698f4f1dee023c29d836c8303026c26d84d90a8e0e3495e802703023b4c1978f4f0da2135471a88610f3220e20c0c547071a003c2c585f708861064278402f87da00bc6d98e831c6a3b4c01996ad0f2e1d844878f4e805f0fb41fe8401005e03d4a8d8da081eb00cca8d80b681cf3cec0308e86816f39dc77780618aaa2182017cd831c4a384470f8e3b0a72023c073401d803a026c0178401052900be146801f013600741f680d705120a0c0308db31c6a14ec017406181ae026c4108061016d00be9ef8e82803b007404d828305120a3406b8181003e00bc1d083bf00c3136403d8b81153e0a3437684db03be272c5fe8bf517720184b81961701ea2e9a1dfc4df09ba4bcc1df848b17bd0efe03d828d0b0a581428b80808743137c7568eb51ce238646ca83f1079d060604d8547257a0074141828900f6035c26c81d703020b1405b8b810922327a0c0c09b052a0a3437684df09ba0bb40c0842f090a2ce467f94db196506061768547071a003495e809b052a006c14684770302146c2cb975d07660e84229862687431bb426d84d91a1a2d1ca6d8cc08303026c14a81810a8e0a3426d84dd09b25944b0f975d25220e8463b84870d6e340a1d0c2ed003601ec14686eb09ba136418c831719e614bc30e8d0719b6057c684401d8136006c144807b051a035c26c859b003a151c278829528e60e3495e8439001e162c20c86b718ee1b8454f80b70632244418b864b19e614ba14ac0d71b663a0c71a8ed3011e14ec13a81c71e9d00761418289051a007c04d80d7016e00bc00e40b79ce238646ca8ea91d7a023c29d8d36805f01ec06b847f01da00bc71a401d80f6035c04d80b7074200746a88d712bf234ea05bc59b051a136c26c84a70b0a57d405b872918ee0f7435b92f317e9007604d84dd052a) (ReplayFast.packedGroup 6 0x43c34b85b709e216641878291084200941328a2317b22ec45e8879b18821b045bc40258b9e07ec0128a2317b22ec45e883312c6a1e6a187c0c9050251545118bd916c2310c5eb410f8a8e4af418783988193006c2a382892a0e4af40db923d01924c6c21c84ad2c6a001c49740c98a8e0e34006950718fa50e434b84f10192043c25d83b12c6a24bc35043bf858a3c145c243b9a2ae574490943a9aa122ad21d3c733123d0e9664b88a48743561c4e24391934e221c1d382d486cf0d9c01d803320a50d9e541911e852b0a349bc835126ae305c1469379112210d44e58a6129d620f44028b8f0722121c14a836717250d469ab8b63182e0c4c44882ed08ee122c399835112ae1c5c2f08863101631245c7436785de2ed21a8c64d122a1b8219dc63106610cde3308898862b299c9fa8a74860f0df40f042e1a52258a421142d39452568c51742b9a092444c90195e122d50ab661a889084eb0a4411593cf25a509ce4dd83ed166e23bc233845f01570214900904923f20cbc8ff8031015503162f880c484df19e42a740bf8cf202fa135c28f084508e6983853f11520d9c0f885592cae5c4c39795f30b0a0cb434c86b90502263420e4235862a0c5c144832683bf075c99c8ace83a30d1c18940b78c8202da0dec573240506e620081248363046c1f7416b97821cac53941678e4e3d8a092c5fb0b0a12442a186190b0a0374454838d0026144c44d800f08ee110c171975d07d201ec008800d0d32117c34f8487296e04940b397490a5a0d42092c0ef01d21244104847709065d7a091d041207e411401b901a81fb3fe411a925a81eb06c45ea82e117f5025687291d724aa3fe492d83f924b900261dd90e6800f001c23389bb1ef60e8422f84650012025407a80fd0da23d8207ec3690ae203ec2ca812481eb119423383a11376001c22f8009012a021407d8037209e483c0e185370a0d02560eb80f5012a40744ad8acf07e6444ca39911081eb0da425e902b159e0fcc89f9473226d02567bd8095211a402429981c7159e0fcc1dc94732109025615681c50a662b3c81483f3227a51cc89a400983ae0dc42a3838d0022003c7bd86690012409c88a908b228e451478d81c101f61804299876f159e203c94d844f093611bc2c58887226643e404883cd047100267bd838f00120214906920b01f621c47b086010a761e3c3ca94fb101e216494d844f0d9a1aaca888675263e2072004c00906d2499483d80fb057100267bd838f0a76002407d80950a121dcc83c87952a6d002629d86011ef640548768dfb2d5a242445c878f0f2a3d8433a8671003a1e843e686c70d96002407e8335213e023c13782750b1a03d436a40fd86760c6c80a909f011e0c7413a90a501ae439419385f7060d00267b086cb202a5ab43c7880f0f4237ec29d81bd036a0cdc6df90a50246002407e909f04de4c542c6827103be1f3c139902e8247405429d860108a2113c24d846f0b16221c86f81d1205d0256300837101f64a8478d954d024617ac0dc8dbd02d654dc3c7880f29ce4a6c227849b2a22162c4129065012a049a003c547071a26ec1d0846708be119400392632282498433490eb0a6654dc3cb877503ae481c83981c10a1204840048171047a477406b807305a64952003c45f04d641ac23381d7074a1014135845f28e6418c23289bb0742119c2a3838d0026004483b90251f0e41d480995370f2a21643cb87750f1e1fa4299904b0da2071425588e90a02141c28585fd206619bc33c8009000e0f6481f849b07520c9c06b828d11fe225a1d4c1c50cb618fc15788e3075109ae2a3838d001e119c4dd83a108be11941e783f307a60efc13594731fde44c486e8537038654dc2838797001247ec3ba823d02a6048406b8073239e0b4e1938aec84d744e492c8ff721c649240e195370b360fa43cb879509361dd441b87cd02a609ac36882d287a7495ca399250879f119c1df8acf0386071c04243bf88ce075a1dcc02b210e0ab48894095808e025445742398472518a1d2c56308ed0e862a1855b0cc6160c006848729e90dae24985b8852b29d45388a6714ee38f453540ab81f60a5202bc05711de3f3202bc01d23c60b148d981c5080202ac8ea94732396075c57683bb00ae4792055d1e3003a46cc0e2904503ae0fcc56740578bde0e8200ed0b12016007485483f52a36420200ed00b06d6420485890af0bee100484b805721660e8485680ab049614ec1b4801d0c72116a1d0c54708725422055c7970ec21e3c3f483c90155015e85783a3001e425c02b8f8f0802402c1b59081216254dc3c787970e7e1fa43b083a1215a02ae1f9953101561e021d0c0571f1e42bc200947303124e8c855420784fa58ba02bc20700ae42a2103c37b040e0ee403d83a509260e821dcd389215d0e962fb90ae840f0fb4103908080af26ec1f6908100ae42cc29b900b166e42b41f785e68743110c857439f95020bd45df439d829a0854039840c87130c9c18c438595b22b44504866715ad02ae06b807701550b8e2ab828d2be5005e00b8a9c85c3132c5fa40f58fb603d2169c5a109a90afe24382e284d7480490291ff222600de01b826a852b0b4c3ad8e5284d721c43cb87750f1e203c7b0929b09924a82134c539071107ae5c081eb16fe09ac5c384cb04d109ae394864126a907ae5c08b83097e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae0b585f7034b03b41e3416b82d617dc1fe9389031603b4059854500364a142d385c7136d05ae2fb80ed034a4e22059c20f092a01642a2820f031607240b5818703063a14232862109ea11842498489110e078c1f685af2902573c0598135865e055c35e9226816716bc1f6807b049a110414783fd016607ec13d80f3096e0a4446e92d30e26084c2d581350649084e03d809716322e7c2b9949d2cea2da20e4c23f0a3a072413241e3841e13d4249846102fa061c0c1818b08ca01ec02c8751047e078c142828b04be15140e4948111ba075c1978acf148e2c220f1c1d72dba5acc0f1420f80b2020c007820704c64e24742823f08ca075c0438bdd051a0a24b5b82832d764f4c12f851b08ea1a5c20182cf07923e5c10781af065e19243838af50d9e5752107c51b08ea1a5c1f681d7041e084c8e189bc84272a84b12420f83ae055c52383ef126658920e4c5230c26260a01dd2252276496c91c803b076e54a20d1c545034611a44dd86410c9a07a40e48087030e05f43a881e3865e139c56741c980f603b4b04899b19ba1f1c58541a3937603d40d1828d01da542451f41a381ea11a423089bb010e05a43a881a2835b0a34043818302d226ec2d680f508c217dc0d1d22522764954b2a90e481370a34a4f85ad031216a42cd801b01360fa40d1815d08be4af4232800709da17c431581ad26624b2458184b8835b172400d83c10932107c2f996de83470a3404385f7092a172404d859b07d20a3400d85c703061ddc14585f503423e5c5238353052e46b204dc28d001e01fc04d417387b6068cacd83eb0716100a0b3c9ff014a294a0a2cbcb14422b345e0846b251e2d7a04bc09702ce2db40a281c882cf0a0404b4145812e0a945e680b902ce29fc0a28c07012e06ac5ff85d90e2e0f7427141678356124c5ff414583562ffc04b813f0b6a0a2456d8bdb260e28b40a2828105da083c5b680b901c21d9c3bd81ab17fe12142498bcd17e2215453f4097812e059c0b981e317b505ce2da809682cf06ac5ff8097027e2b6c3968bbd06662e145d586b92ad9025e0b98167012e2c5c0d5948717fd025e5de81ab17fe05cc0b3849314fe085c601872506be1f4c4358c07012e2f6c4598e6917f1025e5de81ab17fe124c53f821702e6300c392835f0b0a2f340d69203012e28b44f481d704e6517c49941e3977a05cc60181ab17fe04fc56d93af0fb21dac2498a7f0426078ca294213945a25f406f41e3977a05cc60181ab17fe04fc56d842f09822f9a0d6cbbd02e6300c39281ab17fe10d42138a2d1a022f9a0b9c17315b606ac5ff9417177a06ac5ff817315b604fc603828516da0a3451681ad170a2c5c05c849314fe10b44be8be72eb6170c176889104a20dda0d6c28d145a02e40d58bff027e301c38d849314fe086c1af87d90ed607f45e64173850a16b4603817317b60a340d68145177a0ce438d8a2d1e4a2db20b9cbbd035605ca0e4c289145906ae0f184e9039206ac6038adb04260d145de421384262db40f184e9039206ac1448a2d08160a961458c02842707240f18281050a059a0e4c1e315b613a42d683e7079e084c51682a5177a4c6c7cb818f03de07e45fc84b311ce0f4441f884305da4b6c3b48b852c4622442da8bdb01be07240349300854b084c51685ad1806078c56d828116da232c1e9421385122ef42d681e315b6084c27483cf07b20a943ec92c50b950f66144807b193e588c44843cf97560f3c1e9c5b517b50f3e2d68c03079e2ef41448a2d03c62b6c46583d2879f078c56d83332ba90e760c992dc84231adc46141e3ab9e2e120b9cbff0926121453f8bf1051a2f346b38adb145a0e745f38ceb17f20f642da8c0682cf301c5de8adb180605cc5e681e300f629fc0b3833904221f2c1e743d9867208442648f8c83c7300c5de8339145a3a2c3d581e30fb22f9c5ed87f319d6109c5fc93c1288a0a420b9cadb177a301c5ff81ab0689059e56d8bbd180e059c5168c0302e60f3e1418b6c82e70ce4794416798062f3419c816900e6059c74587ab03c61f645f38cbb0ed61fcc675882d17f22db49e083c92cdd025e2b9816707ba2cbc1e7813f0bda04fc39280731e822e6c04b82ed19220f64187821517561b4c3ea877b1bba05ca1ecc21503ca05340fe8bf10ed2561c3eb8b172759025e039975b03ca025a0b3c57302ce0f9c5ff94ab10861da41ec83ce82cf059c1f3857317fe52ac42487db079e0854597944d275a32440058891061e2c5a0b3c3e70ae62ffca5588490fb6210c3b488410ef60f3c10a807302ae0f8459793ad02ce07f40e081e52bb50f861e7857307ce2ffca5588430ed20f621eec3cf0ae64c1c17683d90ece1dec42a848517e10f660fe80b907a70a045b643cf94fa29fc2b98a70879b065c18343b180e62f221ccca7d145601cc5e543319f622dda187c19d053a0caa11dc4912c0908a6012875e83bf19843248a5482d7031caff410f88ca265a064c3bb0b81009601285f7004a0324221849308ce23bc0b581de81930094064842f0922121411440779ef642cc8e48fcb0d16459c82191df009608ec03b862481930094144807b13260a242a3838d0022119c14180c905da1a44351830701ce15ea064c465000e049445880b709e25d7a004c00921a500962a392bd004a06841cc40258a8e032495e838d001a) (ReplayFast.packedGroup 6 0x124405a809681c31244396963d051210bc03d80e1175e58943df8bc281c3025c03d85730bbe2174432881f0fb603c424280e081e3025c03d869b0eca47341ec8a6c81c330f453740b5851a186c2758bba80e315cc5fb406b80d60a2c0358157098e05b420c930700df119400f406b82ae131c0b6806b092605dc534406b82ae131c0b68485092616b4363806f02fa2f2c510893712762f1439280a5029a124404b96252bca1954426876501e2138408287d90ade01c403580b50232038439e81cc82fb055c26385ad02da05f4a2881ef0112118420c417d80de124c0438491012e161417a8389090a0fb420c846508c20de40e7956880df12445d78485176a287c0398bbb092601bc04b81f50e3a4a4c64f81778c9a10620b6cbc7144e02940b6945502ee2eda0b6ca27178e124c53c816d085a2fdc0bb8bb70922025c40b828116cd05de2498a7909f6124404b416d944e2f1c2498a7917c211242428bea82af041c56b849314a605dc04b8acd02fa0a34a29848502da2b640ab842f15a61c743428ad082fb2b342498a53141225fc0be848528aa2b4c0b5c16b05da4c1a0b5c215012e05ac9558ad9085a2b420bec097159a28242498a5309f62b2a0bbc10709222b5a0b5c71d0bb2085403988ff2525041e26689db02d6041a0b6c2ed05ea582456541078b5a294c10c86b715b22b34a75883b1086217c083416b899a01ec504821d092a16b456c94eb1086217c566810791fe041a0b0c48515a5052e2428bf281c3208c3b5847903ca076c070414983a2327a09ac70b1f5d024e10d80930faa21d43de872102da188416182931cb607942704079809601e2090c679227d006637a8018821714cc34140c387ca030a00bc00d002d03de10b81d281d714ac22c40d1ac3e24a2059ccb7195100fe01f8668815b0494a16406385da042a02dc01b095d015602a803b00f6062c0c1818700b60a2c96996570dea1ce4031869705020b149e993d5093d018e01d818b0306061c02d83ed0fba0a2c02a80630b0a0b141df8cbd078624b40a5913d24be439c8c596ad038259da031c0550076062c0c1818700b64b4c39c86f502fa01ec47783fd058a122423688d705ce127a02dc03b00f6006c0c5805500b6018c2478497015a110c22083fd0a1e0a42056c5a30b520342031c0ad0076062c031805b016617dc03d83c4816723bc1f685af0b0a32f4886951b237d018e02d803b00f6018c2d985a90789018e02d803b02fa061c0c5807b015a018c05985af0b6a169c188801b13520a4413d820706522582059c0ad00c6016c477803b00f6006c0be818703162de4a4282030bee0a4413d8207088632f419484f70eaa020202dc03b0306062c02a805b0b5e16b405940d186fe18aa059c2c5007301ec5ba8a1916ee00e45c38b7904361c6c1748ac506be1344218405b807601ec02d8291091209fa056c0550076062c0c182c480b700ec0c1818b00f601540348291058a51bc5c18b7514322dec392821b0ed900f633c8c6a80770154b19808717ba0a2401d8273166e26ec2a3803f08ce16d42d381d71a5a0b1425880db062606c4575403b810e03ac9c48289051a2f7423f805500d200ec02d8117007a517c04b80ad055a224437a866b130102b68e18a71179605dc5d7405b858a32f464f91d880772f7423f8055122a19bc043938905120a349b7806918ee016c1628117007a517c1318337015a37848e1893312ae1b448ad925b0aa200ea056ca7117962ebc9ab84a480b711fc9b79389015a4c8402d8b76815b4e2404dc1d701070cbc562405b801a016c02c83370626470a02ac0830922119458a80b308d20154062808705060a2414680830136025c24281d72c7a1c4c068948105760a4c0568149148e03dcb1281bd167503de0eb8087051a06c40ab91b0815b075c04b8087051a22440d8815714a602b456340d18a3a184c0b0863d1cd633748e18b768167124c041409b8dbe514c1168086810702cc34a809b01061cec062846500aa034414483ed010e060c0eb8134816703140418b150166006c06880f70dfa1bfc30788a70ad2048403d9285052225bc3a941218166031407b86fd0dfe006c068860f114e15a4a2f83ed0136020c2328055010e0a240eb812105d20b72090c3ed018a1194324813481ef020c2328b1500aa02cc2a2801b01a2169c07b936f010e58e41e0828905060aa40b5812108d20aec3098973111a0b3a090c0c508ca04820b5c3c113520a6423081f90ba21b6a090c31316ee470c2af840281ef151404180d10b4e006c58a80b300f6060c94285c70eee0a4424f82bb0c260ac4063833a81a3006c04d8083162a02cc2a286972a12118431381a281372c5402a80b30a8a1b7400d85b508c218e415a81a326be55a425c818903f62d22041c4610b5e03dc0c5801b0be20154059809b035a122422c84b501a21bf43a9882880ab17dc9c4849301da1104041805b034a015414786f707fa4a2c13a9388810702cc9c480ed031605ac27b80830dea4f5431e849e810705ac37984f701da17cc22183fd0d2a1b7c23084b50e760fb49c4818b01661bd49ea8083004e1ddc062879d08ca1884a4081d72ea20ac418d8169012e04840e48325060a409c84581c102ad072616982550cda527417b8ad68243090ca8d878f0f2e1e843ba8d4d1a22048407d8cfb23d9)) (q (ReplayFast.packedGroup 6 0x279400f40b780d62d745618b6329b502d605a8729016e3594af995f50a26157419686b900aa08e414885b50872080c54a8ab52c6a239425640b5816a002c02a884e816b06843208053061a002a049c09305160bb405a82fd050a0daa049c5f7092602d42e4818505fa0a1403d830b0b5a16bc0d0828b05da28cc04b89b9004603041e88b9715ae029404940c180462ee43fa8396816b0a2c2d785ad007102ae12f805d05c10226446828f169101ae5c180db05da03040358a7d045602ac5fe80b5180a037c95d8841103e133c38c808914564fa42448ba917de0dd45cc92d30692055432c86f3088a0a045b580b9253a5cfc0c784b917ed036e060806b14fa02ac5fe80b5180a037c95d884110ea1ef406d809717064fa409d8ba909120dd45f78b99168252943e4406b81562ff405a8c0501be4aec42088750ef6030406d80970e322e0c9f48ba906ea2e6432b87c105e6182c03540c181be02d460280c11775036e06d8bbb01c22b64b4b8b8281c302d460280ab17fa4aec421876901b62eec0448a2b043a0a047828b6b01720e6407140db81b6037e56c95cf1705036e05a8c05018302aca0d8bfc816b02ac5fe80b517761c9c0608089145620ec35b86b90b6a07a45fb95f117b20e7456c40b58b6a2f6401180ab0112030478280b4818303042da8bd881830224515809701562ff40608a7d00462e0c4d6813b0c9a2eec16181e915b202949a795f1053a2e649ce8092818302ac04481690b6a2f6401180b5810e0e642218ff8815702240558bbb1456124c2488a7d012e13ec5e540ab81125154983832717050226044835501e202ac56c8bfd016a506c60240b597fa02ac03d95d506aa57c435c883b0b6a2cec5ec80230d5102ae05a8c05044602ac19a9319175102d603d800a815702d404b8491015502d61aa8bcb016a1214055d5d517f902261448bba80ef01547024045800e0a0c144807b051a151c02a8045257a0e34007846508be075c296808925e612440c48585197a327c03b408980f60a3420e4045880201544f483ff0b6a0fb4144846508be119c16280ab065e022200bc289051a0a0c1c7807b01b629f45dd8b6b042e005c2178231086a269c5f28b9901824fd440687db0272063c022838709161a5c04b800b11c657c407b4017851a0a0c06d8b6b177601ec53e9389252235941c78bfd0e4e1e8c420883d103e20149fa8be508562f64011801726f2001c4fa401780f60a3453e8d65071e50445f7814d08f654443298097002e565434b83b281b70a0c1c780df01b62d740708bad177103861c780df085e03844d38b8a81b70a0c1468d6501b503861468d65085e10d45b18f0d012e122c39983ad0afa0d3436e869681b70e3c14480df042e01ec94880db085e10d45b189a706a24e7a06dc0df01c2085c03d8b690b7e1ab49cf8a9f1702036c33084372b3a2e9a070c2170b960adc462944d2bae210404b82ef0dd2207c5ac83472822051c23d8b6481bf01ec5338a6f0b7e577c43192c510160c54215842f14e629ec011821f25fd036eaef81150b7e577c43287db10c64b14392807b0f46298c01089cb085e2e42046caa90555022606d8aea80e3156c9a8406b85e6079a011c02303d2008c04484c500d601c424984910e7251540468ccb05f608d2046c08d2dc62dfa046c1410f762dfa035c06b00e3022426580232b9e2e02035c089098a01c4011808d176e01ac5ba408d892602345348a190922025c27d8b76811b050404696e3144d02360a080df0922025c27d808c81bf124cb718a78811b01ac5e3408980e2008c51780df01122efc248809709262a0427d8bce8113124404b8493150228bc2428bcf17e6038417688552b1a1dfc5f4887b011a0222070c7391995037e01183ed01ea01c43dd8a2f18022efc06f8c05117603845408bbf05da0bd42f88957012e077c5c340e1843a50ca06fc0df11762a0206fcc01177e28bc0b481030bba0bb407c8b8680e30fb403880f5081e008a038c28900f60a34248809700e230145408bbf0bda1d92038c0230922025c14684c501be103c0388bc681bf124404b828900f60a342078bf714f21d945db406b82825b8a011c06b0c6e008c146807b0512037c2688ad914a62b2c566849111fe1d9404b40df80d618dc011828900f60a3456e8c0515022efc392820d0296124404b8655073e17b443e81c51c25008e03580df15ba13140118ad481bf01ac26884c717f6008e0358637004628240b080df28aa124c566849114a601cc0b540df9596124c529849102c2025c7d58acc804701ac2688023170d02263588c04804701ac2688a2f0c6e0224249970b05164c1c17d8bcf1502025c60280231739022603584d10c6e124c0a5808915022efc5178491012e06640398bce81133e5c523406b820e055c03589c901c204140448f972bd9022653d8bb9011228a42d68bfd275e1f643b583b101bd0416035810701c2055c4e480890d6e20ec082809707da16b45e48585088606f45fe41058d6e20ec0e295ed2db22e0414e813b0c9a585400e85ad00a50386083806b139208445c04089851201ec53d820d0d6e20ec1468bfd17721c9403d8a7b012e2a7c04481a92bda0d743ea87d710ea217cb508bc881132ee4044931b01c257b499340e1888a114ca538bec80d7055c0358289051a0384078cbcb090a) (q (ReplayFast.packedGroup 6 0x1e843a0905301464c54ba68c3704e2486c28180a7016e17642bc8077051a003414581a100f216bc1748191053a3e5c72a858b00fe057205bd11f20a6028c05380c5244e1d1c3c787a1186e16241b387970ec215142db80ad87da243c91240a7a23e031491387470f2a1f34363833f038e4892051d053011e0d9c88f800d2372031491387470f2a1f343cb87610f1e1edc2a2801b06360c748cd86131562432c2c78f7107da01e455a83a92d621b1c36f86dd07060d0426b802d05e20ee203cc28b034204f2030c28d00d5015e33986770cf2060201fc077144100b6909922700ee153a013c3df00c1009600787c707da17dc012853f1152080a012c7c701b2003c1f685f7087e10442028055004a008c82091c723c245948858fc9048e5592007c2830f8e036404c800f0512009c2178052804f1f1c1f6847701b23fd404c800f05120a347348f97016e01ac5d7964d1ae5003e02a893d151a0fd40074025804646f2007d037220600cc8b0808f235601547e1802d0f1e1e5c39f8761001e0fb401291bf007e029c06b8026807f46ac0e391bc804b03148e0903723564584881802d0f2e1d8400780250f2a21648de96bf08c646ea016d6ad165a470406291be804b007402a8fc3206e458404791ab22060fb401280c5237e0b2ca9b823d0f1e035c39f8027a37217dc21f80d9080a1044ab291b4804b46ac81b801d0382440c8b0808f23821ee41628871047a1e5406b8859237217dc22191bd03ae4c1c3688af715da2bac43c8500801f00cc48791bc800f001c00783a308be00fc0118024801f001c4dd8547071a117c1da4007804e00b44dd8467004a001c006845f00960e8c00780572216030488640579ef601e402b8023228d01e6011908a80af05c402b9025228644a425083bb00f1015e0b883f9023a451424d849d0b1644d2025d13d227e44e488483f9210d009e0168467004a003422f8663024a003c013913f227244248119087227605c41f9811d225e126c2c5402d88be0094011802c806f00dc0a9906a805f0da4838815323b500b6016800d0096015c0179265024a497202bd261024a4952025d1e1024a475a017c6010a7600b4233844b05361b1c3ca88590c5a19bc017925b21da02b40b894fa805f151c2f896a50b6d00b601689bb08ce0094003800d0ad614dc017845f019202541d180cd0096180402b829b29de350a02bc01d0246028c481402f88ce0094003800d08be14dc0178057053619e43cb87950f221dd442c87410d9a042c86a815320b9015e29b802d003a21c401b80df0f1e1e5c3c891c507921cfc3ab874107762024a0c402f805e015c8ed402f86d214dc017817124820eec19140df803a048c01b83f3239d03268f1924501920da2025c0cd0096007486b83bb04dd012e11b887100961e3a066c34323ba09bc91f404b86e203ec1fc873d0096471a060c3ed000e406c88283f30776441c88485f70a8e119ca8488bf03ae5904576409381261a341848f0505020a2c39a92d303e607c4105822f2d2e5c2c062856b0a7e57cc11c84072bea3594454832d04d60d1c4c686c300d60e1427985df0a9621945cb8a2917ea308c0c9813881271a94144828b050201ac983856b16ae28645c48b8080df132c691405f96c651aa029c0232c35013e327845680930ea42b6401f819a04a44234013843a1e8c43789428023444c7e99153240600b402481d8801b004c02f8093001a03041b0801f0b6a0e34008806f00a610ec20c945509221214359845d064e013a037c09300dd0306249805e801b017c249805f0922024c037809300be004c006832728aa014a006c05f06321ce4049801300360d8400f9455032e0f341d184f108b61a5ca1c843f0dfa197c006801108aa10940fd84bb08ba013e2c28087197a0cc4800804f1f15024e14585f1034201542d7805f002616b42fb85e90126037c06095eb01c328845668bc1014a323a06fc5af00be1cdc2338465000e0b0c16c86f881830404060409381261de402f40d59f0a071c7fc405f80be004c3be80d500be01ba06ac0e101aa017c06f8361257a007a06fc01300be014c1b2806b06c2007c1148281071a008c06f801105f6067a070c0d500be01ac00982ed003e116c012805300460d941b18281060e194c06f830305f6044c0a2815f012d037e5c08b570816286206dc03720d5035606a81d708ce0e0206ac05f00260e0403583ff08ce0cbc1c28a0915ae108410e88c51585017e2fb8361002623b41768093010e06842d785ad00be009495e832f0046021c7fc906d12fe059a02fc28b01a203047cb805f13ee0922068d11323d62c24af594cc81830a2c523401381820a2403d811b051a007c20081b7298616d41ff83ed002603fc144807b0236035c0db82b905d2291c19582eb056607fc06a40c180260304144807b051a1a4435183070016298400f8361071a004495e82ed01ce0a0c09740c1851a007c009828900f60c5c24c80072659004e144807b09220c642488361051a007c060838d00260a2403d8585062e036c396864d000e279406840db85da0a34144806b00f6046c14192f316c6030400f80250046036c18b95cf03c21b0452340db8b0a0d6c0fa920a81830a2403d811b051a007c1b081af0d3a169c18c83170402006c060897b053e0e2c43340c1851201ec18b8319051a) (ReplayFast.packedGroup 6 0x16b42d78037006217dc2f881a10516297c5668bc1288600fa01bc0550b5e00d42f885f700fe381201ac05518160034018815c805f119c017400788ca16d400340318b5e01fa017c07903ae003423282c1010500aea3780aa8003035c007804500d20a24015856b018a0a342c2806b0002037423885432c6e5aec1418b63005e35542a4837b00ae2734552807b006a011c0189023006e421a023d07106d200de0e18acb14a6085c0b884a88063035c0078045051200ac2b580c5051a01ac000847106f6015c06e8aa52c6e5aec2a18d550a920a0c5b18585005e00d4308853b24d21e5c3ba87570ec201d401b8031015240b201bc0d7001e0114144802b0ad60314146858500d6000406e84712c6e5aec1418b63005e0dec02b9011065e4f32018c06b0ad605c4018817b207900d6836913b24ba456c01890e4805f2a941bd8057004644ec91c925d22b64394243853b0e0a57bc0b8816f09522ae2000c00f008a00ac062828d005a00040118d6525de00d2000c00f008a4ba4016802b018a035c0179023227644fc13487e70ec60b5c000402f801e00ba015c00f008a01a41418289051a035c015802d025600dc837913d24b60fd49e681c701a100de095802d077a01ac5d78b5f0e4a00dc811913b19920e4a01bc02d077a4acc35780472ce900bea8d802c8057003406b800f008a0dec02b80690056119422f80950096090c01187970eea1d84017803721ce438c54b801c806f02a401b8122806300c429d8e0f08664f7c9e68277038236745d9404580aa003c7d680d71f0a3eec7e9808f01aa1d2a01ac00f01ae44ec0bf9238804f156cb5c96e0802f006c446400f802e14fc2b5800d004e003c03d828d040a57cc4548289050600d45c0814900c607e40f8820107f64c6c34b842b2986298402f403585060a24013800f0af5005e01380ef01d20a240068079001e03b406b8283002e01140298257032a12b401a4045801a01e40768044802f0a0c0138289001a01e400780ed00f60a3406b8c9f16ee005c4a883730dc607ac1e54035806a27ec0bc82a709c9011600b8378804f0114326800d058a018403c8045051a16142d8828301de582400d800f01da01ec06b849908c6050c2da8477011a104401389f110d222441ca83790329023602296092b7e573c007807b051a5d7cab492912822005c9ab8b0680c30284022d5cf014e0114ae780ad011a01842b5828300f6294c56185bf2a9502b6057856b015902be05395cf008902b614480ad2b9e01ec0078a6100c20234141939b16dd02b604684cf068a0a0c144808d00f6573c0078a6105b60182053c08d00c2573c007807b0356029c1448a61175e52fc2df828316b9029e007807b06aa040c04681ab2b9e01ec0538339056e294a053c08d0356573c03d92ed27b2294a046c289001e2ee40078c01001e573c56b808d00c23a2c3eb885f2b9e177c2b58044811b003c5dc95cf00c201ec0078a9f14c2023425480211791023603d800f14c22a7cae285bf011a0a0c612408d80f6003c54f86d71791011614480a1001e011439880230119011602282890142291c14180a705fe19844d28a3c814f003c215807b052a0afa022c28908560112046c0a10c92121c007847701de03a4144807901da01ec006808d0166297c52380172e063e5c20d842481471bdc2cb96290ac214c2050c0a10c8e56fc321836f0d6e1ae42b5800f00f60a3414181f700d629842da85210046028ca3584ef0b7e2d9c5ad8b5d0f062b0a051cb69177257b43e540a1801a1202046c2e31161020624d9645121a130c56e4079880201fa02fc05f00d50116007807b051a01ac05095d514f62f8c10b9668801f0a2421a807b001e08ec14680bd001a10d4022800f00f200341188289085e10d4076807b051a124459d8c9f1122269c0108081124206247fa81d528ca072c0bb8a46804315cc04b400f8042003421a8045001d008603c8283051210bc21a807b051a29cc5d8806b00421f643eb880b10be2f445b097570bc62f4c2458cba80f310d403c8bc080ff1194003407980f21244006828900f658940074079886a003402240718196227c104401380e6004a02bc467005b45c48f5800d223e01e4914802d0d8e015c913817511121d1a02bc02d00f2015c3639229223e01547ef88890535015e912911f00f248a429d800d237214fc2f8866f267609143ca87cd0f1e1edc01686c700e2414c1dc81c705e20d02016d053223e01e4914853b001a46e47798033011e5ab43c787970f2a1e443d0876110b21f143a08057186e096c98a85030a1616342c8802d244e05d431485770e2e1b440df85e110c6216c40192e307ee02bcaa283390c0e0b3417c402da23e01e491496ad0f1e1e8402b8c370b1200b43cb8761006602b42534057805a01ac18e919b06420c6c016911f00f248a4b5687950f8a21643c787a1011e14ec00691b91de601fc22d808d058e015c2cd84a702ea0be405185bf0b7609b202bd11f00f248a4b56831b00fe0c748cd800d005a116c04682c706421e543e288590f1e1e8429d91b91de6486c43f85bf00ae0be4051c05706ae0cd40df85ff0c5101fe88f807924525ab43cb8761006602b2016d11f00f248a4b5687910e8200cc29d800d0bb217c49138175005a15dc2a88c0b22ad01e688f80c5244e04ac3a3878f0f22)))) (q (q (ReplayFast.packedGroup 6 0x34a1e805b0dfa1bcc29f86a7170a00f6011951b196a00f419e404180fa2ad4020403782f2338a015d277006200ac07983fd001d0006018946f0baa034c000800e804744f409091088037006c0114001800200da008c001002102260008330810f000400d8088810b000405a4083803605ca040c001070901ee000828e80f30004180407580362282038c01b07ad01b6000890480d3006c48040678036189a031c01b114d018600d96b080bf006c44d405d80024baa02cc01b0f51014e000829080a30004220404d800228d201fc001143100ce000843e805302045fd890d17e9008e2e685d10c69007e7e9801f00f23f3a00fcfa5004600cc00f87970fca3dfc0728fd680473f4c01181b91f9d008e7d280c51fb63dfcaa987970fca5af47eb401f8a6e54dc1258f7e8017213c005401980022882007c00f08850026000801500aa00c40068291260e007cb2b80190882002200fc031001a4c1c948801f088601fc702805e803f00c40069307252216d400f87dd014607cc135828f0013002402f401f8b6a00c400693070932007c36c802308820022011c0f307fa02aa00fd2911a4227ba00cc00d260e4a44018801b0266595c78292850dee0064135805d003d00660188145088601fc03b4015801a000400d828104f609f400a801900b2021ca4f85270812019c2a280230ace39ac93b88a70099008e0188037019d0056018806b04fa09ec14080011f52015400a843f008a01fc0168077007e2ebc5e18bc10e4a4f1a00cc0150062003400d802328de4a2c22180192a12019c20c872d057a21a4164931b114a09645544019801a14442a282bd00320b7c9bd401989ee13e420b82091f2e00640614023802a00c4035800d003601942b39277110e0e840b283a5254e0a7c02685470a8a0b14011805101c200a433d4051823e04b4038809d07c6089c04c80f513ee26ba011ca47094631040968023013a02644fb404d801a00c416a9509009a13dc2214015801a006c00a80370ace49dc9ba8b12806f00c4b44826a802b00c47d48015148224bc20081ca802b16d4018806b001a00145d78bc31442128c1ac821b0b7a0c3c0999357273d00161f68031000a01dc6b6844709e200dc07e81c7036611f2002c3ed08020dcc4a886e3002a023c1cd400380620034000806b000a080c2d985b50b4e1004001828112de110400895cf0052291c62c9621048100a601981cb0042122c13f401180622ebc52084a3290e0d62001c03100d60034148930700062d7c5108bc90b7e5c8cae789e080070034983803100d6006c008801300a22da460080b900521c5cb3a8a7b29aa3c142e3885d10be025c0108b9710ea00cc2ed8003059a1b2c33e4051843a0182009c00d260e00c403586e50dd21b9c2df8b6916de004c3ee8097004225e443b8032802708941158ac314ce397c0098f62802300c40358a170b7e014a002c001001a00c4035800505224c1c0088a29142e16fc029811100c10046006805f260e00c4022806b0022254c5b4834b0b7e02e40148a7b02663c149428ad7012e008437a809f2cfe09e489e9203157e21940da8b9712aa22ac028814f024d00a605c803100d616fc00688ad03fa025c3b5848110c623346004011806200340358723043a01842df801100520084782824f14ce2b0c009c1c10025018601895d700d5017e0069307006201ac5af8a2118862f22004c03100d62d8c0069307008a014c0308be318021c5c469838f0012017c4974061806201ac10e854a80a700c4035800d145228bc39185e110c64b143d192bb13fe04cc5044005806200040358271050225bc008800500a6018450f8a25145216f42a9406192de09c40188045001a01ac0148021090201840318bb30bba2f8a014c029227a462c7fd915d011e01b41294063801a01845d98be906720cd45688ba5061e04cc60b4061806201ac2de80612e2a2ee2030c03100d616f402287252bbe234c431838f258a0024a56805f822e07040eb8ad680a700c40358baf178628845e4821b2e0d0016138801112de00c4006806b000a2ebc5e18a21043616f49cf8035092e12049ab8359061e128a002c271002225bc0068053000a01dc7e3827f134e12342458890800b25bc018806b001a0dec2a380b1000e015c162861303ae0cbc0638a4715962b442e2959d0e4a02ec5298005158d014e029837b000e015c5938afb033a1912029c00d00ee3f1c13f89a7091a058a025d625074e4d5a019c033001a46c2019c0310066021402f91f12406012c03083ed07fa482c8fe904d0bd6014c220840500aa3f640b8825d01221f9c3ff83d5156d014e025920305da00c40308033010a17ac0eb806300be0fb421393070926124418f89a700a6072a031cb251422177c43192c52d262c8c21393070ddd0186905805f23e200cc042904d0bd6075c1fa8ace80bf01e4901403380be445c90186c523e214f4826824b0f2e1f9403081cb013200ca030d2030d8a043202fc79d2405014e13991f12a36445a025c00f240500ce77191fc805300cc0148fac808f07b45294045808a408ca8d8036808b008c8364037a0a61194811907120a6119c808905308be036c8364035ac4a124cb1280552c4e056c176893917922ebc566941b179e588cb2695d4802b0054ad483bd242d00266b6805700123e62018c035051a) (ReplayFast.packedGroup 5 0x118c0d385e500420ff402880eb00ce01c400b83ab00f50086006800b0b6a004c32482c508c616cc233866f2b9e00c41f68083008a0a8c16e81c70101006e00682bd002500661159331031a4ec402c4013803600640378281006216140358b77170200fc010801311c1006e00c8011003601d44b7802328de009e24288868047004400c801b001a109c03f8b79004a00e464f401b80620034005873b00a600742d985d500020e4401540198022003400c84910016169c2d9805f00361a9c39a801d004e006400684910016169c2d9805f00361a9c39a8074803b00c400e401b8922002c0188093002216cc011401980220034062801b00621a54344837d2dba03142a28011001a0d3c24a806308ca1244234846100aa010c0eb801905a2000404381f325a6014a00cc3ed0a520eac00c8029011204d2013c9170001008e454801d92de014a008c01d00620044011805100660ff420085b5050e00c402e854c8047026c008c01d08ce0424006801100ae11a4231802709222e1401185150a7e16cc157803d296e3fd2011c011001a11a42338057004e12445c28463006200dc011803d2a360fb43d383a8806f119c0088057004e00be01880bc804f002c02a804d07da16cca8d8fed004e5252008c05508ce00c4028805d092612140068031006616d4028806f0b0a327c029827f06f2004200ec07d092600bc03e803728aa0244046800d005a0254884801d288e00c42c2800d00ee517c7e34095801a2a1454489a700ee4d44abc855d05c90076016800d23b646448eb801d11020112048c49100f9023603e8491006e01f4037808d001a4424232802d004a546a046c493193d00de02a807d09ee00c4249805d09f20034969808d0112327c01b408d806201742c2407d806201f2026c03100d6013462d866718ad01f60358b7b007e199c5c040758062014a037c233001a1ce49694037997a3f2a015c02b12dd00661ed8074801f16d4005c0550062003c0228031001e01fc0168037001a01bc1fa807d003202940058acc80fb00dc018800f001a02142c2807f13ed01be018800f001a00dc042858500fe00b45e0951b2929018600691d6806f01f401b805b80aa01060048002806f00c4006800f0d2e116c01b806100fa01fc1b3802d00aa01040358c5f18aa013462d8261153602fc037404182560114ac295eb011e0db40a84037806e00c403e800f00fe00b434b800d009200f45c284871162598c02082810e221ad201bc031001e00dc024c03100fe15142348048806f01f4018807f005a1a5c006805b007a00dc1278b8480fb00c463e4037806e01dc01e8b85090e22c4b32405b805a)) (q (ReplayFast.packedGroup 4 0x540038003002200140068001005a4c1cae78a9b19de013c0459626800f0034087400580ee001c02a807f000a24ba00ac4910001004601780008017000c0068001260e0044a3780748007206c001800700aa01040094003801a000400d801300164dd400a82c528be009c0014015801a012403188f3246e517c0018065002a099a005c0130256159c005800307da517c022802d065e546c0ee808f21f9006e0068001260e16c42d280010e5a01541108041003a004200cc0310065005e02a801e801f00340188084801700c434b400980de0006000848703760154020800b0b6a004a000c00f0026002400d80010016003400b813b09321cd404986a70cba018a00bc009001a0b12004c001001e005c0058031001a0314324846908ca015424c8b011e165b9c0ac802100320ebc004401b8002003429185150c7a20ac00d8498804304dc021400180620004029400980a201dc150400180420154004827100160fb401880010c92016c29f96e11152008c016951b224e43dc7d6819b227d008e324800d06f6015c16240018002221c4b74021801600c41fe850f00a100260058021006216cc45480088043015401885850005006e3248735012601a200bc055001616d400980310082161400585b5002616cc018800d0c92006c16281430262) (q (ReplayFast.packedGroup 2 0x4fc24985b50e5a1b8435c807f090a000c002800f001200340128055005e012c0368aa3008d0016004800f14e612b4b1a807900e6005a001c0030b6a006424280090009001e2498c9f063200945bc4005910e0072001c00b000600340009307008a004400a8005000e00b400d84ad07ea00d4030401b8016) (ReplayFast.packedGroup 1 0x424880010926000c0dd803b0081000e00080130b6a000c326800d260e190400384650007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32919 : (runProg 6 (evenMask 217) (s32919,get4 s32919 0) p32919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z6871,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4738,(R (R (R Z7714 u40 40) u94 94) u110 110),(R u79 Z751 79)⟩,⟨(R u118 Z1962 118),(R (R Z5309 u20 20) u84 84),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2920 49),Z6158,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,(R Z7041 u82 82),(R Z189 u100 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4936 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 Z2224 108),(R Z5615 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),(R (R Z6322 u40 40) u85 85),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4146,(R (R Z7227 u82 82) u94 94),(R u1 Z424 1)⟩,⟨Z1426,Z5125,Z1426,Z1426⟩,⟨(R u49 Z2511 49),Z5828,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R Z6554 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z605,(R Z4408 u26 26),(R Z7462 u85 85),Z605⟩,⟨(R Z1733 u42 42),(R (R (R Z5231 u20 20) u26 26) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6034 u70 70) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3439,(R Z6721 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R (R Z6909 u70 70) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4774 u20 20) u84 84) u100 100),Z7745,(R u79 Z785 79)⟩,⟨Z2027,Z5480,Z2027,Z2027⟩,⟨Z2965,(R (R Z6192 u82 82) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z251,Z3976,(R Z7081 u85 85),Z251⟩,⟨Z1265,Z5004,Z1265,Z1265⟩,⟨Z2303,(R Z5708 u100 100),Z2303,Z2303⟩,⟨Z3115,Z6438,Z3115,Z3115⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4196 u20 20) u84 84),(R (R Z7253 u82 82) u110 110),(R (R Z482 u26 26) u42 42)⟩,⟨Z1456,(R Z5152 u100 100),Z1456,Z1456⟩,⟨(R u113 Z2533 113),Z5914,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6587 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4476 u100 100),Z7594,(R u79 Z656 79)⟩,⟨Z1788,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1788,Z1788⟩,⟨(R u118 Z2781 118),(R Z6063 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3517,(R (R Z6749 u82 82) u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z6978 u70 70) u110 110),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4838,Z7786,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2081 u100 100),(R Z5531 u26 26),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u106 Z3003 106),(R Z6223 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R (R Z7124 u94 94) u110 110),(R u15 Z320 15)⟩,⟨(R Z1338 u82 82),Z5053,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2351,Z5743,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6482,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4220 u20 20) u84 84),(R (R Z7279 u82 82) u110 110),(R u106 Z504 106)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5178,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),(R Z5970 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z6620,Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4576 u100 100),Z7651,Z688⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z5268 u20 20) u84 84) u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2820 63),(R (R Z6087 u70 70) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R Z6814 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R Z7009 u40 40) u70 70),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),Z4917,(R Z7837 u110 110),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5554 u26 26),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3051 127),Z6270,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4088,Z7151,(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,Z5093,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5782 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6522 u94 94),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4252 u20 20) u84 84),(R Z7424 u85 85),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R (R Z5213 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6004 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z6660 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R Z7682 u110 110),(R u15 Z731 15)⟩,⟨Z1911,(R (R Z5287 u20 20) u84 84),Z1911,Z1911⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6128 u94 94),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3633,(R Z6844 u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R Z6884 u70 70) u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R Z4751 u20 20) u84 84),(R Z7720 u94 94),(R u79 Z757 79)⟩,⟨Z1990,(R Z5420 u26 26),Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z6168,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3878,(R Z7047 u82 82),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4969 u26 26) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5659,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6338 u85 85),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,(R (R Z7231 u40 40) u82 82),(R u65 Z440 65)⟩,⟨Z1433,Z5135,Z1433,Z1433⟩,⟨(R u49 Z2517 49),Z5858,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3259 127),Z6559,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4432 u100 100),(R (R (R Z7470 u40 40) u85 85) u110 110),(R u108 Z610 108)⟩,⟨(R Z1737 u42 42),(R (R Z5235 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,(R Z6040 u70 70),Z2700,Z2700⟩,⟨Z3463,(R (R Z6727 u70 70) u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z6914 u70 70) u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R (R Z4780 u20 20) u84 84),(R Z7753 u40 40),(R u79 Z789 79)⟩,⟨Z2059,(R Z5509 u26 26),Z2059,Z2059⟩,⟨(R Z2987 u26 26),(R Z6198 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z269,(R (R Z3984 u20 20) u84 84),Z7108,Z269⟩,⟨Z1282,Z5011,Z1282,Z1282⟩,⟨Z2318,(R Z5716 u100 100),Z2318,Z2318⟩,⟨Z3124,(R Z6451 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z488,(R (R (R Z4200 u20 20) u26 26) u84 84),(R Z7259 u82 82),Z488⟩,⟨Z1492,(R Z5156 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z5927 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z6592,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4502,(R Z7627 u110 110),(R u79 Z660 79)⟩,⟨Z1809,(R (R Z5255 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6068 u70 70),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3525,(R Z6755 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R (R Z6985 u40 40) u70 70) u94 94),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4858,(R Z7797 u40 40),(R (R Z888 u20 20) u26 26)⟩,⟨Z2096,(R Z5536 u26 26),Z2096,Z2096⟩,⟨(R u106 Z3007 106),(R Z6232 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,Z7129,(R u79 Z335 79)⟩,⟨Z1343,(R (R Z5061 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2358,Z5752,Z2358,Z2358⟩,⟨Z3183,(R Z6496 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4231 u20 20) u84 84),(R Z7291 u82 82),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5184,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z5984,Z2594,Z2594⟩,⟨Z3326,(R Z6631 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z693,Z4592,Z7657,Z693⟩,⟨Z1871,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6092 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z6825 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3843,(R Z7015 u70 70),Z141⟩,⟨Z1038,(R (R (R Z4923 u20 20) u26 26) u84 84),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5562 u26 26),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3062 127),Z6284,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4104,(R Z7157 u40 40),(R u88 Z389 88)⟩,⟨Z1392,(R Z5103 u26 26),Z1392,Z1392⟩,⟨Z2454,(R Z5788 u100 100),Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6535,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,Z4340,(R (R Z7434 u85 85) u94 94),Z565⟩,⟨Z1659,(R (R Z5218 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2645,(R Z6014 u110 110),Z2645,Z2645⟩,⟨Z3395,Z6672,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),Z4696,(R Z7689 u94 94),(R u15 Z737 15)⟩,⟨Z1922,(R (R Z5291 u20 20) u84 84),Z1922,Z1922⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6134,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3642,(R Z6849 u40 40),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z6894 u40 40) u70 70),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z4758 u100 100),Z7733,(R u15 Z761 15)⟩,⟨Z2004,(R Z5427 u26 26),Z2004,Z2004⟩,⟨(R u113 Z2946 113),(R (R Z6175 u82 82) u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R Z7057 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4975 u26 26),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5671 u100 100),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3107 108),Z6404,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,(R (R Z7240 u82 82) u94 94),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),Z5140,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),Z5867,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6568,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4452,(R Z7571 u40 40),(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5239 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2718 49),(R Z6052 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3489,(R Z6737 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R (R Z6938 u70 70) u85 85),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4813 u26 26),(R Z7765 u110 110),(R u79 Z793 79)⟩,⟨Z2066,(R Z5516 u26 26),Z2066,Z2066⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6204 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z273 u22 22),Z4002,(R Z7114 u110 110),(R Z273 u22 22)⟩,⟨Z1287,Z5043,Z1287,Z1287⟩,⟨Z2340,Z5724,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z6458,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4208 u20 20) u84 84),(R Z7266 u82 82),(R u106 Z495 106)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5161,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2541,(R Z5955 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z6602 u40 40),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z677,Z4538,(R Z7640 u94 94),Z677⟩,⟨(R Z1814 u100 100),(R (R Z5259 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z6074 u40 40) u70 70),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3542,(R Z6761 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R Z6992 u70 70),(R u1 Z103 1)⟩,⟨Z935,Z4874,Z7805,Z935⟩,⟨(R Z2108 u42 42),(R Z5540 u26 26),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,Z6248,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4056 u20 20) u84 84),Z7136,(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5065 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2368,(R Z5758 u100 100),Z2368,Z2368⟩,⟨Z3196,(R (R Z6506 u40 40) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4238 u20 20) u84 84),(R Z7343 u94 94),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5189,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z5991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,(R (R Z6640 u40 40) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4620,(R Z7663 u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1885,(R (R Z5277 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z6102 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z6830 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3854,(R (R Z7021 u40 40) u70 70),Z152⟩,⟨Z1129,(R (R (R Z4927 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2203,(R Z5581 u26 26),Z2203,Z2203⟩,⟨Z3073,(R Z6303 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R Z401 u70 70),Z4116,Z7171,(R Z401 u70 70)⟩,⟨Z1401,(R Z5109 u26 26),Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z5803,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),Z6540,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,Z4364,(R (R Z7446 u40 40) u85 85),Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5222 u20 20) u26 26) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2661,Z6019,Z2661,Z2661⟩,⟨Z3413,(R Z6700 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),Z4716,(R Z7694 u94 94),(R u79 Z743 79)⟩,⟨Z1931,(R (R Z5301 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6140,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3654,(R Z6859 u110 110),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z6900 u70 70),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4770 u20 20) u26 26) u84 84),Z7740,(R u15 Z765 15)⟩,⟨Z2010,Z5461,Z2010,Z2010⟩,⟨(R u113 Z2955 113),(R Z6187 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3907 u20 20) u84 84),(R (R Z7071 u85 85) u94 94),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),Z4988,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5702,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6414,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z460,Z4184,(R (R Z7247 u82 82) u94 94),Z460⟩,⟨(R Z1446 u84 84),Z5146,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2529 113),Z5874,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6575 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,Z7589,(R u79 Z645 79)⟩,⟨Z1783,(R (R Z5244 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6058 u70 70) u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3496,(R Z6741 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R Z6973 u70 70),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4822 u26 26),(R (R Z7778 u40 40) u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2076,(R Z5520 u26 26),Z2076,Z2076⟩,⟨(R u106 Z2997 106),(R Z6212 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4016,(R Z7119 u94 94),(R u15 Z308 15)⟩,⟨Z1330,Z5049,Z1330,Z1330⟩,⟨(R Z2344 u110 110),Z5731,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6467 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4214 u20 20) u84 84) u100 100),(R (R Z7272 u40 40) u82 82),(R u106 Z500 106)⟩,⟨Z1516,Z5166,Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z5962 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R Z6614 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z683,(R Z4556 u100 100),(R Z7645 u40 40),Z683⟩,⟨Z1822,(R (R Z5264 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2806,(R Z6079 u70 70),Z2806,Z2806⟩,⟨Z3559,(R Z6785 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z6998 u70 70),(R u65 Z117 65)⟩,⟨Z961,Z4910,(R Z7822 u40 40),Z961⟩,⟨(R u106 Z2115 106),(R (R Z5546 u26 26) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),Z6260,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z354,Z4076,Z7142,Z354⟩,⟨Z1371,(R (R Z5070 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5774 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3201 u54 54),(R Z6512 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4244 u20 20) u84 84),(R Z7363 u40 40),(R u79 Z543 79)⟩,⟨(R Z1627 u24 24),(R (R Z5209 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),Z5998,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R Z6650 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4640,(R Z7670 u40 40),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1897,(R (R Z5282 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2859,Z6120,Z2859,Z2859⟩,⟨Z3618,(R Z6836 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,(R (R Z7031 u70 70) u110 110),(R Z165 u20 20)⟩,⟨(R Z1154 u24 24),(R (R Z4932 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),Z5604,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R Z6314 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R (R Z7184 u82 82) u110 110),(R u1 Z414 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5114 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u108 Z2498 108),Z5813,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3251 127),(R Z6544 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4384 u26 26) u100 100),(R Z7452 u85 85),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5226 u20 20) u26 26) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),Z6028,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3432,(R Z6713 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),Z4728,(R (R Z7705 u40 40) u94 94),(R u79 Z747 79)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z5305 u20 20) u84 84),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u88 Z2903 88),Z6148,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3665,(R (R Z6865 u40 40) u110 110),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z6878 u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4740,(R (R Z7715 u40 40) u94 94),(R u79 Z752 79)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z5310 u20 20) u84 84),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u49 Z2921 49),Z6159,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3874,(R (R Z7042 u82 82) u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4955,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2241,Z5619,Z2241,Z2241⟩,⟨(R Z3096 u44 44),(R (R Z6323 u40 40) u85 85),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4152 u100 100),(R Z7228 u82 82),(R u1 Z426 1)⟩,⟨Z1427,(R Z5128 u100 100),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z5853,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z6555 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4410 u26 26),(R (R Z7464 u85 85) u110 110),(R u108 Z606 108)⟩,⟨(R Z1734 u42 42),(R (R (R Z5232 u20 20) u26 26) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6035 u70 70) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3452,(R Z6722 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R (R Z6910 u40 40) u70 70) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R (R Z4775 u20 20) u84 84),Z7747,(R u79 Z786 79)⟩,⟨Z2028,Z5484,Z2028,Z2028⟩,⟨Z2966,(R Z6194 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z256,Z3978,(R Z7096 u94 94),Z256⟩,⟨Z1267,Z5006,Z1267,Z1267⟩,⟨Z2304,(R Z5713 u100 100),Z2304,Z2304⟩,⟨(R u108 Z3116 108),Z6440,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z4197 u20 20) u26 26) u84 84),(R Z7254 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1466,(R Z5153 u100 100),Z1466,Z1466⟩,⟨(R u113 Z2534 113),Z5915,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6588 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,Z7596,(R u79 Z657 79)⟩,⟨Z1789,(R (R Z5249 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6064 u70 70),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3519,(R Z6752 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3761,(R Z6979 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4848,(R Z7791 u110 110),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2082 u100 100),(R (R Z5532 u26 26) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3004,(R Z6224 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R Z7125 u94 94),(R u79 Z328 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5058 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2352,Z5747,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6492,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4222 u20 20) u84 84),(R Z7280 u82 82),(R u106 Z505 106)⟩,⟨Z1553,Z5179,Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z5978,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z6627,Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4580 u100 100),(R Z7653 u40 40),Z689⟩,⟨(R Z1842 u44 44),(R (R (R Z5269 u20 20) u84 84) u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u63 Z2826 63),(R (R Z6088 u70 70) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3582,Z6819,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7010 u70 70),(R u65 Z129 65)⟩,⟨(R Z966 u84 84),Z4919,(R Z7839 u110 110),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5555 u26 26),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3056 127),Z6272,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4092,(R Z7152 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,Z5094,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5784 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6524 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4320,(R Z7426 u85 85),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2634 113),Z6006,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6664,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4684,(R Z7684 u110 110),(R u15 Z732 15)⟩,⟨Z1912,(R (R Z5288 u20 20) u84 84),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z6130,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3637,Z6845,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z6889 u70 70),(R u1 Z18 1)⟩,⟨Z758,(R Z4754 u26 26),(R (R Z7727 u94 94) u110 110),Z758⟩,⟨(R Z2001 u40 40),(R (R Z5421 u26 26) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6170 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z3879,(R (R Z7049 u82 82) u110 110),Z194⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4970 u26 26),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 Z2274 108),Z5660,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R Z6340 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4160,(R (R Z7234 u82 82) u110 110),(R u65 Z446 65)⟩,⟨Z1436,Z5136,Z1436,Z1436⟩,⟨(R u49 Z2518 49),Z5859,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6560,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4436,(R (R Z7471 u40 40) u85 85),(R u108 Z611 108)⟩,⟨(R u106 Z1756 106),(R (R Z5236 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2712 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,(R Z6728 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R (R Z6916 u70 70) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),(R (R Z4781 u20 20) u84 84),(R Z7755 u110 110),(R u79 Z790 79)⟩,⟨Z2060,(R Z5510 u26 26),Z2060,Z2060⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6199 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z270 u22 22),Z3992,Z7109,(R Z270 u22 22)⟩,⟨Z1283,(R Z5017 u100 100),Z1283,Z1283⟩,⟨Z2319,Z5721,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6454,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4202 u20 20) u84 84),(R (R Z7261 u82 82) u110 110),(R u106 Z489 106)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5157,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2538 113),Z5930,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z6598,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,Z4508,(R Z7633 u94 94),Z669⟩,⟨Z1810,(R (R Z5256 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u118 Z2793 118),(R Z6070 u70 70),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3536,(R Z6756 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R Z6986 u70 70) u94 94),(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4864 u100 100),(R (R Z7799 u40 40) u110 110),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2104 u42 42),(R Z5537 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),(R Z6236 u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4048,(R Z7130 u40 40),(R u79 Z340 79)⟩,⟨Z1349,(R (R Z5062 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2362,(R Z5753 u100 100),Z2362,Z2362⟩,⟨Z3184,(R Z6498 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4232 u20 20) u84 84),(R Z7299 u85 85),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),(R Z5986 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R Z6632 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z694,Z4600,Z7659,Z694⟩,⟨Z1873,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R Z6098 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3596,Z6826,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R (R Z7016 u40 40) u70 70),Z146⟩,⟨(R Z1044 u22 22),(R (R Z4924 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2182 106),(R Z5572 u26 26),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z6290,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4108,(R Z7159 u110 110),(R u88 Z396 88)⟩,⟨Z1393,(R Z5104 u26 26),Z1393,Z1393⟩,⟨Z2470,Z5791,Z2470,Z2470⟩,⟨(R u63 Z3242 63),Z6536,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,Z4348,(R (R (R Z7437 u40 40) u85 85) u94 94),Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R Z6015 u110 110),Z2647,Z2647⟩,⟨Z3397,(R Z6691 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),Z4704,(R (R Z7690 u40 40) u94 94),(R u15 Z739 15)⟩,⟨Z1923,(R (R Z5298 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z6135,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3644,(R Z6852 u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z6895 u70 70),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4759,(R Z7734 u40 40),(R u15 Z762 15)⟩,⟨Z2006,Z5445,Z2006,Z2006⟩,⟨(R u113 Z2947 113),(R Z6182 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R Z7064 u110 110),(R u1 Z206 1)⟩,⟨Z1235,(R Z4976 u26 26),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5677,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3108,(R Z6408 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4174,(R (R (R Z7241 u40 40) u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1443,Z5142,Z1443,Z1443⟩,⟨(R u113 Z2526 113),Z5869,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6570,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R Z7574 u110 110),(R u15 Z622 15)⟩,⟨Z1773,(R (R Z5241 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2719 49),(R Z6054 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z6738,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R Z6965 u70 70),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R Z4815 u26 26),Z7767,(R u79 Z794 79)⟩,⟨Z2070,(R Z5517 u26 26),Z2070,Z2070⟩,⟨Z2992,(R (R Z6206 u40 40) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z300,Z4006,Z7115,Z300⟩,⟨Z1317,Z5044,Z1317,Z1317⟩,⟨Z2341,Z5726,Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z6460,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z497,(R (R Z4210 u20 20) u84 84),(R (R Z7268 u82 82) u110 110),Z497⟩,⟨Z1503,Z5162,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z5956 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R Z6604 u40 40),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z678,Z4542,(R Z7642 u94 94),Z678⟩,⟨(R Z1815 u100 100),(R (R Z5260 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R Z6075 u40 40) u70 70),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3553,(R Z6763 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z6994 u40 40) u70 70),(R u1 Z104 1)⟩,⟨(R Z940 u20 20),(R (R Z4904 u20 20) u84 84),(R Z7812 u110 110),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5541 u26 26),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z6250 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),Z4064,(R Z7138 u40 40),(R u79 Z346 79)⟩,⟨Z1366,(R (R Z5067 u20 20) u84 84),Z1366,Z1366⟩,⟨(R Z2370 u42 42),(R Z5760 u100 100),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3198 u54 54),(R (R Z6507 u40 40) u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4239 u20 20) u84 84),(R (R Z7346 u40 40) u94 94),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5191,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z5992,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,(R Z6642 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4628,Z7664,(R (R Z720 u94 94) u110 110)⟩,⟨Z1893,(R (R Z5279 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R Z6104 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R (R Z6832 u40 40) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R (R Z7023 u70 70) u110 110),Z159⟩,⟨Z1141,(R (R Z4928 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2204,(R Z5583 u26 26),Z2204,Z2204⟩,⟨Z3075,(R (R Z6307 u85 85) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z406,Z4120,(R Z7176 u82 82),Z406⟩,⟨Z1404,(R Z5110 u26 26),Z1404,Z1404⟩,⟨(R Z2478 u40 40),Z5807,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6541 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4368,(R Z7447 u85 85),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5223 u20 20) u26 26) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z6020,Z2664,Z2664⟩,⟨Z3417,Z6706,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4720,(R Z7696 u94 94),(R u79 Z744 79)⟩,⟨Z1933,(R (R Z5302 u20 20) u84 84),Z1933,Z1933⟩,⟨(R u118 Z2899 118),(R Z6142 u40 40),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3658,Z6860,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z6905 u70 70) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R (R Z4771 u20 20) u84 84),(R Z7741 u40 40),(R u15 Z766 15)⟩,⟨Z2015,Z5463,Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6188 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3914,(R Z7072 u85 85),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),Z4991,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨Z3112,Z6416,Z3112,Z3112⟩⟩,⟨⟨Z470,Z4186,(R Z7248 u82 82),Z470⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z5879 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6576 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4464,(R Z7590 u40 40),(R u79 Z646 79)⟩,⟨Z1785,(R (R Z5245 u20 20) u84 84),Z1785,Z1785⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6059 u70 70) u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3498,(R Z6744 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z6974 u70 70),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4825 u26 26),(R Z7779 u40 40),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2077 u100 100),(R (R Z5522 u26 26) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2998,(R (R Z6219 u82 82) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z309 15),Z4018,(R Z7120 u94 94),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5050,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2345 u110 110),Z5739,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6478 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4215 u20 20) u84 84) u100 100),(R (R (R Z7274 u40 40) u82 82) u110 110),(R u106 Z501 106)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5167,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),(R Z5963 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,(R Z6615 u110 110),Z3316,Z3316⟩⟩,⟨⟨Z684,(R Z4560 u100 100),Z7646,Z684⟩,⟨Z1828,(R (R Z5265 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u63 Z2808 63),(R Z6080 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,(R (R Z6786 u40 40) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7000 u70 70),(R u65 Z118 65)⟩,⟨Z962,(R Z4911 u100 100),(R (R Z7827 u40 40) u110 110),Z962⟩,⟨(R u106 Z2116 106),(R (R Z5547 u26 26) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),Z6264,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,Z4080,Z7144,Z364⟩,⟨Z1375,(R (R Z5071 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5775 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u54 54),(R (R Z6518 u94 94) u110 110),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4246 u20 20) u84 84),(R (R Z7379 u40 40) u110 110),(R u79 Z544 79)⟩,⟨(R Z1628 u24 24),(R (R Z5210 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),Z6000,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,(R Z6651 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z727 15),Z4644,(R Z7672 u40 40),(R u15 Z727 15)⟩,⟨Z1899,(R (R Z5283 u20 20) u84 84),Z1899,Z1899⟩,⟨(R (R Z2880 u40 40) u54 54),Z6124,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3619,(R Z6838 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,Z3863,(R (R Z7033 u70 70) u110 110),Z172⟩,⟨(R u88 Z1161 88),(R (R Z4933 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2214 u44 44),Z5607,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3089,(R Z6316 u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R (R Z7194 u82 82) u85 85),(R u1 Z415 1)⟩,⟨Z1421,Z5116,Z1421,Z1421⟩,⟨(R Z2504 u110 110),Z5815,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3252 127),Z6546,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4392 u26 26),(R Z7453 u85 85),(R Z591 u44 44)⟩,⟨Z1712,(R (R (R Z5227 u20 20) u26 26) u84 84),Z1712,Z1712⟩,⟨(R Z2671 u20 20),(R Z6030 u70 70),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3434,(R (R Z6714 u70 70) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),Z4732,(R Z7706 u94 94),(R u79 Z748 79)⟩,⟨Z1951,(R (R Z5306 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u88 Z2904 88),(R Z6153 u110 110),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3666,(R Z6866 u40 40),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z6880 u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4742,(R (R Z7717 u40 40) u94 94),(R u79 Z753 79)⟩,⟨Z1977,(R (R Z5311 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z6160,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3875,(R Z7045 u82 82),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4966 u26 26),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5621,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6328 u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4154,(R Z7229 u82 82),(R u65 Z434 65)⟩,⟨Z1430,Z5129,Z1430,Z1430⟩,⟨(R u49 Z2515 49),Z5856,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z6556 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4412 u26 26),(R Z7465 u85 85),(R u108 Z607 108)⟩,⟨Z1735,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1735,Z1735⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6036 u70 70) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3456,(R (R Z6724 u40 40) u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R (R Z6911 u70 70) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R (R Z4776 u20 20) u84 84),(R (R Z7750 u40 40) u110 110),(R u79 Z787 79)⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨Z2976,(R Z6195 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z262,Z3980,(R Z7103 u110 110),Z262⟩,⟨Z1268,Z5008,Z1268,Z1268⟩,⟨Z2312,(R Z5714 u100 100),Z2312,Z2312⟩,⟨(R u108 Z3117 108),Z6448,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4198 u20 20) u26 26) u84 84),(R Z7256 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1470,(R Z5154 u100 100),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z5918,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6590,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4498,(R Z7601 u110 110),(R u79 Z658 79)⟩,⟨Z1791,(R (R Z5250 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6066 u70 70),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3521,(R (R Z6753 u82 82) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z6981 u70 70),Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4850,(R Z7793 u110 110),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2083,(R Z5533 u26 26),Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R Z6230 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R Z7127 u94 94),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5059 u20 20) u26 26) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2356,Z5749,Z2356,Z2356⟩,⟨Z3175,(R Z6494 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z506,(R (R Z4224 u20 20) u84 84),(R (R Z7287 u82 82) u110 110),Z506⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5182,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5980,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3324,Z6628,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4584 u100 100),Z7654,Z690⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5271 u20 20) u84 84) u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R Z6090 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,Z6820,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R (R Z7012 u70 70) u110 110),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z4920,(R Z7850 u110 110),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5556 u26 26),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6278 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4098,(R (R Z7154 u40 40) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,Z5098,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5785 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6532 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4324,(R (R Z7430 u85 85) u110 110),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),(R (R Z5216 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2635 113),Z6008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z6670,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4688,Z7686,(R u15 Z735 15)⟩,⟨Z1918,(R (R Z5289 u20 20) u84 84),Z1918,Z1918⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6131,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3639,Z6847,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z6890 u70 70) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4756,(R (R Z7729 u94 94) u110 110),(R u15 Z759 15)⟩,⟨(R Z2002 u40 40),(R Z5422 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6172 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3880,(R Z7050 u82 82),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4973 u26 26),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 Z2275 108),Z5661,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),(R Z6347 u85 85),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R Z7235 u82 82),(R u65 Z447 65)⟩,⟨Z1439,(R Z5138 u100 100),Z1439,Z1439⟩,⟨(R u49 Z2520 49),Z5863,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),Z6566,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z612,Z4440,(R (R Z7473 u40 40) u85 85),Z612⟩,⟨(R Z1761 u100 100),(R (R (R Z5237 u20 20) u84 84) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2713 49),(R (R Z6043 u70 70) u85 85),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R Z6731 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z6925 u40 40) u70 70),(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R (R Z4782 u20 20) u84 84),Z7758,(R u79 Z791 79)⟩,⟨Z2064,(R (R Z5511 u26 26) u100 100),Z2064,Z2064⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6200 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3996 u26 26),Z7110,(R Z271 u22 22)⟩,⟨Z1285,Z5025,Z1285,Z1285⟩,⟨Z2338,Z5722,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6455,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,(R (R Z4204 u20 20) u84 84),(R Z7262 u82 82),Z491⟩,⟨(R (R Z1495 u85 85) u94 94),Z5159,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2539 113),Z5942,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),Z6599,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,Z4510,(R (R Z7636 u40 40) u94 94),Z671⟩,⟨(R Z1812 u100 100),(R (R Z5257 u20 20) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6071 u70 70),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3539,(R (R Z6757 u40 40) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R (R Z6989 u70 70) u94 94),(R u1 Z100 1)⟩,⟨Z917,Z4870,(R Z7800 u40 40),Z917⟩,⟨(R Z2105 u42 42),(R Z5538 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3010 106),Z6242,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4052,(R Z7133 u110 110),(R u79 Z341 79)⟩,⟨Z1350,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1350,Z1350⟩,⟨Z2363,(R Z5756 u100 100),Z2363,Z2363⟩,⟨Z3189,(R Z6500 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4234 u20 20) u84 84),Z7333,(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5187,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R Z5988 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R (R Z6638 u40 40) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z695,Z4608,(R Z7660 u40 40),Z695⟩,⟨Z1879,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1879,Z1879⟩,⟨(R u127 Z2846 127),(R Z6099 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3602,Z6828,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z148,Z3848,(R (R (R Z7018 u40 40) u70 70) u110 110),Z148⟩,⟨(R Z1046 u22 22),(R (R Z4925 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5577 u26 26),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3068,Z6291,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z398 88),Z4110,(R Z7167 u110 110),(R u88 Z398 88)⟩,⟨Z1394,(R (R Z5105 u26 26) u100 100),Z1394,Z1394⟩,⟨(R (R Z2475 u40 40) u44 44),Z5792,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),Z6538,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z568,Z4356,(R Z7444 u85 85),Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2655,(R Z6016 u110 110),Z2655,Z2655⟩,⟨Z3399,(R Z6692 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),Z4708,(R Z7691 u94 94),(R u15 Z741 15)⟩,⟨Z1924,(R (R Z5299 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u118 Z2896 118),Z6136,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3651,Z6855,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R (R Z6897 u70 70) u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4767,Z7735,(R u15 Z763 15)⟩,⟨Z2007,Z5455,Z2007,Z2007⟩,⟨(R u113 Z2952 113),(R Z6184 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3885,Z7067,(R u1 Z207 1)⟩,⟨(R Z1256 u26 26),(R Z4977 u26 26),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5678,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3109 108),Z6410,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z455,Z4176,(R (R (R Z7244 u82 82) u94 94) u110 110),Z455⟩,⟨(R Z1444 u84 84),Z5144,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2527 113),Z5870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6572,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4456,(R Z7578 u94 94),(R u15 Z633 15)⟩,⟨Z1774,(R (R Z5242 u20 20) u84 84),Z1774,Z1774⟩,⟨(R Z2724 u54 54),(R Z6055 u70 70),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3493,Z6739,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R (R Z6971 u70 70) u94 94),(R u1 Z42 1)⟩,⟨Z810,(R (R Z4816 u26 26) u100 100),(R Z7772 u110 110),Z810⟩,⟨Z2071,(R Z5518 u26 26),Z2071,Z2071⟩,⟨(R u106 Z2994 106),(R (R Z6207 u40 40) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4012 u100 100),Z7117,(R u15 Z302 15)⟩,⟨Z1318,Z5046,Z1318,Z1318⟩,⟨(R Z2342 u110 110),Z5728,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),Z6463,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4212 u20 20) u84 84),(R Z7269 u82 82),(R u106 Z498 106)⟩,⟨Z1504,Z5163,Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z5958,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z6607,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z679,Z4548,Z7643,Z679⟩,⟨Z1817,(R (R Z5262 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u118 (R u86 Z2799 86) 118),(R (R Z6076 u40 40) u70 70),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3555,(R Z6783 u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z6995 u70 70),(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4908,(R (R Z7819 u40 40) u110 110),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R (R Z5542 u26 26) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z6254,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R Z4068 u26 26),Z7139,Z349⟩,⟨Z1369,(R (R Z5068 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2371 u42 42),(R Z5762 u100 100),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3199 u54 54),(R (R Z6508 u40 40) u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4240 u20 20) u84 84),(R (R Z7349 u94 94) u110 110),(R u15 Z531 15)⟩,⟨Z1606,Z5192,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z5994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,(R Z6643 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z4632,Z7666,(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1894,(R (R Z5280 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u127 Z2852 127),Z6106,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R Z6833 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z7024 u70 70),(R Z162 u20 20)⟩,⟨Z1142,(R (R Z4929 u20 20) u84 84),Z1142,Z1142⟩,⟨(R Z2210 u44 44),(R Z5598 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3082,(R Z6310 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4122 u20 20) u84 84),(R (R Z7177 u82 82) u94 94),(R u1 Z408 1)⟩,⟨Z1413,(R Z5111 u26 26),Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),Z5810,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z6542 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4374 u26 26),(R (R Z7449 u85 85) u110 110),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5224 u20 20) u26 26) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,Z6026,Z2668,Z2668⟩,⟨Z3418,Z6707,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),Z4722,(R (R Z7698 u40 40) u94 94),(R u79 Z745 79)⟩,⟨Z1942,(R (R Z5303 u20 20) u84 84),Z1942,Z1942⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6143 u40 40),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3661,Z6862,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R (R (R Z6906 u70 70) u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R Z4772 u20 20) u84 84),Z7742,(R u15 Z767 15)⟩,⟨Z2024,(R Z5464 u100 100),Z2024,Z2024⟩,⟨(R u113 Z2958 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3922,(R Z7074 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1262,Z5001,Z1262,Z1262⟩,⟨Z2300,Z5706,Z2300,Z2300⟩,⟨(R u108 Z3113 108),(R Z6422 u40 40),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4188,(R Z7249 u82 82),(R Z480 u26 26)⟩,⟨Z1452,(R Z5148 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z5882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6578,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4468,Z7591,(R u79 Z647 79)⟩,⟨Z1786,(R (R Z5246 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2738 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,Z6745,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R Z6975 u40 40) u70 70),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4827,(R Z7781 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2078 u100 100),(R Z5528 u26 26),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u106 Z3001 106),(R (R Z6220 u82 82) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4020,(R (R Z7121 u40 40) u94 94),(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5051,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2347,Z5740,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6479 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,(R (R (R Z4216 u20 20) u84 84) u100 100),(R (R Z7275 u40 40) u82 82),Z502⟩,⟨(R (R Z1522 u22 22) u26 26),Z5168,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),(R Z5964 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R Z6616 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z685,(R Z4568 u100 100),(R Z7648 u110 110),Z685⟩,⟨Z1834,(R (R Z5266 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R (R Z6085 u70 70) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R (R Z6789 u85 85) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7003 u70 70),(R u65 Z126 65)⟩,⟨Z963,Z4912,(R (R Z7829 u40 40) u110 110),Z963⟩,⟨Z2135,(R (R Z5548 u26 26) u100 100),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z6267 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4084 u100 100),Z7146,(R Z375 u40 40)⟩,⟨Z1376,(R (R Z5072 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3208 118),(R (R Z6519 u94 94) u110 110),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4248 u20 20) u84 84),(R Z7380 u40 40),(R u79 Z550 79)⟩,⟨Z1629,(R (R Z5211 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z6002 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R Z6652 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R Z7674 u110 110),(R u15 Z728 15)⟩,⟨Z1901,(R (R Z5284 u20 20) u84 84),Z1901,Z1901⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6125 u94 94),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3620,Z6839,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z178,Z3864,(R Z7035 u70 70),Z178⟩,⟨(R u88 Z1162 88),(R (R Z4934 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2217 108),(R Z5611 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),(R Z6317 u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4142,(R (R (R Z7195 u40 40) u82 82) u85 85),(R u1 Z421 1)⟩,⟨Z1423,Z5118,Z1423,Z1423⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6547,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4400 u26 26),(R Z7458 u85 85),(R u108 Z600 108)⟩,⟨Z1724,(R (R (R Z5229 u20 20) u26 26) u84 84),Z1724,Z1724⟩,⟨(R Z2694 u100 100),(R Z6031 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3436,(R Z6719 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z749 79),Z4733,(R Z7709 u94 94),(R u79 Z749 79)⟩,⟨(R u118 Z1953 118),(R (R Z5307 u20 20) u84 84),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2912,(R Z6155 u110 110),Z2912,Z2912⟩,⟨Z3668,(R Z6868 u40 40),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z6882,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4749,(R (R Z7719 u94 94) u110 110),(R u79 Z754 79)⟩,⟨Z1989,(R (R Z5312 u20 20) u84 84),Z1989,Z1989⟩,⟨(R u49 Z2927 49),Z6166,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3876,(R (R Z7046 u40 40) u82 82),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1218 88),(R Z4968 u26 26),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5654,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3099,(R (R Z6335 u85 85) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z4156,(R Z7230 u82 82),(R u65 Z437 65)⟩,⟨Z1432,Z5134,Z1432,Z1432⟩,⟨(R u49 Z2516 49),Z5857,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3258 127),Z6558,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4428,(R Z7467 u85 85),(R u108 Z609 108)⟩,⟨(R Z1736 u42 42),(R (R (R Z5234 u20 20) u26 26) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6038 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3460,(R Z6725 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R (R Z6913 u70 70) u82 82) u110 110),Z35⟩,⟨(R u79 Z788 79),(R (R Z4779 u20 20) u84 84),(R Z7751 u40 40),(R u79 Z788 79)⟩,⟨Z2058,Z5505,Z2058,Z2058⟩,⟨(R Z2986 u42 42),(R Z6196 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3982 u20 20) u84 84),(R Z7107 u94 94),(R Z268 u22 22)⟩,⟨Z1274,Z5009,Z1274,Z1274⟩,⟨Z2315,(R Z5715 u100 100),Z2315,Z2315⟩,⟨Z3119,(R Z6450 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z4199 u20 20) u26 26) u84 84),(R (R Z7258 u40 40) u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1471,(R Z5155 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z5922,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6591,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4500,(R Z7619 u110 110),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z5254 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6067 u70 70),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3522,(R Z6754 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R Z6982 u70 70) u94 94),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4857,Z7795,(R (R Z887 u20 20) u22 22)⟩,⟨Z2095,(R Z5534 u26 26),Z2095,Z2095⟩,⟨Z3006,(R Z6231 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),Z4040,Z7128,(R u79 Z334 79)⟩,⟨Z1341,(R (R Z5060 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2357,Z5751,Z2357,Z2357⟩,⟨Z3177,(R Z6495 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4230 u20 20) u84 84),(R (R Z7289 u82 82) u110 110),Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5183,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5982,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3325,(R Z6630 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4588 u100 100),(R Z7656 u110 110),Z691⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5272 u20 20) u84 84) u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R Z6091 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z6822 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3842,(R Z7013 u70 70),Z139⟩,⟨Z969,(R (R Z4922 u20 20) u84 84),Z969,Z969⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5558 u26 26),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6280 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4100,(R Z7155 u40 40),(R u88 Z385 88)⟩,⟨Z1390,(R Z5102 u26 26),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5787 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6534,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z562,(R Z4332 u100 100),(R Z7431 u85 85),Z562⟩,⟨(R Z1655 u94 94),(R (R Z5217 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6013 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,Z6671,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z736 15),Z4692,(R Z7688 u94 94),(R u15 Z736 15)⟩,⟨Z1920,(R (R Z5290 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u118 Z2886 118),Z6132,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3641,Z6848,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z6891 u70 70),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4757,(R Z7731 u94 94),(R u15 Z760 15)⟩,⟨Z2003,(R Z5426 u26 26),Z2003,Z2003⟩,⟨(R u113 Z2943 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R Z7052 u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R Z4974 u26 26),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2278 108),(R Z5663 u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3106,(R Z6348 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),Z4169,(R (R Z7238 u82 82) u94 94),(R u65 Z449 65)⟩,⟨(R Z1441 u84 84),Z5139,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2524 49),Z5865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),Z6567,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z618,Z4448,(R (R Z7483 u85 85) u110 110),Z618⟩,⟨Z1765,(R (R Z5238 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z6050 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,Z6736,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R (R Z6928 u70 70) u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R (R Z4783 u20 20) u84 84),(R Z7763 u110 110),(R u79 Z792 79)⟩,⟨Z2065,(R Z5512 u26 26),Z2065,Z2065⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6203 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z272 u22 22),Z4000,(R Z7111 u40 40),(R Z272 u22 22)⟩,⟨Z1286,Z5042,Z1286,Z1286⟩,⟨Z2339,Z5723,Z2339,Z2339⟩,⟨(R u63 Z3138 63),Z6456,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4206 u20 20) u84 84),(R (R Z7265 u40 40) u82 82),(R u106 Z492 106)⟩,⟨(R Z1496 u94 94),Z5160,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2540 113),(R Z5954 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z6600,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z676,Z4518,(R (R Z7639 u94 94) u110 110),Z676⟩,⟨(R Z1813 u100 100),(R (R (R Z5258 u20 20) u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u86 Z2795 86) 118),(R Z6072 u70 70),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3540,(R (R Z6760 u82 82) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R (R Z6991 u70 70) u94 94),(R u1 Z101 1)⟩,⟨Z934,Z4872,(R Z7802 u40 40),Z934⟩,⟨(R Z2107 u42 42),(R Z5539 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3011 106),Z6244,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4054 u20 20) u84 84),Z7134,(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5064 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2364,(R Z5757 u100 100),Z2364,Z2364⟩,⟨Z3190,(R Z6503 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4236 u20 20) u84 84),(R Z7336 u40 40),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5188,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z5990,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3335,(R (R Z6639 u40 40) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4616,Z7661,(R (R Z718 u70 70) u94 94)⟩,⟨Z1880,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1880,Z1880⟩,⟨(R u127 Z2847 127),(R Z6100 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R Z6829 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z150,Z3849,(R (R Z7019 u40 40) u70 70),Z150⟩,⟨(R Z1048 u22 22),(R (R Z4926 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z5578 u26 26),Z2189,Z2189⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨(R u88 Z399 88),Z4112,(R Z7169 u110 110),(R u88 Z399 88)⟩,⟨Z1400,(R Z5106 u26 26),Z1400,Z1400⟩,⟨(R (R Z2476 u40 40) u44 44),Z5802,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3245 63),Z6539,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z576,Z4360,(R Z7445 u85 85),Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6018,Z2658,Z2658⟩,⟨Z3412,(R Z6699 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),Z4712,(R (R Z7693 u94 94) u110 110),(R u79 Z742 79)⟩,⟨Z1929,(R (R Z5300 u20 20) u84 84),Z1929,Z1929⟩,⟨(R u118 Z2897 118),Z6139,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3652,Z6857,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z6898 u70 70),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z4769 u20 20) u84 84),(R Z7737 u110 110),(R u15 Z764 15)⟩,⟨Z2009,Z5460,Z2009,Z2009⟩,⟨(R u113 Z2953 113),(R Z6186 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7070 u85 85),(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),Z4980,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2287 108),Z5679,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3110,Z6412,Z3110,Z3110⟩⟩,⟨⟨Z459,Z4180,(R (R Z7245 u82 82) u94 94),Z459⟩,⟨(R Z1445 u84 84),Z5145,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2528 113),Z5872,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6574 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R Z7585 u94 94),(R u15 Z634 15)⟩,⟨Z1782,(R (R Z5243 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6056 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3495,Z6740,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R Z6972 u70 70),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4817 u26 26),Z7773,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2072,(R Z5519 u26 26),Z2072,Z2072⟩,⟨Z2995,(R (R Z6208 u40 40) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z305 15),Z4014,(R Z7118 u94 94),(R u15 Z305 15)⟩,⟨Z1324,Z5047,Z1324,Z1324⟩,⟨(R Z2343 u110 110),Z5729,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6466 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z499,(R (R (R Z4213 u20 20) u84 84) u100 100),(R Z7271 u82 82),Z499⟩,⟨Z1510,Z5164,Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z5960,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),Z6608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z682,Z4550,Z7644,Z682⟩,⟨Z1821,(R (R Z5263 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u118 Z2800 118),(R Z6078 u70 70),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3557,(R Z6784 u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3808,(R (R Z6997 u70 70) u110 110),(R u65 Z116 65)⟩,⟨Z960,Z4909,(R Z7820 u40 40),Z960⟩,⟨(R u106 Z2113 106),(R (R Z5543 u26 26) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),Z6256,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,Z4072,(R Z7141 u110 110),Z353⟩,⟨Z1370,(R (R Z5069 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2401,(R Z5763 u100 100),Z2401,Z2401⟩,⟨Z3200,(R Z6510 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4242 u20 20) u84 84),(R Z7355 u40 40),(R u79 Z539 79)⟩,⟨Z1619,(R (R (R Z5208 u20 20) u26 26) u84 84),Z1619,Z1619⟩,⟨(R u113 Z2621 113),Z5996,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R Z6644 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z4636,(R (R Z7669 u40 40) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1896,(R (R Z5281 u20 20) u84 84),Z1896,Z1896⟩,⟨Z2855,Z6108,Z2855,Z2855⟩,⟨Z3617,(R (R Z6835 u94 94) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z7026 u70 70),(R Z164 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z4931 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),Z5602,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3084,(R Z6311 u85 85),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4124 u20 20) u84 84),(R (R Z7181 u40 40) u82 82),(R u1 Z411 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5112 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u108 Z2497 108),Z5811,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3250 127),(R Z6543 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4380 u26 26),(R Z7450 u85 85),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5225 u20 20) u26 26) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z6027,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,Z6708,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),Z4724,(R Z7702 u94 94),(R u79 Z746 79)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z5304 u20 20) u84 84),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u118 (R u88 Z2901 88) 118),(R Z6144 u40 40),(R u118 (R u88 Z2901 88) 118),(R u118 (R u88 Z2901 88) 118)⟩,⟨Z3663,(R Z6863 u40 40),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z6907 u70 70) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4773 u20 20) u84 84),(R Z7744 u110 110),(R u15 Z768 15)⟩,⟨Z2025,Z5477,Z2025,Z2025⟩,⟨Z2961,(R (R Z6191 u82 82) u94 94),Z2961,Z2961⟩⟩,⟨⟨Z249,Z3942,(R (R Z7078 u85 85) u110 110),Z249⟩,⟨Z1264,(R Z5002 u100 100),Z1264,Z1264⟩,⟨Z2302,Z5707,Z2302,Z2302⟩,⟨(R u108 Z3114 108),(R Z6436 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4194 u20 20) u84 84),(R (R Z7250 u40 40) u82 82),(R Z481 u42 42)⟩,⟨Z1455,(R Z5149 u100 100),Z1455,Z1455⟩,⟨(R u113 Z2532 113),Z5890,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z6580,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R Z7593 u110 110),(R u79 Z648 79)⟩,⟨Z1787,(R (R Z5247 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z6062 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,Z6747,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z6976 u70 70),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4836,(R Z7783 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2079 u100 100),(R Z5529 u26 26),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3002,(R Z6222 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R Z7122 u94 94),(R u15 Z318 15)⟩,⟨(R Z1337 u94 94),Z5052,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2350,Z5742,Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R Z6480 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4218 u20 20) u84 84),(R (R Z7277 u40 40) u82 82),(R u106 Z503 106)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5171,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5968,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3318,Z6618,Z3318,Z3318⟩⟩,⟨⟨Z686,(R Z4572 u100 100),Z7649,Z686⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5267 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R (R Z6086 u70 70) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R Z6790 u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7006 u70 70),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),Z4916,(R Z7831 u40 40),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5550 u26 26) u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6268 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4086,(R Z7148 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,Z5091,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5781 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u118 Z3214 118),(R (R Z6520 u94 94) u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4250 u20 20) u84 84),(R Z7415 u85 85),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5212 u20 20) u84 84) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6003 u40 40),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z6659 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z730 15),Z4676,Z7675,(R u15 Z730 15)⟩,⟨Z1906,(R (R Z5286 u20 20) u84 84),Z1906,Z1906⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6126 u94 94),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3632,(R Z6841 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R (R Z7038 u82 82) u85 85),(R Z188 u84 84)⟩,⟨(R Z1181 u85 85),(R (R Z4935 u20 20) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 Z2223 108),(R Z5613 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),(R Z6319 u85 85),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),Z4144,(R (R Z7216 u82 82) u94 94),(R u1 Z423 1)⟩,⟨Z1424,Z5123,Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z5825,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6548,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4406 u26 26),(R (R Z7461 u40 40) u85 85),(R u108 Z601 108)⟩,⟨Z1725,(R (R (R Z5230 u20 20) u26 26) u84 84),Z1725,Z1725⟩,⟨(R Z2695 u84 84),(R Z6032 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3437,(R (R Z6720 u70 70) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4734 u20 20) u84 84),(R (R Z7712 u40 40) u94 94),(R u79 Z750 79)⟩,⟨(R u118 Z1956 118),(R (R Z5308 u20 20) u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2914 49),(R Z6156 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3670,(R Z6870 u110 110),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32919 ok32919)
