import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067577) (lf 1044926379994693668) (lf 57349)) (node (lf 270351) (lf 1335368) (lf 270351) (lf 270351)) (node (lf 47833655336967) (lf 95662612480046) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541666230281) (lf 3490079) (lf 9002920926362240368678) (lf 22541666230281)) (node (lf 26940786663461) (lf 119856431841296) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165199) (lf 131956428636256) (lf 13893165199) (lf 13893165199)) (node (lf 13429734148749317144652) (lf 9002677715489687502856) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222795) (lf 3162443) (lf 108863597101106) (lf 11745222795)) (node (lf 131403384971431) (lf 119852807847960) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 8265096221399022469198) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867109) (lf 111059801817096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 963870385950048390) (lf 3309941) (lf 134156257230956) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 95668786282536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 14966489108) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 8117477196528920117260) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597575) (lf 3162371) (lf 12348489764) (lf 1597575)) (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 136351656640566) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 14966931530) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885787659) (lf 3244331) (lf 107763548586026) (lf 2885787659)) (node (lf 31339370061833) (lf 7896134284241535614992) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026200147) (lf 1135009369000869946) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 747672308155727880) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 3277139) (lf 134152767569976) (lf 9731956873)) (node (lf 1466419) (lf 9150341751067296202780) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 9298276022413756923988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135043461982863572) (lf 666609713080860684) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361555) (lf 3506557) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 122610311200804) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68726792364093) (lf 909808493555646484) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 990902974870536228) (lf 4630814725)) (node (lf 303139) (lf 1008923975214694486) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 14630469704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803301) (lf 15838576735) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3408183) (lf 1098981670956531760) (lf 1155085)) (node (lf 58827831894059) (lf 981870486713761816) (lf 58827831894059) (lf 58827831894059)) (node (lf 133604958691475) (lf 1008922871206674504) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856946225) (lf 882780298319101960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 3342685) (lf 120959433146436) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 122604673695752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 909804095509135372) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 1597464) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685090977) (lf 963862685006004264) (lf 12685090977) (lf 12685090977)) (node (lf 1990885) (lf 122608163455024) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 1062930883168043028) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 882796790993518630) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 6862945479326081286160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 123159127523406) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 8559919828922833928200) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279629) (lf 3227973) (lf 1098989367538040880) (lf 10537279629)) (node (lf 15839232170) (lf 622616) (lf 15839232170) (lf 15839232170)) (node (lf 51132995510293) (lf 1008922871206674508) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679251) (lf 9002839845076273135624) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558702747794) (lf 3309929) (lf 115462277578826) (lf 116558702747794)) (node (lf 31339772715033) (lf 1134992876326453276) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 765688908842614796) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 1062926485121531916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682645) (lf 107213658619944) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004418177570586674) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 115458653700116) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658034785) (lf 11408850980) (lf 90119)) (node (lf 778267) (lf 1335372) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 8265069182209072152622) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663))) (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 129753513033766) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 138548129792016) (lf 31339370061863) (lf 31339370061863)) (node (lf 15101190289) (lf 138554572243056) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091627) (lf 801715503818375176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 3342667) (lf 8707908135768241799218) (lf 13892968591)) (node (lf 130853629149326) (lf 1008919572671741976) (lf 130853629149326) (lf 130853629149326)) (node (lf 12618104422856248672278) (lf 8265105228598277226574) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724918087124272316500) (lf 115457848393736) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 84626873552489231146975240) (lf 3408249) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 9297942731852075089960) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 122607492284452) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 120955675049996) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1044938474622779428) (lf 1597587)) (node (lf 2214830105) (lf 16643981379) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857281687620) (lf 113262180548666) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66527500738633) (lf 1062972121162809418) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033385995) (lf 3178801) (lf 9003074050948594499626) (lf 5033385995)) (node (lf 89462576903014139050622984) (lf 8265105194513416765456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033618214931) (lf 113254932774984) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 91268592222216) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3424599) (lf 111063291478076) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 100066027552796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 8855446079352376918102) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 837761894768394280) (lf 12685107357) (lf 12685107357)) (node (lf 1585337444088922144) (lf 1004413778718703654) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672121417788) (lf 1098959680723779604) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 14093533220) (lf 10000375941)) (node (lf 1368227) (lf 756683904919994384) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 16912449608) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 1062970465587028060) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42332338626565) (lf 3277113) (lf 1044942872669356080) (lf 42332338626565)) (node (lf 12550791339) (lf 837761893560287256) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 981902372551442504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992432) (lf 9127198728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 8560280149878373056580) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 963856087936204828) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 945830694914506760) (lf 68725987057755) (lf 68725987057755)) (node (lf 9150697582724241866934) (lf 1062926485121433612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 10469531676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750106329248) (lf 1116985074618302504) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990887) (lf 108858027065392) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 103364025614356) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 1044926379994775590) (lf 11208351879)) (node (lf 127005338443943) (lf 8264898028930557345808) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458639373) (lf 117661971955796) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 6124985639985762959368) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 3162439) (lf 15570108464) (lf 1140973579)) (node (lf 15839232140) (lf 15033171992) (lf 15839232140) (lf 15839232140)) (node (lf 134705007206611) (lf 1008923970718318668) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896691) (lf 8560136001704948105224) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 3260781) (lf 134153975529546) (lf 1237015)) (node (lf 1405189058262908968) (lf 8265096193911231774748) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725718491165) (lf 9396019212) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410315284712) (lf 7231952416195958210572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386137229) (lf 1080956280485314600) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 9298275998224501112872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 12348547128) (lf 7315693605) (lf 7315693605)) (node (lf 2105595) (lf 134150351650836) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 393252) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 13825065027) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 12214403126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454789) (lf 3162407) (lf 9003074048749571244070) (lf 92918464454789)) (node (lf 57728185999399) (lf 927820693310603280) (lf 57728185999399) (lf 57728185999399)) (node (lf 15034073232) (lf 1116992771199664182) (lf 15034073232) (lf 15034073232)) (node (lf 16175177957) (lf 891787497707962376) (lf 16175177957) (lf 16175177957))) (node (node (lf 26939175854089) (lf 3408207) (lf 8707746009480191049784) (lf 26939175854089)) (node (lf 62125695688745) (lf 1135026961187029016) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 8043744303011894837332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320661) (lf 127552476479496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 11274911784) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 122608700391460) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 8707854071681992327180) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 13153894436) (lf 1409359877)) (node (lf 6509830169) (lf 123156241842248) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1004423677276291154) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 3309873) (lf 1044932977064558640) (lf 11476770955)) (node (lf 128104447402121) (lf 8855446040869469945872) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 123151745384520) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 765686706665242632) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422773267) (lf 3359067) (lf 8560280145480326545468) (lf 3422773267)) (node (lf 837769598262853778) (lf 113260167282716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 9298276025712291807322) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 3539327) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 927833887450136616) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1004423674323501094) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 8707628896098669903892) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1105927) (lf 3440913) (lf 15838576676) (lf 1105927)) (node (lf 1315106069458231330) (lf 981863889643962384) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1053962173398212802) (lf 14630469708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465768) (lf 6124949611188743929864) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9887797112474236461066) (lf 3440955) (lf 13288128560) (lf 9887797112474236461066)) (node (lf 15772115115) (lf 1008898681950502936) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 1008926169741606984) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1098953083654111240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944596496389) (lf 3539297) (lf 9003074065242245660740) (lf 15944596496389)) (node (lf 100617327796375) (lf 1134992876326420508) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 14966390792) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445950943288) (lf 93467883945996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86322065875085) (lf 1008913529384468508) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 8043735271623384268840) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 122609640030256) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601103884) (lf 138552693194836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3293511) (lf 1062970465587003440) (lf 5301723147)) (node (lf 61026184060971) (lf 100060390408216) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470319253) (lf 1117012562409111628) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 8117450172732132589576) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 3408241) (lf 127557442535506) (lf 5838675991)) (node (lf 136901614297257) (lf 8265105201110486532124) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 81370236092436) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315186360) (lf 103363488743436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6936696433977169445004) (lf 11677491246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 116561454579844) (lf 11677564974) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906709733) (lf 909830485197799484) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 9003074038853966594068) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 134148203610148) (lf 1597573)) (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 117659958689846) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368171745412) (lf 3424553) (lf 990885382684278826) (lf 92368171745412)) (node (lf 57727649128485) (lf 981863889644388368) (lf 57727649128485) (lf 57727649128485)) (node (lf 16107962512) (lf 8265123229802647207990) (lf 16107962512) (lf 16107962512)) (node (lf 1957999) (lf 990866690986508296) (lf 1957999) (lf 1957999))) (node (node (lf 10035244966473436872716) (lf 3539279) (lf 115461069619256) (lf 10035244966473436872716)) (node (lf 1369155862660497448) (lf 756690504137375772) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9076798001593970114710) (lf 9150566961834990714964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 9003001974662858768392) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 3391869) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486450858) (lf 119858042454056) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 81367081975828) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3408135) (lf 1098986069003108388) (lf 2483134469)) (node (lf 15100813469) (lf 131952334995532) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 622664) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751456828358694338600) (lf 14764728412) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3277107) (lf 1062950674377408560) (lf 11476885643)) (node (lf 127554691580040) (lf 10469212184) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092925651) (lf 963883575726948424) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3178845) (lf 8117477227315245695044) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 123155772080156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 747674506507878412) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025421) (lf 13087408144) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 1116985074618269736) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 945849386612178986) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 909808493555744788) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 1062977062656868388) (lf 2617368583)) (node (lf 1368103) (lf 702640711807500304) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 16912449612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 7305541231908302716936) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3350935) (lf 13556596784) (lf 9731940491)) (node (lf 15906349227) (lf 927837185984806936) (lf 15906349227) (lf 15906349227)) (node (lf 64327135158341) (lf 981897974504865868) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952557) (lf 7231952413996934955016) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525670547) (lf 3309923) (lf 127556637229126) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 981870486714155036) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057749) (lf 666609717040283660) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710125199416) (lf 909804095509233676) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572230797) (lf 13087604776) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 127550328922160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 9002902902068126203924) (lf 1056863) (lf 1056863)))) (node (node (node (lf 22541129293831) (lf 3359007) (lf 108862791794726) (lf 22541129293831)) (node (lf 8486285992611741450374) (lf 9664299024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 138552827412566) (lf 13893198023) (lf 13893198023)) (node (lf 68726792478797) (lf 81372987424776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 3424585) (lf 1099008059235991600) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 116553870278680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 1135030259721961548) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 7453376393276635529224) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 3506545) (lf 129757136912476) (lf 14429642899)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 891794096455729172) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615723) (lf 8560172032700990390284) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 123156980039726) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 909818389160312868) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 90117) (lf 8658067569) (lf 1062940778772611108) (lf 90117)) (node (lf 778273) (lf 589891) (lf 778273) (lf 778273)) (node (lf 56629748359175) (lf 927837185985019950) (lf 56629748359175) (lf 56629748359175)) (node (lf 7047274567) (lf 13154115652) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133852274697) (lf 3522847) (lf 8560235097389424853030) (lf 40133852274697)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 136354475212896) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408012) (lf 747672307484622856) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706443) (lf 3244363) (lf 7748542335944778924082) (lf 13892706443)) (node (lf 131403384938639) (lf 123151745384472) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 9150539936938691559502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 8560199052099731406856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 3342709) (lf 8707908158857985982556) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 783718698971414568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520916) (lf 990873288258060308) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 8707773006888699510796) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3187075) (lf 990893079265738788) (lf 1204363)) (node (lf 1826959) (lf 16107044931) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 138550679928886) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 990902975072010314) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033271307) (lf 3309867) (lf 120957688315946) (lf 5033271307)) (node (lf 57728186064937) (lf 8265069165716397735952) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033483997203) (lf 8265105217603160948794) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449927727) (lf 6789149491433807593480) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3293523) (lf 107764756545596) (lf 9731940489)) (node (lf 32439284424723) (lf 9297915703657241051164) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1117027414004498644) (lf 6272559594774731063308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361547) (lf 3539325) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 819747495990444072) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457348640) (lf 122606686961702) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672658419804) (lf 9932406804) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 1044946171204288548) (lf 9463472261)) (node (lf 319523) (lf 1008926174237950042) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 15033172040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 15839518828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559947) (lf 3424567) (lf 909834881834975280) (lf 15944059559947)) (node (lf 10994736881380318601250) (lf 1008892084880637976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 1080980466318344264) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695729) (lf 891787497708060680) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 3318163) (lf 127556503011396) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 85767007830044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 882780300131205128) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 9395535884) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 756694358065217564) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248526521) (lf 981877083783921704) (lf 17248526521) (lf 17248526521)) (node (lf 1876163) (lf 107756703440944) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 1098959680723877908) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 891803990382477350) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 756683907067609104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 131955220676686) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246853) (lf 3260741) (lf 14093533232) (lf 10537246853)) (node (lf 15839084684) (lf 13825064984) (lf 15839084684) (lf 15839084684)) (node (lf 64327672045589) (lf 1080980466318344268) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 7453331357280361742344) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558232961156) (lf 3342697) (lf 120959835799626) (lf 116558232961156)) (node (lf 66524279136297) (lf 7896134290838605381660) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 1004410478438940684) (lf 68725718556749) (lf 68725718556749)) (node (lf 141303956283577) (lf 1098955282677366796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638221) (lf 927848736896958504) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 9150593959243499175976) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 11946156082) (lf 7047258149) (lf 7047258149)) (node (lf 974943) (lf 120956211920916) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155655) (lf 8657969249) (lf 97859890708516) (lf 155655)) (node (lf 188431) (lf 622659) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 9150593962542034059310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 1062957271447494724) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 8560280133385698639910) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 8264961079325340647440) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174932113) (lf 138555109113976) (lf 16174932113) (lf 16174932113)) (node (lf 16175177963) (lf 828737101985251336) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600842263877932630150) (lf 3391821) (lf 103366441533496) (lf 7600842263877932630150)) (node (lf 130853629116558) (lf 981901273039798296) (lf 130853629116558) (lf 130853629116558)) (node (lf 12618104422856248573974) (lf 8265123242996786741326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936101522781798484) (lf 8560235080896750436360) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330320810210796666888) (lf 3424633) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 100066832859176) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135028616763703452) (lf 103360468844580) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315707) (lf 127552744914956) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 891820483057057828) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (node (lf 1477220814650114056) (lf 116560715481146) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66527500738601) (lf 14093639762) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033517067) (lf 3211569) (lf 882803388063301680) (lf 5033517067)) (node (lf 89464347826474012186542088) (lf 8855401004873196158992) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 63228026183699) (lf 116553870311496) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194343) (lf 8117315064743311228936) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3473751) (lf 120958896275516) (lf 1204243)) (node (lf 11289920815357025861650) (lf 102265050841116) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 9298167937122211463254) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 3441023) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 7822257249148155150376) (lf 16980091067) (lf 16980091067)) (node (lf 17248821469) (lf 945847187588923430) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792886373586534460) (lf 747678905225494548) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 1044950569250865188) (lf 13221601413)) (node (lf 1400995) (lf 9663873040) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 13825065036) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 1099000919389798492) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42333143965709) (lf 3309881) (lf 1062957271447273520) (lf 42333143965709)) (node (lf 11745452171) (lf 92363808899096) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 1008923970718318664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242032) (lf 990866690986606600) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1220629) (lf 3473761) (lf 8707854102468317904964) (lf 1220629)) (node (lf 135802102669491) (lf 981870486714122268) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1004418174752014344) (lf 53332555816989) (lf 53332555816989)) (node (lf 2039929) (lf 1098955282677268492) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 13087506460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17181409440) (lf 1134999473396219944) (lf 17181409440) (lf 17181409440)) (node (lf 1892547) (lf 111057050353712) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 7305793440084505690132) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 1062940778772693030) (lf 13355835527)) (node (lf 100616656707719) (lf 8855193839290336739344) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 119860995244116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3211591) (lf 15838576688) (lf 1140973575)) (node (lf 1433647) (lf 16107044888) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 1080981565829988428) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846332147) (lf 9002857859474782650376) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 3342701) (lf 8707854105766852788298) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 9150539909450900865052) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 105181121531399715726983244) (lf 14966423564) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445854497302812360888) (lf 7453313345080875483148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 100067235512366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 12348809272) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 8560280123490093989908) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 2105597) (lf 120952453464100) (lf 1138821)) (node (lf 1319067) (lf 14227767331) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 12214435894) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3211559) (lf 882798990016774186) (lf 756683911430455428)) (node (lf 57727112241161) (lf 954842291477479440) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107815056) (lf 954863182198439990) (lf 16107815056) (lf 16107815056)) (node (lf 16980517101) (lf 909801896485879816) (lf 16980517101) (lf 16980517101))) (node (node (lf 26939175837705) (lf 3440975) (lf 108863999754296) (lf 26939175837705)) (node (lf 62125695688721) (lf 1117015860944044056) (lf 62125695688721) (lf 62125695688721)) (node (lf 999917328870719638) (lf 8265105231896812109908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 129751499767816) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 113260972589096) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 111057050353700) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 9003001976861882023948) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 990899676335603748) (lf 2483101701)) (node (lf 6509830161) (lf 131952334995528) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 131953878499386) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 1044950569250971730) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3326257) (lf 882806686598234160) (lf 13624254603)) (node (lf 128105521160329) (lf 9298239956233342550032) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020455122562727954) (lf 131948912148552) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 3391835) (lf 108864805060676) (lf 5570256915)) (node (lf 1089973376620322978) (lf 116558702215196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 9150666047623862812768) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 8117234002149041668108) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 9663963152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548445) (lf 954855485617012776) (lf 1548445) (lf 1548445)) (node (lf 876645) (lf 93464864096298) (lf 876645) (lf 876645)) (node (lf 139105067180253) (lf 846758097833033748) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 16375513124) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 6198808649475800924176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 15033172044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621449384) (lf 630578717843881992) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887797112474035109892) (lf 3506491) (lf 990900775847247920) (lf 9887797112474035109892)) (node (lf 15771984011) (lf 1080956277062172696) (lf 15771984011) (lf 15771984011)) (node (lf 51132995625029) (lf 1080987063388209224) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194349) (lf 7453286321284087955464) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 3162467) (lf 111063962566726) (lf 46731190542357)) (node (lf 135801968418983) (lf 927827290380402716) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 990866691188293640) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872528070710259515448) (lf 828739301008605196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 11274616867) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 778288) (lf 1925283) (lf 1925283)) (node (lf 9445872510601273245884) (lf 7453376399873705295892) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 100065222246416) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239495) (lf 3342663) (lf 1098999263142838320) (lf 3154239495)) (node (lf 26941189316623) (lf 102259682131992) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 1135026961187029068) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 3441009) (lf 129756465823826) (lf 5838659591)) (node (lf 16711622825) (lf 8855401011470265925660) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 747678908379611156) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410180968632) (lf 7453367388276404027404) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117288054694580748428) (lf 13087653934) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 113261375242286) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443580645) (lf 12617244732) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 91262686642212) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138823) (lf 17248952545) (lf 882803388063301668) (lf 1138823)) (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 119858981978166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532038) (lf 3522857) (lf 1062942977795948586) (lf 92368641532038)) (node (lf 31338833158153) (lf 1008885487811264528) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 102259682246714) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 1044909887320260616) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035244966473436872712) (lf 3162451) (lf 120958627840056) (lf 10035244966473436872712)) (node (lf 11216124826914795094032) (lf 756690504405811228) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 139104664461525) (lf 8707908112678497615880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 3416479) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486450842) (lf 123156577386536) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827031) (lf 778276) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 801722100888141844) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3457287) (lf 13288128548) (lf 4630618117)) (node (lf 1319057) (lf 981901280086278228) (lf 1319057) (lf 1319057)) (node (lf 50032947060747) (lf 13825065032) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803303) (lf 14967079004) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3309875) (lf 12616958000) (lf 13624369291)) (node (lf 1044936279962468488) (lf 85766739034136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 981897974504865864) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 801715503818473480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3244381) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 630578720997998600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 76969035464716) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 286744) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 1134999473396187176) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 11409285162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719037) (lf 9932505108) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 1099005860212703268) (lf 4764852231)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 116562057658446) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 7453115184498247565320) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3547567) (lf 990902974870536240) (lf 10537246859)) (node (lf 15906201741) (lf 12214255640) (lf 15906201741) (lf 15906201741)) (node (lf 46734814781461) (lf 1008919572671742028) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952553) (lf 101164197019656) (lf 17248952553) (lf 17248952553))) (node (node (lf 117108525670533) (lf 3342691) (lf 129755660517446) (lf 117108525670533)) (node (lf 1107986675685179542) (lf 1008892084881031196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555767837) (lf 76972189581324) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554793) (lf 9395634188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730843) (lf 837761900606865448) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 8855401018067335692328) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 129757338239024) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 111060607123476) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133315338247) (lf 3408159) (lf 8560181054193896308774) (lf 40133315338247)) (node (lf 8486322021408760414342) (lf 113259361976336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 123159932829786) (lf 16040714443) (lf 16040714443)) (node (lf 62129722662989) (lf 8117233999950018412552) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956871) (lf 3457353) (lf 101167015591986) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 119852807815192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 1117024657037197388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 108860778528776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 3539313) (lf 134155183489116) (lf 12282159239)) (node (lf 33539064487963) (lf 8855446047466539712540) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766813) (lf 909808494965243924) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 8707745985290935238668) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 12482797626) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630151028807) (lf 131953073193006) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 945847186716147748) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067553) (lf 1098969576328445988) (lf 155653)) (node (lf 221207) (lf 1597512) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 963865983540854830) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926016521) (lf 3178789) (lf 120957419880486) (lf 40134926016521)) (node (lf 22542605918217) (lf 131951059927056) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 138553498501216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590604) (lf 765686706262540296) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745222791) (lf 3260747) (lf 9002920932959310135346) (lf 11745222791)) (node (lf 96218677297294) (lf 138546787221528) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269653250196) (lf 9298113889528636407886) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389332) (lf 8707773004689676255240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 18143619751945) (lf 3252619) (lf 9003056064037875679324) (lf 18143619751945)) (node (lf 103916399648939) (lf 783718699239850024) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 93464864047140) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599003) (lf 9002920912068589207564) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1044936275599491108) (lf 1335435)) (node (lf 999887088542466190) (lf 16643981347) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57729259986953) (lf 12482838586) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 1004423676739420234) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885804043) (lf 3326251) (lf 127554758180906) (lf 2885804043)) (node (lf 57727649128457) (lf 9298113855443775946768) (lf 57727649128457) (lf 57727649128457)) (node (lf 63227623530515) (lf 8265123232001670463546) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449731119) (lf 7231871349203642138632) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3342675) (lf 8560172059089269456956) (lf 10805715085)) (node (lf 63225878470707) (lf 95667980976156) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 8855419057754612645974) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135041812513980628) (lf 666609713886167052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550643867) (lf 3359103) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 819747496258879528) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 1044916484390027284) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 1062960569982205988) (lf 10000343173)) (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 16107044936) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835899561) (lf 16375513183) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42332338626571) (lf 3506487) (lf 13153894448) (lf 42332338626571)) (node (lf 10994736874783047434250) (lf 1134992876326060056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 1117009263874179144) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926084186161) (lf 909801896485978120) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161240211) (lf 3375457) (lf 129755526299716) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 927827290380369948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 990868890009763852) (lf 16577781943) (lf 16577781943))) (node (node (lf 85835946946058649289785356) (lf 10469269532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12617973920) (lf 1008898681950797864) (lf 12617973920) (lf 12617973920)) (node (lf 1876131) (lf 107758515421232) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 97866467393556) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 11140464678) (lf 11208302727)) (node (lf 100617059377319) (lf 756683907336044560) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 136353267253326) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 9002641686692668473352) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3293509) (lf 1098993765584617520) (lf 702640716170477700)) (node (lf 129754989936780) (lf 14227767320) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327135043605) (lf 1135023662652096588) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332403) (lf 103363220307976) (lf 8255332403) (lf 8255332403))) (node (node (lf 954848892909928580) (lf 3178861) (lf 127556905664586) (lf 954848892909928580)) (node (lf 66524279136281) (lf 8265069172313467502620) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 891789698409218060) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905641238713) (lf 7748434228663000907788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682637) (lf 963877533915988008) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904130) (lf 9298167911833444024360) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 14966734898) (lf 7852630117) (lf 7852630117)) (node (lf 909407) (lf 127553281785876) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155659) (lf 17249050873) (lf 101158828245028) (lf 155659)) (node (lf 778263) (lf 1597516) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 9298239972726016966702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 8707908129171172032550) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 837748700628860944) (lf 57727649128487) (lf 57727649128487)) (node (lf 16175079569) (lf 100060658991158) (lf 16175079569) (lf 16175079569)) (node (lf 16980484331) (lf 846751500763168776) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187857) (lf 3539277) (lf 7453367412465659838520) (lf 1187857)) (node (lf 1071952929991475342) (lf 1008926169741606936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 8855446074954330406990) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566740) (lf 9002956938666584981512) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393243) (lf 102265856147496) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232471708) (lf 122608163455012) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846250203) (lf 129751768203276) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3293443) (lf 909834881834975268) (lf 1089541)) (node (lf 6509830173) (lf 16913031292) (lf 6509830173) (lf 6509830173)) (node (lf 1477237857281687560) (lf 117660227125306) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66528037642313) (lf 14966997074) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3244337) (lf 11945787440) (lf 9597722763)) (node (lf 101716168335497) (lf 9298122862643030704144) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 117653516157000) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 8560036922513145774088) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3490135) (lf 127555966140476) (lf 3422724115)) (node (lf 102816619585683) (lf 10469572636) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 8855446081551400173658) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 3473791) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 9150422822457658785832) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 11140849702) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245805) (lf 91269397528596) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221666949) (lf 3375377) (lf 14764703780) (lf 13221666949)) (node (lf 1466531) (lf 79169937670160) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 14227767372) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080992019110461608) (lf 5460866824533992112136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 1098986069003108400) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 92364077334552) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 1080981565829988424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209264) (lf 1044909887320358920) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 15944596496403) (lf 3490145) (lf 8707908145663846449220) (lf 15944596496403)) (node (lf 101717107859607) (lf 1008892084880998428) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294605) (lf 9127321608) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926621122665) (lf 91268860657676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663780156267462668) (lf 954870333855924252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181376672) (lf 7822347321140702724136) (lf 17181376672) (lf 17181376672)) (node (lf 1892515) (lf 122609103093808) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 107762072190996) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 1098969576328527910) (lf 11208417415)) (node (lf 127005875314855) (lf 9297915697060171284496) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625468941) (lf 123159530176596) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250187) (lf 666607514862911496) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3227975) (lf 16375513136) (lf 3154255887)) (node (lf 26941189349415) (lf 16643981336) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319301) (lf 1135024762163740748) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 7453367386077380771848) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910023) (lf 3211631) (lf 8707908148962381332554) (lf 1677910023)) (node (lf 12416639145) (lf 9298113862040845713436) (lf 12416639145) (lf 12416639145)) (node (lf 105180088500219139439820828) (lf 1044912086343999500) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153058410315284664) (lf 101164465455116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 11677319203) (lf 121508719730837) (lf 121508719730837)) (node (lf 125908377182341) (lf 102266258800686) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 14966784056) (lf 7852564517) (lf 7852564517)) (node (lf 2105583) (lf 8707908119275567382548) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 127550328537124) (lf 1204357)) (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 113261912113206) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 13288333382) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174032212100) (lf 3309863) (lf 909820588183650346) (lf 79174032212100)) (node (lf 31339370061861) (lf 1008885487811231760) (lf 31339370061861) (lf 31339370061861)) (node (lf 131956429406352) (lf 1008906378532192310) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980484325) (lf 945830694041714696) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035172900632860393480) (lf 3457359) (lf 111063023042616) (lf 10035172900632860393480)) (node (lf 62125695639569) (lf 1135030259721961496) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951382) (lf 9298122900026426048596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028069) (lf 134149546344456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 116559507521576) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 122609103093796) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 1044942872669356068) (lf 4630585349)) (node (lf 10805813393) (lf 116561319460940) (lf 10805813393) (lf 10805813393)) (node (lf 58829174317131) (lf 136351925076026) (lf 58829174317131) (lf 58829174317131)) (node (lf 108807751488355205487820840) (lf 1062964968028889170) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3162419) (lf 12348489776) (lf 11476787339)) (node (lf 101166412513416) (lf 756690501989793816) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222074355730) (lf 136347495530568) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3490139) (lf 9002902928456405270596) (lf 5570453523)) (node (lf 1089971177395601554) (lf 117658213859356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855771) (lf 9298240000213807661152) (lf 138003407855771) (lf 138003407855771)) (node (lf 7986667575) (lf 8707529812508821061644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 10939924496) (lf 1286173) (lf 1286173)) (node (lf 2072765) (lf 1008898681950765096) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 882786895388868628) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 1044956066809085988) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 85771570872336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 16107044940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 6789032397843495747592) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461060) (lf 3522875) (lf 1062958370958917680) (lf 9887797112474236461060)) (node (lf 8633913991695749628042) (lf 1134999473395925016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1135030259721961544) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194345) (lf 97865662087176) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981044251920580612) (lf 3228003) (lf 115462009143366) (lf 10182981044251920580612)) (node (lf 828762948696850582) (lf 954848888547278876) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 1044909887320743944) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 846753699786522636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230805) (lf 11275624488) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1826864) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 108861583835156) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122313) (lf 3490077) (lf 107763280150566) (lf 1122313)) (node (lf 6715398561535624495238) (lf 102264245534736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339945998) (lf 131955757547606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3375433) (lf 1062977062656868400) (lf 5301723143)) (node (lf 61026184060967) (lf 5100863512) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 1080987063388209228) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 3457393) (lf 134154512400466) (lf 5838921751)) (node (lf 136351858475176) (lf 9298122869240100470812) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 81370236190740) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 12214255651) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 116559910174766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 990895278490615868) (lf 15638241477) (lf 15638241477)) (node (lf 2056415) (lf 828753594659684388) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204359) (lf 2105585) (lf 11945787428) (lf 1204359)) (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92368641532036) (lf 3162411) (lf 1098971775351783466) (lf 92368641532036)) (node (lf 57728185999397) (lf 1116971880478769168) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757764691) (lf 981886979388571706) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211047) (lf 1062924286098178056) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035244966473436856328) (lf 3195219) (lf 127555697705016) (lf 10035244966473436856328)) (node (lf 1369155862660497424) (lf 7822176177757792567324) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 51133398278219) (lf 9298167936022699835476) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 9003056017858387312648) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 3441021) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486385306) (lf 131952670539816) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827023) (lf 1826852) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 882786895388770324) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 1044943972181000228) (lf 2483200005)) (node (lf 15100813457) (lf 1008922877850550356) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607051) (lf 14227767368) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404841) (lf 15570108511) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3326259) (lf 990895278289027120) (lf 13624500363)) (node (lf 127555698237576) (lf 85767007469592) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605361361107) (lf 1008919572671742024) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 828737101985349640) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3277149) (lf 115461874925636) (lf 14161191059)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 666607515869544456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 828739301008506892) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537050976269) (lf 1335320) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 927833887450169384) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 14966669354) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 990873288056373268) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 1099008059235991588) (lf 4765048839)) (node (lf 30239724199943) (lf 92368640737296) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710789) (lf 117661569302606) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 76974940848136) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720901) (lf 3178821) (lf 1044946171204288560) (lf 86321394720901)) (node (lf 15906349197) (lf 12482723864) (lf 15906349197) (lf 15906349197)) (node (lf 64327135158293) (lf 963886874261880908) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 8560117987306438590472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771907383428) (lf 3178857) (lf 134153707094086) (lf 85771907383428)) (node (lf 1107986125593821334) (lf 1080949679992700956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057741) (lf 122604942032908) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775554745) (lf 990868890009862156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88521223348365) (lf 92363808899107) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 8265123222106065813544) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 134155384815664) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 8707773011286746021908) (lf 1007727) (lf 1007727)))) (node (node (node (lf 40133852209159) (lf 3440927) (lf 111061815083046) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 116557896908816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 136354072559706) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930637) (lf 8559955857719852957704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 3490121) (lf 7748515314347014651954) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 136347495497752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990909030104334484) (lf 1135043453861691468) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 3178869) (lf 129757942218856) (lf 14429642887)) (node (lf 67623924949019) (lf 9150593952646429409308) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103322218709) (lf 945837291984273428) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 108861046964236) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 13087752250) (lf 270363) (lf 270363)) (node (lf 43435608825863) (lf 136351119769646) (lf 43435608825863) (lf 43435608825863)) (node (lf 1099008067021611204) (lf 1004413780731969604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1153058960071049438) (lf 11140382756) (lf 1153058960071049438) (lf 1153058960071049438)))))) (node (node (node (node (node (lf 286725) (lf 8658034801) (lf 909820588183601188) (lf 286725)) (node (lf 221199) (lf 622627) (lf 221199) (lf 221199)) (node (lf 56630687883271) (lf 1008901980485648430) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927719) (lf 990899676537126980) (lf 7449927719) (lf 7449927719))) (node (node (lf 40134926082057) (lf 3195173) (lf 127554489745446) (lf 40134926082057)) (node (lf 57727112241189) (lf 136349106503696) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079631) (lf 136355548954736) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314358860) (lf 74770012209160) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892706439) (lf 3293515) (lf 129754318340146) (lf 13892706439)) (node (lf 130853629149350) (lf 981897974504865816) (lf 130853629149350) (lf 130853629149350)) (node (lf 1761367) (lf 8043744299713359953998) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681428) (lf 9002920909869565952008) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 31337759285257) (lf 3375481) (lf 9003074085033454960744) (lf 31337759285257)) (node (lf 103916399648923) (lf 7822203205952626606120) (lf 103916399648923) (lf 103916399648923)) (node (lf 9298167940976811344028) (lf 6375735332) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 115458116829196) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3252619) (lf 12616957988) (lf 1597579)) (node (lf 1318945) (lf 16644333688) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 12482871354) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 1062960569982378058) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885902347) (lf 3359023) (lf 129753781469226) (lf 2885902347)) (node (lf 57728185999369) (lf 8043744265628499492880) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 9150593969139103825978) (lf 63228026216531) (lf 63228026216531)) (node (lf 110620845065368920025317422) (lf 7305658325498614562824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 3359063) (lf 108864268189756) (lf 10805715081)) (node (lf 11289920815357227327522) (lf 783712102170083356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139091) (lf 9298140915524447191126) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135043461982748884) (lf 6567707499954620760076) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14698127515) (lf 3383707) (lf 14698127515) (lf 14698127515)) (node (lf 1548475) (lf 837761894499958824) (lf 1548475) (lf 1548475)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658288700) (lf 1062930883167944724) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 1098989367538040868) (lf 13221568645)) (node (lf 417827) (lf 702640708586242064) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 16643981384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 16376389748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143932939) (lf 3522871) (lf 990899676335603760) (lf 42333143932939)) (node (lf 10994736881380117200906) (lf 11274616856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1135023662652096584) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242088) (lf 945830694041813000) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 3408225) (lf 134153572876356) (lf 14161436819)) (node (lf 101717107957927) (lf 954848888547246108) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 909801897895477256) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 1044912086343516172) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 10940022812) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17181409464) (lf 1080956277062467624) (lf 17181409464) (lf 17181409464)) (node (lf 1925351) (lf 122608700391472) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 101165002326036) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 990883183661023270) (lf 13355786375)) (node (lf 96218610196615) (lf 7822176171160722800656) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468997) (lf 138552290541646) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 666607514057605128) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3342661) (lf 14764703792) (lf 1171471)) (node (lf 129754989936780) (lf 14362001432) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785989) (lf 981902372551442508) (lf 121510330785989) (lf 121510330785989)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747780) (lf 3244397) (lf 129755928952906) (lf 116558702747780)) (node (lf 66524279021593) (lf 8043735265026314502172) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 1004413776973873164) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 97865930522636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719763613) (lf 1008898686447255592) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681079912863791333380) (lf 9298239969427482083368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 882806688410271800) (lf 7315693637) (lf 7315693637)) (node (lf 115457138689183988937637950) (lf 129752305074196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 107756703318052) (lf 77978150488493595035746308)) (node (lf 778255) (lf 13825064995) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 102266795671606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454791) (lf 3326245) (lf 9003056034351061729318) (lf 92918464454791)) (node (lf 31338833174537) (lf 79169938063376) (lf 31338833174537) (lf 31338833174537)) (node (lf 16107962574) (lf 963870381587365942) (lf 16107962574) (lf 16107962574)) (node (lf 139104396091621) (lf 882780298319003656) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 3359055) (lf 107764488110136) (lf 26939175854093)) (node (lf 26941189333009) (lf 1080983764853276696) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 9150593980134220103758) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 120955406614536) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 11274879016) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 107758515421220) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 134149814779916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3318163) (lf 945863679390810148) (lf 872488965)) (node (lf 2214797329) (lf 13086851144) (lf 2214797329) (lf 2214797329)) (node (lf 1477237857281671176) (lf 119859250413626) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642281) (lf 990907373118521426) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3260721) (lf 990889780730806320) (lf 10403029131)) (node (lf 128105521160359) (lf 8265123208911926280208) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 119852807848008) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 8707610875103090622472) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3539287) (lf 134153036005436) (lf 5570207763)) (node (lf 133603213631667) (lf 10469605404) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139035) (lf 9150593986731289870426) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 3506559) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 92364077596712) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 14966636582) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245789) (lf 93468420816916) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 882786900221427845) (lf 3408145) (lf 15570108452) (lf 882786900221427845)) (node (lf 1315073083908046852) (lf 954842291477086224) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129207314768011) (lf 14362001484) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117020816129425576) (lf 630578717038575624) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 945864778902454320) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 954855485616750616) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 1135024762163740744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991536) (lf 1062924286098276360) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 46730922074131) (lf 3514795) (lf 9003056050843736145988) (lf 46730922074131)) (node (lf 135802102669479) (lf 1116978477548503068) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 9127583752) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 8560036924712169029644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736230924) (lf 1008895937198424092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 8265069178910537269288) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 115455096930352) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 8117450179329202356244) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 101166210285606) (lf 13355901063)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153036) (lf 131955623329876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3260743) (lf 1044956066809086000) (lf 5301739535)) (node (lf 26941189349391) (lf 16912449560) (lf 26941189349391) (lf 26941189349391)) (node (lf 117112149942421) (lf 1008926169741606988) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 3285391) (lf 120960372670546) (lf 3691192343)) (node (lf 16711622839) (lf 8043744272225569259548) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983196) (lf 1062972117002059788) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1121531563521933496) (lf 8707691942095406694412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730829) (lf 11678277678) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554259650) (lf 11677532206) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 882808887433527356) (lf 6778560549) (lf 6778560549)) (node (lf 2105567) (lf 9003056024455457079316) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 129749620228132) (lf 1335429)) (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 116560447045686) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 14966898758) (lf 16577781959) (lf 16577781959))) (node (node (lf 756683911430455428) (lf 3326247) (lf 11408900138) (lf 756683911430455428)) (node (lf 26940786647049) (lf 963849490866470928) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429406352) (lf 7896161326730020814902) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135039063399416036) (lf 9127100424) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035244958226898321416) (lf 3490127) (lf 8707773031077955321912) (lf 10035244958226898321416)) (node (lf 1369121227842846736) (lf 92369446043676) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108007568553853078) (lf 8265123246295321624660) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028053) (lf 8560280116893024223240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 3375485) (lf 1946378251) (lf 1946378251)) (node (lf 846779546229620890) (lf 117659019165736) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843423) (lf 115455096930340) (lf 1843423) (lf 1843423)) (node (lf 68727732084845) (lf 747678904554389524) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1062957271447273508) (lf 1409392645)) (node (lf 1319069) (lf 123156241842252) (lf 1319069) (lf 1319069)) (node (lf 43435877294091) (lf 138550948364346) (lf 43435877294091) (lf 43435877294091)) (node (lf 108807456308923179341512744) (lf 1099000918718709842) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3195187) (lf 1044936275599491120) (lf 13624270987)) (node (lf 127555698237606) (lf 783712100156669976) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410953392339) (lf 954876376337989704) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 8560054936911655288840) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3539291) (lf 111063828348996) (lf 10134659219)) (node (lf 1089973376418857106) (lf 119857237147676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 9298276029010826690656) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130803) (lf 9002677717688710758412) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944730714125) (lf 9664225296) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 1080956277062434856) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 891794094777827348) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 1062970465587003428) (lf 4764803079)) (node (lf 1315106069256880132) (lf 702640711539064848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173196812426) (lf 16643981388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 3244349) (lf 1098987168514752560) (lf 86321394720907)) (node (lf 12684976269) (lf 11677319192) (lf 12684976269) (lf 12684976269)) (node (lf 51132995624981) (lf 963883575726948428) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177961) (lf 9002812823478508863496) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981046450943836164) (lf 3260771) (lf 120959567364166) (lf 10182981046450943836164)) (node (lf 1107986675685277862) (lf 963856087936237596) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555767885) (lf 1099000913752653832) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710259417144) (lf 882782497342357516) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186381) (lf 11274838056) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 9150539916047970631720) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 120952655151152) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 8560181044298291658772) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 8560172046994641551398) (lf 13745036271623)) (node (lf 8486322024707362447522) (lf 9664266256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339913230) (lf 136353804124246) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722712141) (lf 7453151213295266594824) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3408201) (lf 1099005860212703280) (lf 5301985295)) (node (lf 61026049777679) (lf 113254932742168) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 1117015860944044108) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 3482023) (lf 127558113624156) (lf 12282159251)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 828743701672427540) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615731) (lf 8117450174931155845132) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939724) (lf 12215148598) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 891820484734795844) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 882796790993436708) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335431) (lf 2105569) (lf 909828284765110308) (lf 1335431)) (node (lf 1826971) (lf 16107044899) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 131953610063926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 13556768842) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3195179) (lf 101166478721066) (lf 1138699)) (node (lf 57727112224777) (lf 1134986279256686608) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834460741651) (lf 1008908577555447866) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211023) (lf 1098953083654012936) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3227987) (lf 129754720993336) (lf 9731956877)) (node (lf 1369155862660448272) (lf 8264898035527627112476) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 50033349713947) (lf 9150666041026793046100) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135043461982863588) (lf 9003074032256896827400) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85232590957988797898440714) (lf 3473789) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126002723126591642) (lf 136350717116456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 120952655151140) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 891794094777729044) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 13556596772) (lf 4630683653)) (node (lf 1843361) (lf 1135023667417153620) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385855918146) (lf 14362001480) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835915945) (lf 15571083368) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 1062952873400696880) (lf 7453250302387237781643)) (node (lf 1400875) (lf 927827290380009496) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 1135020364117164104) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 846751500763267080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3293533) (lf 8560235113882099269700) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 138548935098396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 666607518017028104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 548888) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 954855485617045544) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 990885382885965866) (lf 1925349) (lf 1925349)) (node (lf 141304224653501) (lf 1044916484390125588) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 79187223900077411688054791) (lf 3375385) (lf 828753594659766310) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 6715371526736136437776) (lf 56628003266567) (lf 56628003266567)) (node (lf 42336231399437) (lf 119860592590926) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 8117197971152999383048) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940485) (lf 3195205) (lf 1062960569982206000) (lf 9731940485)) (node (lf 12617859212) (lf 589848) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045637) (lf 981901273039798348) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 8707691939896383438856) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 3211625) (lf 9003056051943247773766) (lf 954848892909928580)) (node (lf 1515577) (lf 1116978477548535836) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 747674510333100044) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775456441) (lf 1044912086343614476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914654638229) (lf 92363809120296) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 9298140890235679752232) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 1007711) (lf 9002920916466635718676) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13745036271621) (lf 3473695) (lf 8560199068592405823526) (lf 13745036271621)) (node (lf 1384489) (lf 117657408552976) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 138553095848026) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314408036) (lf 8707529810309797806088) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3539273) (lf 107764085456946) (lf 13892722831)) (node (lf 96218744414351) (lf 117653516156952) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 7896161339924160348238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867123) (lf 9002902895471056437256) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 3277173) (lf 134155988795496) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 9932890132) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 111060070252556) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 589859) (lf 270359) (lf 270359)) (node (lf 56630687899719) (lf 138550143057966) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 990883183660941348) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p40617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108421391131db6019c20d8479222a196491f924fa4920952926d0210bf6443c02083d10bee447c2ed9247249a094c1f3524da04217ec88780410bb62394417888d2497465c924c2992169491e22e846b248744540598f6ca47f223441788e5110a208c47490210bf6443c02083d10be644742ed85c30b7e48fc7e3924307ce1174233846b222a446c7b681eb009203940918edb08aa491623984792226180c02b840ca48717ec88785f3223a17142e185bd1bda108421391131db6019c20d8045090200ac8f08127012948fe446882f11ca22144118901204217ec887804107a217cc88e85db0b8616f491f911508ba0f9c210842722263b6c033841b08e6110c0518f6d2483010c90c523f8bf6443c2e185bf248248fc22b5241a04217ec887804107a217cc88e85db0b8616f41f48421084e444c76d847900ce106a91fc4db09c248f291dd23b09c6137491ed11b0a4a446291dc92112fe4834385879b223548e601e824105ae484c885888b0f3a48d6415897f0e1548a68108039224209042ed825708d60f442ed85c30b8222144468823105e240447283eb106e134426f84d91f8e446c88c813d099a146c29291150146196422251fb8e8e05fc1ac4253a3f6445491488e5105e22344708827108e02cc7b692350bb6027c12980cea3f748d42ed91fb11ca20bc4469021246f090412b5235807600d491b51fb87a2176c2de809f004e006c8fd91210bee17cc88f911d204219642109113083611cc2218901104622144b291970c621a028fdc3d10bb60fac26885c1004e008c41b84df09b23f1c88d9119099a48d4889842323f648de76d921b1ed948d601385c1004613340d784cb0b7a006c0098ded0836143c081822503c205928fdc51b07a2027c2108423223a3b6c90f85f1021a447c32c80cf23f61112914c3d10bb61704013802301663db401d83eb09a248a48898421223a17cc89084df09b2446c919d1192463149426652298b7a009c00d9228a45f24044c988dca44f3b6c08990b484a702cc7b6803b017a427c122922704a64082916c4212457444c914c4790835489e086801b002609fc04280971db5489681092218072095a8e0c5f9223e408404f8027002648847e392251eda11941f885f9223e19641ea85fb2242176c27a84ef223644643cd851d23ce47042225225a04248847e385f9223e19641ea82410bea44742ed809f004e004c90d8edb07e200cc14f84f509de094c88d9119110a118428e882312021112910c5f9223e19641ea85fb224217d488e85db013e004c12083d91bd237ac01e92211eda02c484f83f109a2484c44288891116208c413882b104222744b3885912fe0b1c91284612236139c905911903321b84097870b0f3a20d2912c6590d02488e36190b4a44317e488f8659013e480290fc01b0026025290ec9011326221290dc01b002648660918094a42f0f4441b8fc70046004c1f283e709be00ec88d8f6d03d6057a41bc5eb007e13941f5483582ae0554007822902da072c436886f106e20d443c88610422014c0c8521589ba04bc0ab52138bda095a908c74702fe1452907c22d0422169443c89a71289483628d852522320f5c370812f0965482e12084d109ce446409782572413055c903c88b240b25bc42c5203807209042688de91bd606fc0dd81b7223613cc273912122320f5c370812f04ae221444588231056208444e891b10b225fc00782c509660554385816d01e61dec29182111266266c43d52018bd200e412083d508ca095c44288891046209c480884712ce110c8ffc0cf23fb1a04239810d0d7a124a8fdc9011326210a8fcc75b0ec21ff28fbc04b07e547d60b8872d23e706448f8c75723df219c4a7898ea3db085c10a830b0fee0d6a8f5c6af0615059e1de816f0e5e0d143ab88bf134e261a0b0c7850a7902760b3801502c1026e04e8011013547961ee91e48d0f1844157834d00da09ea341c6870b661a0a8f4d1e102b9479e32c84610d09479633880bd08a9478e3c78398a3c304e409b8224a3bf22d44c9897ca3af475c44847d38b3a1ae424247d18fa21fa43e9511780de00aa44bc24d222d20ce4198896a3bb2254478c94311e1476e4c98900a393208c4744007800e00148e451d991d2475e4c9895ca36b0f648da50078cb6196480351d5932622728e9c0070006196c16251d188c2431a8e7c82b12414736301840ca39720944af51c986f21b8c19548b9905622e2475c82511d5471e4818985123d224e4498995116d47162218907920e228a8e1c685238324044c98964a37f46cc13051bd932a224a8ddc5f523730f641f951b78be617d481c51b58bf613e41fa4907905e241a8d9c893132a227a8d8c8070ea546be4c988909143261445051ad8462163c04085a7235704748d4c94b10a725dc42951a782f205f4015417782f605dc01551a580e209ea8d1c2370795468646689a7132d467e09d8334a33b023c048802aa3371fb4393c2cb06111c8639385c10e41445e09d86ef066944460d181a708ad4436888911708d64432888c46508be44428ccc421084e3bea8cbc24104a546563f481a50735464e034806d044946463f787e9036214f28c7c04b07e946360248164a317462c8c6802f00663c828c6d18b1cce00e4726518b806200dc01e8e4ea31346247c6846922f1462623584671f11) (ReplayFast.packedGroup 6 0x6d42c5483589a2196412083d51bd237ac3cd879d2236139c27a91191f8e1b84097920b240220d40cd84b2a49306d428d87950b1523a60038edb20420a7c12092330bb623a412a5245809246fe0f4815c91d3001c76d910f084e48fc919920d222a0f5489085db111a20bc47283e707d2117c22d84d109ca23a47b6911b1f8e01c402481eb237e057a474c0071db6443c2139021053e090491985db2226015c921882311d20434045883d104a221c12a52438482221412a48e9800e3b6c88980570c06187c8878427247e17f4810829f04821dbc919920d222a0f5489085db11d2254c8e6847309261a3c15e8baf17762ee421a86ff0b751dce121860505260154130808b0c6e0c4c85a476f8ee61fac3b7523380664082906d20d0b8616fc91983d3247b444c23c8454a473203c3e45233a41a001c76d85db0b8616fc810829f08aa465c442882311d2491423c8425222548c692f8888a45b249c4d3885ea44b139426f84d91f8e446c88c813d244948662ed85c30b7e0fa426f84d9247a115a906c0071db648fc89085db004602cc7b6802f2432443c1e88427246248341f4922d244a446a918c0071db602cc7b6802f0bb62394417888d204248ae14f9196a433001c76d80b31eda00bc05e909f048a008c00d923f2242176c2e185bd0bf2408488f829f0cb6465c44288891046209c4a9896704a6446c90c911907ae1b842dd8603245548662e185c109ce48c2129c79b08da1a12095d1c911b9001e003812b223e17e48878253245a486488d522d88d2116c92152198bb604ac88f9251204242d490b888d105e23942fc910f07a2001c011801b247e44842e185bd24324454912922d07d14866095911f04a617e488780070036004c22f92191ed948962e185c109a2136491942538256094c88f52178532465a129c5db247e448400385f9221e094c90688e5105e2234810824124a2493a095c12b204148361e883e509a2485a901c79d0d0947062e185bd083504ae33a8007247e187c2fe91c1000e44540598f6d007202f484f865b0c3e19d491f85fd0482027c00985db0b864894444888b104e20ac85a896710b21b0c340846d22360fc426884e709ea44647e3812f2406055a003d23f2242176c2e285c30b7e001c8108241241a443c2fc8047223e00ac92d8fc7007a43ec095906f0c0a4974442888b104620ac4a9923924770f5432c85ba825748fc89080070b8a170c810920d221e011c01590fb249204aa91cd239222943ee37086e32232051c87d489d8f36138c385412ba042496c7e3803d247e448400382410bb60954442882312a62274445882b0b8a170c906910f008e00ac2fc911f0b7a37b4095909f0cb648ec88a83d5015616ec162860305d6444c13e841d07e212ec908523b8bb6170c2df9239a476115a095d02124b63f1c906910f008e48e40039021241a443c2fc911f24b63f1c01e82410bb6095444388251156221441188b50b8a170c023802b025616fc85a86c305d2498c18d82eb05aa0ddc1c2832b21f5498e0239262a47317e488f923f2242176c2e192652471498e0868094a4b7408491f9121000e17142e1920d221e011c015813b21f61b8c09585db0bf2447c9318251027a446492d926589a20fc2128c24104a1498e9249020a4430904910525b87ae221444588231056246c4bf84b30e16494c28d87950f36442c88d84f503da162a925c6590d01483692d923f2242170c2df924b110a208c48d9263008601147b68fc708be11a427291152236483422b5263a496223441788e524b6408402083d1000e48fc89085db0b8a170c2de802b237e3f1c27283e90842444c04a841b024611e47b6845f222946fe095888d105e2394442882312360f4491f91210bb604ec09e90fb22321b8c26c84b107d2141c8df524ba496408292dd02100820f44120923f2242176c93180451f8e496c41b5263a04201041208007247e44842ed85c50b8600ac92b925b91ca20bc446924ea4af0f4441b83eb1f8e136409e9118a3a7196c34051bf8b8616f4210841d2225001e92b9251223e001c885902100723db48df82d7213d46fe92b902100ca41bc1439251223e090c03391130c06014485a82ed237e474a928c5f920420104887400780a2019483780672226180c00e925724a2427c810865b0006090c91f91210bb617142e0828704a222144118891113a22d413182c7000e0cec1bb833921f5494692b806520de090c2ed9021050e010488785f9223e49441285257a4ae496c810526191c2497e4c28966a4b7019483782430bb6496a92ec2430bb6408492dc28704a9495e810805100ce444c44288231122019483782430c060a1c130925724b3427c17690b4a4af019c8898603110a208c028888d105e239447483d30bb6494488f85f905b6443c7b68421081a0f9c239845f23ca4452928c5bf0b8a019c889860300ca41bc442882311220144121828704c20bac16a82630676254c1e9806300c248fc30f85db0b8637b492885bb0cb2445422b81b1044a049c92ac2b70135494e3ce870aa4a3007489085c50b821b8c926c33521f548fe2ed85f70bf6447c810910f07a20104926925124a6221c446923f104a20bc2db895f11ca0f9c33b92490c6d494e81085fb221e492e02085db2495494692690210bf6443c02082410bee447c2ed85c30b7a)) (q (ReplayFast.packedGroup 6 0x4802919c3dd246520d61e9883487e70f641f951f787b247da906c599241912162ce84848a73166429c43f187b20fc21fac3d907e90fbe1ec83ee88b30f7422c445387ba114a228c3dd08a1467e126919e898f0f7c263427b849209ea13bc24904ed09f6124827c866309341984335849a0cd2267c3df099d13261ef84c884eb092413a441d87b6107228cc59b0a31145e2cd85168a2b166c28a519b8202466a19cc24d06710cce1268332866f093419b42d584960b5220fc3db083d106e1ed841a882f0f6c20b441987b6106222ac3dd08a9115e1ee8456899b0f7c26645118b361442289c59b0a2516be2cb85ae8a8316642a0453d8b3214f229dc5990a7514fe2cc853ea2230f7488852d187b64b42950c3df25410ede11b83b6a423166c90848e9849a23a297cc04b23751a1e1248686a36b01348da52f7874e30d297ac5f30e3d4bce11d83cca5e30634977c94910c7263443152ed84ea09ec30a8308a5d704f40b252e98d5e0c2243dc87b04214b9e01f83e8a5cb17cc32592e38b921c7a44cc98d113124b6462894f1259230e4c688c2a5c301a411252df8d5e1b7296ec1a503e14b6e38483e911ca260296cc12d25614b5e0f881a70b054b560d78160a5a71ff41818224a5a301c430d841ea59f0414080802a87d30f441f452cd8afa16ba965cfbd217a06f47ae52c9a592137426c8fcca5933f84272913c89970f7c26552c781fa47aa962c19903914b0e07c8224a58320242ad92b9045a25440e4887791b621da2d4c58f0b514afe308864ea57b1aac35485d8a57725244c5c98d13154ae62c7822d0ab6169295bc0e103f14ad6308864aa567019402280929f0b11742358f84a5630f4401f815524fa0fa2265c6f909954abe1ef83d90a014ab640786930f9543968668fc309b64392265c14709954aae1ee86710bb1229646c88a4a55304f426652a7a53e4a8a952d04909a640c2951c06504f54a862cc859b098d4a7e30c86150ff90ca61238328a53b0f7c09e84caa5371e1c1cd50fb901e43ea94cc3df099525864b0883f928620fa94bc2490c2209da94ac0ed05f54a4e3c3839ca52308dc1e2528f8bc218e2946c30725171adc35985d8858f091405082c69f233e448a1842522653e46213842322b13e067b681871e613dee40f83cc9ee73dcc7bd8f7708ba3e427bdcf731f02116c7bd4f83884e17841f44f8188c23dce7c18f8108ce3dca944c7f10fd21dc28e2c3d50cbe4714942514b88c6117c8a5528780764a02942c24501560b1a941c7210dda13f2940c5e707d523964a188e492fb04bc01e84dd24262486903815490b7250c42d42558bda0904490891b12de264c445897d04aa0d9c384527f8bee1f0c38f527d91ce217646c885ca4f7171c2e48792a4f316fc2e08792a34b186c8d252778be2184491d43c9903e08fc1e4527590261f3a939c81f047e0f2a17cc6a1077e0c4c07682f8876f0edc938c8130795169e2c7880b0b4d49be11d83caa4071794901526d8bd2196c12280a124420b14935d1d5110949a691d880d0ff9499e3af87670ff9499605582c4a4c70b2c1668456916b264c45a525da4ba17b42f49150a4bb40dc2f29038a4b70a5c1458ff6a0c3403c1429060a4af1764387869686870ef41a152518ee6237a927c03507cd49360598452a48f166c8d3802b03420892453c9a7114d490e7cc82851f5548fe2c785a7038e48f64a3886f933621ba91dc7830f02176213cc24904f148ce0598454a34b09248d2522990320dbc1e652258be61d9432552238336148a90cc0b308ad48363c484bd0a7925364a7894ca4170ed43e552018efe06741bf510b8f1e43ee35487fc92cf165c2bf85ae92bf16643c887fc87e701341f94901847e0f32474c6f9028e0cd2448c0fd10b308ec09441fb8dd2176439c872283f307e410981fa907b13940968156906f178c12a48358c120174207482fa32e20ae0458827910e1dce4ca883c84af048c04b40078bb6001c88e85f52042443c12080410ee6095a411c04902b91dce446882f11ca208c3b9910a9047223441788e5111620ac4bf8889104e259c003911d0bea443c1e89021008217cc89085f1223e176c3ce882307d61a1491286592229208e003911d0be644842fa910f0be2447c2ed85c30b7e11749238467222a446c912845724a6149437091188ee7001c88e85f5221e17cc2f8911f24523db4411845d08ce445488d81ef248e001c88e85f5221e17cc2f8911f24523db43b98edb0086209609180e49047001c88e85f5221e17cc2f8911f24523db41e89021008244842ed883707d63f1c268804903d2495c0b24773800e44742fa910f07a2408402085f32242170c2df9219084648f2003c5db000e3b6c919902104820a7c41a906f10b2443c9218823112209542138887104a20f44af877290b317e488f80071db620d483780550c0a408414f8241247e48cc90691152242176c2e285c1232e2214411889112a6098c91d833b0dc643ec9264835800e3b6c810829f2466483488a85db11d217e488f8659232e22244138967106a488c33f4835800e3b6c810829f2466176c47485f9223e465c445882b10b222244138847110a208c48d89011042483488a923f2242170c3ce910b24023db402582d7213e02ac41a83f0a4031e6c88d87950cb20f540518465106a1114069851b1bd3) (q (ReplayFast.packedGroup 6 0x163c4a28947119a21bc4b7838106fe07240e587a90f4e4734050865b0dc604b4065868112ca475445a8881058a0ca439986a312a51f5e3eb8b3d1916315c2b49356a6b30124072535787420e9c61a8aed033208a42468a870196072c4398853090e311c632808301de04523ebc81f0fad4d5607e935385920c223ebcc8718ae322c3eb8b3ca68319f4401856903361dec21987a92682148a3ebc67d100615a43eb83a1047e0f341d3836d186a2bb461083bb03321df4114816f0f5226844cb8875119a072c1c080c101960afc543848918ca165410880e701ee04a45fe82ad06094d46438886303194d3e498886ca69b1ea44d1c87713454d2e0e5931502311f5e1da87d6a6930b541715347857e0b8a3ebc3b30fae320c6458b3d260b08b4402856126091f5e1da87d6a68b184413c47d78fae322a427c5f907dd1f5e5cf87d718ae12345438c47090e3194077884f26894bde0b88190909f02141d085690456032c08a884f10de072c0cc92f6a687069c29f53138c3610723ebc7d718ae4d0c4098c8719061ffc645867d0aba4c4c97f822d268b0ecc59e53138742251c4b79312a687207c3eb534191fa268299fd2310d094ce60d887910a7d4c6e0a981c8a60b4c6c97f47d7876a4c12367c381057e0c22364c6cf0fae1b22982cb9f190e311c3188c570742322c401867d26721b3c4b8896f267e2cf49828c830aba1ea43be83a918694c1662b8c47173e321c3188c8b267219f440186cf12e225bc99f8b3d0472200c1d083ad186a1df498287a8a67f321c645867d10060e842b49313a6261ea299ec22d25fd4ce633e880307420c541888a8717fa03f41d983a7167a30d42b481990efa1ea44cb899f119a25d41c093390d8d4cee1188aeca6730afc34c8308a66f03f418453358b024c9a999c0fd25d14cc60e5932fa47a4bfa996c7850a7d4cae34f83f908ed4ca611e85ae90c321bc4305327847216ba992c94d12f124de42a8936a6474a0408d532181fa0b24974531f8d720c2217dc6a505f54c7630892a2a637251c4b7886f128a23341d083a7186a06643be838103961ea415f80c10cea0b8a872d2c921c94c662fa83eea62f046c94086cca62b214c43953138efa4bda988d1cf11c54c3e3bd8520a61b03bc41c530ba5fe4c263d4930792de251a982c5430b5d4c0e452887ea5db05c40c652db834e31f2966c83912894a9e0308063044946ae8d585a6a52b08444ab528782321b2c940c85512f549de00d8092a4cb17ac96d52638ef625fa92dc0ef0235495e80785eb2031493e402923f8ac24bfa911c2d70609485e4ba86caa4271abc18348d591aa25420a3c1470df20cda907c863032147363d385e50f5147162fb9256a297163c90750fb84924bb2830c249254d3e0e116923e9363496c83045a59012169244ec5e5113926be2f6925284a71794129416786ca059a4d6c597259926ae232914a935311ac94349a7806a3e0a3c1c78321f5269605591c493370efc94a4999849249da4bec24112f926561e8928093270f44927498d8cbe49924c2c3dd24c525fe2c8922292ef206c480494f87a647324a1c03d242524d62f69236906f090441b483d807e20f212bc04304ad236e2f19216849f090412742c3848a0b0a162c2450589111e1ea844688130f4c204440f87a6103a1a2c3bd0689098e121826284c3090c13042fb877e0bea221c3d508850d061de8340867f0ef419f42fd877e0bf2195c24706550c9e123832687cf0f441f343e587a20f921f5c3d107d512c61eb84b088170f4c205440d87a61032208c3d3082112b61eb84ac896b0f5c25a44af87ae12ba291c5910a4511d62ca847490d7236c43548d591b62352463c8db118d226e46d889a90d3236c434485591b62152108c94f042121d64a78874922f253c48b48fd929e24d246cc94f11f9219e4a78866833f23640cf400f91b2003a459c8d91165223e46c888e90972364425484191b2210245ec8d9117920b64a1882c927f250c49f484992862122491c943124520c64bb883092eb25dc4ba491592ee245247dc97711f524a64c6892891f3263447c496f93362662499c99b1265242e4cd890a919f266c4674953934e254a41cc9a7107124c64d38930924f269c493490f934e243a466c9a7119922fe4d388be92db25bc4bf493d92de24f2464c96f119124ee4c2893a9207261448148d7930a235a456c9851159211e4c288468d4f265435348ab932a22aa440c993110120864c988209237264c48d47e7935a1f9a4adc9b10fcd25664d487e692af26bc3f3495593561f9a4a9c9a50fcd1a9e4b686a68b77255c2dd488392aa16ea440c9530b7521fe4ad85ba90fb25642dd42119102084243cc87f042121ae4418210907721f4108483990f208420cfc86b033d017e41c805e906320ec02f400f9062003a416c82d001d20a6414800e904320840075301809a13d41fa438387760e0a1bfc3bb06fd0e061dd83808a43164429045098b261422285c5930a1511de2ca847688830f54220444587aa111221fc3d5087d12ce1eb84b2a5ff163c2d245a18b1e16822d1c58f0b454b562cc92d482c316640b052fd847e3dea951c2492545463e1ec918ea557092c95552a987be4aa22d3c2330b4d4a1632f9284a49b0f74926521987ba486297dc5e92441259e11c8966a383019c8e052018776) (ReplayFast.packedGroup 6 0x4cee43081c4a66b4dfc489491990d6246298fc1ab04494c5e08d9315039144be1b683cd0fd61fb489752879346072a938c87511a5491e0cc877d269a072a90bc86310751f764a587dd242d46b64d187a6a3370eec466883906fe05a41908358a32323f4469512f84ca0c2c110835a991706c49c19190990f12dc90847d7874e1f5a641c2c918fb042498f4c77a396237a62bc07504b2187c15d4c358f1e0b441ce4c21808a4a9c0154bfda25e3f242729122812701149538092973f011c1f84b3d89361402576c86f039528ae0d8839a945303bc08c4a27a6d20fa2512c67d250d1f5e9c682c90796084c10b93888373249c4a285a8819303240dc87d71173207493746cb90224cd20d1c1a1034646720dcd1ad19064cec0dc40dd81ba491a0dccc871906202c62b87d701921b2c4c28c8b0aba4bfc4a3896f128a24c4466894910c619f411d83cb0fde1fb41e2835f1456289c5148a2503722cf40708b9f17fa03f49aa83090616224461a82bf059601d415680650efa1e8c576837506760d341128195034e06841c18c7d00561b8c291802d087606440b6816b065220a645c8828973f202c3eb89851916157497f894910c608ec1e2835f06222e7c1b68aed184205bc2378129043a07c40a5818c8373202c3eb80c9130a322c2ae92ff128a233411d83cb0fda06e45fe80fd26aa0c2461a8c65857e311e0cc8c768373202c3eb80c9130a322c2ae92ff129625d44a3890b1292218c4a2867d04760f2c3f483c506be163c1df83110d422e7c363836d15da30840b781b91072039c2378129188e03042388427032111be03a8190837330844a3896f1216252446187d7032a066c0cc8c7d186a0e6c19088e9068615043ed84310f5206e423746cb99064cec6438c830d96315a44cc1a1034600aa365c0c923362cf411d880b0fae4a441db83cb19161fb42ae867d25fe25244a588c312ea1b2c36487e10d3e1a846328bfd01fe0c2c44c8c46a337202c2af92ff128e252c4b7897504761f5c4c283cb19161fb433e86cb0fba1a7c35087a918ca2ff41d180ff271d31de1d19386950f05bc0c84985847649c2486c855121921e64298878922324cc488437b8c62021498b433f8b524bbc0c940e9909625aa064c7d724e626143eb82f91906163c0648a87273226143eb8a2b144e28a45128c8710160c541898b9f17fa08dc94883b707960d7c1b68c8b0fda4e348cd8c2115da30d41de816f0efa4dec62b84950aba19f408485a726ee0c2c4a48945128e252c12c8267118625bc4ba8345067e1e8c3f087350e660dec19186c718ee20e42ef8639248e03ac074895d005a20829d2cf5d1eae116c7ac40c9a35a26143eb82f901914e8e22f90caa7431cfc3fe539f88664e6e3528474a7171e2c1cd869d8de61ff217cc237055320741e540c9930a1a740648c83190e2a1c9cc82f9130a1f5c62b84950aba19f408485a723564e2c4a38c3512160aa401a8470913318c49cd8b9e81932a1c9cc82f9190e320c4c28c570192125435c810926a630d4154869d876e322a34dd1cb110d0aa608486b90616096418482bf10164e643eb8a29144a157433e877d0b4e25244a289471296226446188cd12de214c4ba87a30d961b2494887e10d361a742ef835f27362e7c576808102360aa41039237070622143718880a73b4444242539b86be09641328c2115da05bc1a2538b834a4e2a9ccc7d7046649cc64142f997fa1f5c93982f8a72f4e5c234846321854e5e863845f21b54e5633782d4a5b71e3c1ce42f9990e2a1c4c28c8310160edc64582f901824a1c33e8c5685f30edc645823710161f5c96d82f90b4d4b6e3eb85430a924b6c0fb42f98d4225144a588a712ea0be436582bf0cea0b929c8c8212527221491b528781da1a849434985930a46b63eb9272930b46b435e9293173e315c59e8c830abe2a1c065822b0fae28a4512881d07960f1c10b821915da0dd4040939117fa1abc8f58309069e1ff49a98c352726322c3c28693130a4b7c30f8c47092212142d183f7129223e647c842ca72708ac92791cd874647329c8c081061e0474429894b0b4546b69498b9f18ae2cf4641855f150e032c6438315101646b4576529399064a4c24c538fa6a630d2949cc57167a157c543822b0fae28ac513881d07960f1c576821704320d7c1b68c2102de4a4c5fe86af23d6096413482af25be4e3c645868f24761ff43948345118a25342d15293903a2bb43eb83c706da30840b783bd06be0f2c1098c570abe03b49c88c8b0d264e4c0cd819918fa30d43c2929b25264ab493a88e90dde15dc2a0872323ca11ec32186dca727163c1158839128a168a9c8cc21271f05bc402937b188d4e3616487e90fda0e7410e9352a7170b249c4d3530fe60e729c3c77d07014e162a0938391d20e6a9c0c8fb12954dfe494850aa41f01d4907537d8106046a367c0e7040e1b3a3ebc3b30fad4dee119808326f316a49778190a6ef202c98485a6a6eb012c1f8537380ea096415c5371847e16ba9b7c86310a14db60cc936b839621bc4a385a2a6d3223c4735367914e21329b2c5730b5d4d8e3bf84330a454d860bb835aa6bf03dc23b47d7876a1f5a940d28102314c163c885408faf2cf464587d7260a320a9aec6910bb14d6e06f80d900554d5e2a0853f096e16328e6c77d03320eec2b08805045a)))) (q (q (ReplayFast.packedGroup 6 0x28c2328821019e01ec65540c5805a0a7c2ed9197111a20fc44285c10b7a03142129169210354248ae40c5923604bc14f8241005a005400883d70936031402a805722ba106c20e847908fe12042839211210212c413e86e726a60ce488240c5818a2082a8ac4650885544e1a38334818b32ac062808a929f10944a75487911a216c0aa8c3d189a01f4a4355119fca45fc09785db005a1b848be904f0482543c4a184b3111a222c28d885b12da4854385889d036a1e542c59176aa1f0904492950d911e250aa85c46b07cd4f763a393dcaa1316fc2de84790836541e00d8454a387010491b48d78146196423291c308850e9691b83a511ae2222a82c0390066395aa81c2cf035a0e5aa80c5b5246d53fe1409196a9fb46f444354fb916a2212a7cc1350dce12caa44d48912ad53de3e094f58bee1c92a79c45d0cb21a12a78c31304c151562fb9454a9df0cac45ec8bd10fd016612180a500b2003aa76c5bf0b9e1c72a75d1af04c151ee021947aa9d3005401180e4a9cf0faca72d2610d0153362f894cca4a713743709252a9c71d3c38454e18b9e0cca129c65b04a5537e28e8444a9bb0944a6dd2310d01536604589610c6d535e3018636a9ab1bb494c54d38f36479aa68d19726d20f9a928c03507d2494404554cf85d20b7c33382d4a99b1b5c324487d91e221f2a65c65f26064a12a64c5c70d2d531e0f6815ea98b05c49ec94c3a3de0632a60c665246552fe2fb87c10e3952f647186e3297725b438454b9836a163296cc4e525b1023602b808ca96f1d3c06454b58b9e1c7aa59c011003a058aa58c88723964a3aa57c679110152b65139196a95719dc44054a986660cc42e4801d04f9529e0b283b90e49529605882d4a94707bc17054a18142033aa4fc5c704f9527633880bd05a9526e3618636a93352142585497806620daa4ac69b0c6d524e32d8880a923197c221548f802a0fd2a46c5c708a9522e8e788eea913165407b8210a90f2214446882110b6031c0ab548592462232a41c82d1119520630d807104f951fe3329218a3cf17a491b923123cd51f62fa83f2a8f70254a3cc01b01c951de051888d1092034aa3ac47923c951ce51392368813180c20454718a4a4862a37c067083951b6055865f088951ae05180d2a8cf17eca335469918a219c0c6546789e6463aa32c6e3007a48dc44288b5025a0ca4445896d09ba25f438587091002059aa31c6650d2d51862fa918ea68f03049a3545fa4be19faa2ec847019d516e0118162908f211c44454598be61c8aa2bc1eb2319515637687c10e49103e212860300ae103aa29c03d02aa481c8cb528f8842180c94754518c1e1072a27c6e7026a12c2a26c4f1027a058aa25d2370e1251264b6888aa88f011c8dc5445808e0fd2a21c6ed255151060328274a87f0eec3be8952a87b2cb462483a3184950ee9b49196a873092c12483068def205432386dc8d3b1bdc34e54378efa1ea2393c02b259e1c9aa1ac03d049d50ce065822b039550c62fd91f6a85f0c2418582cd04d21762a16c6670d2d4e6e07b939aa8571fac3fb86dca8531cb40b8850aa75308cc07793a90b51509e0469425904e465a88bc2250282445aa11c2312843063443189490b51507e0d887910a79507640687170ed94c1e4029306a837205c3b6541981f203ec01554178afe505640b9326a82706643be837ea8231d141ae540f87660f2aa06c73502ea0d12a05c23b28130dcc9f954078ac2072aa02c1710e5a1422a01c63323e9500646188d0a7ff08a49fec569248d4fee4678958a7f3223c43f53f7a1ea3c6c14b9058a7eb0a6c80a53f390320f32923c3a3248d4fc69f893f3204a0a5c85b53f3854a0a7c80653f19d7a3b7414c8e8aa7630e8c9d853ef9292252c4c589750eae1f8436353ed8b524f8c463c8c712a14fae8d38516a7d3021c76453e78aaa153c68e53e5845a066c2a59330a2d70d948b553e386ca05bc3978344a7c307040e18f30a7bf0eec3be869f12a54f760bf8518958b152456253db846206429ecc72d0ea545ae0b793cca2733dcc4d5913908d645aa0a0c1450282089225fc4bf0b114f5e8b38f8d08be45125bcc55d0abe151c5bc53d5808e02629e9c4b70a212c16582855d0ac22af2582cb050abe2b129e8c485091d46268c49140a79f15742af855716d94f36404937984624de29e5c36d12ed4f260d28224950f020c543537782ea4dda927c8cd070128960d2929a8fbb15a433e8803045a493c3ee930a8ca708ac40180cb1449194632885bd0ca504668d48118a78f0414137830a99171fa4645487990f20462966c4b70a2907162c78171259a16a2087c199077608ac9e381c5021e044c41d886303114f1e438886d10c620e40888188a75b4eb40d58330a78b0b6c1ce53c38bee1c7a9e0c4bf09f94e0e35c9382a77f08841ae53bd810606429d6c8e9275a0cca9ddc81f0b5d4ee6116924ea76f1dec3d453b58322219c4625351a6a2073a9d9d27103914ec633e9246a75f4ebc5be856919ed4ebe2b0855d16bd4eb637b853ca757011404a53a988ea4e9e48a894aa73305fc28b5307a5fe4c1c3d3538f918e256a985c80526154e36185826704de0dd29c4d2cf06154e1e1ef83dd0a751b3e34c86cea7070424185530d82de4c329bfc20b02354dde39a8342a6ab00740ae534d82de020c0c88199242d) (q (ReplayFast.packedGroup 6 0x17c063888080bf017c01685e51302173c0238015110a250c7428e8909563a32063c05f005a17944c0825f0b8e1b84268804700220f5c8ed891b096612c4283841d01e6031c41084071d223be40b9c5e512862234444884924be397a063c0a31d263b4c7718eb31df23ea41c283ff018e326a079c59123b60eec900877f033a234c47e80f31042028c7498523037e3ea2079c173080e3a4477c8fa91bd206ec07a821080bf00b42f289810caa1b8426883d7048a03cc02f888081e70284122802d0bca173c32a86e109a2011c00a8011110a250c0798e8880bf028412291d5058e017c162425f8b9e195437084d1008e013401680150022199433887e70e62399c74e8e85025e179412280a101e7220c7ef405f87ae246c41084b3096205cc079825f080e4804467805e8e631f9c190802d009a011c26886710cca195437083d7048217b43989237025e04cc442888b1a7e34f473f8e6b23aa22044b689af24da0b1c38587090d461df4400872b12b2233c1bf47e7808e01347918731026a04bc737473189a217b4008802d008e1b843328671246e222c4b687090e162004120865507ae2214440891b0b8e12cc25885910a0e1dec20e88a11d6a1cc412080a124da20841df86a302e603cc12f840710621f9a450ceb91dfa028420388209107171c32a83d711462284491882d110612c42838407083a3a427efc2c706ee0cda7ecc6d70d2e171c331866124ce53327e9c60f0835215e42b81569f53482497d48578966246c42b4f9f883a39d2740ce811e693e6ea4584ac9e6f0a64a4a4f218936150c7904f35808e013473c4e819d020312797c1bd24293a067408f229e5b1e1429c4f218a7214742318cde9d0300b41208e811e42011c0df8f0e9e43090401689430bda1374370812f1e413ca60de9209246d3c9e33284549e47011c74b4f21910a2234445891b10b625b4259921524921c2a76bc24112853a0690a92051116250a509c67108ad0fb634d9196818b011c78a407b8096011c026802d002617ec2fc83ed0bea01ec06284dd1e2a004c01680c509ba3e3c009802d018a137450990529ce30a9480c4a13802600b40628a1309ba4602509c013005a031426e917f053e176c8cb8885111a47244248a129cbf19642328de923fa0ce2726c7950d05284e26e85bf1426115423992532101284e8b490ed02260ce60518465019d03167f28e790bb63cc406285bf0bb63e8c19c8fda929f160c0d3858c8c43160c2c685bb834e150219cc455053e465c44291c908e6494c23c8fd4818b3f9c7d184650cb2028c14f9197110a223444491db1092497c8ff8de880f717042df85db0b7a00b400a801300220f5c24d9511018a16ec03d8f351e423cdc12086e10cee221444591d52392246c4b689af1e52253c79786591102180c796841d0a0e18847938a131e464a1490883770671284e2e08015070a484419c494f88ae115428d8473095a494c283841d1e5919de14f949680f701ec7f34621853e1b8409a9499292d12ae1c2833680f717042df85db0b7a284c7d1829f232e22148e4867700f63f7c22a847908e6494c7ec407b853e465c444925f111a212444291db04820f5c051865908ca01ec31084ab088919de14f9197110e472c444925f110a09041eb86e1129e188433b8e4c8c43196423288810d0218846554e4d89363f4c20e92110669253e370829f232e221448d91c908ae115428d8473096612b40058507083a253c7ea4a138b7e176c2de8a13110a48ac7d48f9b0dc204d47268fa108ae115423c851b08e63e7ca7c8603084a015c48e88eb08193936051865908ca32ac2128f9f0836107423985070886471c2584a138b7e16f41eb891b14263ea47cd86e1048e04d4a7c84b10a36141c22b841d1f423e7c05180571041284e2ed85bf142519de3018425110232ac33b86369bd3028c32c951494270a7c8cb888d109209047e2891b07ae04d4a7c807b0a36115c7ed45bb8b8216fc2ed8e7f1cce3a0472686e125f62214446888b23aa246c424896d0e1626bc3ca879b1ce239ec2dd8e6f29f2146c22b858b1cee06d4051846501a516ee19b8377070a3b5c73540c58b7e176c2de802d002600440628a131d2e1b8409783d704824414731950f096212cc283851b083a115c72c8e5b0c06196428e85bb1cbe25b4902870b242a1e546f451059e261b8409792fb110a2234445891b10b625b425992150e16227428d81b50f2a162c7874a138bb6284c88252538c06109402b840c9303494c0de898110b6485276bc65b058d284e2de85db1dae04bc2df83d72a32249442e921502aa30f403e8c4d1426031c00755198dc204bc25884b30a0e146c20e845720a240fc81d8465084a32aa76bc12f07ae090414f8ed6aa2f10948ad51058dc204bc7a1829f232e2214446888b1236216c4b684b3242a1c2c28d81b50f2a15548825487868e09ea882c58b1f1103160628f8e9e33180c21286389dd7122420d40c5818a460276bd487232d031609785c10b7e176c01680150026031474f92fb110a2234444891b10b6497c0ab81b5037e3c647758ed729f2146c22b858b1e0e1e5432c84650d093bae0978e9f25f6223442d8157037e3c640de8eeb036a313419b846501960ebc7838a7d0b1a122422a40c5825e176c01683d720a6090414f9197110a223442480c500f7) (ReplayFast.packedGroup 6 0x5720fbc1f7124607dc75c822381820b8a0fbce3f0b2e16640fb8d811b3a178c01c8e170446374444688490e9a33c471483b90b0a1fd43f780a31da61f2c0da80d31306377a1dcc5970b320ee2678ce3f0482178c01c8dd11bf238823a6c88d11ca33c427a84f70e99088e0fb8d811b3a385c01c8dcd1bb6196470c8dc103da36c46ee8223013937e62328659014633c46fc84d109ea13dc7004e1984321fbc1d083ca9c2f00e471f85e31c2e239c44788a49c2f3e7c6788fa90e99383e09d815c9ba300e446d451f8b2e167424743b983da1612111c1f71b0213d42688e3f0bba33c41118e1d1b9a37f41eb86c308d653944d442238fde07dc6c084f509a21fec33a86dd1c7e33c42a180c10446165c10c859d1c0a147c03a83b88a3f119405186fd0bba1d3441888dd11ce238436191db1096497c6e88de9088a0ce406992030a3e03bc11593169c030f54442888d11ca3cd47008e0f16d61b844404e11a3b637a26fcc5970b322234444884924be034c34281b50f2a161a6f0c60500aa0a4c1304ddf88be38326d8c1ed0b2e166427b8eb299e313ac4c047f98dde13dca7b474d9c0a38847238e2d09b23cd2382c5970b3213cc902898283ef36040fb8e3b0e0a38843a68f230fde1fe43b484630b3238b428e8cf08e9b38ec0fb87051c42118c7918e3f0b3616646d88e470e9a38b428e8ddf1bc2339c2d485991bc20d7c4a4886325da2c026f0c2311601377e2cb859919dd36c6723874f1bd936a62cd859d0c0a180c6d492d11c21369e42f81909233246423a4d51895210144104d4d8bc2109c14f863896d7166c2ce86050c06369c9688df88e0b38143fc81f70fde1da471d8e3f0bc200ec5b58b1111ce223c72387050e9e37b46a68d9d050e20da6a6ce3f1a4236bc68d8d511a9a0a946ea4d4d80ae10842f085970b3a124408692509a43166c2ce8daf25a2385a68dc045055a3466032809896d7137c72347059c8e00ec2f087f50fde165c2cc84df1622238c4b68d4d09f6346468d85490a961c146908b6b0dbe1b8c37087cd07623be46f04d4d89be17842cd8599027a133c36f8708858f166c2ce86050c0636c49688e1883ef0b1c6c091b503ee38ea1dcc129092907de6a687f503ee0ee46c6c9af1c590ee62698f2083ef118c4d780c10fea165c10c821f0b32380428e8f2119de15642ad8cf316b20ee40fb4d4d935e030470e8e251bfa11a42698d4d1c52165c10c821f0b32337c67085490a9633946c68b549a9b26bc70e8e251bfa134c23487f50fde165c2cc867519be33842a4854b19ca35345aa4d8d8f8607da452c5e324410b1e1638d8089f31474a7c42c79c7638fc26884f909e236346de8e210cbe4a4c700851d01e6242448288a5239e53e46ef82c724d94a4e32f84630bc200ec1f588dd11ce476c44780f31b32236c6e8526d8dde3be609d8336858f0ddc1634d8d89e213e426880c11c7e086410f85991df236446d08d991b2a178401d8b110a3a237448d94f91b121bbc09d8337070a07dc6c681c3166d3be671f84d109f2381401c85e31df22c4471d4ef98bc63be28e1c5ef238549262cc859d249925564c58954a46b1f042c44983a8ce165c10c821f0b3246d44c152058f8a160a900c23123ff202497f91fda5761d5a73bc1b51ced47d61b391f4a38f1fd43f785970b32160c2c281ef0f95441627689aea10348d44714fdf98a62cbc2a58c509f531f042cb859909ee160a7cfc5f926013cd622f83ea9e4713bc4c04efd87d63be69b491c29dc7173c2674ed38b2e16642c14eb98b32167405e867108b13ace3e285869d031bbc19b4e778f2a162207ac5990b3a114c22880130b7e0fd2078c0f101ea2082737c98b0ead39ae020943b07d52c4623483ea82e705cc7358b0d0ac22c42735c54b0aaa2c5272fc223043217e4a2391f7025135361dc87ce9a7b4c943664c77802216f48dc4ac585da09824c0c59b0b3226024d7c6ed2541260e0f88584930304f4264497d8c6e53c404549238b321674451c66508a12286033841891071e440d8839c906319642f394e68fcf4e5c9d246e58dca1df419547318aba1d4c95d92fe8377092415b41b780e24c4a0b9cac1158a2b0a063c8150ee1031663b863680bf0a94a4d405b808e3a5c02f80c51d02031c79a805b0dc21344023802d00264bec442891b0966146c22b92fb110a476c12081731e01016e01680c7018a17b474084d11e6a3ca412086e1008e0f5c4a1897d110a2234445891b10b625b425984b1242a1c2c384859102e206ec0db81bf10021dec39687a9133a268449488fd0a16148c051882d00b6353410844ab80ba098212fc611290d031e0268047018d017e023804d00be031e0978e7880bf3a04062825f0dc21344023804d005a004402f8e671cee09042f680a32526171c32a83d71236220441084b10a0e101c7cf405f9e4603142f68e8100be091c32a86e109a200b41eb894312fa2214446888b116a246c440885b12da0ca425892150e161c241b284ab0376200430191f480bf011c02f80c71e46543479185ed008e017c063825f0caa1b84268802d07ae24944c1887f09621c243a584ab0c06101c4a185c7110a20840518f05299a3c0a255c0110b8e141c20e80471df503ce051846329bd031e12082451d3a199c742405f808e017c1208e9680bf179432a86e107ae))) (q (ReplayFast.packedGroup 6 0x415e0a3835ca08b011c04a4f49a06e3d2422f90449cdf39bc822903708b6415aa82c07104f13a0e741828d1d3552560369494a937526c74b51f18e5e47c454351d78c0a37848eb8636a3333c448cc8eee9dff3bfc78e84211ded53ce1c383369fdf3f446d48feea9e31fb43fb8770a9cf004c00d8098a52b1cbc0b79294a9cb413c1468ffca9c71a1c11254df80ca018c1ae54dd9012532e11885a8a95b1db4328549b85163ff2a4cc45d132546ce2ca943f130d09868d9826091e322544788834a92f1ae42495495869a09eaa49c47f00e2106a489d0510d86413a47cc8f91225523e74b9031084640eaa45d3810b51521e0188e8ea7eb20249fa547f83da0272a2ac22d27e9511624d81b8a88747544c6543b8ff607a48f4542f84764f969f29425844204a24b0c9610115504e3a79180a6a308a49a8540f8282133aa03c7ed0fee1da29fad1fd0b514f9e4248338a7cb16fc2de93130252360407e86ba81ab03542d453c58e5e1d5a737ce6f206611848164e6f88ba119c82040d592921cbc73740d181aa000c06853bb80ce3f4a9d2d2bb0b514e7e04f80cea72f201c9cb53998e5e25564aa8756a72f1cbc9c6c6c70eae262c4b9536381fa0c12992c94b12ea1b1a98fc3010d754c5e98b902d08ca3cfa98bc46b08ba3d02989c213043a04a2976c23503e14b4623d9232a567019c20d52b18dc604b419540c5818a0f9a0abc157001a034a4bec2350251086609682189083015446e88e711be46bc42091cb12f936660198d98a54317a4a6e529387aa532a393d4390e4d4926945942e867f08c419f41c584620712915c105271948262ef94e298bf00fc62f4f2980723ca2418c45d1061017e2ee805ea40f08b4a034a87845e2a1a6eac60b1ba936360a18d8c823308cc08c4b538bde2d4a902c039232d480e01e91969e6b00ec79a41f78bc207da797c0371e5d2c4601d8b10a38f179ca7951ab8a964f9a882c0f7273d41ee0ce93628b4b163c2d24eb98bde3ae27f5c4e928a93ea640e83cc9e470104a824f218746504a77ec811135926a61e889a8934f0f444d3498d848a2632769c4f128853ae602083e69d6717bc2708b529c974fc414a82a31d35391e29284569c6f1d1c9cc4e318c1618343fe4e2d8bea511a712c237281d0d0e39783429c3b02c405683089c334bfc9d384769c2f008c00a812503ca0392702c1a70a793806043836127b537e62e585c30c9137b603784189bcb086c10a81f29bab19842f885d89b9b0acc04d4dc18c26106a6dec06b044936be15082a727e936a626f84e51fd5368e30282609b43109c211907a9b3b13945ca4d99850a3656a1280889b1b087c6c4c69d066d36062ce80ff0449357612483db0c3648ea6a8c3b51309169e35885d882330c4c07681190b4d352e11f93ba96af02ec296845696a7010477e4981901a1da2491c599263d1c1611681c8858f20249ec42198dc60ca20dcc809046206e4a0241f788424b9a046cd2107a6086410f85990b3a187c0469105058e35ac71681f7006e052c38281f31c7606fc4c089831c423ae422989231b7a027c721824508da034c5ac8b531aa2210a4c1c51d08c62d624c0c5970b3616645ab8b6f0a8e2dc2163d431011b34841e989830b32167430f8dc11c0a178404681f71b020b1c4c08d4b1ad636747218e2d1bca090402086e71aba220446e83e708ba49347104d5d8caa19646e68e209a97187c0468d811a42370416381f71c0a36bc44b83470bc235ac6ce8e431bda4924020829d1c421174a6849af8dda133a046ce05011a34846e085e1007e0fa446f91cb135e352a6abc98b0ea5352e4c186371b3a0a646ea49af8d7a147a4a1c1bf09911dce377871e899300f49049196829f20249f240f58482250c935898c811b023407a8e0509ca391a07ac0f509a2363207ac08d09b63812046cd2101ea13442e092a10bf635742fc91c7173e023207ac4d1288a1344690859b0b3226bc8c7808d291e1322046c08d1a9613743828d56811b052c8c584d101ea367402b842507a6178c14f814f011a1dcc443922a829f0a7c2f18241029e465c44288211c42028c6b54d5d9aba392c26e8e309abb138c26b8e36935f13446ae89af1c76138c7234d5d9c76135c71644f9a40e13e26a0c0430162209262fc4db1e692dae01f83e911ba22d4096832927c64ac23fad449232d13e601e815487cb0104a5642c79b0207dc71f87f5043e16644c082c71b323574a3f91b51f5236546c88da10bc2116c26983e511ba246c27c8d8924da0b749e246398b36167445042c79b0238fc62f82c70e96178c8da8b6b1b8e0a6431c8963111e0942163cc5f0e9636040fb8e3f0b3235aca3f82c704fe0a64143829f1a82368a163c0410bc6465c446888711ca472c1f386391b523ea422d82c69bbf0154a134c5f9bbe38fc2f18d81130217dc0fb85991bf235aca3f8e0507a201048cb8885111a23941f383e909a23ea439186df18be116c2698e1c98bf178c12082c71c4a317c440498189e226026fcd1b51b01377e6c081f71c7e0a64143829f1ad6368c13f8d419a82048c9594ddd868e0cca6edc5f923ed317e2cc859d087210d462f4dcd8b32167405984589b8310847024db1846646aa698c2450bba524a678c7ef04320f2a4adc5471a6121de43b895a930718143018d208e9b008c0b243b98046) (q (ReplayFast.packedGroup 6 0x58662ae854918a14cc62a5819b22954cbe2af9330a40f15849979206a5832c944038bf525822fe20e3c947040a21bc0e3561780c60602b0ac0872459584e60f8b3b191231bcb07c8012c1d58460a98b2eac1f08a40a98703298558362be8d4aac17054c5ca5609832650daab7c16f2add3e0e2af8f82a5834ae410292c0abb315e4aec52c182a64b02b03c36518ad47f6ad1872d23f958163e18724a74f0fe49d385a8abc7182c32647058ab6054c11780830b46578c4a382050e094e9e9d3935eac07007c20d560184920ad2affc4c30df557f614b8ea8abf717242e786ba9267165483d877f1265530e0b7872f298557e60cc8838a5770d641ab817b04f1315e11895a32576202462b55f789721452afac213079556ee2b395baabe71cb4a1f55f182a60f8c7e648bb88fe145a3bbc49b28090d0e118858f0e5e05bc1de88070ac24bfc4a4894510c6230c4c5943f12a606341a193e30eae1ddc0a6803106560154316808b107e22eaaf7c249049a0d5aaf6c1472421549e11492ff1292251c431886f2a4e0632499c93312b157ae3058648abd300cc4158676abcf0db497945a78d6a169a430c22f10c1579640087030ea5578e2ad81530b465786977818aabbf3f347ea84231cf157767f386c31fc9576e11f9408abb312f470255a98c5a0f8c7e85569ab5255a29c6d11f221e11ac7b6467b8c4e19ec9c655d789724bc628a851102fa106a8f6c3df07b6144237cc24d07be1be42ec512f86da44bc13291ec98af559c8b58c5727894ae6118815325e24ae2aead11d0532408281ed03d084640d2ad4c72d124e261c3ab54e5849609249b1497f92fe5392202c2312b46252449488630e5a05c428593cd031a10147d0c031011525fe14c897e9f3b3e747d0845d1f4d25fe1409086926f1bb439147d5ab5245fa3acc43312fe24dc08a47558eb21f543aa55d38f8a1c82ae8c7030cfa4602ae7c4b90a21392e72582a127e157361fc80cb1ef92cf60a58b3cab97032c7ba55c7900a571aae4c10b0449571e2ae85a0ab8b1cbca2ac80928a9570e2368f749257145c4958510ab8341ec488c911220956fe2a0821b0a3138060b78e008e0b21bc38255bd95be2b8c5738adb0e6b03dc0bac1750e6956ee3d389a3934607228d9c72f23664f12adcc703172924661df8c3b18223104596859501ee05bc48c55b7919e21ea99ac259056d1cd61fc873526692466219819b04522462adacda120ed56ce14c82811d5956c60b895af900a4de2a49d49325660ae2ad6c77d281956ae11680d48fb70a5c82747319002157411893070fb61cc2ad4c29920a5569e4558886a0030a94145829720011eae40087030f5554be3f687f72a5d15ee2bd934290c3020c916418990c20622a61d4c30ea5466e0cc877d2335569611895a31292262c404835f06da29cc8b5842527894c56397943e9aaf355c4ce41cd822a4c540e655a3901216a2ad0c85f150d567e97885a2ab3b05fc1ae559b81963972accc4651e25565e14b8fa4ab2b2cec0a98c6eab2705c4087559182de218c4c58191054a4f12ac7d37322d55636118822f14d124b6118892c8a1330740b78508ab172ca40a98c16925b4fb4ac44509983a31cc39793e3125a1422ac4c1b91831561e9e68c80ab0b32048b58c1eab0718b49cb558190ce263c9e2540d877a1cd49c7940caaff30fc6089405125a4f8aabec853022955ee109853ca66b4cd423b532b846a3602916c1712ad224be9168190925705e4266491582de0fe439a850b125624bc48a8869265608040c855799f9a3f542108fe4aaef0fdc71b556982e255a2abad035052e3bcaab9c0871e2155c60b78342aadf0c841a1556d8a7e14e40d59298aad72024ab3556987f21cb4285556784624fb2ab2c80b0b51558e40585a0a67708a499d818ca71b201c9c64fcf87c615940a98fcea333082c23b4f919f224662a9fc62d2a7d40ae213842520555586316932492c3015c4b094d6a8770124a1d555f98724d04620555d871e0892aadc72f06ca1d5a992c80b264a16a23d5c5630f55556678886c31e25555e2ed85bd0066465c4468889107e22b4045831700a20bac13e51ef82860892886d1ef03213dbe0b78f6b90164de27b4d10d1ede3da422e8f6aaaab17cc2fa8ef6aaa72224456831e9e0b1fb49794e63aaa63c1422f8e62aaa71174780554b8846552aaa8c6090821553e22e8994aa9b465c44488ad062d552e22e9152aa2f3c4ca8b917caa9300cc33b842500ae20aaaa3d541232d55160bf835aaa8753f41285541911222b418c553f900e059aa9ec041232d53aea758884aa77007404a553991b225e2a9bc8092351534602094d0a8bf517c4445443a88622128d4c2330b5246a408a44ab8c1212aaa9ad16d1f2a117c8a65533828653caa98d17d1f1611ac8a1552f8e321da2a96c141099954a601c9529294154ae01c80d12a53211c8cb53b783364a1c9db41ff9e2607f68a2842322b5073e90e8444839b07340fe81ce8327150c6a5418f832607fc0c75527840a0722a92c197105948f62b093b9247a073aa91c4e516a5548620d81050609547ea8280710d723702a8ec00107cd546e0d4919caa330a8c1449000aa2b0324525836514e53b76036827a9d47545476e828d1d455456152828b20e152b62f994acaa233e4475a4da380ba368aa86c5711a95) (ReplayFast.packedGroup 6 0x1fb406495e72b094f6e3f692f30fda0d7c7128c630cea09ac03a87ed0d320324af393db100e30746218b390e5e05bc316822923e54f6e118956122d630428f7c5f70d2d33f63fd813f23dd318e13587ed0d3233f49378e2525e6579c6a883a705660b8c15f8c6327b6122457580c9100e4fee55c8adb15de2b7457183bd0e5e311c3be859527f54f6e57587ed25e60d7c71291b38192201c5748ab915b656ac56f4c6384761fb493783a705c64b0c0b492f306be3544712869927b61224b139447236603245fd8b3b18c6307c644948b186546ce24482e3057e1a6406491b318762fbc6128c49165a165407b83bf0332311c11495b6a367201c31695311826312c62c91b3184d4f6e11d87ed24de0e9c17192c302d24bcc1af807527b6561c06453db8fda49bc1d382e304764b0c0b492f306be354403a80c9279a4f6aaabcb3917f232146308c1d2aae30c29edc6991886321460e93db18a555fe16780bea9170efc11481991002522a961c7fb2cc255b4961551b835a546aab6c0b92cc1555e11483bf0332522e3be872f0b2a52229d7d48b085933f6091826a92b7256c67e4d37808200f47e64cfda75e34da4add3af19fa4ebc4ad426b84d619843f6926f04760b7498994250da63604b2254938c26107aa1dc7f30fda1f2cb248722a85f16246298c7b167232142aa9138a7cb164cad652c181f601ca903c199240d3e863f982d7073659824fdc4db106124b602b882f806620ba415c0331056093a41dc06d2c611cc602b805520f11426211915684d7354441d87fb0d321fdc39883d92caa27ec07080df01b2047c092943123ee0fc4a1d85c52c4e0ae415e848908fe09641af93eb1f4213fc24d814126b609ac06492c10a1220244964fa190761cc44fd91f72c4e12243fb80d901be171423f93eb2caa0ae42df92d101c2047c092943b01820f646a8810d04fe1fcc2a185891f4206540d881ab2cc24d6c170826b27ca56f4aab955918894f961d082bd05720d7c12c869901924b049f295592bba54fc4038185285e2ca29f2cb3b190208a4404942ea583524c57549fb9076597c24489fa9f4316342c484e70a8127eeb2396448e63354441d827f0fe61fb434c87f70e6257ac6fc96412cae176c2e085c501fe122423f847b2ca64f9406f80d9024a4faca1d926f25e6579c1d383a105ae0d7c15789fb0a0a55b40648fa129264b049a891aba3562cdc59c8549167d46ae8d58c510abe31ea9a8d0a305da42124fdc7f701b2037c9f596532876030408687fb0d32150c2c685890a02126c0a0852926b60894028816913f62b7c0648c43037230fa4fdd48f019209444428889115a0c7ca49880713f62ce40dc8b3493f709041149351007a0534a178199032e27ec410542fa6d6072c6428c73186221b42c995f2a7cb50bcaf5473190761fcc3fd87ed0fee1cc499493e501c2037c06c811f024a123c23f847b24de579c1d382b904920964b1893eb003a01b41128f9103662b7c29c849b2afe0322a1dc7fb23d14f96a12931327ca08ec6c053e58fda1cc499496588e634f9408f81250e62354441d80d901c2030413f87fb0fda49bc97995e7074e0e84a1d835f05720964b18801d00da08940ca81b30ae256a40644731a7ca049408f883b091e11fc6a887ed1f221cc41af92f28e63037c07080c10fda49bcaf383a1057258c40368adf0b1216342a187fb044a248c0ca852902ba140437e96130e622d3ab09c22926d6310a398cb51169a1cc45a155bd922631129f2cd5110761fb434c87f7284a597c11e848902524f94afd80fb0e3e370428b8e2525e6579c1af8f912b7a598c2b880c91892584c61e95d11871598e48c95bcacc319ac16a565fa84a4c4c41d823b2cbb3604247565b8336066461756599076123ab2bc5f32bd559562fa95eaaca708d40708128aca34ca4247564f8c26105aa12c215284958fe07d817b00e5589e2de963e84d7007c00d801104d605dc03955a98fda1a647d094932b522cb4a9f8b28ab53593c99d816f2c4e304cad48c10ac9f562c0a9953f1879524e56d8aef15be2b849edc67d2b053e86b098aea92332fbc48c8c38991f1fcc3f687130f9520ee086827f0fda1af4b2780df01b208ec97995e7063e0d7c45888ab107e221c24686ab0d5a043413f87fb0fee1b5408f82b929260924b1893eb00a201b4112819510763e448fb85db04a240ec74b8425209d20ee5f78c43077e163c56f8231191e30ec07b883b10c606347d093da991f05c40b78c8ea7d747b49f5564f8fda1b5411d812901f6579cb26d6310571592e12582e2ac8b1aecb209644ac931fcc3f685770f9d591e33582e2ac8b185415c523d845a48f2ad5c62d2b55590e2f895eaac831fcc3fd87ed1c6257acb1fc5bf0d7558f62b4855519dd58ee3968c18ac732ffc9af8c66ac631fcc3fd87ed2c6158de3348454ac6b02bc0568224870f050c1c38330a33301ac20d450b8e5a0fe48cc850aac67157c5df5631a53e09f2b17c6ad092156f6ade8ad6ac5b13f428286ed0e3d58ae2138e5cac531c0c5995627972a579c60b562586ca583ab11c7f30fda0eac3e582a90dde084c94d5621a34250dab0fd1fb028e1462b0ec55b2b3d586e53b86ad14f61aac34c87f72bae05d453f49f38d561ab43fb8a6f17fe27bc4f98beb17e62c9495e960f17ea575c5f7886117ed))))) (q (q (q (ReplayFast.packedGroup 6 0x6549ab8541288a31e2202c21307990bf612e80c91512295406a86bd04fe0c7c458883f115247248ea82310b1e1fb4356825d0fee0d0c4a282fd06be54541e38a6f14f60e841d380f7233629d217ec6ad14de29ec07b823110120d0c4a2890f114e15842c7827f0d321fdcade847518ae101441a93ed05fa29cc942836d0746466a62bc3f7101208c43f686990fee56949d383c7079a315c53f83a7042a587c5394c6580ba098a06ac7ed1c4a0352604c171221a4f6206ac25d0fda1fdc06a836d078e0f3497e83a7076a089c10a8359064231946048b2506262cea604c0c9181232246408c33143e288c8e6834298130c4c5ff93db18122fb2632ca55019229d45448a8318133c8446a834297e7164cac94ad98ace4c6a1a1c801247d04464668c6481ab097413f80d507420e9c1da8343019256a40888c1f06262faa088c11116762fec6198c8903322a2c43695eb18a904461898b2506ca0c4c403822f02224f6c6a5854317e2032c9d84343949629cc542869906852ac633e943686870324a8a8343150629544038a8914de29d45458987132e4f143619608868745ac52a834315112a2e45f88cd27c60bb4623490bac42311a06ad27301a920ee10a85ae8f9b15f43e641118466568c4a2858f0222307c59d8bfb18660ef40b780ed2bf1035641d93db1076035406495a925c20d7c485483b84ba2a0c06a883b0191035605782e90cea09743f6861f078e0f2c1af822701922a2c9ed88092b52044406a8c1e95171a6456c8ab1272e2a2a56cd325150916a62ba9342815f1fb471280ae885f03bc0768c08815f2b64217825d015e4f2c47d8bf2815f02bc2d48ae88eef010c07240af95b210bc12e88fb015e4f2c5f940af8b522ce4064825d085e2b646a086a90d5a48cc2d487f301822a0c11488fb17f2318462980ed284201d4021811501ca214442680af1252243c8828c7b26ae15043bb8c72a8432434b264d4191f61fb434983b5078e0db417096311a820ae2486c36d057911c608a890d08e1481e400924688df05bc0b393c504b2263c23782b895b31fb471285a904ba2b641da927327b60ed49398a8295b3097421785a915b223ec9ed92fd06da2fceb18947b05712b6612e85a901922a0c93983a70182352c2a18a4b150a51e452a467b8cc21a5a2d4d2070cf61ab40648809085e030456c82bd00ea08cc2d4894b10a6045407780ed17e54c565088a0f239a30a295ccb29262a2caa56cc36d06be481c11987ed1c4a19ec35680c9101210bc060825d0b52252c4298ad900ea4ae2903c7ed1c4a0324060825d240e0f1c1e683a1074e0ed41139612a40f0db4064842f10770974525883b14e527c659289f113da4e4c5f64ad98466045492880ef01da2b6233dc0c9018209743f68e250cf60f1c1e683a1074e0ed411392072c25494640485a9279a252c105957c8cf719ec1af836d24a256a295cc8fb2c9949463f68e25019210bc485c1111076307a088c2332b4625244c588c3128a20242c7831313e227b45928beb077a05bc8b595672ae24f14a10811100ee01fc6f0812d1072549444a467b84ba0324525836d06be1fb471280c104fe1a6411895a3128e242c4a4898b101229545398a8514f21cbc0b7956722d64f1433d855f2572015431686c324a211c29b6c6950bb14b8615e82b700ca58c2631c96f0f4520ee404958f2acd168e3fd883b25c209f20e3c2310b46071cacf442f98c64bf4217520790124db46448c33240e2cea9b6c313164a2fb49b68bfeac27202452a8a75240e2a22af9d4e910451f262b987c888df219c23755eb8ad250ca9b6c56126d9554602e9550abcf010c04a55bf987a2cb456f960f189156f64028e18ab6f4dec5255275876a49d2ad6c23327e956ae47d841a80e71054039537b94e6295453e960f151146a6404808326f6082c8d4520b8fe61fb49054c638fda3894631558188464572a17c2ed01e9318e36a8c630566030412e836d24e6352c16e83a7076a4be4a1795812b532bacac2c31315ad56062a1835f2b0a032430f8c451912307c54388012b01561611783130192201c9d8cb2517e22fb49d88bfea8f3201c1148a8914f24ec453a542fac8211fc5428a7703fe2a2433e8a78a7f71b44b2153db97f20c4c64051fd901208c48fe4fa185c20f2c05882131f414b0e09e84fa804b005c01280e4885f10bc356825d09213d466d181131d6a0bb47544da39e9a0bb47a84ca59efa10947c54c638daa10ba48cc3cd042a0d6a47dc01128f121965f78a7706263112217c49904bb09743f68e2484bb318c246825c88571fcc3fb95be85e72124067425d8fda579c12e426b8842535a12ec26b18c6097406487ed24de35441d38ae90d5a0bcc09186d305c50bce4048699057e4fea12ecc630da609ac0478c630d5a1af403a810d04fe1fcc3f6869924de08ec9798d51074e0c7c1af88a9239246bc09182e323ca5984ab692c3004605a40c0850726ae03249e68c1d123209741f0942e84bb4f3459c83bd279a08a40c8885f10ca22fc47d93e3085e10ac6d1825d0c460bcc20885951072066c0cc8ca4a3673e8c01c8f3098c71fb47128c632b0a1fb4af393db15d61fb497993db06be46caac3c7c7265153ce3fd87f706ba089467e94f2a7b74f6c63195858912589c33095619aa21a5aa45c2dd24e54f6e13593db00ea) (q (ReplayFast.packedGroup 6 0x3eec07a90d8a62b17e4a234f7380ca3dca981c21b0a79238649d88e0a5c3154c2af8d16a5ab02ec29981b2a5730104a394fc3a5723f0c26f8fb4a573138c27090cca4cb03f409452578c2a09da741c65f26062632515ce831455494698994252cb948fe30a931ea11b3af485b829320bd400e11681532c393c6e767829f202d3abe757908d20b20a1478d4eafa0063a741438eaea0070a7c80151c38c2611fc35d519ba16e42cc2138ebca2bf109c211915e9a3f18cc3188d1ea29b02aca485001a5aa3c9a741d0012b663a0a413c827049d289e8e185ef0082289a89dc5eb20b544e674b8eb51e2a3c0407a8e78a007400c14990589d73470c9b48eb8a21b17b487c51058bce178482c50638bc617a42f7914c9ee7185413c4e19a4ae17b42f790cc9b331b8c3854d41a1da13947dd4d3d809213ac9754cdf9d9a0a747434c8f8dc21c2a62bc65f27f130b626c883098373b2483282852021305686890c508463b22545d0d11d9210948744a2b9d9243a41499064942308b49b54a0f8c1627e62f8864c93eb01546cc49f39d92404414f90e893e33b6c810828520dd2726319863119f527167d18187204126fe8a2918109b245ca4ddc03f09ca49924dcc05700aa418a4d5c03d1ce5268e2f3925c9267432c86a84231d9d235686890c5084243a2462c3bb126521de2a58cde90c30d94a614835aaca18b469e48298c5a1b323d4c7f70c264bc4b2747538ff654b22d1cf5b21d2404484b85e32a5112f62f794d086831cbc1a04477a16a43a43a790ec885f1df40cc837f93461ea217ed3b911aa311a163d2cd0b110976b13867a848712f42c641cd90124e9416341c788463dd20e2c66908f611420cfc7fb0cd60b54ab680b5044904c611981c681531fb471280a881ab3e3c2329168815f3dcc89c89ab08da11a489d40a981aa02a40578693076a0b940e292730fe649d4b2586ad0d561aa48f281312cc2067c0138585191e1762098c7ed076a0f2c10983c706da49cc349962302624a6c0148334838f032c99741318d26592c35586a90fe60ebc0e292ad026217620cfc0af0d261fcc0e292ad05ca50ecab686ed0a8104c63f687f30f9e323c3778a2b0b0902a609880d50152067c9e5927307420e9c56b8ab90d5a0efc57780c90d3220045718ae115b62b742ca85690e5e1df40cc88772865071634882e8826304c40cfc0a901aa4f2c9398977074e0d7c0e2819f0192071c356869910022cc45968b290b2a2a1c95c885e838f2cfc0cfc25d01aa1ab405481c5015e03240e3897724e60e9c1d0823f27961b4c117835f0d5a1aac35487f72c96067c4f983bf01da090c1bf82fd1822020c60980cb0ad2073217ec59502de583c08782fc86ff1654400822f0d5a1aac35486990fee054c17e81990efa4a5460889f92b1621842ec95d718310bf64fe8c251856176443095d71859090e6148c1518762a2cad041c792ee0d7c93983a7279608bc5ff8c67189230dc61183bf01da16549a641c581aa1b4c12e80d50d5a02a49e59273074e03244bb835f047e02bcb25819f14f61aac3548a7314de26e49bd80f72c3617620cfc6ab0c860b8cab696610b46487c15c419784960b7a054c0a915d202a459c80d50152065c356842f190a032411787ed0d321fdc0cf835f06ca0f1c1e68c6117f230741d083a7042a16541df81c4833f03540548197190a1ab421780c9045e31842ca88010fda1a643fb8bf9077e067c1b683c7079a0e841d38215038b30c41ac81990efa0c840a3837f11a6245c108847702e20fdc9ee8c72833f2fe41df85950fe61fb434c8c1d02de555c1d383cb04260e6c19088e92ae2231448b821108ea066c218854118f5065e054825d150502a606a80a902622bbc35686bd15724ee44a488c30ac2201411987ed0fe61a643fb8ae3137626fc8e680ef1c322b741fb83a7078e0f2c1af836d0426085456d839b064223a49bb851915cd04c612e8a4a81530bf406481c701aa1ab40cb82312b46251448788090b1e1a645928b31077e03b49d4847707ee04c45948365015104c63f686990fee0db41e383cd074e08545958359287e051c39693dd166902a64e489c50462568c4a4898b11862514404858f16524ae4397816f2ace55c49e2837712a61d4c41c86050dc604c43bd87790e0202a40cf887e832f08c4ad18945121e233440487ed01aa1ab435e87f30d321fdc0cb835f06ca0f1c1e683a7042608544f883bf01da4c549d4847708620f541fb8243038a0d62121c9f5239a303a0cbc2312b46251448788cd10121fb406a86bd0fe61a643fb883501de4ea423b843107aa0fdc0cb824306da0f1c1e683a7042608544f88359077e071619081471e424f742a08c2d2cb60712121c69910124ea41ea84310d7a1fcc4fa8c13239a10cc6078c1b074e06c49c241978462568c4a4898b11862514404858f077a1cbc0b7916b2ace55c4a1f8753107201dc03f82430dc604c41958197105120d64a488c30fda1ab435e87f3141e28448e68c29074e0f1c1e5836d04263054ab7839a838f2cfc06482fd01aa08c4ad18945121e20243f686ad0d321fdcb1c8c6717fe0fdc07783bf038e0d7c1b283c7079a308c1d38215186e0d640cc8147038a4f7463c41c78d3220243568c67275210c407782312b4625142c787f318b2032c2af843324a2071c63f81831072) (ReplayFast.packedGroup 6 0x4bf46a589ad108a50e42cb8dcd0b16024c933863b28fe1e2429392c9142a1762049cd4b24e60ed440e8e250b161234357830705ae47ac110821d047e121c5a186d7135a211417585970d7a193c718860d0a4e145c81c904716da26fc96489a30126523c7918c15167e316454480cb1ca12db65b68ce51a2a2a94ae68d04a08f219c62680c92c5231a453e95cd18b540e6624886718793736939848d103a3894357830705ae121c08087d7076a4bf45a18d4b135a21142cb85711b9a573c3274dcd89a21d2c9338dcd0f261b7c571948f1e463fc62f6944a9f1f2c640408aba9cb708ac0cc93b3188d2b8e5c78c39165a310456f8a771876020421980cb1cb5263e516886714292366a7191ea90cf1c0c0644101a3ca040422a4429819220043968757131e21d443388d91fe210a47c783f915c53fc66208b2d14ee066ca194f8f82e20fe49de8a7a9f0b43c486d84651eb93d2e37a86f10ff93c3639f87fd0dea1462728d54715e60a0472849ada5fa1abc11f8597103a593c78687650be651644d6871e9e1b20742cb86af2c9e49cc97e92df0f8617dc93f87250eba352c3fe85710cc61f5c3c94845a4e6207442292df05ba3e3c17592d3108a414c35e8c9b22fd3c1e2fc91b89def3c9c8f2810182020c22732c4e7109d326e6e882992a81211642292d325fa1af436b848d193641747328dcd1e3d399617586bd0bde2bca64dc2eb22a238b42fa8c9b07e63fc482e8297063222ce455888728692116459848725a64bf435782eb0d7a39948db903926e238b497c83f323ca326c7a5918b208e044c19c831d11562112732c8b3091a4b4c97e82eb0d7a17a45798dcd1937555477b92f907de46e4732805b1e1a139c6a54af380662bca459c81d090e123411f88b30b5d2d0e7e9860f233201c48f54af3852e551a4fdc61104f522ce4fd881d25a649cc97e86af05d61af41da87d71c4a59649b882bf23ca2d0c4598f8519362a346e68af301063c52459cf850a8649cc1d092fd0b2e066445980c924ce37343ba838111a621d44b581cb03923c1c0a98ae09e0f00ec4d4883111ce3c1c823888f0a4525ae114822b149922ce2a183a10e964684341896b11660c6413f964896871abc97e937123ca596c5a15371860e0c2403482af0c22588c1b7827a96874bf47c28b4314b22d7caed93711635596e357874b2c460c1c8f28f85165d596633a86410c860b8c15f91e51f0a59262a183a12c92032459791a118b159265d48a8d19364dc60428dcd1e294686400877d188e46843d349fb903a49cc97e86af0b2e1af470e81ef076a1f5c16b88fb01ca0c1c0168049055e184413d834f06de1ff4b1192790a4e14ac8ba916913f63fa2969c81d0d7a4b4c96f84872c9216fc2fa85f3219a406487c804105f64dc42b884d108a220c48705649903a4b4c96f92fd0d5e08fc2cb90ed0eca593c38f89ad0e45590e5478baf01022bd2969d27325fa1abc2cb881d2c860c1c1848069043a088434890ed0f864b4cb27871f2bb609ec3eb9648ac9f1bac37487fca5a708fc2cb836f069e1c7c37592d2ac93165c2e4929f0e4a5916a86927aac870b64939563985b20c1ab11c2af257d4dc693992fd103a4b7c87687652ba50bee40e937081ef03dc17d56218fc21d5ab0fc5f10c91587639c87370bb14db6346936cac3722e416b9332ac270e849395119a232448426c910eac1f1d1c82b4f7b847a3deab04c73b0ed1580e40c92f2a77b08bc9de55f9810e3daaafbc44b090941a6287806f0839417e39d85169fe73b24874842721890a4682f9069053a0a447f94bd597aa2ecaaf6c4172c9e57ae30b87fcabc338c432455a5ab4a1942aecc6110569575e40f8e24ab9f49ec7185581a28e560478a55bd836e0c2c35c964eab67205c2d755a9a87200ac9678065061541c63168b9c935f0a0414a9070861b092418649298a0a26bc27e4829900e20a2285c69f100e18b4366897312f224a448b850aab4b0ad43088648ab47172432455a18c5a1d5a6a0cd412189567e2e69602a16f17248cc4fc39f86431c87984e51f79417e85b905f2019025e033809697af431c2138eca97ab2f5c3168bd4ab270ecc937557d809a0fc2ab8c66d08a155be76584611d89559e3f987e90db9555eaf691fa906b201c41a505782fe38dc90892d120ad55163f487f10ed154b63f887af13015496320863b2475547e31e8643247502360468e3e904f044c4138088aa0b183c32654d98be2171c33192670c95520ea41824e8a470a5ca10447580ae1b0c2ee82a50c061094a6c420788661a7c401867d0aa21dec363897911fa245c291820708e953be8bf842522b953464a792ed0b193ece0df81c31f65530e2fc8696a923139451354798c621b22329c3130ca548fe335923ea20b17bc8824d3d83d634f24d1c675134551ce39f95f6a88b0d94ab8543b8e7e573a9afc6a526bd50862f49204a7db1e24aec457b8f0a15ea9ecc7472a894b4630d9504944b19a496843b18762289288bc3db222d4ec612394ee9fb317c47ec5069a0d20a0c80a53a98c2a547a9d2c47f1b81283e3688a0ea0bf0a1c82f5397a0ea0a0c8185385a2823e2422f9162a6f708c4af05377802a007404c536bacc20b9a9b4c60b0bea19329a6c52903654cbe09182e8a64b005c00f8098a63f4044874828720c94c6e808909721da))) (q (ReplayFast.packedGroup 6 0x4a1c3d3526b84760f128fac62d1c7947ce7cf85d9089214fa8f8c2171f512486a1a803d025a24823f1c6330fc5474e4ce898b2bc946de37586ed1c0946b60d8879107354686307946ea32725948e94ad98ace46b456c51918bf60fba748c3dd0bee3a422bdc57b013906ae0d5802aa2a33a4c71c51399c06136426f8e2b0a4a38e21dcc0130771113e25b943b27a6144c3f887430436469c2ec844f0a8141ee1b291f0a08f16442c78c7aa07b088428c502b83624c127cfc7890f1a17623f1c0870fc53bde02683f48fc70d9c3f14e4f8bd6393a761c88f28411f8e3f18203041a1f648f9474d80261d32758c60d0e7e176274ac04b01660392001c5950b22000a1bfc15306fd3a4e2718d7e9d2319942ec4e89a90a3772742c5950b2202ac32f8446927310fc49c856a9d07223c33b4e5b902a5822220c8172c11000e47691c912062374220800307cd34162ca85911a09396626f8e389ca313ac954456b8b22163c2b54e4f89b20fa49888ddd8b22164c37084ac9b9b02cc01549958b22164c26c86e11b9a26522b5c79b0ad5373698884ac887f16542c88659087d345613f8098881316542c984089a0b028c2204ca1a62230fa62bc1bf0ad930fe2c88593025e12ba614c4411273476c49c4bf3827a00aa5b6d1c9081d2cf602b840a95e71b9c1944ae790260f1a571c5ef29fd284e3a587030e4245fa4dcc2451d0526b639e87fc92ff1a2c9ae48fd845e02048fa4845817a284a3bfc50f1b011d6624580fd23d61316038877e88e3190431d85d885f7464c13e4093903a3894049411584160452049c81d0d5e024c17d8543098a4bf4238837306da4b7c2438ef724e6123433a83a106be0bac35e80c90eb256dc52a8a7914f629cc5258a890ae208a44008a8108de10cc9db903f193643623acd2fd08e20dcc06486af24e6207404992df090e48ac17d88fd0a86131433a89ad108a0e843ac8adf189230e45969039045e20040658571276e310247ec77f2c711d6697e8471103a1abc04982fb24e64b7c16e84871dee26b43ac482b9eea3df42108f8a8eb3207496f86af05d60b6418382ad1f223e7c98d913902263292262c81d01264b7c939823f09891306260902b207911c640e809325be49cc11f8471098b1f1c2d74471903a165c35792fd0fae49cc04992df05b20c1c4158487061204143bf80e705ba389477b848d0cea26b442282eb0136131447e8b8f172229745638ba1162e1d64065822f0ad23964210847091fb2e3c457ca5d01062b1a262c09b020a1dfc17584c50852229656f808114ed1316262875890571a746ee477f8c36106a3acce9b1e06398475b85ed007226349359236898b177c262824105323b0c7628ebb1ca63ac41e986030dc6315c45244c58bbe3a247498e911d0a091c37183d50c063a0a260ce9b1d1e10847484429810e0214525431d9f222e3a0fec97f263d06763a185168203171c2df864e81271abc97e9273090e2d0c36b8d4b091a187c4d688452872165c40e86bd076a1f5c71287590202024c13f82b30dee0abc1b6863d0c8647ac18382bf05ae06740e4c69d06650676110854307420d7c175831d0982052ca3f84eb0ae2144c0ce81c924ba3b0472b8e8f0072551a0e4c4d10bd607243bf81fd1e464ae4aa38c1483fb4c5c74e419d89a210a40e4877f033a07f45138c3f15be29dc6128bf3202107f60fe842308d63df2214c1c90efe10a40ce89bf184a020c56e44c18442087402784c10b16263c96785d9098a0522260d2af0a024b3c26085d8863b150c1f083ef2602139c2b88513063a404418c88a9235e40ec2558ffc885329e42148a7e863b462c2f69547232e221444681c9235e212418e8ea109563b0a18ec9b9063a20ac61c8b2d137e309218ec31d010643647ad833921d50c76573842915c1024e35792fd047e1d6440e8e2524e61f5c1da84870dae352c24689ad108a165c35e809325f217d41f791b905c615c400980151b1206cc46c8d4b0bea0fbc2b884d109ce46e498092f91c5a040497e82eb0b2e088417f88fd06ea1d2c93387930dbe0c742f285ed20a10c768c58ff1063a393c02d8e94863b462c7f88ae320220c74a5d88ae863b0c74042831891fb0dbca08864e8eb316fc1669370812720747129273076a1abc97e823f090e2d0c36b8d4b135a211417585970d7a040404986870c221d642c588fd044a041417f827b26e20b8c1b785db04ae51fc81c948f182a2bcc89c48fd8c221a1c294852f0a261ff4933834f257e17043a44759a5fa1a1c71287d724e60ed46a5823f0b2e15c43ac82cb05fe08940d98139028214023acc61106124dc4082927904f60d3c3fe41c991fa3162049c6af090e207471292730fae0ed46a58543091a26b442283a123d60c1c07382bf05ae024c3208b6d0ae21d640e488fd98fe30dc5448c67167e066c83d934f28651d663bf819d0eb22a0453d8a7520f621d68c88c46833b2cdc5958b310ef606723acc22b019626fc6128b8d185e30a4042877b0eb11dfe5978a7918a2309c6238e5b0ef6066c469814b11fa140424d8520833b067483d9191070107265b08cf3153e328411581990efe0e04469887511fa072459e852096db352c2a18b6d10ce31644338a8920720f8cae58b3e96db313453e8c7118562ccc4dfc199188e49c4a1940938d5e20747129273076a) (q (ReplayFast.packedGroup 6 0x8c4216938115a934ce5668bc7179234cc5d74d0d9aa2019c04c937704ae111496886391142106c6e085bd0b8e343434b82e9074e4d22699c231238133d630b874728dd2f3e409966d130923e6abf844525a201d41fb8d512a3233d45f28be3176a200447c8bc509162f8431686a10cfa10b4a9c86c691f32ed45f193770c72019c03a83f7114237045e788f917c2343640e8f3925e523e631688f899eb4b4422295192afe019c04c804726ee095c817863900ea0fdc7fb89af062233d44508dc11e7234cc6698d0d0c6623e647c935e9e73207445c83a7275d33d679c848b08f23fe467a557f888a4b44a8c8bf89ff3117c7fc5519a6ee019c31c881f24e64bf424483a7114237049d7c3751b1256720d6c1ad2afd4706405862d275d44fe31993ae96cf151c2af855716cd40be222865109164eea222c4452c053fd69ab8588888b3fd422295050be23de4091812700ce4e9431c876707961ff4a738ffb87160b8a7fac44510323fd47fd501b8ac208b49854ffb824620647bc86391aa20b8cb6296c69feb539c7bc812700ce4e9431c87fd07160f2a7bcc6170e7651ba1c5c66f07160b524d7c9af2a323fd27a7c5270f251116091812700ce4e9408692d10c721af424588152776107c450841b2382511c36e85c9117248a43fe809929ce4ddc3da802d008a3c9c19a83a724f6396c28d85070dfa1c9426884b709fa150c7a78b911ff63fe479c80a3019e210c8ed891b088a16e42564f4f9ef23fdc7fc845f1e733ce414096b49e733d3c14c8f389ef30c7c45488ab1236221c7bc96cb20fa117c7a64f799ef244fc80d94f9205d44fe8cb8dd10b6a12b489f4f799ef2236c79f56cb95c640fc22f8f42a7034e04ae34bd98aba155c5ec56c98a62140ab63d1ef0ed15b1633086630ff95b0e2ac8bcaab9358d4ae456c185ba22e2b59d6b3079553262de94c8ad7f31bc5ca831514f95af694585d90cce0c22aaec3512ab95656aca8aeaacd31fa437d54b58cc2199c99b5063a70658dc83151058b7e52d2831d1e5060d40de25d81792d4540d68319105206e177481a47158e1e1c542ec555387664a42a09d41322f9423e40c9668a1171fac28a5083a7064792825c73b0e8e0dd220fc6170e76107a802d55328413fee7fd828d0502412c82a8feb20b53fee7fd82992106422c7f5908e9ff740147fd8feb1ffd5aee2928588ad7316342c496b78a4a140225fc4bf0b1941fe27b947ea0ef028c0674ff7a0ee3fdc1469034a0ef0a6414090769ff33fe414c828120fd3fe6821828d1ff15ad61468f46ad67085c18556b181fe03e422a56afa0de0bb484f50258076178430280c49feb26bc7fa828d204926be14c89aead5b1bb474856ab8d5e02a2b54c2e901620b821f2c5ef07c95a9e3e091eea8530a8c14a904e925f05c44979428a9271ab4a4956a581fa0c2a03dc3f100f60fbab51c73b0a295a8640792deab3b1d1cace4f9b9f36103ab4fd1fb04f95a1e2749686ad3b19b42958456ad3711e426256998c825872b4bc84518fa114a05bc0b708fa114ab4ac57501395a4e2e485c10c9155c62959570ad2309ec94b806906115a3e022806505620262b46c4f52af95426a84847923720044009948d08355a2e3708ff0ad1311e420d56878dda568629284cca48f1cb4ad041118ad2491c0e5867510da0444170568586ca560a0e5c1990746072a9dbc555276d4aa62df92a8a693004c0219348aa930a7caa45683a2ee1b0c8bc5283a5061c7a069c0a30386118c06956818be21b5c34b567f82ca06d40694de185da3782b3ec5251da559ee2e485c10c9d4e861da83ca811b0234b27459b8b364e82b3cc3b5055159de2e08696a57308dc95c4bf38a0a391c280485789e617ec1fa43b187620e6c3c58724840304bc79485b510ad04760228bf2822f045c100811c90d70ef40b7886aa3a311748e85675874e49cab39c81d078d59c61da8ae69563200c558566f903a4bcab36c7b50ff959ae07e93630612089435b8edca6cf16f42e4872493370c5412d80ed0d42266c9b3811aacd30dbc39e8770accf171c2e78337257556e6adc8ba0accb03241b38b90acc731344338c5895e704d4579565f8cca115ab2ec63f0c8a1762b2dc7f10a3159662e685c50c915926af2964aac7347b428a8225027a506289dd0310bc244ea423c039246e211c06656298bc217ac8bf464b8b8e16fc325543ba87644caaf2c5d30b8a1a5aae7c5d10b861a5aae6c5bd0839572e2e385bf0c910c36125830cab6f38dc96893d8aaab206c35787fcaa83191c40a83710ee153fe39e8358a9d74af436e54e38bd2536ca1053e7a7ce223231bc6050c6d52ee8f0804502c552167f3914509b645ca39ac6a50e69512e9b687ca9f67207432846858cb61a127aacfb31e4a07047aa4c8f96aa33942b08ce0848b091405088208feb17b43fa8c8ea877457426c9154a86704bc26e86e109654ece2fc9462a6e3124404984928b63012c0724261a6e216cc2d8826105894dc68cb935d110a16dc8ea82c49e33178c14f86770d363c629aed4eb232d4d3e29a852f09f94c7e40e86dca6374b4408484c4a60f15841169306a62308541e653058e761442980c7190e221762969c6b70ff906be3078416835706bc0d54dcd8086373295cc3b305514aa62e78724a50f069c11b81f2a4ff3e7c748853ea4e3) (ReplayFast.packedGroup 6 0x192435e89e104fe278c7779031138300cc2f494db232d0ea61ec832b13c20ea41b9910e87530f64195903107520f641958eef1f9a061c4e043a986560f641af88c922460ea47ba8029003246fa1d4c3d906563bbc019824113c60f6c899805707be44f41ee91372776175401483cf0032044c05180cf1086208409a812f21fe3f3419b83a91c1d27861ec832b1dde4eec4f08297206127864f089e387b20f74195913707b644cc2e185cb140a3e4450686d703fe11947ba8c2d0c9e24c44f183db07b228141958eef27760a5ca4749e3804e00644f283f913c6122c95c80e4985b0cac1ec83dd226e0f6c5028f91141a1b5c0ff84651eea009c00c827f185a22e417c80e4985b0cac1ec83dd226e0f6c5028f91141a1b5c0ff84651eea3bbc899805707be44f42ea8029079e0b5ca4790a1048200cc2f480ab232e22148ea8821250a04d41bb833721fd28361ed83d9140a3e442e185cb0c9a37e450695db093128362e185cb07b60f645028f910c9a502c6fc49d988b611a47bf432b865628124c7c46b1efd23261d0870990320f1a1b4c5e711910cae19583db07b24eeca47949906d24e0438484231d5228748d7888515c51c269dd83692702263c38482b513b1263e1b483db20f20f748a983d9291e17bca4c8f912776170c2e58649299a1af40ff865908ba536c571470987b20f6ca47836907be45549dd938129323e443b2915d0dc21c221b4d49907b20f6c7c885c30b960f741ef8369055e588c32687650d7a1b5c0ff898f0846454ca1d8830931f0f741ef8f091e0230b478a48c98cb21174340436987b20f6ca4785ef29320cac7c893bb07ba263c211829722a6444ca9c91971bf2222c4648368931f0f747808edb27760f641ed948f052a17bca4c832b1f22172c8cb888b11920da4a6681ff08ba28321b4c74b06d10cae01085cb0676263c1ed83d90baa0cec0148335291e3bec76a85ef29320caa77dc3df07b6108c8aa85d5067600a419a91010dce00d49dd82971df65504384c5ef07b60f748a983d91f220f7ca9c91971bf2222c3a5876512da1c2277dc33b27911c26a1d870922b90cae1ef8f09026a1b9c1ee8f0107b63bec12093bb0ba20f3c9c08ea9232e01744428821235e22d405580a309560cac75a8e5d05d60ddca52554187b65504211910122260cf483c55419daa3b6c19e8ea8aa731af436b915b0cb2117495055198a021f1427e549b8e7a5502a4cc03500823a5aa32c45f1eb54f2601085cb131f263c13e53bb87b20f6c60a8a04a75f179ca4c5381a9360a04afe53499dde3c0422e8f12a63b17bc8cb52dd8052515a964d0c5097a4042957d0c508ba4362632d55301c92b66862845f21b128b63f887e90ed928763048c6493fb0f641ef89afa592451c7f484db22e90a464d7829093a3151cae049cb83da14024c7c9d125ba4c7411d87d7131e49cc1e587ed266e0afc4fe89ca931f006411d80210b96263ca04922904f64d8c16b8099112127f651689fd05fa28724c7c0c9074217542e1871f003200a40ae87d7139628b44fe89c10efa20040cc92af045228b44c78ad914294c766a889d0a5bb274407092b925b922c61d488b0a62f554c712881906e94b761d983b72b9e0ba294dc237281147b61da9272a32b1fa41e5502f87ba0f7c7964cf58efa406a51ec21725d1274667a93708757204c1d595f5253527364e685670ac228f24e6c9cd0ab227427fbc0cb03953d261d1943699eb1ae41ed83dd021212125e7c21b042a07d2498c73b23d923fe8b7914109b245ea47bc3d907be45bc8a084db1fc5231e0d393868fa704243e948b1a32a468a44dc36f078d1d661b7873d06b2085491446398b7a172431d94ea888b08c41a188c72889063e98b8f48819b11140c780cc8987159c5ad418f8eb2026a066c09b019a194422293bb27063fe498e40cd888a019c066838301fa026a066c09b088a063c262806718fa095c04c8047008a00b4b4d810d05d635441668317116222ac424888709860b6434b85db232e409c7a18fa3207e06f405180cc8987043418b88ab110e40d48cb891317390e0e9c18dc10615063e0c781fd234a026c03382570132011c9bb94e7088a4ea498d81b702fe33d428a84c518fa186c124863907b6049c11287d505920b3417481b30a6a130c3fe85d90bfa0f0c1c147d587660ba20c7c1fd234a026c03a818f1ff23fdc06445218ffa14c4686418f888a07f498d81b7234a33d42628c7d013612249d4863900ea0fdc29081270faa063c3ffc7bd0f661ff20c7c17f0a2a089429481950a86199c12c82c70d2e4f2493c81470ffa0d643ff835f031e03223eac09b1ff24692163c2c70b1914861ed844503fa092498d861b036e46940bf8cf50a2a148404d806704ae02640238045275218e47fc85050faa2f3cb4d90392cc618c43d1d3851f16118c8b245218dda0aaa1c1c4c518fa06dc31c91fb0dde049caae8336855717dcb5e418f8c5e0afc33a86670d2e176c9f7956315d2310c6428c7b186210b43be88f511ee23fc466893112de226c43483830a421e8c1559465031d242e1d1890a9ff308ec9144ff7898a12241fb8c8110122bac6228231227d1116222809a9e7349cc24c4d3388f23c9a686cf4b099923e61d692dc888b4b4403a83f7088a40bc47c8d511a1a122c0fe8d3301922e745c791c10c5a)))) (q (q (ReplayFast.packedGroup 6 0x641ed80950132043413f8029004e40ec020931d111a212407983cf1ef903ce091832a804f03cc01343df85ae49aa079c0f30053008400c832b012a0d7c1ee90d900520e8493540278656008400c8095024602641fd82b104fe0d7c00680270ba2172c7ad8f431e9a17bc020931d00ba1824442935d235e0bac6d18a1d05aa0cf47b38385265e3dc446494cc81e70cac00c802101320fec158827f012a043400680f30ba20f7c01d845f0146033c421884b109246bc473888d263a41247fe89e518be287479a8fa306760cf426c901d112e414a1fdc32b00322814010809904fe0254086800d07b20f6c1ee80ab0bde01048cb888d10920fec2109165024620ac4f0907687f700341ed8a0501560104086832b07b20f748a9812310560f3e22f9076815740ec210904e805300340798a050656009c00c83db07ba0f7c8b09153207e44a421085ef00820a548b291970052223447283cf01560fac2688a0d13c502ae2e883d907ba02aa1e7c0410f2a1f148b484d90fe902aeb40898e805307bc412400f8b26164425a400d81e6281401483cf07b200641ed83dd07be44cc89b913d206210f426883ff001a1284251800f1eea00e405183fb246e02ac4468439109259fa1fdc5d507b217a42f6914529ee451a055c039048212a491b840327f1003e21e83ff01e6134496e400d87fe03cc1ec9031087a134401484a707b2281481880ab228a0ffc079843d079e0f6c89983dd226e0f7c89e800d0cb21344014800f01461272006c6590bd2003400284a5246e28d444283fb23b6111a055c3ff01e60f64818843d09a20f7c89e83dd226e0f6c8998029003202ac1fe92dd1eea00e420085b30b6e16e491b8885111a472448d8849096a002c20884352cfd10061ec903101e610f426883ff25ba3dd401c80ab04820f7c89e83dd226e0f6c8998a05079e003c09a84a521fe1fe48a385ed246e22148ed888107f6111a1fec0f307fe02ac1ec9031087a13441ef913d07ba44dc1ed9133140a00a41e78401093e0ff400784a780721276a2b8f7481570f641ee80ab226d0ff61ec83dd226e0f3c2d9865f0952231a007c241093a0ff41fc800f1042249444284a6893b0904223849d12122414200888f239e129ea8084b4893b003c484844687ff281407983d907b644cc1ee913707be44f4818843d1a6e27f426885d50b860f3c1ec83df0e4653dc4989485142e0ffc24e8a34887b0f643b99147094e40c40798a05087a17a48a2851d09ee285228ec3d904820cac01080191a6e3f3428e88851a2a50d228ec3df07b244f409a86e707ba44dc1ed9133079e246c2588401104202ae05580a3118d10f61ef83d9227a129c09a86e7206209041ee913707b644cc50283cf0a3a34dc91b8885123653e425883ff080210f4440451d87b21dcc8a383df227a129c09a86e7206209041ee913707b644cc079832b0baa00a42e183cf003213dc47b910f294e448c28e968f2286180c14e8251110a22044648659297e451228ed03120ea4e5caa1851c8ee70f7c1ec913d094e04d481883dd226e0f6c8998a0506560f3c2f687731f9a23dc88789cd04a20a749cb968f228527361ef83d9227a1b9c1958885111622d44b68af324120cf48a1968f20e923de1ec83dd226e0f6c899832b00420f3c00c8d1b012a41d402e84a902463dd2254c2411399129e1ec83cf140a0f6c89983dd226e0f7c89e903121fe129c8a387730bda090407985d500520cd419b93dd2056285c50c8401095223dc7ba89cd8072028c9c848f787b200a47e6801903d605723b9c6e10bda090401e8ed7025e2214447891b096212cc1ff840110fe10f621e8820894f0f6407988f71f9a40c469b8a050baa00a42e183db07ba0f7c19a833727ba40ac4e6877307be0f74815837707b244f489b83db22660f3c50c8a17094e0ffc51a9145145e0e9c8914a2f87be0f6489e812f07ba44dc51d85e3145e450a51dc2411e524a4c463c8c71ee928d612085e90cb24fe491b49cd87b240c412083df227a0f7489b83db226603cc50283cf0f8245142f486591432285c91b84a707fe4fe247bc02907b20f7427b87f928ae263c51a40f38656008400c80f30129231e16d90a08a3b0174304826306760cf444b90fe82bf17bc73540f391ee0cac2e883d907ba0f7c08680f3206240fc82492a51efe048c7a1803b0146033c421884b23b6239c6168b1081e7043447b832b005200841ec801907ba0f7c04c827f02be44dc89e851d20f2231c27e815d036a03844ec8f752a5603442d9884323b603ca463c3dd07be28ec8179387118e14e451f82130fd216bc4e6507987be0f6489e80290032134426b81631f99057e19580190042026413f810d00520f7c2f78041232e22344728f7f07d6134426984e11fc2057c0da81232a563e1a7bfc32b07b20f7409189d891ef0cac01483d900320f74826914122c617bc0208f7f021a048c4ec8f890146033c42588e707d613440b188f69eff0cac010801901293bee40c926e931f4f5c4c7913708ca3dd24ecd38513b244dc2318f749bf320149984c2d8b6603cc4f2904c945f1d944644a0d80520064a6349e58bd6414c2f385e120a2413c3e0968093c70f741ef916109b63f6a4c7c45d131d27868b283a988be3e2a195c9e3145e0f641ee832b226e0ea41ed8f910b9653348a286590b86) (q (ReplayFast.packedGroup 6 0x351623584bc84bf0abc12f4841884e21044d34d2180224d522a4cff70ac2152459b4cf3852e27025acc04502b9236e308864c90ef17b46cc45d38832187228fc5d3076e147a3fdcbcb0a922f0a2a5c54b16c215245ac454b8a961584679451f8a3e165c2cc87efa52a31622e9c51f0b2e16647ef459d8b3a156c43b459d96b215145aa451f8a3e1fbc2ce85990ba6114471047ef8b3a16642e9845108c2116c3f786d71ace4be470647ef88b6118c3fd87ef0dba38fc2cb859d1bfa358c2488d911b8e048c6a2810d11b60b6c6db48db8066236caa488851ad634826fec5970b3a397c24849639d06258a6b7cff7190935ae8d78de08ba735ac2e385cf0ba625fa6b5c7ef1ad6359c6b78dfd1c52116c7064dfd88ce11846fe4d6f8b7e174c2e792f9242d359e6b38d6f08c638a26b3c46d08c2359a6b5c5990b3a4934721846d1ad54cf639c87370fee25fc37b53318a565b2293bc01324ed4c8e40e8f4aa63b4b4471b487d90fa05e4289531191d240aa94ad61918a6154463d4ff7ac7a2ce2510c46d2195282639d876c9403092415c8765056926d611585691fed04662af8118922305bc0b888f0803f288400f4025825a4a5200fca01136a271c00f8017012a26f404180252b3628221e7c911079d4c062fb96049b7b17cc392406f80de36f2977c80b26794b860d88791283e132c1cd52dd984207ca967c10700554b2e07180db20914826089803327ce148a43ec5111c6e1cfc19a41558bda0a74904944904a10006000800b02a9103643e840c896704bc25952c58b9a171432752bda0623a5c01a9051106320c481f52a58f0a1f2a3b5c7f70fda1daa94ac24129054a4e2b885af042a4b32946c22f01064c8c41448f191e22872945c611049217cc3b091f92c9e477633785d88c271844158864c8957184caf5405d8c120174176841123ba12aa942c8090462021c89f400d801a5af2155c00d05551c560068714a4ff00349b64639801a18e2934c00d2711498e0069698823b003408e5259801a5972924c00d2601491e006927e9b9b00346e6523b801a512a8f9c00d23e53e7e0068f9e889f00342274eb1801a3ac290bc00d29d506ae00681aaa3a70034ad440dd801a037244cc00d11314716006951ea37f0034a9251bd801a58728d3c00d26c111c6006847092ff00344bf519d801a546a0d1c00d0345169e00685a69bab00346ea4727801a1c9a8cac00d2831464e0069248a2d300349454c21801a30828b0c00d26b544a600692bca24700349464999801a266283dc00d24d141e600691c483f700340fd5073801a48ea0bbc00d02ed412600691a6a05f00348ce402b801a00aa2ecc00d0bb13fc62ba8d4a9eff1bd429384ce9eb300348fc866f26013d563cd86829e9b0c041714a2f849228bc0fe4f29807a3ab63718ff09d4f0c8c4104ea1825a1b8c9d8477f8efe3f4a1e7c551079d39ae403924695c70104571489b9032226a6d1c039126936862cb95549a370034175830d259d11be1b2846e9a2b0ef494a4c6386c25642217c3a3085d317e14f95e8985b164ca064b118aca4b821a1c229068528be2eb85c50eca1c7a510c3b3032d096e12d8ea0832f065c1db8a2e942f4e3c9f143999036259a0cbca17032e1af41258398832f065c5104af386e61c224f7c91726bd065e40e8e25032d0c364f7824904964d8c1864a87851e3ff251fc2491455160610b83cc861b27bc1868581092a0924125921294771fa4993430d82121ae41864581849609244f783052872085c3f6921329ca160401285af147615f4b244a3b93de5394124824b242650e43f68305042e16042d78025147615ccb244a3b93de5394124824b242650e43f68305042e16042d780250b16592c12587c705bd16063f693270b025794b24824b294528be1258a17004a0b7a50cd44528023c821abc35706aa1fac9884a178496354445c8399abca0b820c4c2290312100a1cbc397042646541cc4a15847215fc0f94a0d86e6026a502c6b92c6d27f630882b1254527960f589e381664d624f0c6d30db2593a4e6c5ef0bc24052498c7390c3923de006878b0f1e11c2473cf552595065e01281969193150429d87850b1908060de8200918f3d64861846b21bd22de0c38ec8904b17c434b47ab801a1c4438c92488ee717ac1f4472386e659c232fc81525bd17567538ead08423a922e8d5b51b42109483945cb901216822e1c787075e4ab22d2d0f123a2436a28ed1d30f5512d611788608953165420044a7900e18b483d44a582de0d9490b8a868947246ca2744a18d5a1b7224fd6ab0db9127697785a4887b204c9794439846a0384932443586ce0322219c6a5274d0dee18a837a88070e8c96244018d4a52221ffcc63128d0ff640993a087f7123c24c83dd81fe12121edc2e905c60e9c16a43d98102266a08cc0cb02310f3e2199262843f087c3fe432b8bde54f2179c73d06ad00a619e802915e503ce3b780c8805322dc8de8a1c804f1dbca5b4021a4b241ba00cc98d08ba47548c9400d8656008400c8a05004e00340148095065603cc15981231ed903ce19583d907b6048c4154029865600640108098801b009c0068a050656008400c83db0052408405582b3013100a6006803b004e0cac010801907ba025404c83fb021a09fc159931d222a223422f80a305e5009e006832b0042) (ReplayFast.packedGroup 6 0xcc4b057098b7a172438e4961853e2582b83d04902ee5beab82c66d0f254aee2ec95b50d3a4aeab81c5fb23715c065cb8b8b17021cd45c94e5b902a1da472d87f11fed5bfeace84c51c6d456e789917d20a255248ad4c7784ee31dc13a56fda0223b24874954921a13dfe7bf8500adf718343a4507388ee0322653c6890d1e41ccb2447158e2a501a605cd2f1a1e329cae08c0aad7b08ecb5e56f9807e3e624a1c12d12855bde0648ae1279a314aa2ac0c9165e5154629510d8bd2443252fc36706ca297ab7ad5b506b151a60b7946927c555a640095688d0f0884343830aa77f4efc8f556f3a7064dc2b78c2371f515b8628687fca44b19cc2ec4fffadc20ad24f5c29705163ffa121c2430b11276e71892249387276c4f589e719ea270ab77d2bf28215bb640387569a6b20244008d34add708ec92849a38bd617bc4d1905c8f1f17cc3d89060873f0e7c3c5878eadd317cc7fe871eadcf14044d78ae4adcb032455c945515d15b8e0598484adc3184417d4f7d9ffa3d2c28041c79cba071c7be56df88b6459a9e4d3c90ff95b7618082b4adb71fdc3f6876cabff183c0ce4ddf8ffa377caff51df8ce63ac244ed1df11395b563f896d4adb346f43b456d780ca528206ec0d701b95b5633995b4ada7203c36e56d18bee278439256cf9ffa4f0ab66c3730579060600d8180ad9727849e156c9a3f606dab62cf4b25315af61b682fa921b243413e56b589562de2085cdc702ba348408556999a961262b47c06f08390a2615082891d51042e011810aacff4e2413a566dac9e40740d9566b846a07cab2ece3b05f5593e092811f04495926ada87fcac7b0c1c18480692c3909ee034827aac7301bc20c56358d5e0bac1868815237a1ff2b15cb1b05fa2ea2b0ece3b04f558661a787fc90fb23a443e56058cc657fe3c585d8abfb26bc626459b8b361d0c2ec55f58ac22cbaaf6cae906ca30728aecc2306ca2bba829c4d11a1a26ba652cca51cb9258e7c8903922ba414c78a896322fd57ae57280c9182e55ac63655e99292230caf0c0c915de4f8c61155cf8a1e0892ae4cf05266d1e3e3c785d89fcf3f9c7894f819f0239727ebcf9f2bfd3f460a092989f97139427191409ceb12ac20d4e739ce63f4473e84231fad39ce7398427084239d2739ce73084a3f2aadac7450e821762ad4c1ab0a7d568e175830d0d6e1acc9249406ab3719b43fe537ba6f6532aac8cb2d2abf3124622955f187555fe3ae87630ff9558e8279031084240eaaaece97209e109c81847bf8cce17620c0c0230301140e0a085028f6b1ed43df87fc818b0a940625555903a4b7aaa1d1c50f9d55068179195017d3ad675a90a5084e4282a9ecf8b2c563dd2a9cd31325d954ae05d8f26aa4b1fa41cd4fe7830e3f9aa8fc69d06a647a42ec48c991921612a8dc80d0f9554060bb8224a98f0ac4a6354f9843a085c0fa54eb83ca07641124475806211d2a6cd273091d535e0c08224a9a704eca0054c780ca095a774c299052e3ba2a5dd1bd1c1952de3db8ffc92c7178c4b194d6a94f3ff42ec40c58bc20312a50ce3b04f95266063876f0bee46f2a44c13b005552163cd87a1218149c60cd877b24e150d653e8a4b02a6295222ccf9f08b113e627c9434a90702ec112545dac0659bc32854579f3e14e20abc03710b621240ab544b83660892a24c13f030150ee2e382d4a83317b49014f55a4623d5283bc03920ed503e39d92f0a81b1964a7150cf87a60f5c8674843a49236620e7c659039d0916a5082451085500634e8334a7f314dc22cc66d08b114d629a821ea7cf3e7c29f4395872a0b529ebd0eb1eb64364873901121da00e4a6953c99f3e36da9ddc8f70ff9359e0518d66a76313b48c853a7902a191c96f53a19d624faa9cbd35b052e0a6478e5391870a051a9b2c81126c94e3e28685270a524e2e3fe806f27494e26036806904494e1e213829f07c94b9e1c78224a4fb17ac973483d89ca20f493e8772a70b13dca2b536d808a371a9b0c0b904494c1e3be83a3260d4d6e80c90f7053e3b429aac99910494c8e1809660a5bb089444c8dc6a5b30dccb3951dd8eb226b434e91dc938b271474b52a78e3a4a9c969c6e90dd61b5436d87fca54f568c38e529f89e64c62945c5e904a1147e28f932280df147c03752678a3e4a2a255c51f0955485e28f92dc93c3147c4f04f598a3e3d620e4c51f039147e628f95c8a3d3147cb6245218a3e1482686c51f1a191ffe28f87fea3c3147cb1c51178a3e59aa885c51f25a541ee28f94ba9e1b147c7864d898a3e3622830c51f2bc1236628f88d8a03b147cb1a4f4b8a3e3d2a7fec51f2c9d3fde28f95ec85f7147c17d4fd98a3e53624d6c51f135938c628f8e309d07147c7ec469d8a3e1a7272fc51f222d050628f81409843147c6104e438a3e4e2a71fc51f254d1e0e28f87829c77147c94f4e298a3e4182710c51f24cd383628f907a9bfb147c8fc4ddf8a3e442a6e3c51f23d136be28f91e08ffb147c3fe42258a3e089266fc35f1b5e392c66f4db78a3e3d2ca074d99a37a1db26c8d01d067a3ff20e8c51f03a247a25bcc51f00de106a2a5cb790a9535ae091809a9acf4bec01c945c9ac717242e0864c9a63221c8e594d699e300cc1428dde908317ac96c45998026114a2cbc6e11a61147e67883b30a3e38ec2cb8599076a1622146c28d1081))) (q (ReplayFast.packedGroup 6 0x12fe2468c4304760ecc40e82d9262a0484369936d2d9e12fc636858d15d2314c7e78b3892b733dc4ad8c0a945f0dcc2e949e78fa24a942c245d39aa222e456c85d3145e12342e582d726664a5c58f8c1b13cd2c7e51785d305ae4ccc94b8ad906ea172c36a80df01c2123408f81251b8e4be432087650c7620547108f9f0b121414a6889af17a634745b48ce10ad2419a56cc1230ba52afe7cf86fa945f174c0708375102a12342e58abf024650ac96f86dd0ed21aa43559257145e50c49248a2b013a16345e28ad1163e2e3c7e78bd2957f5b042e9c8b906ea2afc2e98ad90daa3884448974695b30dd455f85d313fa539c96382e3074e598480d4abf86ea20542e992df0dba49bc11d83a72e8a539c55f45d38dae0dd445c82d9266612342e58ad926265094369848b0ba6092451589e695b3205434882d926661a2c086944109161b4ca23932529ce5b6422a89e112fe24c406681fd1eb62b642d14a2f945e279a2e5cd510b952c16297858893ef173c33789c7adf61ff24ded481057125868248514914345dc82691572a923c3a2e5c5cb1171140e0d5802b0b12140a2e5d3cf1142172c09180df01b203841af89610c3e18f432182af25f2207411d83a709162c1408f86d51b8e03244de814513ee57144e3414581be0364824964f2582144c0a29160937b5ba430f859f2b3e3f4c5bc801d0366535c7cf8f7f043e1ca44de4b05a5f2187c06f80e1023e1b546e396e92616150c2828f7e956f44a4912496185ae4ccc16e86bd021a122c15c84c5263e02a48088ec9151643444b090e8937b167c06492012dc9172e45085cb0566122c36b82e323ca1b6c36a9313055e4b1c31e86470b3e0ecc1d388592e8e03e43fe82d50b9e1d249ab85890a96458c7c49179209a439c9048f0e8b97172c4de896384760e9c4489745263d172e4de942526264f3c450868b0d221b4c16c86d926660ae412494811e1a1a4416c933311420ae4a4082590cea0e8413f86bd076608ec1d396bd2d9e597493d87750b960fcc7c88c4928aa30e22e5c7750b3e03244b183ef0b96150c58284ff2ad6126cac445cb81922adc2e589a12bd1258e4b18b1d0a09359e048902f2092050428c49bd91420ab496393cf0b3e04344de848b2ace0b8c09391e507660e9c98f80a9033e55b4b30818126ae16242a58f5d21b6404c7c28d6721e1326ea6b8ff50a0926f603a93cf193626f44fb9351a2d6032264dc2d911424c541568091279e167c35e881d076608ec09086d31b8e5b3c25f858d1efe45dc7c4904d21ce4d4464d44bfa9ae024428285012d7212fcaa054558aba26829e7c37311414ab60cb91bf0eca4ab2450cd51114118e640786390dba1aa438a53c58192313c3969454a617032440485cb1292262c9e2963b0ead4bfe05c82d4a0cf27ac7659067050a404a7bfc59f279e4c2a4eacf7f0a0922861ba88a104924c9460d89d49b3b4c941248a2b13a92c762c685270a0122864508b1d2c36224258ec8a125722c74320881525fe18e436a8e211f3e5c643b292970a9649bc11d9747023e4be406f8dc70a0a45ec60d91411b3a3f8aba3c2e310b203e41c54b1d902a4bfc96f86dd24ae1aa4a15863911424ae45158b1d171d5d16a129743833e0b8a58ec59f0ed24cc4924858d163a3c3c8a0842722ed5d0622e846522824be47c454d18282343297fc8a125fe4ccc07e82db10b14c2e9858c8ea5ff4bfc45c530b8ab2156c5b05055852e4152984c2df23ca276297fc6d30dae228424582dd262650942e9c85904760e9c07d967f0d161a448de88150ffa1da47fe930112fe1e4c96685d29143228445c812329ce1b5436b89fd258e406e7fd8e209143539c091881524de0e9c45086dd25be2afeb3082e29143205493792b9074e048c24582d92666228255bcc5913df4c2c80d82311579268640293092b8d228636988150d161a448de87fd0eea510498a94e71e4e19d41d0937716b21da437e8ffd260225fc3c9861d07ee228406684b709fa150c4d081fd21b23d6c862845f1795268640283ff0f4a406c11889a1157e27bc55b43ff900a0ffc97f52b7a9a24adab9fd1c50ff95cf609381210449166e2cd87fcab4f569c1285735a37e3882347c68f101e5cd2b9dc8150c715ce618d95a7049d5cde1d18cf499fb33f419847cf901e1f3ab9ad1bd2db25cce3d687fcae6302ec229572fa71209e2b96d72521693aae787904d052e439a4f5c9eb1d560a0474c4c1ba702306ab95d0c516a640420e6c23103995ca615282991d2d5c9e2938582ae4b3b6c14b9020ae473ff4a2c57218f0a1ff28efc7f30f9d10ce4048231086510060cc840088b311644d64ea98fe2477a141c29b05063aa2b82ce3b04ed50466f692d12822105a51ac3d514694cc692491908a431ff42908f4b26625c1298ed31d2b392316352880111895c7e10d80bf02ed132e26589aeae3b05dc015822502860d72b8dc18104495c662468588ae2f15845a3563395162e3aa6bc5050a02076c294858896cf38fca6b454f8b3a33bc670854f16b516765b3859c963b58cc58d8557163958ce2ad9632ae2b2f742a98b1e99bf337c9f8571394562e3a38ecffd0e393c36786819d0bb15c463a1861c939716244e585829ee71abc7b9570f97922b345d2916b17895c364d88ec09b2b00cc6ca570b9b5e050428049618bc6) (q (ReplayFast.packedGroup 6 0x138c8a452a5a4f638ea942c065288203f487d5225ab6a406a852d225214949de2e79676a4d314142808571099d48968b280f51fc9475e073809a8997134426543a9a2ca0ea48a14ab7868e1a7455b51a7a36600dc7a15041a09e289c8a15033a19a438422f8f62a05b59945704907931a241ca364f418bc60a64aa34f3f9e8240b481984631e7d40b622d845f1e893d067a0902d08d241028c9c75d23d249223a0c7410e8a25fca15513fa1b2519486241f1842a07c2893c81527751eae73787aa801b39bc00642ab9cde0aaa413c297104d20f601f883ca247198c9aa5027a87249a24dfc569137d3f6673791929ee739bc8914d35900e34d2737d4e5003d367629284e70b7e115c01185c10999284e2688a1289530efc2544d37901244fa633c80727dd31863328bf2876306941d848278066209a00cc5e70031080601e820093730f544dc49bf874626fa330c6611fb12e1e14991d6956f1a44073801f12fe44a430e4a3f98b2309c6298cf5165d10067bf840116d11be68fd82710df1286e8a0914709c63f324e1c0e7003e2ada4d0d0c51f764044a4890ec92c74334855900f1e523ed245cc04324ee0392246cb871789039e24680e6891703245708c591896313cab48c3887f3537cb8e40e7a24e0fe4b6080e7117110ce36a86db043d039e1fc82d726660e844b180d901be03844d0902701ce354424589c3086636740bb4433a63a5044b2781950866310c51f8b9a88674c74a0880c1143628fc0648ac7172e2e4c2198b809437286c61c4a3f95163dcc0644a1b9436157c2ae8b509437284459649c3903a08ec1e6835f0916354407383f905ae4ccc4b180d901be03844d09027021a1af430f92c502024be40bb9233233a176c2f9811f2c9e371c98e908d29ae4f147378d37246e222445689c316722e6c2008eaa93873dfc4e190e693a30d64af7817693873dfc755831e92c7048c1fcc9630d16039c4e8942513421a4436c86d30d2619d42458a1b204e49bc71283a707420fe451f89c287f30d541af95b50ffa5bfc8d38775225a03241fc8b3918c22e6c6398ae9045258521fcd45518ce2bbc5d08c7907f24a12896cc4318922cb467a8c249ee718cc3edc7db1e210d56b7a824906a9258e4e88a1b12c60ba229fc5410a7e139c2c64245806e09124e8d12d1436268481380e7264a539c2458121024e3dcc349868b0d224c5436c86d31e4e56d43fe94df0132011498e9411244a07f430e960512fe3e7c9e489e11efa26bc4e88bbea44b4c7499295b529be02640229315024e0f34712835f069a5b3cb9e908d13b2469e5c880c9187218cc9e24f7381ce26842459027143650ac17194df23ca4f544c78f73226307f45c84f739ee64c7a896c6af258e039c138933329ca409c68c8045008e122c89686930db20b644bf89e11e9614044d792b70b1a4c24626512d8d5e4c7c50dd12d0dae409c17482e3020244c450d519dadde193a50dc859074e286a898c891225b409c36b912d29ce04041ed512d8db6389481392c7257e17cc36a94e726ee474c02280e72642122c08084550dae38b44c7812702421b6c1e688d9069e06cc3fe8535269e57f2893cff901cd415e171838505a926860738ff9091626826c6c2951d912686b3789a101ce363406c824d01be05dc813964f2cf654cc45c49a19b1a268409180e7068e0d2c06c824d01be047c092971d2c7e559c9639027103a49bc7fb83a720ad36366c6966e870b0b8c1c282e89b1b2684073834b068e0d24963881d24de0e9c89386d50ffa3634b9e9746a24f26840738347258e207411d926f074e0d24ba186dc93435b044d0966e93df3b9c85e82a52261268636b88b901ce1a44126868b2b6a409c1a383a7028e20741d983a10d2619d489393130da628ac42c87fd0d3a5ac43ba87930a76150c5d08b9b134227ba893d02726ee1b4c6c4508d8b1a16242948500a04f039c1b6966e81ab03548c0501babde469a0aad16f22ee45ec82686e102a93fd68b1974122f13f3e23291629e1b150427393e681cf039cb374edfa5f20af2751cf4b0a29302e2fd944697a34cf40634b7f88022dfc2b18b68979b0ebc16a4bab800e4afa5c3d62b179503a619c80e9249527465d58bd1179a2e1c4e88bd2963f20543b64ad98a965c52517c68b2931286e07c82d492b73b642358ede918b001ca2345d39d4642322e5d42b0ee110062b285691a39039e6a885d301ce231407082af258e191c24685cb103a49bc1d3848b17f20efc5748c61183a32140648b39186216540b788010e5e08a43be8400918b039c2e982b30dae172c2468647055e4b1c36a848b0db64ae417191e505d24c4c1d3974710b22fe43fe80f90e520b544fb935712b6314c6308c85186235bc4628c7a81cf039c45c46a5a25a409c7729549224d067e8ce92fe81cf174c24685cb01ce0b5c16e93330246122c15c84c506e61a9498f40e78ba612342e5819f262628bc073942b2ace207411d8891263e4e2c352cc4301522a2a0bacf4308ca40fa073c19f091650942e9848d0b961a2c34882d90da61b6499982b904921314786885917f2310c0738c61183a31cc3528174897f3e44658419f891a172c50d85d3055a4b1c047848d0b9628bc40e83b304760e9c2458c43097e559c171931f1cea4794054819f2ada598446a8181288e4d5c2fd858927ad) (ReplayFast.packedGroup 6 0x30c40cdc19b10ea4c3a63acaef15720bf456e49fd9892309417e8b2c926302ac40c809b1ff2048401b80cd23ae4c94a739377091e24c49ab89fd0eca2fcc9c18485141e0f6a498cc7520821c6438889310b4e1212820d407118e121263ac73b260a5824a2584b90e32169a573d4d72491258e83880c88afb0d9ca5e40ab81564bf4055803723ae19442be937729ce033403a8ab318ea258cb878ae7196a54c263ad1d70ca202ac01b857d01364bcc3f687eb087a49ac9bb94e7264a048408680cd26aa00b4559848f090a231cafe86fd206a554c1d3961b27160bacaa695628afb00dc06694e70156475c04d812125e61fac3f693d3091e1214b2f96972c3507361d981f881570dd401b80cd1c6e0d7c8eb86510136049c820932529ce02ac244881f26523bf42b8857d08a6263c4e4848a81570dd437e8e3706be134465a81cd1f16450c055953128ca439424741cd98ea0732820c375006e033471b91d70ca2026c09381210a020504a73896389a232d48208f8b228602ac4b194649fdf3f347988fd51fca3fbc7d1507197362b1c8b58b8a9fdf374414c94b09ef349ccae98d4a9edf0ed417441cd81922e6c5cb81cd158d31d606490410c5e320457581cd18e93b8e14c83e4806f539c01b4caba3d2581204ccb5924d607b47f74037806e4ddc5ac809b024e011404c91d71c7e074c1e5881920e1324e6d78162991b5adc5724037806e58fca2385fb0b7e4ddc98a80471c5a501c8e983da95eb1ec43924037ac7e026cb0180372b6258fc04d876515ea1224a1c88b11926599257ad1d72c7e56c401b87630eba123c57a88b1144211ec9e44af5a3ae58fc01b966f0eca0d7c03a8c9311aa32cc6588c8d1ede2bd2649d66f006e58fc3b1875d2b62026c0938067274a3b8a5f0ce470b9e568201bd63f0136580c6a0966f2b6200dcb1f809b23ae20645728be109124ca498e88b12d3a58dc7108f7897c30d7c9e28bbf1926338c6708be1195556c6b3b80372b62026a942d28526c556c68eb95b12ad955263ae9548ad6f31b460b8f6f18dd14d629a94d0acef00dcb1f809b23ae20647bc85f126ae55827bccd410ed23de446a8c3cacdf58fc7aecff9013523e65e28acd1ede2e9201bc8f9006e58fc04d89818eca580a01bd1d711f24d5c01b8bf3130123e647c80372c7e026c7ae88b114425a74b01957f08f650e27aed63f0136580c47c80371eba599646a8c389ebb58fc3b1875d0136049c03393a51ff23b8e8d283cb26660b8a47cc03726ee23e44b1898191624c724b1c5010a0a2fcc2928ee291f358fc40c9608806f4c94b1f91d7006e17c49ab8a0f0c9a46f4b0285050ffe532201bd63f013659949bb84d12c7e026c8eb85050a02318401b88172c123d7201bd407006e1d2c090848f090a019c7bc89812992107483482c711f2051c89f8962accb1c6438b91d72c0a19ec331957f2c05050e0a1813f044958fe8eb90718ca243a465ac0c9196a2e3c3178c44996b18cc83849c9996a27245e3862d179158ae29484ceabf3051c27d552da54638a42de85c92a5a1c92a20c589125124c638c87110eba50e433485a7249255fc49894410fa65a5cb4e95f8a897417c9e98221090a3d86334845695cf17dc1ba8f6115ce4a0a948c3c1074e512a7b0d6a70f8244122becd4b0afa4414b534f5d8a0a15f493b926894433d747ab8a21218d3d767ae846708d23d827aed0f108d63d72463cbf30a02173c22484ce916322c44635217a86a0c54aca51498ede41ca573c7c315cd3fbe5ac8237242e4a426d4cfef1b524522a56c7f70fda52b4af1561b85c619c41ed481390265c82b0ad6b70a09581638b91eeabfb4394630559b874e5272334c6692b3557e629884fca42f074c90b50e58cca47bc2fb88130e261eb42d396489e4b3f0c29290e4806f00dc01f803b1e4957a65c88bf106223152aead10523dd57165d09737162d56c63e18984ab131f0c8f748f9846a23e2ab6d2a923dd55a64d6961caa9320646a891e92d8d54ce40c8e24a9f72fec5ce8a5d06262e025fdd4fb061e0c545fd54fb950a0c4453754e598aa29e418a8b90a9bf0e1419b54d78cde19acabf4e81870a3a02a5ec36315b5464e39e91e89c331d8c8c949639c32258a795c0411e555236a9882992ac52d462af8b50a30b4d5c4124da99fde36a42709184a8cb459422f9142a8ab11e4a4692b2a78f085c24253a3a0c64b1a458d3c727463d821d5d1ad075622c42c453c788ba4f1aa1cd63708aa114c3c6957ea8533e240de8fe2a7df4a644d753d7ad7212129e7d63727935a743fe53c788ca3d5a9e2d0c51eb611ac87552c580824b129ddc6512c06026a9c5cbbb174e2ed49838b18a6af171c2df864ca6ab539c68c901aa69f054c2b38188a6671ff4b52838aa643054c0c4455b8ab615645a84f2b807200f479540ab96a602aa4b1c96316a60fac80c94bd20154c766a0972aa6171fb4984c48f090a4b1e42291ad29394a3e28b851102f25a1a8ecc7f70fe61bec2d34c0da9f608625f4c4d322e927564ea8e2097c743b486284df21cd2f860b795f897b747649474bada2ee45042109156956750a4aea4a7195660c4418a8a7095672acc1878c0c96432c845f18be905fa2eb2569cbdb17ce2f84ad88ad2806f3d5c01b8fb4a58b00ec79d4cb5975e32d43178cb2a5834f1c3935149a29e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c00f90b51db6447c00c90210daa47dc7b682e324123d643389114803341bc85a828b223e039c00f973b102a443c36a80190eda1cec5c784232226107420b8011003611e46328f6917210066320881501ce007c35e8ffd08e21d6c7f88669213e5abc00c911492331af4080892b15a659cc40e8fa9074e085c26592bf0c22176c2fa829b0336246460a948f13020bac974954705ae3c8a4c0c0e704f2004400d8c6507b5246626281b725a22acc4c091fa899759ecb3892f512320a24306864f0bea066c9ec83571df2051c2658501172924ae5d582831255246648c819a851f4abc875428985120a3a951c2cd15e14a663579026a50b17d477b4f558bd23d548cb526da8be465a8fed10f097a40828ebc5f907e5474e8da8476a31b00740d951818ae249ea588c5f916213b1e729805b1d8d43963d68dfca10f17ec5888d4aa0e3116c86f50258cde1e4a648c4c51921400e0a183349fe3092c5434fef81ce12427bcc7f10e6e270a7acc8150c8218ec931876d150f3d645ae48b793f60a0a147d0b51d920a3c83242a1a16a22dc7dd429bae5a2a1cb9682a105353d7608393449dbb27140b9904c93e338c42ec4283850627c2714c5f5256936c6ada835a99234f6420b8ded0c2e0d6a5dccbb915950d861b083671921363676d911d221e109c9c68edb20de44747b6910f052640926b5c3e31435347622e91629a333a5c212903a97732e8c1b28bb8992f4b6c2ec4afd8a02141428682c695e31844b48436395e20d8c57e4963803600749a6806e8367006c0d993888e1b36bc8c647078e1a16d4383429b9d920a6c80842838506258a646d345003a599a610d1a51dba417a5aec7610eb638347fe8dbc92572b1c5c78edb1256020c593c0e714b92c862fd8b1189e60fba57acab3036d2b4e5c7843515bd2ace90891a50a22144c30c8edc950f363474b419dab6e09d4968827702fa0672509cac7235229724c0d39118f9258e5438e969263304456f8361171d24ae3288cb522390cde0a183368ec7163496b81cc8c2b1d8c7fe861482af06fc0ab4915a3d2209247cc16f192d18765888b68835b06b401546158f2655fa0f8c80b100634720f3c21b03e1076e0f381db044915f6282962b0a010fe60d58540806f35ac01b429183c6075c11241c18fee5b520d2c5bd25c5066e064857d01922e2c1b28ac6819b07046d840ab964e0c445ae40998d56187201bc03701324c549ea809b264a539c9bb8d21024e30840e982e8813300dc022809b264a539c9bb8d190242049c04c8c2116b2058c0ea81d3034a0f2c3f5881906ea0fe493695f8811b568cb524037811a02ac01b8b9e8157023404d80471a3238b403a960325fa4bcc14887eb26aa258a01bc08d0136049c9ea806100c6539c0238d19262a38b401b9273288e16fc2e080cd06ea54bc05540cda9e602aeb5283da806f023404d80ab27aa018c01b80cd20be0184a7380471a324c547168c0b1ff2501cb52961b090a07f4b808b8e81570d7c046809b008e346498a8037019a38b48eb807506ea0cec71b81fd1aa24cbc1d983a705c62b4c5c782bf12262c8431690871f1645648be8a1d29fa5082046c037019a475c03a809b024e02ac046848929ce4ddc0cd865126ae358c22a93bb1a963fe41af87650a8618544d79299099a417c7f8936502d24614b3a898f165e2b8462c9321184d18561af94e726ae1154066807515ca185461e8c1718d2316c48a8c6e8c2b1d7c6b1892b26ca46144c78c4c8337026c04694e70156049c0868037019a475c0cd848b26520f2c97e8f790f8a3fe4aa4952d255240d40fe83db05d60c5c4558887171e558c79591968917205c4088720840f0c44637419b811a207c97e809b29ce02ac0938121006e03348eb819b06ea55143b48e290e6e1cec7e889af03fa2e520cdc4891ff238dc97e835f1aa2066c4158cb5040e122ca468f2728c9066e81c8cb522fd023604d819b142626044988a1303361d2c055809b024e00dc06691d700ea580c40c835f0796023430a90351fde07f4559959305c65654acd898f11f12ace08682eb062e22acac988872b2a480c4894615a3ae5522046c2592546185404692a31c5216f457a4a13833602ac04d8037019a475c03a893114264d5c6b194e726ee4eec40c835f191a26bc94c905f1eba35445594f5d82d2049c1e591d727760d7c03a9285057e3544ac983a71eba2ce46428ae9269e30c27aecc75200656bc59f4ab3904a0f6a509c931033602ac04d81270242475c03a876f06be20643b487370e763f444d78c8c92633d740cdc19b23ae194401b807506ea2acc4b144538d8646020cdc0ab0136066c6a88720833702ac01b91d70ca2026c0cd843d1566081e0648cb5172a284c5d0419b806e475c32880ab019a38dc1af80c9196a3f948a1917f09ca2b9463691fd18d102ae04d80ab21ca260404d893123ae43940938efd230a4d5ca7383db20e202ac49888170136475c87285010936049c77e91850c3e1224a7393290ae2114c2a19417250a0afcb3a898f040e314462c819b184d081e59b8b3f16622cec1038b2ea1cb41c449880ab0136205c994857126ee539c0939417024200dc06690e509d24c14b0b92fd25220f2a872c8170a02501cb048db6a0e3026c7fc80aa926302ac04d89312c0541065c695c5173521d663d8c851672) (ReplayFast.packedGroup 6 0x30c7534bb3965a08ac6248c3d176610bc67ec15315bd0c0ea5481c9060633f29b2c36d057208fc9b28d4b0ae253242498c7d231a09f29b2c36d2bb60d7c9b0c0c92b7e30429aecc1315c22cbc62c962518994d565258a7314aa2a24b128a7ca69f0db417d82b897fb2ff41d983a7076a0e8433a912c99eb2c5c5cd8ba119ea2e329a6c21b21654c965948ab92ad62ce2990cd1b060939ee73d8fbca61f0a9414c8e9897fb12646a88efb032e5bac16d80e125c238645fe8d3985725c4a5fed2e706da0d1c1cb943d196a2ff469c52e784b216866218adf019255ac6084379981e2b74ab58c3086830d0459c83a319090d0606485a125ce25244a28379118623341a095e11e422ca2970c0e1216d26f67b992d08a9b29e462a831317e1131e1b689bc851b1634970854d098e3f8c84290e7228245dc78789af0c0a58a401f828ca5cf168463a89452ad623346118b29188e303a47fcf4b11fd4b8e86890e91e323b2296dc2a505323a3a799cfe3292245ea73dce7b02263cca7fbc23d025203ec7fb52d7abca3862967c23d24c94b066248c390ad22cb295ad3832d4a124a957cc7d108a1f4a2a5c54b1add0dc615c837129014aa680790c9053e3b02952d277299217dc748867b0909397e2828501211a397a892d0c507ca4042281c1250a06593a70cd27729923864ab650b790461676af981370272593a2a7c1b7242252022a6c59d0a9a153a7b9cc7d098a3dcc85b8304a05309f41b882789fef532413c4deda02643bc14f8eca882f220ca8184568727105ca088ff71bda10642e4806b0725386670c93c29a7340a451391249a6b4b4413a925700d212124abc6a112ad201669a8805101634e2951c103259d28fe9138a3ea4632b7c53b8cb5165a032c0408e60a38759442495001a002228a8afc4132e21453e71d927e87b32fbc56f8c4514ee30445c7822f07b13dd65ab8f74a27b457c28a41e18be254120eac1e103aa08927a7c01328b51ece3d986f51e9d394630687fe91ff394429396e111fd3bce7798e9a98d718149ae45358a6a1fdc28696c48a6b47a48e196c50a6a573a1c9c22507260cda5f4d6290bda178c8a74b23a54a09e247fcf4b2539159647f85670aca2f2a47fcb230ac62c6a30ec61d11fd2ece624856716592be663585471899187630e84df227918765f491468a8b48c4628854518a5153e2ce861d0a9d2a4e57c8bb301022a4a945c7eb22bd15362a7854d0aca2dda930d295190949160d3853a991f18bc63344018802323a91cc787039148c62ab854d18f53fd65428b3b191230cc1158ff4822f032c08b4653965a29dc6248c450ca62fba913cc59165e0e8c61352078fd216ba8fcc3332bf607228c0c7130f5a12ac93f46618cc220923aec75d1955457e3f887f70b3540fe7a1903108be40fa89ec4d5227944d66388bf5166631bc53e86531899430625585d89de73ae4779468183ca07649c481e503b247e21f3c3e70d0142e607384909dff3bfc8af9135084a453a859cf9f0a81390eadc80c889432f14b618bbe8923128424844c39efe130c67c4c97889256d2144ce430512325a6a2d0b9216640346a28f52a17f431c765842321a542f6037822516f2040c0154a53901e294a829c0b526c1325e7218c96a06f1a0c918928aa04b04ec6c44ff58196481a7bcc4170832171ca834ef1a44e3db2529c0e7003e550a517d1c52471132e0898ef0818b109c062401994a6132c073801f145e00627bac47d04490e461c890249ed31ce47bc4f59902a039c00f91271b113bf65d08b8d1736274c4eb9393162d33ce86090bf0f3642f23a0c669243101ce0be80728ba71964679444d8cb61132265c5d309960aec073801f1f5208540cd874106b5132e2e99673103a0e9c15a84ca82e7020c0b94eddace60ed41d3881d1c4a039c53b8c43165a31249dc894710de30e44da8c24970f3d7c2138e5294d302b4b714a619dde044c7ba45d394a62e1c52982bb0ba62e3a529c6d70031041e5348a5314da5cdc53040c7817a4e8a00cc019018d01ce083807280330ad400c4eb1ac5e4c7a063c2bb018d3a8e2ae83fe87cf49841f34d8d84425c7a57ed44925cd291e119822d148d031e00c942b018e2bf4aaa92d118cb3e4456993f1171d2e1e88e8edb084e443a57ec0192856031c57e80190d7a42d488e8d8d1db6447c837910f0bba109c5c396af17570b5cb394afd83360d6c10a8fa88e371c4c38d85d895b314042878afc950f4074072492b9dfa460200cd2fd00312466aff85d91d623a8a226c5e929b648da168c6af25810a2616885d88033039c00f89192e7624ac00c89190c820a2422691f72ce259ccaa983a705c6278e15f898197362e8458b82fd1719231e00983da889b00641448919102a2604b6d876d2ce6554c073801f24c6205439d86412e7612445c88a871ef20b8c4f1844d089253a4463905317292a1e33882d7131d260636a89809383263c5c8498180320a247d482152aa659cc48c875b01ce007c40a86412e762d7442186690caa37f47cf8a871c1a1af4171898129d24914a20498189a240dcb51924509d23b744c08ad91fe926060af8eef1382451200cc91901ce007cb9d801912571b54495881501ce007c516876d135a498c951827692571b54073801f102a1d6c9338ffd224e2bc42388c8d18fa124200cc9190c82)) (q (ReplayFast.packedGroup 6 0x1c415a41f589963dda0dccb35167206e455c41a183ea06840d384ce86b336341ac4a478462291a2a2c54515f231b247fcd1b22d20c222b2c565080107364b09049039920ee3f5883a89d713ac47f4d35900e1b1a60cc14306612e1e9c1849493b3563452349a59e12016c72e49839fbe151c2af8b3692e742644d290da922f0c049a248a3a34a1f4c69a402587a6015c01247c79cda3efc2128fb68ec73f8c8bd84dd22dd194e32990ee8eaf53bc78a472784ce1c9a329cecb20263c6486940bfa17643647ad90e721c6070c4c1407980f202fc29ac2b3006d10c63da94c884bb1f1c34b40bf817e00dc03c40bf970e4b5c6d48079017e194c091812702420db412e83b31c4a575c77982de84bb01e46d486530246049c090836d04ba0e9c16f89d91ece0b3c29a425d84fe3d5c05f88d50ca6043403c8be92ac6048c09081270122371c7959197111222b418b831f0d420dcc6d480a906da2e1c33a835f04ba086c6b582d9019218b440386c712f2245c4b981790eae048409380911b8e048c3b195e50912550421888a32736543429289af18b525ce403862d0d8e25cc4c58e6b2b0630626b5c1230242049c46a80a924e60b7c4ec930884bb09fc7ab80bf11aa194c086807917d2558c0918121024e02446e38f2b232e22244568317063e1a841b98da906da023c5c3867506be5cf47b383c3019218b440386c712e6262c12e87578a0a35ac791425d8192097428b87290ead3d9e0cb82df0cce067a7abc0790ca62e1c05f8da906da3d5c1d983a707860e8433a8f671ee60d7c03c8b870ca6049c090837306da02fc6d48f57076602446e3821b1f0e05e416c81232bca5504b5c8489114654349b04f8796ce5c2c9b04f7380f2194c090812701222e1c05f8da906da3d5c1d983a707860e841b9808f2e7a371c33a8f730a2e144c3fb814125aa12147b38b2d0a52557a7b9c67504ba3d9e994912c84bb532493b95e5211a1d240d5848923d21e4c12e821e9eaf0484093812324e60b7c1e58ef3a616276616f8197028640bc16783308ca73bcc05f865311aa194c03c836d141a36a45c386751e720e9c0648be713b22fac62a8b3b191215a47fa49d9950a29bc4ec8a728ca712646d48b870ca53bceaeb84989b5301e41568ef305b236a41834f2395ca305cb428c6e9dff34849d54ef380f20ab49c194d89d670054a9d4be997d244ea6d4d363292d35ae6b58da9143610845d68eb31fa9276635096848ec74f5c247453587965494a6744bb8dea1442251d01302be431a05fc079094602fa165c2cb2641128e03393a4817f02fc5c392d6817f02fc29a41cd8fd644f205fc079006e0dcc03c8067170e532420d847909121074af28121024e048c01b8091039a02fc56c850103464bb425d82d92a8102fe268807900ce2e1ca64841d0a0e106c23c84892bca49dc0908127024600dc048827f021a01d41af8763233e5c2c96e936d205e05a410d850f036a027c05f86670d2e176cb7b903f04a2211c4428f8709463d9a3b1c17f25b9073603c80672992106c23c803720f60db40648763039a27649ae47638ec60ecc2c64e7195b21632662c15f202114d603c8a0d00f2019c04a8045002a00dc156921f09322e1ca64927709264ad424093c324e608fcaeb881f0a6a54342809069252114d629a89af2269194eaeb86531871330e661862f1989397e8f684989b9b007ca748dcc9c330ab401b4b87a3da2eca1cec0672bcd0a363db918080f30e74741828d1fe601e22eacd812c7117465c38f56851b0a34741839d9aa20e72260ced521fe108c880428d873a043403c828d1aa208ec77d837306de0b7416c94252626224442c8d812cfe28aca649199098254442e884c10bde178c8a1428d873a0a3416e823b284a4c4c6c0889105b2354408680791cbe5bac7fb95e5299238645158b791dfe1304a8885ed0ba33c8c8cb8889115a0c5c17685d10ba9397e448931304762e26a64934e851b0e746a8807924de1fac3f68b8905b6038406c80df032e3864939848f24ee4cdc08f823b216e39c41ba8f91032e05dc968971d06ba01cc19b8e5f051939c62638f9097130e7493996ea922b1e2ca40439d873a3ce45c487670ebe0ed448a4bfd8e5e58ea5f5c313094e2faa5f3caeb2b0a292a5c4c39d2b965a041ce85f10c923ce430693fb0f6929c615788da94db29c45c48be7062629b21cec0791f222ff403c839d29f63fca5fec4c7073b3ce416c839c87fb0c2c10b83fc93ff13ec4ff84ce8f1731f45fe4105ab7a04140848418873b31f42494397872e0e743c5833497af2f5c8774bfd9ee613142de952080f32ff473880789d4f406483682851da12ff68f68bfc9ce317c4412867b0cc63884ae54bfd976601e45fe8bb31ce201e274fca8315122954b9b8a748a9315245444333a6220cca738d5cb10492ff63b3875f12292ece1da89850931289e08f93d094071eb43db906093ff4b0c2824303a106527203ccbfd24e608fc16e83b500f2224498994c9269e3fdcb89407997fa49cc1da83a705b20b74aeb936500f20dbc53b8b8f196a48c456f80811de501e65fe95d724e60b7416c83b5074e4d9411f881f0cea01e2061d39720b639c474f40799892280c4ff8a77188a2e3c6088b2d184a200c515831506064aa496289cd1766134451383e91d0e3cec80588dd00f2) (q (ReplayFast.packedGroup 6 0x15f48bc91631e4641ea0a2cd51036605140738e830476502c44881292b9647fa0a2d40b028a0b740d98e9b13460abc16b936301c2036406f80c106da0f0c6a883a70a06260c073810d0b1a3f8c4fa917b1f963baa0a2d40b0366122411e8e9b055e0b5c9b180e101b2037c06080e72cb25a4cb2083c31aa20e9c6a5811f1b6e162c78e8145271e3c3278ec23d01ce3f44786c9af1dd65b9a6dbc11f047a14042b8970b1b6e41247864eeb989a31c46378b33185619f475bc80327fd3a6e97c81b2938f14142808f7d0b12149c25b89c694231f849fa450381ce123c97c95cb104a5a4cb2c84d10a065bec8a7850517e62c743fe80a91421140e08f850297133504508c28f2e55228623091368f9720343e592392a3511d6ae691b887f317e403c41b394220fe40d98d5105720964073807906be530c93b866705be030408f812501c222848f1940906da11d2508c1b305ba0ae4448836d01ce0b7450880fb10b12846b18843184fa186421848a1868e400a1fcc3f924e521f611e80e700f2376c783884f24ca0b7c009866705aa530c2a9c7870f990fe60d98341847a0b74989926501ce35445c441b386be0ae411d940906da06cc263887d130a0f2c3f487ed266e08ec93280c100e2186c77580fd04b209243eb843922c2037c0a0947507f2154c1a0487d83660ae411d84c724ca14a61b682d712290e3e6a0912483670db411d82b903664c4c448812905d24e2468f83c3294106ce1b6823b28120ae41af811f01c206cc1c782e088eb260c1a0c3410a510e3e11d92731aa20964086838f13061a9445083ab068106ce07080c11aa20db411d9409057209641d083a708ea06cc294c0c9264a0de40cc8a10836708ec07082b91a963a6c00e9389036615c4294887c9d37047c124916102825c2c43ec9af10fa30f223ac2d70742037c0708d5108ea08ec1b680c128120ae412c80e72372123c2de8c7d269e0654508c0e7019216844c1932514222ba4640953f183911d611d836d074e037c0708d51057212249ba91b90b7a176c2df923308ea09f400e950d036511d624482d70742037c070811f0572092413f810d05d6099c938916102820fe4b7e80e7021a564423a915b15fa3464ad3926088eb11d48ad803324ba42943ab4afd9d6e3a6c7818e7d01ea3c7243ed3751f2111d68ad904f1f4640ec23a8e96871f0e3c60c887d27122bf2938c7f305ae4cda930c6c30635497668c86c32e71140e82480730a05494607380788f3f1e7ca4290f8992f43c43ce90f287231a741c887fc8e93585442241c1992e0702378c50d0c2e1bc43a452478ca24d5c2e285f1141e46148de87fea47b31bc638923b8cfa3132918cc49188a19f461c47cb8fda1fcc3e551ff81f20f6a8eec5fd2db13ffe2f4933f28413fee6de87af1bf91cd64c787349cc712ac20e4e57831e0a5c5e04d1f81f23fea661d69328b12f560cb91ad287642ca5e0ce631cad0e5677692a8843f211445140bb890a02ec8ee821e817302e410f866f07291d5642780788b9b18b43aa45c58b9a17143264bbd97aa347c6614ba59ffe0af24d1c9a324b92e16b1395e28e6b2e145d78bbd174a1cd45e051dd8a6e115a8e6c105255d467e91f87fc871f0e3c60c5199982a51447f94a81a74a3e424c1d1991502260a8cccc592bea314a8c0c4672dbd45be3d881a4a2d314b4b98515f80f20b8a8a7c58913fd42062f590808bab4c4c2ea49d58eca275278bc0e724a127ce9878f168fb727ccb9487daa0870a5c8214983967e157c64245539306154a4fad0851e1e27d4826513ba6262244b3f513581ce5baa896c38529c2415a880c6330c5e334a2a9cb3918f6154c62941498442052495149d993b2563456850ff83d657ca877d60f06e9434e4af834b2359239e4738b2ea183291c8ff4ef592d6291c5ad4ea5a39a0d0a747d70d13623a3c1408ea49ddb4b6caba4e579dea3bb42328e56939b273480785e3219121f671b887ca11b09949c1468f8d121a3a183d1e92181074e0e9815c84f74ba413d8306a1071fdcace835d02f6524a38ec5f70e3941ee9ae80c8a0db0ecc04e47ef8fde498225dd28b0976166a82acabf114134262c785930b2a342278bd0551e2d41861878bf0a0b71d949724c9d874e33d263fc77d0ef632723f7c7ef252a151c63f4ff7a5c64042530ca6121892afe55f90e69ad70b5497f80b52e352afe78781131f112a062ae856916712026065923c86830324992837906820e8c4048c84848716241218abe8ab309b46b545578aae31b4642856318a5155e2ab8c4d0ab231622abc5570aba31c253dca6f150229d4ae08a7a9feb1a34a5d41079dfa041a7efc7c12ad93f5688d8f6d08d2443a3a6c74d25d60584b2f4f878e261eb43db914e9b9b23ec6e64f7781ce55823e6c8110f991ad635a915e8f67198c3d948058b3e20127b9c4f72ba53d9e2e6973a9eaf02ec9fc424d849a52223dfc24b0f7d291600f80e7148928e600f80e7147128ce00f80e7146527a600f80e713d12c763c28b1c9e57038495b4f2388c25d02786c1252cd93bce40c91dc9d5308ac9a5440d87a610323bfc77f28a139ae3fb8ea89b533e7c78649f78cd627da653c80f194d1e3e3dd878e9b1b15549384d6b849a547a68dc5f3254d074610981d0966b17dc9234af9832e48ea37cc6f927b1031601a80c48997) (ReplayFast.packedGroup 6 0x98e14f805700663c348cb882f1e3234c41178885100e53145b6408b8526181402a8033106e22148d78263110e472c446883f0bc6109c6a6808b0c6e33c440384b49e1311e4a6047bd8cca149472381c50046133468685c10f7a1b64a3145bba2aa3c242129170885710ac2dd84850fe240f224fc81b093d2d465a885690aba2d325a8cb5119a943de20993048d6b1ad42cd4e518be24fec3248e512991435eaf3947b00c2018ca7550a591f601a403694ea9faf43dc86b90191a623b4239fc73f1fad33ce97490fb214a09f264bd1d909091e7e679879f192d41c62339070a4734f6c54140c5806a03128ffc485091d478648a8f90a3bf23ec9a251c7816651527a9d49f05a9280e64080e715051feeaf380651a3d192e2fb864b140515467dd84e121cd151e2a38be50aa22f122a3c5470ff5074e79e8e55052e3d4a09cc13903a50d460dc82bc835b09240a18351035a0cda1a8c24902860d44a41802aa33f582c58b437f8efa08a40cc856706fd46562b48ab0a313039c52e80cb25722c5a829c18120a51d1639c874506e9456e4bf931ea2a73d2c4bf514f89f60fcc27f512ba5161442858cf9f1e9614f2852c63d05794286272927ca0f704348b08051105d41e632892bf003141b616b8308a0930ac401b4d318bc60a7c33b84251a6116de2f1829f084a015c78643e78a4a2112062c4270d86177406285b707cd07466908061002207440ee8e3ea0773c548a3842722fd40be2cd8e62a0174e244fd4d1d9a3a45e20f3c515032e4b2c0f34fef8e1e49624f8c7ad1c6241e23dcc7b90f5e3ff44f84fdb813600627e4d1bf2acd3e360418a649ee317a49364ce78b26164467348e191c20faa68fc2b7006d2d0e01c94772409270613f8735806e337a38ec2d31b8d068e98981a3006d1b463ed8b8e8d131f0438e464b901e17cc3d686890da252dc4f845d591d2507c9d6459787ae165a28bd383168511065909319088112762d7881b09250e6624783990925123e7f7848e86bb13dc6a5413b81da1a84189928c826f0ecc01b819705a604dc8ca9652826f08ec1d983cb10321fac01b80d7003a36bc09b813b01fa0dd41ae93450fb50636118849d0319035e5c7851705a608ec07380370baa192c0cb8efb079619443f58f9106ea035c1dc8dc71c1e05dc98d835c8c97039c2ea807905a60f0c0a283b30476371c1dc8d21006e03fc07e80e71a3e0f6c73a93571f21175628b84f51a964b8401b91348a2f0b4c83683f1006e08ec07381971df60f2c32887eb1f22145ca12931323c2175228bc23b023e038438642d38476145c40c83cb008a3e34024836f22763dc498994251b022244026801305c60f6c1d382d3293a1d7c39d8a2b0e69145e7c68f71008a0124989823b284a36040948891009a004c07382e905c60f6c68f837507860e9ca4e864b0a2e28ac4e04f8d9ee2011402488910026502c0398f6f220a0f6a7b8c04d24a13d7ea05872100e5056603c87d481af05640ad823b232a04a40e880d72a011dfe98a807887bb502c01b42d38cd60b4c999419f806e502c01b82b101ce3d7c2479383024e04840918e2d2cb2572c047809105663dc499782e3033e566c1ee860f0c9217cc6a887d50efe371c28089af0b1a3c166618c4c87bb3c141ee4f7181ce572c2f88f769ebf00dc15992fc9987330c8c44eb98fda477a661ccc32b864512661c46908ce3e325f1c5f12976587a3b3c60f2d1113ae80890c5008213ac79d80451c3200dc0fe832b2592223446a884900ce025408681270242048c2d18daf1eb6092c9cf902e89d714d486290111d720cac0af92c91112134460a925f0c1e330c8768be309b2438c7af8f710ece13aca5993a49ee3134466190ed09b2438c09e94cd21d65a4cad090d910ce471a7afc6db0daa13aa661c76519864b4ca2c4eb9a18a404413f8c1b1ebe43b47b88b531d72136460a90e3275213ac3b38fb29ee343148088be316a53d7e2f987652c453cee3ed8ff325913cc6aac8ec89e470504b434f1d8ae212dc94985af0fe255ea786c033284d3bae7a5859b099d3a6e3498078905720ac1d48c8b1b6e117c21091529b6f451c8509137285e41d2645cf311fb6117c7e64bbb975e2e9c58c8a63137e2eea4fac7d3090a087410b82212cb65972495d0b11d760a7c80546b58d6a3e7a43ec92b04f91ece28287b30a0115f679d8e53053e3d7a167c2cf235a597a28bc34f233d140e9c186b92c310e6e5e0829f031d0cce8668ed1084e43da0dcd40b00e506a625b854a81f31facb34407380e6039c0dc947d00f206a40dc9313284a08ec11280f91122039cae583da837301cc07381b907f20fcc03c41b9835206e49399134837306a489a81a92626509411e822501f64b3c24480e705720b8c68f923f078606ce3fe834f294106a69708072828b07a485b4073a81606cc0d48073284a0514a9c80e705be21f403c866726325954a6194cd0c1a183c3ff84ff0a2e126c19981b901910cce19993e128510cce7e48f71037e44aa0d4c073028a0ba2039c14503660abc07396932b9601cc11d836d24e626141e588250fda5a9407082e10b1252948d683332d62400a039c1b301ce572c97c8145055e038403c87d105c208ec1b6927307961fa43f696a5294a322c2a5921901c21f4497c80e72d26065c08f848f20060e6c0d4916100e6)))) (q (q (ReplayFast.packedGroup 6 0x2064b01823b11223fe497c835f0ebe19841e592711c621ff434c87d705ae0c1412c91a51842091462c80e71826313c177880319650bbe616877d184d09160ff8c55184e31646098c4f0d8a4f920b5cd51076e032404680ab048a59c43b2816b0d6e27e4905416b876a226cb388e2107fa26640b542459cde1abcb9a967082d727ec47d8f6e811b03240b58a4d048a00dc05580fd021a2f2cb298b1b05de4b3c24483212b46023499b9353098a0b5c5d483a30d490c865d7803701564b3c11e80fd2ca62c6c56680e7178e2efc386937502a639cc3c58ccf2bb90bbe1228acd006e02ac07e9653163608a45e58bc50ac20c841778bbf2772054c4a3886f08061f5c5d44321806e02ac07e9653266e4d4c15f848c85df568c0554245972206342ce80ab0cbe205471287d71a9a00dc9138ee91d1905ae0b58245101e1a4c36e42459aa253920c6ca79062a31520b6d1cd091d05ae05586af02d633ec5e483151aa22a720b5c0ab0d661adc7378714815705b405586bd147220740c6824502d647b4629416b82d63162122c0ab01522b840b586bd1472091473e8c58848b039c36b8c59019229e45f88c391ede03b40418e10831b0dcc323933d0ee105ae05580e702d605b453c8bf115c2314c95c822f2bb649cc9e58b2f01920e9c6098801184e1cbc0b784870efa06642548c4a82d705ac0b6c0ab01ce29e48308b9082d705ac05586bd147203241b9864717a105ae05580e70d7a05ac53c8a0714164ae41d38b2f2726309a0b5c0ab01ce1af4b3982f906da29e45978bf115c2281c5058c1301da0efc9c9844502de309c1908df9235a3142055c54d015604de0708b5e81572cbcaf48ae12816032462a8d51015604dc7bd967518720d7c1b68c590c5a201ca868c7f17e2304c62886a10b220bda09bcc531aa23164114823b021a15849dc8bf1141625144a388cd10de04dc609836d078a0e9c61382ef188e072c201816b02da091209bd3b91292262c350894d128a15842c7880706ca1114397816f2ad6556ca1f91b110da063430286270ef23a82055cf0316aa2af40558d510766575caa981371e552af655e8b5f876647625aacf031ef2038455ed40b157a2d545af8d5116c21c0c04e87212c223fa27bcc0e1015702ac58d4f039aa206d4781809d04763de47f49663281257a27bcc23b0e424d9ca0496031ff2416c13b91309e072b84772c153189920c682884791061129611784a49cfb1a4ca158d9c9c230304a9b4d9d8d26203cb9f86dc9b034d1c6234be181ce1a4434588150dae007cb6c4b6b88ce2d4a562c4791ef115f61ca8ac508be15f2562d0431e052a1eacb8e7c94d709fc526c0370fb526ee8de8374874b00f41d249598be61b5c3e096a712af19ec3318dfd2ba911663208458926f3844442492d89be3fa246fc4231259234e0e2847b0ae6123a440cfa71f321b0c7d2486d877e255a420c04b150d20f63b296568e6717a42f190f48d7f40f424c46a7a33e2b1a2cbc6050b2d195e0738fda8b3b09fc2ce4609ad564c7a303c3730e3d180627689368b3b590c042808714990d1636d86d52dd10bde1de9398848f2c9c53540538bca1b8c018859d214226ec3cc879711ba014c46f42118e6621c443688c312a6181c1a240f180ae18241458ac480a720f44208229116a4ac40cc82190dc604b412384e5007e0f4407883810cb6220402984e30c023452029c053014a2082078c72f077a05bc0968247007e0f4446888d3119e230c4c5821112b22dacaad80f10c021afc32b82f70d4d03a6361811301d123e60b888f88f073b940de8e5c89c721ac4c8955a89af1d8c27184d722e91dce50d8fcb09c245ea2ced0810ee50e1e7c78a56827f039c198838723f204fc6c044dd8e8e1e0a258c74b0e0d10ee01b8e6c880f367427383f5002600545f04165a2ca11940288f8a825f07ac2ce938480a3459422e914324fa012c02881651fc9014693e946722fe01448b884e726e90146827916524aa137421d86e1025e00f412083d51dae28d444285ff1236208425880510a0e101c20e91589b2b514c0058d94a4fb45942309176a4db048c86b416589ea07ac2ce8164a4c300046ca525d824649660e893aaa4ab543ca194f878dae52620e7c5e9039d1cfe1248f868baf175c39f4a538dae294a3e4c8110f91040e08195f69adf1a441fc4ccf81ce333a55bc34b156d21d66b7887496bb17cc5ae4c8d991a4a5a928c3b325210d66af78358898f131c15e51e3abca4a921b8c37105790a260cb828881bb08d406e4ef384963bca47fce6f11fd452e1b29468882f478c20b473f8b921cfa7f8c5f31fe10eae93983aa85df066440183bf22960bbc17e523f847a48362b895b2a3b3039c1748ccf05bd1f263c287c8a397190c31e8288a2ab203c85c503d8d5a123a7ffcb8f17de0c3c53b4f47809207a45434f19809a13bc9754e179a96123a6a6c0e705b231f49b8457d9cc215f414b8f46999f199c16c8d510d2e0fe49354ccd87f21a5a5e6c23b006e28ac44893132e5d185e28a85130c2e106a5b6cddb00f12d0e26893ee906f0ba45e682e28d37085ca0442bba4aa0aea31bc4d1135e1336a3885250b9e02dc2668e17028112d690691f285273334656867d199d073e23280a32842073c32c8465168615547ff40c588d60312135c0410bc60a6441b869b04d5) (q (ReplayFast.packedGroup 6 0x1b4c36c86c50b3631cc2438c5c8d8b16442c795710a56121c63d45198a321b1416e8f388d8b146436247898cca3dda28cc2db1c8a1b5c28c8db31bb2376c6c38dc5008224d444291c923b63a146e58f091b92148621084088a330b6ca45848f1bb6023436c86d70da6030410187d90b26163c16e86910d161a4c82388830a32328c695811125722dc228cc0e7003e166c94586b51f3e186c53480e705524ae410a821729d24d6428c852109091de624795710b5639d23b1c5e72a151cd62ca859300ae108c205472788ba10fa38ac297232d01762ca859305020172386d3dd13e91c168c088a122891bce68e91408317020c222936f0315100e82d87bb08051b3e07386c59bb601e416e926a8d6f528c17146b390361b72352d7091a365a3c7c84635ada25b62246c35f2de110e603c82e883e315840f8417982f2458206ec0dd12f90c5e057808c832b11ac04640f98cea07c2036cbf504762b9407380fd04de03e4a0588192c0648a401b83cb06be04a41d080c10fae3544a9982d726c6445c87d91a500da065418b9595166631c4615923d1d6e31321efc80327f90c5e060803720be4dd447c95df26762d1a137cc93008a012409440f981fa08ec572830d0c6a03e4094826f07be5722137c23b01fa04a406c80df087235443908f5f06ea467c137817722c2248c0a0858b0c7e28ac1a78e1712c2473207cc30d0fae354439080fd0476067c01b808f225e306418b91610c4e2e7c0a085fd1fb203e497983cb1c32488a18bc037225e01d45728635062e4bf4aa98c6d26a2562a18bc23b061a00dc13f819f0c6a039c0868e190efe1f540a79595091a0c5c4598912891b00dc04780fd01ce38649c196a50706032461e87f71ace123231fc0e70c7d18d60738c6f0c6a57249358ccf05ae22447dd819f2bb918d66a8872101ce18d431fc19f0372194231acd510e423fa481c80fd0c6a00dc0478b9f1c320e0cabc46359aa21c8407381b9177a3f92313cd5101ce333ca5a8ccd2b91181607e84c50f165a941c182c912c61ea22a6c80f2e45135e3e181970c95135626b87631fd213547f0450ba59a12dc98144a989c224b2131c7c71f323edc7df8e6d0e66098a246cc6f18d2142c62d4445845e4df2216c6e10dc63d94881845f21f90fb61f686348807276c3d8905a873f20d43168a108177004c01180ba829f004c0a743818bc631aa165c8cd0d9d07c64a3886f128a23346c081ca81571a2c34886af1cde0b249a99213043a09a42ec8ddf0de60e7a046c0ab011906364c3862d2ab502ae09b818c811b06340558d51011a44bc3eb940b15c2304c0648c59184e1df40738c5510060b2c15f8b2f03e20bf49398c5285971cbc1de80ab01fa31f499b830518961a6412c8595142d07c60c680ab0fae309c6a88c59165e0664046912f28162b841149227182603241b2877d02de08ec07e82bf05ae0e04094920f11a1063605587d7011a07c41d983b515c229e4165940906e6085c0c692e905b24e9a165c08d015644bc60980c906ca1cbc165809318aa129c61c42cb819231646138a0b140e2cbc6298983272628fc361920083e32b840f88c5524e6023457980ab225e1abc40e96b304b2304c629956b019107c69398c53011a2bcc05587d7225e163c11881f1270655944a282cb076e2cbc53c8c13184e312c0cc83bd26190b2e1189565128a202c2c780c91826309c6258c590e5e4f7a0f8c08d15e603240468259015644bcab58c12831b554c0c6881903e106360c681f195c24bf404680ab225e03246299607182506365708b2f015602348978c1325fa314c0b7967101561f5c53c83cd042e489c97e808d1cde063431f864518723f6438280830b9e1cdc13881f0831b05bcb3880ab0fae29e41e68217244e4bf40468c390e0a020c0c681f19dca338c0f8937a84e31dc43228842831b1eac3b7414f80460b2a05dc727204d0236055808d0fae02ea046c08d2aa502ee05d82bf006e053c04696710536123205dc14f011a02ec0558c7d2b9212520a7d2fd011b053c04680ab0fae309a0a7c0bb18a90236046818d1aa23162046cb91011a18bc4038377006e02ac0c68891018208ec07e874b06ea02ec73782eb0f2a2b84b2980df01b209bc9138b2f0e3a05dc8b0822912465a5c6288d8d029e1bf4629927309120b5cac88651010e2bf2137c23b245609bc3f6936305ae0f2a0c6cb91031a02ee05d8b90848b59c477e40bb806e207412280ab0d5e039c046874b017659cc1e68217046e4ba48f582bf05ae09c43eb96712dd240b40e983fd0806044c54d8a9f14b20bf454644039d163b8476c966309a22d4a1fec5f5257d09c639a80bb806e207412280ab0d5e039c046874b1cde02ec96f81fd06ea0d3c1a382710ffa329cb6787d71c4a456c3488d4d244e1e24121859d0a963b9a05dc245015602ec190cc7d091d02ee36b8037270202ac40e80e7048a389477a82cd0fae0afc35786870c3e02343a582ff06ea0d3c3fe877506420e841e08225032a16742478c3901760fdc69b842d193e493c47a4321811a039c12282e901820d7c61c8c5315c246a453c42efae4a47f2122c09301550236046824482d71abc9148ef314790236064816b01561abc04686410c7639bc9b88c7d27060b3477991a52c6a3e7c9574245a9ca05ae0b580c9011a02ac07380fd033e) (ReplayFast.packedGroup 6 0x494c21291c912ba017c6e9440f836a1f1c76b4255806a4be412a8e3d1c8a38ac6ee8925111e19dc6cd425582ce13fc9368d4e82cf497412a84d102ce353a12ad3750069059e1b280351c8a16442c981671c561b8412a8f9b1c290d9601a92f91c79095601a80571c8a5424b46957d09a2387c71c80b11c8107162ca8593167902c62308938806b380c01a8e451cb202c401a8e388163366c02b8e45008239042f580b0824b38e46e98467011902c623388e10ad500d601a8e0280df02cc0588788806b071472283651a9e00d40928d7f04aa01bc72790a11c56237429291c9249a1cd423c8e1480df108c2138e1500de38f2092cd4f006a015c7208e4509de108c2138e151c7a183c69e8e2b09b2094c70f89e508f2049420744ef9c8a393c69e8e2a88a300d401f8d3e881f45a45bc406f88f21d9c8b4848f0b5a01ba1b2d26d0389095602b8e451c8235fc70f803f09ca094e393922f2a9d07166b4807b9c8a217403d803b08d626544918e4510ba071403d803b0bca11ac1f588e3127a20d471c8e4510ba071403d85e508d61144129808d1b95094e292859118a101ee03d8e03038a2174722879d02ce094c6b88d83106a25044478da284a7391442e81c50d8a380c03d879d02ce095471c81c510ba015c72285930b1e1e6c2368835128224f444789691dae094c6c28845125a1f2448242559b26388c6bd88350f563b5a0b3c4ef2af901ee70186c5038a2174722807b1c363774492891f111e24ec41a8e232d1a35ec76b8d9280f7380c36281c510ba39142c9858f2a120d940b3807b04aa103c674846d1c72164c2c785790aee24d2207ce2b0a261444207821b0fe214f4b468d7e84ab5424149825480f7164c98c8b9f00f638cc4598d4885274f4c3f58f1c84ab015c3e481c510ba0304722825523ca0b8a12ac593090e122414982550e862a5c556867d15551d0e3f28203041e1f642c9874319da3374675879b0ae20dec7178d9f1d1250823a1c0cb16ea19f45b942558aea08e49038e0482cf16542c885930b1e059c6738d231a0e121c2448d25154e19f40658d27076e2dba0b3d5090b2a16440b38255160e1644a8481670e86030424384890f7a5a34289821b16162c045288a1501962b023dec7e50b22080c10787d91c5e367c6ee8b0f14a22bec492837b1d851d0e2368b0084ab38ac3708ddd124a223c2898511042a1fac3a185af2d1a103c6b88d7900720954a1088f91aee09fca4a8d72881f3774492888f1dae366a1b2c8f311de223c8e7893d1bba20d43de8e2f1dae5a346be4167a7ba16442c78cd119324c146978b0d0fc638540b388f311de223c8e794211bba365a0b3c365040608343ec859311f2059c9f1840f276924d66958b710cfa032c69480e7155124b667284b719d9241646b8ce0914316542c78d09096e3402362c1c51c8a217423288a10d89235e2c885930b1e33a425b8cee914316546f48909111e2284b468d9b1dae35fa450c4650b2a37a4482893d0ad6473c6ee8e2f1b3e16546f48909111e212c23280391dae51ac6c181b51e31071672284d11142071472c91512afa381a0e2c85d1c8a24b40e2879d8b2a380cb4684071b3635fc70f89371dad071626884e51afe04f4235803b07c217942ca89350b561e7446b8e1f0a4a0714686479d89a216543ca879d1be607b42c58d9b22724bec49b8e1e926b13442f285950b22163c67791391c3e37a4484884b11ae51ac3ca94b8925b24b4701803b1c5611ac4ca492d89a201ec7154923811a373a489c5930b1e33a247cc5950b26554247ac46508d637ea459c40f1c25228672284df09a23a4cabe8e02861b028c2ca859108c630a4186486f89de3bda42ec0571c8120d6236856a8f7b364c6cf84071b2d1d8e09587628f1336d47428dfa8d8b02346e2451988be10460468dd2861b16442c7846318ad0a8e0468d7480af391428c8dd305461b1433295091e0e004cb2f8017109e015c2fc94470f1222cca8685930b1e2aa40898d4e80af0c342fc94471a7654246b280570cca16542c98f0723ae004c6ac8d5b1e4e3b5c23d88852392103c2088d6d0bfe1b5c5f196808d8b14646b48e1f054639146e9884f1e0e02342fc944708c61b1402d8d4909ce354a362c08d08c6475c42784d10d8a38ac2738e388d8b028c2ca85911bba249448f885d111e240c74284470b661b146b8829724091b167978ed71b160b646c2445188be34149178f348547374c43788f5011a117c70f86c51bd620d471e86651c8a1ef447a88350d8a374c151874f1142385423c84510ede16542c78d032a1a343a47ace450d8a379c41a80271c1120d66e986d710de20d40468e511122380a41ac8350dae17c436286970b26163c4068a090eda46f40cb801f2b0e290241acdd310de1b1472286650cce23d46f38dfb1b6a3a14484888f106a363a47acdd3011a199443788d188be387a459d28b27a50c361258249061a35841768d5e914310845ed84088d8b374c28c86c51ad2380c046889188d238e2362c6c510df14646b4486d8b361ad42958f9f0a4e21b2362cdd300f2039c0468e0308be1b1470f486d8c361c323dec5191c8a374c3de8e02906b17b414ac29524091ef672c8d6909b21344046845f1c3e1ef4715412b825610223e3c88d127e15ba3d5c88f12811b16332801f0b2a164c2c78d6f00f2))) (q (ReplayFast.packedGroup 6 0x164410187d90b1e144498285130fe2086c29e8d2f10c22c3209ac03b02560a4c0a580350b22163c278813502c2071423c85110a261fc410d853d19dd071601d812b052600d4278814b026a0a540b0c5950b22058423c8cd902f73c743f581c482c3144441d8512826b16542c9891319ae12246568a970b260234101820d041e062c57f412b807600d42fb866503f604d4278816101ce007c095913d2256085423c85af091d04ae0678d690b26163c095889119d104ae0738d690b2a164c24393270255058601a866503f617dc06783e10b22164c2c791ef00f21f0c3d69001032e11ec2cd81610792348a0b0c40502c104d601a866503f617dc01d817b0dda4a7476981350a6214cc0cb859b08f644a4b1b867b00260edc3a6417b806a19940bd81fb8bee1edc36c869682f7033c01a803b051a11ec0bd82a30cca17dc0fd87c30f5a065c2cd42a38b26163c1b241fb806a19942fb81fa851b19942fb900103f75b4434b417b8cca00d42fb8487091247bc00f88110f5a07ec3fe403b806a13dc151847b08f205ec243803b1c821f0433291ee807700d42d58ffd1c2a00ec1468e3c82f700d427b80cf0b26163c0bd836586ca332a173d6a71c8105ee151847908f605ec01a967d09ee052c0678d690dfa080c3ec858f251e4c143f586891c8211ac5818c9510c233da151c03509ee59f41fa82a323ca4a3c98286e9297e3dcc17343f5891e0e8e8b495710b5a16acb5a437b874656ea0bdc0352cfa13dc0bd92110547033c2ca859319fe335c1f18cb882f700d4b3e84f7019e0f842c8859308f24f74151836502f6339c1f18d1086cb164c2c78ce907c6344a0bdd67d08f24f7429584490a5a11ec27b85ad0b5615cc2448f75135a05ec9d586a4854700d427b82a2861b11ac72042a3806a59f42ca85930546484465c42a3806a59f42c885930b1e11e49ee8cc92d2a332a14ac5950b1e336a149c0cf1ad211ac2348e48851b36f4a2c88d31ff504d627886ed260100ee6b480cf007610843b140d19c3e04d472040cf81a2380c0678d69006a17ec1f784f309a2511c8da8d7f1a9e38e471e830d084a387ca848e14840316442c78cef1a5e2ddc0658aaf01ce47d469640d1806a380c0688201051a19c4171428d806a380c2fd80d104020fbc9d884f32376004c00b828d0526115ca0f82e308aa1ab41818611255620747fe428d8ec21d6c38886691ec21764a0f861105190a4e70191bb002600d42fd83ef09e64ec406882010c92572c3088457283e0a3618182e2840317ec33283ef23761b5c00b93b32c0a192a068c0351c0617ec6b48201051a372c0688e270dae1f0c4ab94c281a300d48da8d7b1642388c0df846d1c5a351c08980d1109222342918d92851b00d48da828d1aea2c840fb8d82851b00d42ca8b21051a1344276830d1c5e30fc48f89031bd23a1472482d91b7d0a368c88034840300d470185fb236a35a459083ef276213441468201061a118c15142018b2235ec6f88d930402386a146c5911b3e360c6fa82011c5d09562f9866500f6518c3b089f083ef118c04641f38c22092436b89f92c3e19947f78824838b1fa4285416788f2019c3bc41358b2a37a48ed89651212223c42587e50406083c3ec85e9284241dc1bd924a82572d8c66b80cb1541033e70180cf006a16542c885930b1e17ec09581350a86059c0e28cd1197a332c51891b7034e47cc2d381f308264f1a0e2c12b1bca08e40f981a7006a17ec2c8859319920fbc9d8908b12cd059e09585431bca00d42c885932a12059c11c81f3034e33249d8851282cf04aca8485431bca00d42fd81670a26417c30041678a8616442c9858f250e348a09ac035164238e2095cd69006a17ec59083ef23724ec400b812b1afe06fc71c412b806a2c842fd85950b22164c2c78b45169a2d245a5829308265424a2b40d3889e0fd2067cd69029600d48da80cf09ee04ac0698d8e825700d437e87df0b2a164410482030fb2163c65d8cbd196e15d42d5857319522d1465f80cb2b762a441d0926e81a700d427b812b236a16442c9858f08f212046fd80d31c1617dc3e0813519a228c4665858d129e104c0ea850f216504d601a84f70f82121cab640d3807217a447a843f1212223c91b40cf9ad200d48da80cf1b8a35a47038e0b08da0232067c035236a363c01a85f7236a00e406786bd0dae27843458a331c1217646e285e30bfe3cdc6e840cf806a17dc09591b51c0e16542c780cf1bf611e469994632a5632f4acf8013051a1b2c3a640cf80f216442c780a308c63414484884b01a6033c6f782d91b6a3714483831325fa334a095c035025646d46fb412b806a04ac09a85f3038a23cc44781f71c16059c36b8dfb0cca518cb5387ad0f861edc0cb8e312d5a3a44800847b296d071647c81c51b4a41246a141f7825607dc6a185351bce363c2f482951b8907de0958dc50a46363a09ac12b1c121024479888f0269059e476890311e6223c2ca85910146111c2d992211b1d04d67048dc51ba2363a095d1b5006902c620481c51aa9003e3738135001d01ee33284d72d01017e210812b03ed015e3318dfc806b01ec6b480350096015c26883f080af00d402583f102ce00d402b8e450b22163c12a84e706ca35fc7208e3901621e6c70f805f1a9e048c6e6840f1b35017e01a95091c2a180c02b8e410b2a) (q (ReplayFast.packedGroup 6 0x1ec6ff805d1a921cd4476890311e620cc01d803505b6373c6dc80f11d0a36ac0f98e1a80bb1b5c00280350be600ec16d86131b72365c6d5805d1b9d01be0028e2b016e067c01d806f28f6067c01a80cf1d665352067c19f243e067c00f803b008600d42f983f727d64e841db873b29d901be05b803b298e067c01a84e9024a00d427484d1003e00ec021807b0b22163c6d28e0711f223bc476893d120601bc3bb81b5073215b42b784610f4237ec6f7847d0522078c0eb8141259605dc5b340b78c3e01ec0978e03016e179c09a8467019d04d626880b7000a00d409a845107d223748e487351a9213a46a94135806a13dc2788e2e825f03446a780b70006179c39a91c911ba264c23380051c5604ae01d8e39099a387a068c07b1c05033e01d80c10fca1654101820f0fb2163c6588ca9011a121c2448cb3151e4a0436640b780f6380c2118d4e800716542c985e708ba1c9c00191db08162374a8e407b806a17ec002803b231e13b47154005807600d4a188e03007600d400284db09a635fc007c12f1c71001600288dd239201ea002c5910b2602dc61f800f095e12b400285b507d2108c01d8d7f1a9e378c024921b03a2093205bc91d11d601ee39a88f90a4200ec6a78dad298e38f201dc0351ad2033c01d80d1026a385403d8d7f09b630fc02f891d239e38f447588e311f226a46d681f31c8101ee01a80d1025601ec2d680b71c5504d603d80d108f20e8c09540b78a4a02dc791412b9a9601ea081c4e11c71034670f8d690a32033a03dc0cf0b22163c0bf8cd102c216442c7817f1a2e16442c7817f19a2033c6b48cef08d201ec095810280f716442c7859502fe342c23c85931a4604d46b480351c7213a4982820100f60342095c17f026a00d42c8858f19de48d4095417f8b1e314c0d3817f026a033c6b480350b26163c23580cb037e1af40738a450316068c55441bf891e35a4067846b02fe00d40df844905cd06fe6b488d1019d069e0bf8135019e35a401a87e50b2a164c2c78b5b16e22d944e7846b034e296c0738b7b15862d341f18b6909d2321c5a0968516fa1c6498296a321ee11e49a641a78b1e04d45ad810d093235a4067846b026a163c4e7859516ca164c5b8817f006a068e72086ad0bee1b6436b868b10d905fe09a80cf1ad2163c0bf81a7034622445ad41a79ad2039c067858f11222a6a0d1cd69019602340d38d690196068a0c5c5950b1e2d9466d80cb154505fe09a80cf006a164c2c7817f03162d6c5b88b4d139e04ac14983e3089211ec12a85f716d207ec8f7873f0d69062e0bf803b1ad2062c0e1808d1bae06fc6ba41c3819e35a401a846902560a4c6fa84492b1105fe09a803b019e35a42ca858f16ca336c584817f08d2054c6c141a7837e375a0d1c08d007635d20c5c03b1ad206f40e18d8282ff00ec06783e10b2a163c45084fd1a0104d601d85910b1e04d40bf8293250e33ba0bfc58f007604d401a81f90f86123c0bf86bd148a1ab44f086d90bee033c1f0868b12fe0eb4a7a871f0e721ff43c984fd11ae14c4095417fabca12640d1966a826b00d408187c10bee123c0678d690b22163c09a8cef0b06117c274817f28c6387a0bfc58f0b22164c6918a43006a17dc4f0868b12fe104c8954135806a040c2bc8fdf0f825b42081c58f18a6033c1868d6881a3033c6b485910b1e0c34677403b8206123c0e281030076034409580351ad2033c22f846b1c4e1f044a7858d03160a8c0f681970bee3fac85984130855034601a81350dda071494e818b020600ec2ca858f19b605fc068932d043608740d384850a1a204a0d3c6ed253a1fdc45d40d18206163c0c5803b02fe4ce464f81c519c2052c01a86fd0fbe082410187d919f2083401a81350dda07140bf81030b1e165466d929d031600ec9a187f301a20a5424240d1806a04d437681c5253a040c2ca858f19b628dc0c581a702fe00ec06783e11ad2143c209841526564f9c59a8cb1275617cc068955c82ff040c2c78a370b2a336c01a81350dda071494e803b051a163414a81d502fe143c2fb91e3225212120bfc035026a1bb40e2929d020616542c78cdb03160a342c681ed00760754287817f0fa6121444b91ad1e9e4daa14ac2210902417c390428d8316071401d857a826b07140c581030076052c6b480350b1e338414682950f82163c09a8cb0852b052c01d81030316163c0e28ce1051a28dc2ca8cdb122635a401a86210b1a1bac3c6842b0826176465885f702690a36815858f193e00d437e87df0412080c3ec8f2d248a33e4106c37b16b507160c58103007600d42c9858f09ee13c409585390a761fc410d92cd19d1062e081803b006a16442c7818b09ee04ac677418b8b22163c0818d17019e33440b0c3e319dd04d60688d9a820700d41ae81028257033c6b4845f08d2388a081c03b019e35a44688591020632bcb4a81030b2204ac65741038296040cb4a812b8076027451d85a8820702342ca8591040608341078cd9160212240c58a988077040c09a803b006a122c993809c820700ec09582930b2a163c66d803b02560a4c23c81031226163c71b8c94820711e423d803b02560a4c489814b019e0f8401a858f02c23b4c2988103146e071439d8dfd27d6011425f41c58b1e33dc01a86fd04061f644308b0282c311e401d812b0526244c0a580350dfa) (ReplayFast.packedGroup 6 0x195401e879b1ee10a56073829502e6006492c828a853b173c25d429581ce0a54282806f003e352c36b8a2f0076330c2478479053a5bc420082a39e1e41342848f32853b039c95c947a83f34bf432396ab053a173c32396ab0c861b5c31e80e7003e07e401d947b24321b6c88890b0853b039c282806f0b9e190c32386d70c7a007c00c82590076330c90c8f9f0db65924af542958c8e190cb38928285270a2c321864705ae294c94142918dae00ea146c3b725050a2e36b8cc284ab146c259425381ce007c35e87950e3619547b842118dc212cc3fa92150a3639da107c03313550836321863d01ce007c7cf91c50b0508267a281132025080e07386bd05d20b8c95c83a7057e295453a8a8905fa280a100c69d29bd0186030829083f307e436b8e2d0db6330c35e827f039e191cb5582b101ce007c171867106062d5c1d391ca83f338b404681f90402431404690110dae023487584e51c5a034413f86bd0bde480c444925f089a425c268808d04fe1af481b83690f2a07548708f25108908060468fba83f3023471690c5011a09fc66241f3811a42d20f1c6470c86588c0ebd2fd091d071e06483792bda4c9417e915c82e7191c321962302e65bc404e417382e6075c32386432c461b5c17196732de20ee44bb8259074e07e499185a1036e3ea410b967312ee0994acd91fe82e705cc94281d705621b5c13f86bd038e073e4c7808d1eb64044875940d21b1071e0ca969b0d7a30540ff948f200a071a0caca612d3630540ff8195038d05ce36b86470c860ac4b1181d709a218f413f80e705d20b8c10181b7040225dc40e96f11f5259c41d383b904260854991902502e619c41aa81f32a2905ce26880e7003e1af40f18da909ea073c0b9854922c63e2482691792412439a0b9c173157d073e72e8f011d2e3c4c0e78f0e84070b8c0fc82e884033b6c889842307e6443a0fcc1f92de23ea41d38215042e0ee469094731fb23d4a0fcd211272247ea0f9c3f303fe523c53081c708d6057a0f1c98f182a07fca47815f1dde174c89b41d783ae039c9ac80231046075e32386432c465bc20eac6470e41070e2a687208363207cac980e7173a35440e1848917261a7c0d841c39aa249cc1d080e7173a2e8458b8b99268212245c941b1a4e60e8458b8ba10ad2039c5ce867d10062b1c1149675171a2ac4217899f233e25d491f8cb50d8d03ee0d88883235a30d466781c30692089407d96b122c214fc4c74119aa662e6c5ce8b81162e046452e81d51aa22e820eacb9d17362e0458b811914ba1e5433e9041074e3bea0e2c29705163e5a0e1c023065a0b520dfc34b06a60ad20d7ce3b04f1069e15b96d70579000e00184a48347000c108418b80060bda0bfc00312a9058600184e280a7000c0294141800621aa09ac0031a2904be001943e8257000c43c410f8006043a092c00310f5041e00188388207000c4a940f18f761ec43fe40d181a25be480740d1808200f47da40b79f6a3ee422e8fc081633f244d6407b95263b22037ca1b0ee612a47f1406b80d633545a68567198101ae2ad9717198d017630b841880771c1437940358dae01740fe8be10da600ecabf87ad05ba0b6c07380350cea1af484782f924e60aa4a748213072e041a02ec03501ce0b7416d86d7211e0be415488fb042e43ea01dc0e7003e1a2c7c3403585ba2bca007d4eb0b1100162f994a6800701ec00780030076017471c806f1c820014073841108ba387c3b394750d6e23ea002c06f1c82017471c8003001e00d4002806b09a213dc2748d7f01a200fc23c82531c3d01ae02e8e39006a000c00780050ec201ac6fe87af007602c406880b7093203842c640d18006003c307940f035d02de058805d1c7200d4007876100d637f43d7875b00de390401d80030c1e17cc23c84891c3e007c22e8f9f19ce162c0f581ef03cd02c602e8e39006a003c3b0806b1bfa1ebc0378e41000616542c897270256149c2d6845d29a2120466c406b80ba38e4001800f006a4e9423f806b091e06bc3d485ad0dda13a49c7875280df017471c800f12b200d202ec003082200ec22d84671c3e3c24720400f80f602dc01d80351c7a366c02e8e2b016235fc9c384d3001d017601d803500ba01bc6bf405d884e00d49c384d109c238e4095805d1fd6390205bc07b01a2353c001803b0086048c04b82ad1b5a374c6cd80b7243a2b8a001c0031c2903466f58d4f00f638f46cd829d016e2424447832a816f00ec0018e15238e387c7428727016d01ee01a8e030bf601ea067d6c9122902c626d8ca1134d01ee01d91f71c05017e091839c80bb4ebc9178726800b17cc30786488007001471580350dda017402f807b07ee3e4406880cf01e202c42a194f70256000c72040b180be0344228805d00f60fdc7c880b12392237409285e107d2040c6bf412580ba38f2078c05f01a2114402e807b07ee3e4405891c911ba13441f485e11c79033e01a806f0075017e02f803b0086001401a8e2b289a35fa02fc0d100ba001401d8e2b1c7a1084290805f11da134427089030256000c74280b79c820b6c6dd406f8092513202bc0570f8601bc0cb8dd480af5794a64805680df439426b405d806a0174376803b00de1b5c16e81971baa015c2e3860d299207ecb9940579baa17ccb0f80570bb101be0378e4080bb01bc0028e35000a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a64a4e837701b642b419e8a1d11260c9a06dc1d1225900a6022824d023a42b401490e2818f1af487592a12021019e0b980050c861b5c13f80e7003e1af487590112542195432c865b2516436484b80bd00ce0ad4275886f009a2582033c04527420734033811c80731ff47cf8f60800b031c36b800521d6439c233846d218a4be47ad4005800a00e42b880db000a031c36b90eb278a121c7ad84652376166486c40db800a031c32186d723ee0a3c243924c8073001406386470dae18f413f80e7003e4c6414793c5090e038c926926d13ca15cc60a8d1b071d001606386430c8e1b5c31e827f01ce007c35e803923ee1b5414790c521d6404436d848f0082119c23c90e721ae279460a838f000a19547b891250f2a134468d4039818e190c36b827f21d63d6c80893c508ca11b401c942107e64c6486c90e7110a22347dd84d1080e13cc48d885b21c6084487640c78dae031c17180db055e09fc35e814905d604b41c28303039e46ec009801505aa173ca6f412d8dae031c17481f90c8e04b43e28344825b04b436b80c705c607e413f86bd07ce073c2739318825b052417586d7018e0ba4171959b103a1b5c06382e9074e052417586d7018e0ba417186bd04fe036c15981cf2376004c1c586472d561ff4394931909a207048c582af06be187c16a836d0caa27dc283812d110a222448d925f077e03540e580c902ea179433f879710021bfc0bf86a305ea28d483e412da31604b20a4c6d7018e0ba417181c101b60abc15981f90c8e5aac13f80e70d7a20741b683a706320c0c0e488a91156073c48d888723764c64273801309a25bcc171918b07b627dc28381cb049e05d2096c24f02ea4142063d2b901ce1b5c09696a901ca00b417094e911f6190c8fb81c101b60abc0fc86472d5618f413f86bd103a49cc1b696b305520524a00848f0426085c063848528a21bc42838bd51192162426881a30a02134412991450656221448d81cba2e6513c88341a3906240c2096c1f901b6070432191f701ce23ec16b81cb0c8e5aac36b863d103a0db41d383c12cf25ba40e481a303b22b9453e822f025a30f20ecc6472d5607e40e0864323ee5ba40ec84870392036c15792130ae2078c59681e597de312461d83cf1881078e06d82af2426190c8fb81c1056607e42a1827f01ce523caef84c114f62484117812c83b3271c2c641cb8c8e3f4ca288487039616341a28ad88397514432396ab0c861b5c073801f1b3a1d9c73541c3890e39c2096c6d70c8647dc4d180c10382036c159835f03f2150c32396ab0c7a09fca4781ff0db60944445896d2bbe068c260958110ee19e409641a381ce007c26889af0c6e162c7a58f9f138504b61288885116a223c1208921025a132437295810f321b8c95882190776072c0b781c3034621fa0e1c3d107a644ca0e0c1f901ce43fc32183f301b60abc36b827f0d7a0b8c0e7867123ca02f40dfd38307b50526073801f1b3a1ff47cf858881c72b143b38479002200740be848f22d216b485e40db8c8e5aac36d80e31ffa59c406d40e3ace207e410081c30382038c32191f701ce05cc92c801881c7190c8fb81f901ce1404071848703c6435c00c40e3841a188206dc1f90402070c0e086db0c86191cb5586d70c7a039c00f85d901b62eac3398f9f12ee162206dc01f03b207940f586b701c6036c33782cd0ffa435cb8382b5174a53ac34081bf0291070eb7886472d561b6c0e081c301ce007c31e86431e96176436b8bab0ce63e7c2c4848721ae078c15a41c39e96190c32386d70c7a039c00f91c513860b5c57c84e90385070636d86472d561b5c073926d01660ad485281e3090e11f40e085251c8e0f9c7a586b719e653a4b5d84dd099d070636b82b501665a743fe80e713ca190c8fb9673090e039c852801f03de0b5c67981c10b1254642c2420183f2191cb5586430dae18f4073801f05c60afc4bb82011c5a46ec98c82b50022004c12c828d255619c4422969d27da15dc36d964904fa0b2410181c71de10a36100864303f24c6427389770c7a0a2cb7880e7003e16247d4821321650a2e36b8f6e84031b5c4c796f10c7a190c36b82e303f24aac100897705d2191cb5586db1efa0ed42c642018dae0ba41718173131e0e9c18141f99a9607e497c8e2d05160ad48dd801500224c6432396ab0c861b5c31e80e7003e20747d496710402084c10b848f068a12d48a7851f1fb25a7c267428b855e039c145938323d6085c24e848e85171b5c0fc92f905c60afc174835f2376004c98c86430c8e5aac30f838b103a352c1b683db1ede0e9c95c87fd13ee0d14394914f093612dc06488752b5a080a0fcc1f90516191c32186d701ce0a3494192f5220a57cc8db921900750a3636b80e7003e471493a41f98dae330c0fc82af0c861b5c31e80e7007602cc831828d2be607a4170884506064b1c955832f0ba90a366a585050dae07e401d80e7003e28bc159848f08f2155c151914083f3190c36b863d04fe039c00f86bd052a0a2c149925903f2039c145829324b2190c3238291051a3732149c6d7007600640b982b105260a2c00c81730c8e5aac31e80e7003e1b6cb4d81e3000a31f422482e72de223eca74827d1c6e24a2173c6472d56070a158c01902e60a5432186d70c7a09fc073801f0d7a07e60fc85d91f9a45048189145228e) (q (ReplayFast.packedGroup 6 0x3894914803b00da12642d780b91c421ae45fd40b984fe358c9ab80370f2615c42979217013a402c0ec403b80da09fc01b881901fe3fe4b01823b02520f2c01d8e2124e24a5c9c0406d83b6206413f806d1ece02e40fe86dd25be09dc13c86a9001e1d6400d90568173206405c83c703b601b40f483a70c82039c00f8f6704fe00dc14192970e7a1b5409641e9817201b40ed81e59ece20641e682170d5e4ba47f880e7003e0b34931876c817301b4073937103b601b43af836f0c82039c00f8f671032003c36a82e305d2388489380b9078219bc6b58b79053a11c20ecc1c51cce0a04734406d83b201b413f836f103200dc2498efb03c64a5c60d41e38476499401d82d724e258f2036c49303c607f40ec836f103238940ed827f006e3bec11d913b074e02340f2918d091e48fc9ba8eed03d2081c03641e984fe00dc1f181f903d231120fcc1a319fa2aea0f4ca87053222020f2d61d24e209d20f1c1fd03b20dbc40c8e2504fe348413a8493047603f438e41dd988a0c5453b41d9903207620edc08d04fe00dc40c848f047e49cc91481db0dae024c01a81fd2cfe31dc13a9705071a3d5c712857d231a0a642978f3e83b709fc24792fd24e6124c8f682dd299219845e641d9a5e64bf424b41d5a1f21d3c87a41d1803e2f42092caed0249073e043817e839b021c73641cba196474486141c1999e4cda0d1c153165905fe01b8ecc8293001415c4119a1f607f201dc03b01ce123c35c8119029219447fc9256829305243f6819f03724bca08cc03b02fe123c35c81490fda1fdc0cf811903721db40544119807605fc24786b9011a067c073865101ce306c08c417f82f2047c0cf965302f242dc01d848f08fe0524031819f182a26820bcc19f007644d20abc09d046a09ba031c03b033e039cb2a936902ae20f45009369091e1ac40314157833e039c9b496550fda1fdc0bc403b833e039c11e803b047a12243f680e7029205fc07086cf02ae13140d18b850c0a16ba0d1c19f02e706e415a415782fe036406f811f029208f4244860b0fee067c07381572db6596432896932c824fac15a82eb04ce068c6d7817282af05fc08f848901c2052411e819f01ce06e431f85c51ac62e140ab82eb034636bc41141a3847a068c036970b24d1068e2688fd1135d05fe0a4823d09121fb43fb819f01ce49945c2964102f306e43b64175931e02320b9c0e722c24994b2386ba82af417ca12817d02f1052607387ed107a4bca01dd65526d200ec3b281b880c7182c3f687f72caa09c498c403bab664a7cb6d40398aba2f72007c00f000a00d4073949b00721bdc01d86ad0572055c247403b806a4e9c002964d0ded00e601c80e70076579a030c1ef0b1900ee47d806300c100e696c800f806a00e440a86dd29e200d440a80390dba1aa4a158f670cbe003c073801f257223ec45c902903fa1da49249375063900e60078035102a039c00f863b0c824be436a8039007638843af876511ee3e7c3a08173091e29a49578485272a085c11082e120be3d1c4ea81490d6e53a20b9d2f900761d94073801f0c76190436a8e211f3e23dcb9a875f00721344007874b282e121ca7488b92be627547ac850520be150c3438175187207940b94175a91e577c2608f292b0105ce5988b25166e5704595403b83ae039c00f80390c8218ec40a88430b9e1b5497c800f02e6195a01cc6d525f2190431d80e7003e00e404d803b00323884b9a8f9f2572162c6a5403b81ce00e424386d50c76007c5ae8035102a055c9a289fb1c3a116401d82d724e5055e852941511f500ee32088151ed22bc41b7876c80731b54320863b001e2054073801f091e29a401d815700721cdc0b992628077003c36a848f0c76039c00f8b5d25f200dc9c18a690c8218ec01a881501ce007c00c8e210ebe5cd447b8f9f272a00e42c182e1090a085c1108f4700de306c01d8bbe82e7055c334866d08fa4aac39e83092e09055e24287d31eb9052627d8f4b13fd04b613b8c8d257501ae03590e680d301a413980390909025e2a890c4801f039c00795f3001e07740f482a8801f00d47b3812d01ce003ca0b84872b55003e01a8f67025a2054073801f0d7e123c24886f70902190497c8097018e1d94b9a8e210a0a14047cf9069001d031e40a8019018e01c43f89568825b04b407392b929d104b69ba881501ce007c0968149000a18ec32086d51fa62d7412b945101b61ff42438e0d1f3e34342c18ab30c3a2e542a29066829304b401a8815274a1b72096c0e7257223ea08ecdc11fa61b7204bc043012d036e3f8873b1cc5031e3208005102a00643b692671379019e25b850f03b61622014c00501ce0aea002c067000a02340144067800a02340338fbb0dae43ac00286430d7a09fc808803d23ee3d6ca7194210b72196432d888521b2425c48d80c721da3d54873840707de211487184d104a9031e35e80050dae43ac13f864300ce47dc8088f5b2842222492f86830f2a22347dd81d509a213cc0ab90e680cf3eec36b90eb218a40442f780050d7a09fc901815f111213446a0925f1c9a0752014c02902e60ad400286d704fe1af487590111d9213ac0199285236a13d48768f5521cd00a60338173000a190c36b863d04fe039c00f82b3008a51bc8759065216a434406385b90caa196432d90d9212e487c9128029003a) (ReplayFast.packedGroup 6 0x1b49a24255879a0f143f6906c80a301447f6403f807e00f4a4341d9845208ac525417b8ae205ea0dfd6430b3a3e3456641738b8e16fc1064089973a3114ab98aea80c738c4106400181121b5400092f900c63d9c0b981879fe20b8a031c08900c64bf42478005000217d48dc801325f24afc08081be82e7022436d806325fa123c36a80010bea46e400892f9079a085cb398005163e01b406d9345074e0b8c18184848113018c97e80630932517424c940b011104b6a12851481bb57643284089830e018e00085f52372004c97c8063041a588c2e3860b01124ad41ed408980024be417485f500c6083436d8e3101ce588c00091b900264be417196f30715019e21488ae80c700042fa91b900264be417482e300c6388436a837326d1018e3f9838b00d229c495a400b9d0e3b447568eba8003000412a8e828003002c2fa91b9002e018c6ea83ef0dae00040c3941d237a1994b0683fa800300042fa83f300160fbc36b812d1fd246e400b80631baa1344016801529864eccae583fb0e96506c39e83351f463ab47e2400b8bea0fbc36b83f3000246e400b80631baa0044a2392f90c1e51447e98481041a176439d91e91c1a205c24c942523b20374966851500ce152c7f140018bea46e400b80631baa0fbc36b812d09a200b4008944707e64be40058267230a530c74193b3285a532413f95cb0cc61d2c4e2826f28a23f4c240873b18fa506c24c810d284a05cc8ec80dd259a145413e80670a960cec0ec8e9906d6232c42d883f00020222137c9c5002a00441fd941b0e7a0cd41378277266e09f2137d0211b222b6a12ac5f507de1b5c096944704de1b5c138400b8bea0fbc36b812d288e002c12a826f04e319440398e5e84df17d48dc801700c6375436b801325f220343af8e210f6a38343ff87870f0a183c8e192af299d095600580630bea0fbc36b91b9002e061ca0e860d24fd061e2fa94472b49002e00585f52372018c1f786d7025a134400a944725f2530c74193b32992572c3a5818728361cf419a8ed51e523c520c3d4472372005c1f78499091e5094989932b1b52152c2c48f0e801717d48dc801700c637541f786d7025a1344008944725f2095414b8267230a530c74193b3285a5324ae58663056a09dc086942526264cdc6d4827d0e7a506c247932b0a9616240c38d9509f217b400588271f25061e0c3911a84cf17d48dc801700c637541f786d7025a004c97c927f0c22183495a87b523b2533c2a9849884ab099c12a40638bea0fbc36b812d2372005c2e485cf2d2649dc3c094bb00c61afc1da87cc84ab17d41f786d7025a13448dc80170022511c1f9825504de5064446888b10b625b4138827329863a0ca1695cb0cc60ad41509261021a09de24c84932836205c63e873d294109ce36b82710f2a1c2c38386df0e96375410686110c1a05cc3da8f3884e346143288795096109be36b827f050a236c83242678bda09562fa83ef0dae04b4876405d89020172129c1b1172100e62a38bc300722f7a128c1652305093e59f815315dd01f62508bd917ca158c5e94031848200c491b8885111a208442d807d000109367578f1f20ba461c87c90a9212200cc02a82ed070109169db8c2e846f17c415e4211a516377a106c64f000a1922103c04b01ca376cb544203836e0ad2100c785108901b68f8806d00f601a435793531f52001483c823f01ce1af414d800714ba1234122407b800a00da036c00500d21abc1fe91f1061501a635780e7003e205400686d70c761904007806d00f6210c03489ad0cde0b8a03dc00d0c7600143578e2101260dbc13d866f00f505b655a8a4915aa26fc564407b801a18ec32080e7003e1abc7108f9f0d0e205448c816c80db1abc40a800d01ce007c0368e210c760014100827b0cde11c47a5875f224e5cd43208f9f057e1d9401b80932a66161c8d5809d09aa260401d8ecb085201ea100c36f00db003432086d7102a1abc073801f00d21cf405889ad163e1bac3924069801a190431d80050d5e09ec7f88a2d059a58d2006c8150d5e4b7c00686af102a4b7c073801f00d2423c100869106e601b2100c069102a4b7c357876f1f523ff410b82aa80d3205496f80e7003e171c39c910b1f0e080435792b901ce007c034908f01264dc41b98589270614ac4514201902a039c00f85c725be3e1c95c86af00d2024c9b887d7141a0dcc6a6938318fa186c15f8201151600ec4c04201987250f45c78b5113dd07de14c85e307d900360f485c70b7e173c3339193001a1a6c13d41e981ce007c03488150d2218d20f2c23f2b661cec84384410ed2139c0bec5150a2205f47e941db879a48a47d941d9a0463cf480f81f7201905ae0079078825b015c3899276825316347f140b9820e369a036c8150dba09ec33392492db101a63478638807729ac01d801f00da09fc01b88190172085c11b823f09321afc320863b0dae003c034836f0ebe0f04b9a8e21224e3e7c0e485890a9604a48d290668253121495792c705c901a601d80b9047e126436b863b0c821afc00f806d04fe00dc40c812903ca0a0c94b82790e7a006c03441298c76190413f8037050646940b592d0817320641e69229079600ec00f806d04fe00dc71283b51d0602e42438f670d5a19040078e211f3e16242a5827f05c6087c4f540b990320f341e583b5074e))) (q (ReplayFast.packedGroup 6 0x50dc3d286fd0e021c0c03981230efe3e547f691091286416207ec99d133e262c4ba96ed0fc234d206bc00b01920f0c07483a7074201640718803026e02246a88c251886035c1b68c110e5e30e49608ab1132e04bc244869f1875035e073803706ea32d45c78a2b246207c2005c05901c6200c0f98137011235440738efb07420e9c0058b2d184a310c24492312b220dfc91f8c3c8017206477d836f281600dc02c81f30112002c5cd8c1d007618c40438ecd03c64a5c12d8bf880170dbc40c823b1df60e9c03a940b00b207cc07380d704a600dc3a5803b0c62021c0e68e871d9a00f420180011a82002a071c05903e604dc0448d510476039c071874b281600dc1b78efb10322e8459f8c49190a0e9c01d8631010e035c03a8e871d9a39b475d840302a63ca476840e38112354407192731909038e02c81f3026e35441e180e9167e31240648229100e18b4071836d08de308a071c0370fb62e82018c23b05a61c7409c803101fa038a03ac13f01fa306202ccd5101ce32240f9808901ce3204102813701ce0d7c9399675188a288c50f8b3b02d603241d08c33045220041dd877d033208f45ce836d183e05bc3978a1908de0c8c19286230c5231542b4825d0dfa01cc03a81910172062442f8151117e233409793e3188e197402c887e84bb20046ab87a6847b032413f8633010e00dc788420581ce502c01b8b9d188a00ec9f441cd8076073206bd40b1df60dbc09b823b01ce0b4c1dc871d0272035c11080fd2cfe593c6a581fd26ae491c1ed41f381ce2bac56f8d5103e6502ca998efb07420e9c5638aef15c200ec33e947912e225bc56e9195157107ce0448d5103e60db457492732bae59d457083a115de032433e880315ba2ae456d85690e5e242c55882bf132e04bc34c86a1266e2b5a0f9c0891aa208ec07380370ca207cc5818b1315a22c5478b867d22022db49fb41f381ce194401b8d51103e0dd45778cb5158e2b84515867d03e30d3c9fb80f9a3d23332044cd5101ce0d7c07c808901922b7c5758aef0c5a07cc570408981f202242cf8d5101ce0d7c0b580c9246230e46248c452b8e323c5c7836d1822563c2d0408981f20324102835f047a571c4a488c3011218b40f8408981f2039c0b5808906da307c8b5937327c502260738037196a022211ec23101ce0d7c046839f18a908161028d5101ce03e4402835f299625244c5823d26f201d404380e706be03246448ba10b9a1bf40dc423d9aa2039c07c8231030605bc0b880c91912308c63c9577238108166a880e701f220142cf823b06be508c1028c59067e01d478b80c101c23e0c59f41f3ab8e07c633e8c6681f354cc07c8efb0742502c6a880e7171e31246228b2d00761f7461c40f99df60e9ca99836f2816354407381f115de2ae456e93b90ac25cdc11680f883e308c40f995651292218c11e825d04c207c433a973684c32e847008c2284bb2ca47008b16847b2e347008c0e83e72cec6198c892e6e158407c93b882d7039cb49863f25ea1e3c4c2416788ce3b3a074c0e70c7e1e3c41e96e881c7207c939823b06da01cc15c82fb22de597206ed1e50ce23dd2063c7f5295e2212050c7f70de21212038d6db1fe900c611e81211b8d00be39088671fd1008685a808d00423b6c0039447216a40840108edb000e443c0188f6d271a3f5422f91150cca059c8898071005e1af436b826b223901c6073825d23b100c60108edb0062447c0918071004251ec76d407180423b6c070802f0dae1fea018d10f00423b6c233926d223500be97e84988043031c0178031223a01d400381f3004200140b54021800e01d4018911d018e0084ad2910f223e117488a80712226183cb4d82b50c9901c681080c7221e008488f85ef00ea0a6c21188df021a0282010c031223a1b5c010805780ae5a4c3879276804300c488e86d7005e0b6c063910f00ea03740108423056a444c308912300e2587c367827681bb448401780c7221e408403a829b0656223447283e52142137c88c8fc71a7a446a063c03100024472050c02f0062447422e8467222a446c0598a2513ca5a747e38dfd29224482017c031223a038c36b90211eda01d4778829b01ba427c01789f92c02000488785ef11be54a40639112805f3db406e909f014201d414d90b5204200bc018911d0c1e1844398906f2d5e098206ec031223a038c36b807501d20374b0f40e981c60b6438440e380624474000911f271a42d488790210bd23db4018911d00ea0a5c089920905de237c88a80212226132c3b340c78c1e443c7b68fd508be038c88a40318c3e01d415e8cdf171e008613880c7004209cc7b68edb223a10948899509222a0f54051827b2242177c074911f23ae213c3ed8ef120423f1c2688a490062053442340e984f6447489085df018e3b6c21291132a1244541398f6d005e119407490b484f7031c01082731eda3b6c88e84252226542488a8b212236118c0df42718002031e76d8007221e108c21382712226447436a80c720f109ce76d800704e6443c213827102d64472139c00723ed0086003802123ee3db2010cedb005e04348108001223a109433b9113111a542442491150672447c667909f2042001c8dc80111db6000488e84250cee444c4429509274a475488a81c1131a4b440104271800e108c21391132a0a4472137c00504cf) (q (ReplayFast.packedGroup 6 0xb8c022801100e2337c1419345122e27ec09f806d0ca101c60248057013201340ab807115a63512038c157009a026403889cd00ae0114024802d002a466c2e88f91039a465c44291db032a537c1c286ef06620ccc648847308f203243a781d51bd243720cac071008a01347c881952d920d5a0cac045013201c4026919b0336055e0388099008a01347f98011002a012402680450132015c03881571a8a04fc498415785c61fb43f9876b1d022a046a2893105e60c040d740718092015c1718045009a00440388917003252b2038c04900ae0b8c04c8045009a00440718651171e206403840e384ce0062038d199182a28243078ff080af0134022819500e2038c36b89f90e72055c02b941a82af01c402680450132065436b81e1182a17c446d8283176e187c5da81572aa62c620abc6750d9225e44a692ef0abe30e2038c195008a0ad430885f10202569400b805700e201140808195056a448c02b86110be256940248011104a50b416f815704fa52d413b4157808a17c408095a50cf6518ca16927700ae0264026804900221cf4a0d81cf284a3c5c1fd848f29fe085c0ef945108e63be40ab8c87058e0ddc2a587e712e5073e02285f10202569415a9123285a015c0088276832b013402280991fe606520e6d00f1d0e109c80a4195808a337c15e8b8e8313288427541518cd619bc7104109809a026427540dd81ba22c2080c00505790316a6f85cf20ad0266062809906da0b4c08094fb018a0124026810108720f041e1807901320b4c00a80130926140c0849383069a06541124101818a02641b7836d008a0134024802d002a004c35e815105d20b8c7b783a702f20d1436a810113460f6c17581cd0a2e4e040c441cd874e05e434383c1103a0d3c17f87fd11b2065692885370a5e0c5a0c4cb8f2a8e523a0bcc81d0dba5554b304151818a02641b68045009a012436b808d0da254f4074c7db2311031604c818906ae4f6402680450032054472580c502f20e9c0744179802205e477c85c908390626062809903124b440db87d72aad062602281511c9603140bcc045009a0c720a8c0c50132011402680490022076c10a8151027e1944137801882a31fdc3f687f3141e0d6c7a681ae81c717c483c40c58132011415a82bd018a08dc30880052c3e04fcb38867a818b011415e8099056a09940248013018a05cc1ed40c580920b8c02282bd056a184404c8645018a19ac77940c5808a026402482b504ca231a04cc0c525fa031404c8045009a004440f92732bae47b41d3809d01c601e46a686d3029209f4b2281b281c70314aeb809d009a01241718d4b0ae221140ba40c5813205e406296ab0312005c73e86bd008a0ae412c80e3009a012401680130c12207495c80311ade1a2ca69809d091e05442d0804d008a3e420a8c08d17d20ae4263861b036e34cc2408fd909724a2c12182b904fe1c3479f84c705d6551a062c049009a05e40718151013a13448af80450132062415c8439074e0ed415f807904b20b4c13f814b039a2984062815f07ca06544c741cd9506291c63a80c9229629ca062d04f1d2e41440628f428313038c04c800505a60abc5c3817902e601340718099000a01e402488c682f3038c1b9809882b3082474c40e38092011404c82bd01c60ad430894cd02f2004413e82e305920afc002815904b205aa0bcc0491edd05ae0e3802081c7011404c82bd000a004415a861104fa012407182e318fa125c0bc81c081c7026402282bd00220ad4308827d008a0af43228017059a46f415a96dd0c2220640714099808a0124008809902d6062417482e3074e0afcb3892fd2aa626020c4c0110132013402281890363066c01041898e12580c9f982d9042e43ec00c830529f50266026818900f21b5c026818900f20dd43a592b9013a0234345881d0d7a35bc024802d002e004c00880692db209d427b92490bfe026469987a303ee3cfa0c4c04905d21f541ba809d007606241e183a707420b8c169835f008a013400b80130022052c0d88f9101b64e943b487fd0dba2b9c278838b092643dc08241b19746298c5d38b19159605bc087418980920ba41d382e3002606241c596611c420dd20c4c01113f60124026801320c605d20b5c8b71c950566026804902a30564aa9413f9032226c3ac89ad0712409204cc7390c76026209cc09d046a324a088d1b3007a469a07dc0fb1caa0064308800501ce23ec036827881f703ec36b822281f7030407d86d705d103ee75e82d912b60232074d27300e61262071c7fd25123fc43b640d784fe0e3a044c67d1fcd01d6002849e80e7002c93540598fda3e82018c81d000a39f4b6786dc801702240189273188600c48ec80c104760f2c3f49273032e002c02c80e3100607cc09b80891aa205ac0648b3918a6260c114867d022230c43eb8bf90d425a1460e836d01f600dc5cd8589062237b2018c00b00b2038c0f98089078603a406b803100e619f4629407381c60e9c04481f300b2002c1e180e901ae00c461881371672032431688031aa20d7c07e89831e9100c6064862d078635440738031006e0dd4039867d03624fdc515834f01f101ce04681cf172100c606483c3074e0e84401813704760db40188075027e01cc33e8c1302722cba039c80306be03f4039413f981e2cac09cc22908dd01ce13f80e70efa) (ReplayFast.packedGroup 6 0x3a8c5d041f797c227844bf4157801e00dc40a8f670dba2c9ca0381570d4e02742b2858d1cf507061da8693255a18e20d3d2b9173901c639b86fa80b31fac3f887f70e8e07040d3402d800a0dd4016927300b100b600283750dae05ccb5482e124e60d2c016806305aa1b6c36a90d30721016636b82e9000a018c073881d07960be410a821711f646749a285bd1ade56741708059083a01c48ff41f380de2e52031c6db0dae018c03486af005a001417482e125f20afc16482f92d66588c0f9837513020d3c3fe9279163a001401b89831d5507ce36b82e92d52039c070935880c700b43578069103a5ba2016c48f076e1a4c17480e72d52039401682070eee4d6417092ad02e6203c35e80630bb617cc2e189e70e92529426882eb257a48dc44488ad1712023418c82972691018e0b980632c461e1c9c194a483ab039c00f875f224d058e2688163168503ce0ea80f283e30b7478b41eba62a0d420f1d37f279902fe7bf8b7f017d078693983a7047e47b4aca81e1281200dc08694350d4e00ec0f58ae5045e078a0f5c1f907c602143188ec100023b320f1cb331856078c63841e1ab2a49cc1d391ed03c22b945998c2b18e208a406e80cb021a50d20f0d1ed0e42565497e835f24e60e8440f91ed0192093c33e851d0e5203e40f041e78456078e06580dc83c3574412741df83260edc2a18d4b174215745cd419383be064c5cd41df8abe2c5a08cc27f0231076e78d82a505323a72070c0e1257207acb4c41d5a82600820e7c6930ea9073601987148083010410741c58b82175a0d7c5c9048506b60d690028337039c51341958be61ee20c4c2870701057e167841682b70714921415784962b9a0a0cc7d043e4e0a09fca4901962ad2096c067114a2e3a086c81f01b7002c97940398002005e0468017288e17ec8a44017802e023401c91d3057a337c5e44039811a0af466f8038817f130c2004017800202343b785fb288e46e4008908f10321dc406d80212d9a2a2c498400d8002003400b80bf210e1dba05fc00d002e17e48dc91f7262a002c1b99087027e352a00bc5f9001a46e400883ef00024c5400b960d057202340518487098a055a051c0a30572124ca1694c918fa2432051c0e72baa0d4200bc00d00024c540468c3924e62a2c16c878b25a244c2006d3150bf247dc8dc801101464ec400687eb0fda1edc36c94c9276612641fd812d0839003605185f923ee000498a808d002e09fc006810d199e168a006c08d09321afc34996cf0e9600341b88ff6802f028c59085f9237200441f983ef23ee000405f86bf0282005cb67403985422b3200bd315000202340ab80010bf247dc1f783f32372004405193b1017e12640068b210282278437e80170cea54242a780db060e07f43ba8a65178a2f2c01c823307fe15849228b2e817f123c07380ff017e1c5c65580db23c502fe073808d139243a2051c0a3093217e48fb93152269028e0009315011a055c2fc9315000247dc1f991b90026005c05f950901ce023405181b7029206fc76440a38db21b4c2478473011a104c7ad8fbb21b21f6c80890ed0146506444291db229a110c84b865504220b5205fc6d90da617e48dc80170022123c1f991f700024c540468c7d2706199c0ad9509036e40bc30d928b1aba1efc7cf82d907221bd40f38243017d056e0468157951630e20a0c08d076e1f0c473403994ca2f145e58039178608cc3bd83fe827f39940df89a480070664001410988f20fd206ec67d07bd01c616b92c680d7048ca3d405785d64d12026c14112a10126760815f1d0d011602b804900d60ba4171810901320134009807102e6011413f80dc808b015c024806b05d20264026813f008a51fc0c4413f821201c40b98057009201ac17482e30132013400980dd8ca20f041ed86af0d0e03742754045821201c40b98057009201ac04c8045009a004c00882af027e30547e9848107060f6a09fc4d1013201348924071813201340228071013a134409f40dd81ba2882038c0490faa01ae02b804d00f24ae402b80710212013403c8e9b02ae0264022804900261b5c7f9806b090e3c9c81c9019219a4d6c81984bc80d73fcc2c6806a82af0264022804d09a21b5c09fcff30fb64492084c07100ae01340848be100f10426038804d0092005c1718109059a04fc40c91dc827f0424034805700220dcc1b782d313f64e0c249410980ae042402482e3002605441ed4109827e042402482e3057e015c1748099008a01340088ff3074e0dbc1b982d304ea07f45dd413f80921f52084c04905c60044009804d008a026402b8071027e0b34406801723ba055c458810900ad055e0098a050402388209fc2e9075e20341718837071659840a881b31fe634e2038c05701320134024807105d241fc0c4407180ae01c43b2804d0092004c03c8d6f1d36003409f907f0ff213dca6783b1013904fe0228099009a1d947f9874b0092004c09f87e71a663c9cb688653090e056c5a8413f8eca3cea038c057009a01c403c8e9b2d9501c602b8099009a01241748f730311015e02280710092015c1718013027e19acb6e83da827f011403882bd056a184402b8049002600440ab827d07b604fc0b94157a5fa012402b82e9074e59c4aa9804500e20af415a825905c60afc00b8265059a05ac93388190c8a3662038c04900ae)))) (q (q (ReplayFast.packedGroup 6 0x274572805b17290176001923b1f81016e01d8081087500d60cc83bb06ce0204400822b0e5a05c497b88fd125e302405c885f0c66189431586ff01d603bc466812f081a197462340318006008200ac131189900463f984832a0e39d2001c003257200d2001c0110006011401a80e72be635bc1f9868b0d26007c00a80050cea0dcc40e8eff013a383c1dc8d2102ba04f424786ad0062016c046805d00fa028403c903b1f2254f46998105083a06dca32842d05aa17fc2ef8eb51d3e3d4408989b91e0102860018045002200d40738015013a057409e8373091e1ab400f80311ade453a03ec03501ce007c00a8373091e1ab40188d6f074e0eac8a7405d806a016c04680150022039c001809d09a201147078eff2be635bc1f9814b0d2609fc53b8c4916a201741d383ab03ea0f940ac405d965a310ca1e880880b7005401a800500220dcc247800301ce3bfc1b68d6f07e63fcc02d92e72705016e02d83c1042e00d4073801f002a0dcc008848f0d5a00c40028003008a057409e8e0f1dfe35bc34984c7192e42ec0af943c80b7005401a800500220dcc24780e700063bfc1b680451ade0fcc6e384811f224b9c0a440118006011401a80e7090e024c11f810a800700541b9801506da016c01a86d30db2000c34586931ade039c00f80152d9e0044939823f1a960e9c2b8805d02924c5475985010f663baa02ec571231a21f40d9405b806a1b4c36c868b0d2635bc073801f002a001433a80ab00d20174b67922b0146024c9b8807d0142016c9c18ddb262a3c1c2cd8e6312fe096428f85a11d3e269465281131515028e073801f2b6a09949df405d806a1b4c36c80e7003e0054002869d12fe028c055922b04d247ac0e481470442017455b40a3806a1b4c36c8011014659d40e440a386da0052008c0350db21b4c00a807d262a3c1c0a480110366028603e8ddb006a1b4c00a931502921b6434996cf0006039c00f8005014213fc7a5897f0c36260c82a40a180fa376c01a86d31e0e005498a814904b2004c006848f0db21a4c3458d6f01ce007c00286750b125a7458280791cca42cc3c881b704da168465280c9264a032c74f407d806a123c36c86930da65b3c00184d10d1635bc073801f002a001433a8f7d0a0a14044bf85892d722c743fe9649095638ec050821705520b641d382dd147e44fc64583a9207e36dc4158ee280f321b42c4405b84d24e0a001c00300b600d434996d10da61b64427868b1ade039c00f8015000a26bc7a5897f00f201bc2c585270b3612ac5a18eb31f2101e60fc90391fd1016e01a86d30d16005400281e8800700d4369868b002a00140f480350d265b4400a80e706be0db45728003090e163405f8fe322f650d4ac59039010605bc06493cd18d9000e00a8ae506da00d4073848f26e249cc5fa83a7077e30f453e80ed01922ccc60b80031855015602a8188806b002c24c83f924e6005403c931500020d0403c9315002a000415c91b900220b6424983b518fa532481480a2802b00d400a960d039d005601a8015102e1d2c005807d1ade2db403c81ed09a2461466680f907e646e43ae866323261cec08880111cc658746a584931cca4e0c1ec809b194a0804096805b1e15005600a807d00f22c446a58034802b00540f6c07d0ea907967cc829f1f7d005601a881f00fa002c00f8d6f16da01e407c8f07276649dca64867b09261fc48258011002a398c242821d1b52133c0a8c651013632d40968f0b00b6398203ec03500fa352a074ce430d4e3fa203ec6d30d263a0c01a823f05520e9c345807d06ea2f840f485710c2901f601a8487001608fc154881b0da61a4c74183b3074e0b7404d80930d7a0dbcb0796cf072601f40748fd7151640e42b8918d164503a604d8093011a3ffc0748ca480fb0b7404d81fd172258cc7ff9189194900d601a800b093100d60058035001a376c04d82030fb6026c09691891cb900d60058203006a026c3ed404993e637b201ac6930cea4ae40a88049193a00d2024c00b0d2601240f2809b04060d7c5c780c900fa2e6a0a8c00b0d2601240f2809b04060d7c1d08b9b006a03245c7807d97ae02348c48a12806b4ae4005801f006a054416f4049813601f40ef84d1011a06fc02441e58db2002c35f868b0d2635bc00f820503ca08242c48583075a07b47be87928413002c00f8d6f0d7e1a2c36c81e50fe20e84349867512be4ae467a42058db2389400586d90d7e1a4c6b786750b120aa4109904112be1d1414442038dae000403c42018eae3464b4585ba83ef0864495402f8f2a00ba043ca9303ee021c0428a4e83ef299c0418ace816b02d405e848483cb59244dd87fc839708749ce41c1a5a246940db86f9242106bead282bc82fb468410141798b4a41c40e541298252069c3534129834e055c2b2812882af2e744f481a702ae039c04d8b8f02fa05e45c8417d801e121ca9e8ca5210e396a0bcd1891739055e0a886d7001e0b8a0a8c36f102a055c049823f02f21d7c0a8848708e21b547a581d502fa35aa0bcc15701ce026c11f82bf06de20549398487076a0e9c16c81791ece006c829841b03ca3e445dd4157838201a40ab86d702a211c432087650ebe205400786d50002075434e8b91293a06bc05741578382039c4ec881502ae19d4348866717c246f437e81f70d561ff43ba8b9b1722) (q (ReplayFast.packedGroup 6 0x337c565404581da03bc60140298006075a006c0032ce61b5c014800d000606dc15b4029801a1b5c014805924220112014c0030051003601b80030d221a2c0e0801923ae003202cc61b098a1ab4073801f0db2454a022c003056e0b6448a400d808a000c6ed86d7262a337c0068101158e46247c0404d80064bf2022c003009a4c542fc91b91cca001c6ed804500021dbc15e8150809b001cb4c4045809a01143e180e7003e000c3458f8703f61b4cb67404d808a000cb394045800e421c24c4023800e008c7ff804d0046026c95c801f0fae024c03080032aaa018c1da83c1171e0c84034806306ea0b5c02282ff183501163578069245647ac46c8045257e01641a78433009e06ac93c4061809a008c04d92b92ce63ea410b92e905ae0b64aaa8001171e00ec5698a7701f6044c0e9404d804607745c74023804601341b9800503a10136011881d000a007cb55860900063ea410a804d00061a2c34883550ab236c2026c023000a182400192fd266a1682011c023009a0224066806080470134897836d25fa008a044d6750fae008a030c04d18862b7c0268061187629dc6228c25019202d460880ef23da08bc34f8807165a31240cc877d02690136026806110ca2b7c3eb823101120ef40b78c3b14ee311461280c901de537434f880b0e5e25244a288c30206041c1be9444811344bc608404d95be0dcc3849409044e4a6c03088650e460e9c61d8a77184a2cb48978c4901de0664608804d277101860448061019b576c62140618112219463e82bf27060964641908d016a310c6088adf184a032459691ed27c6312403088c0816b575c621408990ca31f415f938304b2320c846859f0b4254cc39189fc80c3233c623402399a62a541898c0680173b2c0b38ec0800f002c93592f30fd6033c030800704760334044802301ce036c08f814501be036412a82bd206a2e7456389c50362406caf789d125a2050c7c880b481b708ec08680231e2d033e003800b1381001e00380618016580a003c0e70ca2008c06d80cf0be603ac003810d087a49ac11d808900463c5c0a280f900c201ba07cc43d019a008c0738ae5247a3f9a075c02301b6033c2f992f30fda1fa421e926b0476022408680eb1e2e051428281450046036c044810d03de5aec64d817d033503ae01180db019e17cc935823b0112043478b81450a01036e05181b8819f008c073800b035d0336001810d004608ec0f8926a8173584457040b5804641ec798408980160222057c1a9017d02ae0ed93f6811300e40118001057a039c66f8b9d0042043424780ff026e354442c823b158e01146ed8089174102469af88f101ed023e1cd81652a6901ce0b2917c80b317d4308820c804702ac091802300060b8a011c02300e6067c3b740239aa2008c0758e1900e6067c01b812301560b8c0f58059024e0484048808f01ce49dc13f81ad019e2354892405980e600dc048812109a204e46a04023815e008c001819f1a3d008e01b8123015e189c054808f01ce4764218812323b200dc057819f0c4e02a400181bb00461a5434695b50f69008e01187eb01b5008e01b808f0246049c0488121015e039c93b81ad23b201640558073033e07ac00189d106b2008c0108163021a123c22587ef099e272c0aa4059806e048c04880af033e189c0548003011e048409380e701d6476402c87b5299249dc13e81ad23f502be055812305c502ae01b940b1aa2333c03980370122048c0908127033e002c97e83c501b6554c1d387eb0fda371c8a4808d015617f44c796b92c5a02e2055c19f006e0adc12c8121024e024424791b9118a16f42e080ab066e47ec4e8946f016902ae15f843d078a0e9c0e3407381d6386412480731aa20f7439084d1019a302c01b808f012209fc09192fd25e61fa4aa980ab062e02bcad4854b094502ae090812701d638646a88c0b019a01cc124955326da0f7439092fd015501ce0398d5107ba1c8427480cd006e023c04881232c960b8c15f80eb04b2386407c9553074e4bcc2c487e903561504b9e80bd02ee05aa07cc0eb1c324bf2075c19f0016347a066c0372816039c6a895d48173163466140ab891e00dc04780910156112c9e0802a8157048c043c84505c50056005853506de0dcc00180cd015602e407588e90f9626bc2808087002a1af407c812881d720648d19273001614d41b7837306be0334055874b025a03ac268810500762e6c5c58ac7162e05bc73c87831ed6003c5ce41059cda3b4475d8f291d0d03ae1b9800b025a20648d180eb01f300ec76440eb8d4e39e2074c041246d038e00182e8819b1c2477d80031032468caf982e881731c24001881924de54cc10382e88163027407440ab8e12028e3b285f3041a182c0b980a3032e06940ca8d4b01461d9401685f3041a2ecc0d240a38eca17cc1da81a5041901160228dc68143395c046407d81ce23ec071407980f201f414592f9076e039c00280a111720062050c28b00da0edc00280e723bd01f61da802c80f31b5c36a80e7003e203c00280b100d25cd401b805da52e016e0008018802b017463695331666005453e9533013a2b945798b95006e31bc01d808100b63afc0de80cc802b29f4a9983a7166630ac637880b0742066400a405daa6601740f08c4c80bb4bf41b9809d23da31bc03c8aa514ce00ec02e407986e6) (ReplayFast.packedGroup 6 0xf40639202807f0b5c85b803700521e2c968803f006739e47d18faf1f5a3f9401982ed00a900fe02982d70f164b440018029011a29340058037023e00fc093804b10ae4dd423a84e700e6015c12690a720a24224a17916680af48443618b9d001e0dd201fc78b25a2023481a803f2aba3ad48cb8109110a46bc9a48073084e378483a4053804600a2024cc7d01cd00a601b8029009258cc0149011009242dc029803705ae022c02b8070811700dc7f9407180061ccc1c790c50dfa01c47368fab01163efa038c3e509a2467c7648cf120c9014e001901100921ccc014800b216e0b5c025885700a6015c9ba84e71f76480c44290ed20ca43ac84b90e90b2e438a02bc78b25a1014e0248037005258ca024c001006e012460a8029216e014a024d011216e0124005405381460e3a024cfbb014643b400190c52a4604241474029a022002c01b90b705ae045c08f804900a6059c03880571cda056c01481e480e3030c7538029805201c202bc0ad1dae221445a80570052306c038c5f500964d1412f89fb1c3a0b4447f87f300e238a202bc1fd02320cec1a381f680a742dc01b800b0092000c98e89a1051e042460a404981461f6a005c037216e0b5c08f80530126002c0938167015a404402480a303fa04641a683c102a10126001804900ae0a7c142809701563f0204bc00102c9015eab78ece8093000c8868b2f00923b2c7678e6d007a025a024c003221a00cc14280491f82025c7de4049a21a02ac04b90990092419c86d805721e502ae87c909b0156437c835805780ae03d204bd237110a476c04b879b0aaa4274a3690e0812f48dc444925f23ce1a1484a400ba022025c00180b9072a3a3c051825f0a0a002c62640b9a1ce025c0018b6b21d5024e02990e703262e42029c037216e0b5c001808d00a6024c05c812702ce02b40b5800104a25a0c5ce92e922c6428c7878fe3209a45eca178d31210a4b448ab416b8002012205cc09300a600dc85b8eab0a0a07ca049c053006e028ca188f0f22ee008c213914080a7352c1da898280170e840bc800b00a643e486590f11f82405c0c9949101561d9c49940539f86024c0298f991f7a2dac7da4093a19a119c87940538126431c8578053217e1d9c5eb40938326119c4d88395215627ec19d80b8800f001c0494167800e16c2096c0070259058e003904482bf001c91c415d800e081a033c00700cd056600381d881a7001c0b6401f803e034a0aac0070d7d054600388408297001c1234149800e12720a3c0072181051600393548287001c5f3413f800e29b209ec007037d04e600396be826f001ca7d4135803e4cc2099c01f2e0d04c600394348253007c9244127800e3a52091c01f11310486003896a823f001c47d411b800e487a08bc00729d1039600380e48227001c4db4111800e26ca086c00714e9042e0038a88820f001c5394105800e29fa080c0071495025600380948057007c01540ff800e297207dc00714dd03e60038a8481ef001c53c40ef800e2952075c0070925039e003849481bf0ae40d2890c803f001c00f40b98dc6227410c409b81723132049cb9d17222e8452e8b1703ce2e32048c00d0b95020600686b280ff001caed809a80ef033c62240618d7a01840d3809d02510186022800d1edd011603c8061008a16b4b3c4045876e00341da8eb901ce23ecb698077008a00341da87d10f9e039c00f85f3237e50c412b907880ef00341da87d11d72028cb694045801a0ed475c80052da5005e06f84871876037c97e835f0126001c0678023002e2b840df8a8f180208bc92d8851109a218c48792f726be55dc656401795be001c53b80df25fa0dbc1af8093090e033c011833b008a08bc04089df13ba03245c1809100ee01fc00b884d121e4d7c9cd843701d5005e06792b9002d03ae1df88a7124e03dc4788a1d1222501444a8107026620b2048c22f023621444268863114e243c97b8090810308bc06f84870126011497e836f06be033c003809b0046020408d8851109a218c45380eb03fa096426280f725ee38dc60240eb801a00040b98ecf1d8211ac22e8e5324663b1206fc0df06be3b7206fd2b901b60dbc0678023000e026c0968ebc81b7310c06780df169e001c52b823300460e1c06d8aba81bf2b7c06480d9045a033c0118007025a036ea6e894b10a6078a06cc00714ed005e0118007002e0e1c92d8b44802f008c08b8023002e2bdc0408bb0819f033493983a7019e03346a5854324e60e84002800d263e1ab4aaa80e7004629dc61c8b2d0196011475481991849033eaeb80cd81ce001440e800d092102fe006942a816b2054002800d01ce502411f84908113001c24c406397720d841b14061801a455202cc00d01ce026c00292fd1d6100c6356931e8053139ca304017819628a2006c6930db2000c01486ad001a005c2c08484802f1b64001866501ce007c7c380290d5a5b3c02c8017262a00c424386d7001a123490f8eb316b25ae463080bf1759016601480230cca000c073801f1f0e1b6436b86ad2d9e41ca00bc0030202039c04d8003002e199436b800d01ce007c7c38c64802f199401486d90dae1ab400680e7003e000c2fc8ddb1e0e005c66f801303be01647c38ca508ae03240109055091a2c84292969d027e2694b24808314bd0166011869100060fcc36b81010542))) (q (ReplayFast.packedGroup 6 0x497e808900a700c42474051811a027421d404d9e02566472e404982ca3e2c128846322d900e601c8018808f18b4403804712f62644b108828808f2154434844504164ef2019c047006500be268802e80231fb40084045801a1822018c00d0061010607090b6807f0034b50403d801a01d201dc00d263d00d600695668067012c7634029809a00340444025801a555200ac015004a000c014813724e6207485c4029826e009400a80130059009600a9673026d00560128b81006600a40128015076a2e82019c02507662c5a014c025074e2e3200ac377005208ac0128313173a004c06489d313ae2b1c7528b9b090e4bf400a8b9306be2e5c011812d245900a607f80258742004c1d983b5074e04dc06486bd00520c3c086810b01de04440898101100210d41148025140600540828023025a500a012c229100215841a18949128a4c1ca938c63119a009437f8701029a311c790872b06520b0445e4029802603241d383b507662c945f689ed01f62ffc56b803517ee00dc1d3960f06ea067414140258efa0efc466810305e2311a00ad0ef25f9004e0098137005200943eb8015076a00eca998013000d00a60128037007a00a41b791a52706004ca9980e7000600a48d2814f24e6418c0468033131d00f6012836f00761f5ca99803d004a000c020803f18fa1f4c15f81271ede2602020c0132a6600ec3eb91ed000d00fe00980e6807b004c8d2938301d500a67c88022804b554cb3887d700764bf44f192fd0092004e034800f001a0b8c01486d5004a0754710939500265274320800d001e46e40ba4025801e1b5401e807b102a28b4012403d801a3d9c0c34029902a003436e9407001a3d9c40a86dd0d5204a401d8061012100964d6805c803f0024170400b8d7a005c03b837480130ecc08b82d7216e002c00f806b0012059c97c91f7013e0ae42e0951325f20ae47dd827f00820092004c06b003e002c13f90b700060d7c01e803f008a00a437e82630012432c80b90f51d9e43541f281a30b6d0026005836d007a01ac005803f019e00a400482b9023e09f4b1885bd0b92186407886068053002c01f801f00510116005806b007a14a415c404186da245201fc01f007a01ac7f9403da16e007c035800b023e000c051803d182a09fc4d180d12022465c44688e51a821d9c862828f07d500f600f800b014600a685b80d6804b4044764803d215a0094868400985d60b5c63e801f2022030416b90b7001609fc00f803f023e12f41f2845d08ce13440738d410916002484c90952ba602cca1c40098dfa27340689197110a47541f284d1097a119c001835f0cb60b141618009013e029c05283bb00523ef413180b7279e107cae940299d9200a4417403f939a03446e1900f21263b047da90c9232e196c44291d5058a002405380a518be00a67868185030604aa00fc3b5003e002c16b802900860db401f82b923c2008a01fc3a700160db40018373007e0f0c01480430026007c04690b705ae0304051804100a2008c0b9969307c603240228023007e023404480eb2a1a31f42808bf30f2602a43fe86f12692552c0ff4051855e028c1b6800306e600fc064808d0182008c0b980eb18fa050c0448053243205ec0a2804517d657c459d404186be0db41b98003007e187c020805080a740c46db8fcc808b01140a240418146000c1b9803f022e047c01194512d262d0c020405181ce31f40af80c913062ff40a3404595ca31bc6158c71166608bc06e404183fe49a491e4029874e0394005802907820db40c0901c8053002c1b980e5015a0b5c08f802900d601040518721034a037c9748c7d01761fdc02a84e925e10106035801f216e01040058373015a023413f82d70742030400189a3232e222445683c106da407460c8169007e01140298c7d00a201566a580e680a701540ac805280ab03bc1898b2480a7014c08680dd0215014e1898bed01ba2ffa022c9a3008209fc060831f2a8e0efc0768b3b008a056402940458a860112029c125033230ca028c0bb00a21fdc3f986fb038a12e42c540518006053c7ec82af0bf90116282806f18dd00a60058373000600a401fc0050c1100a6001801f01ca02cc0058373216e047c1e0836d203a008c04a802901465572014c08d1f3a0b5c064802301d6523c63e850f02861404ac58131094e565200fc00b216e0b5c08f816700960f041e183b5074e0db41b9901d0302011430f80290152007c92082b8803f520413e81b30b7a007c93d40298c3e059c04f8127011a09fc175814f055a00fc0144045824e0234001800100e500fe001803f20a2178c901888523aa01144c69166808b000c853403f808a401c01f82c5201100fe361803e808b1b0c01e8f408053049c001805100521b0c7d7865b058a00fe44f88ab063100a673f8fa71fba3ec4a218676801700cc97c83b5001600cc0148037216e0b5c08b83c3074e0234001802303fe00fc328808901d600ec0ab8c7d0cfa04fa01fd5df291e000c05189a3001e1b541ba8d890676130403380e9181a3c52005c033216e002c01480a305ae047c97c8fd328a21e2c09b8045038500ce0018029011a014c526800b006e42dc16b811f007e3e4409381670096215c9ba91f7015a1d5c26884e70b7a176c0398d190482545c2dd86c307ae1b845ce800f25d2032413c86230066) (q (ReplayFast.packedGroup 6 0x21cc4318853022a0642000c0010016004c064800f000e30f40048ae50276129c5fa912f182d00260058013019200040038c3d0c5a003c0008c3d172a02140058013004a00ac0bf400780165434003808d0011001e00680030cfa002c8f6802900260324400800f24e64bf487595d707420e9c011800706da004411581e701960912008c00b002603240078b29094e2ae2006c00f062a002600591ed0052000c00980c9001e4bf4875835f0cfa005401640038016004c064800f23da006497e835f00062e8418a8c49008e2bba001c00b23da4bf400c80130192003c1b68aef1846129c6244001801647b4001800d0012004c2688721019202740088d4100023162004c00b2bae008400591ed0032004c433800309a21c84007927325fa00240138f628007002c6a59273002647b426887212bae51fc001400f8016004c00785431a96002a007c00b24e6032400e800f01fe18bc018800b23da042c01a835f074e043407b867d01fa2ac2007c031005e002c40f80c9003a47b40858803001e00cc083803701f624041af8101001a0e9c077810d0efa066406c862d2ab6062c0b082cb130d00de0648033020e1cbc007801d001647b408588030d4204041d3810d025e063406c4035a5fa002a019c00b06da4bf2018d613001500be00680ef04520402013c0cb002d0046017801109a202743a58026805f134404e8002804f00bc33e809a800747b400984d1000604c4017810a800747b4009802725fa49cc26883a7074203241af831501620db4001886715de2cfc61b8c2302de054c0874003a3da009c40383a106be13447f4800300621cbc3a88987131225bc01a8033049d00d656e8153165500ce3be812f0d821e92018d58b15b5000e00191ed08a6009e2688030802708fc40f83cd06e6009c0098001004e000c009927300124f12013c033047e04f401a9417004e48340a08b2f02422e4400b80f71826266c5f84035a62e026c0284033847e48a2018c031005e0062002c0051889001e002800680630014aca402d800a48c2015c0050271009e00280ea804b00143284021800a2cea00fc0051865007600280f8803700145754019800a322200bc00518a90006008801d002e006c000846521b243b42039509219e438c86886e1003e0064808401f800a101c7648033288e02242df85ad16ae38fc04a40198482180c2ee86771a6252ac4424001802e000400c8f5a803b2c8400b4019a8ce006200dc00121d1005e00080172862006200bc0171eb500668a48005009602241f891b9008200242df85c102ba15fca7c8bcf0472259c27f8149044a06843f68123082a072a00bc46d21cd00560238ae0802300a4875400fa4e6002a006d5d700170224002c011003e002c0078005001a1af417182e9057e008400b8bc11162023c00a8023029600fc16483b30106034a00bc021017e00ac40d80810d561aa401d8019000a0dd400b802100560204243881b004e009400c800506ea2a2c007800d000a4ea408e908300360074062402b8042014a013c025004200d405f800f001a0ba400f801906be002c0028069007e36841d9848f01b62a2c9c181b715ea01540578f84804b008401a80bf001e0034174801f0016001400a803f1b420ecc24787d3270606dc57a805500b9008600080190146003400782e3057e0ba400f800b000a1af45e088b1031e268c00a80230142073417582c9076601e444480d3115a020c18d401f800a023409e8ec88033002c008801f00724bf424780050032228a00fc0210016007c007800d131d007e00f800b00020094153800503be003c00680271642015a013c00f001a009c06a40258002002c006804902ca03ca00fc00b0022003c006804c8017007c0058011000a01b400a8025252e4b440008c15002d009600f800b0022016a00fc031003d002e00f8031004a000400f8479002200ac007804f01323054005402b801e0034043802d001e038c002801f004a59ec0b9800108fa028c2258133006e0f041128533005500de1e08f74805b003c00086db003e028c356800d0ffa0b8c05e88452d3a14c4015c00f001a13ec30e8f04804b007c356800f001a0754034949d05c5007e8f2800f001a0b8a007c00f0023001401b400f8022002400f800f005a004200fc03100220024939848e8023003c0028011003e0084246807c803f0044002801f1fe6005c0318020803f00140128014802300140258011002a1abc70e806a80234be402580c92e0611da002c01100820044022803d00c2046c021802b00ca4a64008926d00be016408d80cf0086001400688d5237250c40b38009003e176c2df8fbb0f3e06d485d94a506ee0e948084061808a019c030406bade20392033c01d02c5018601e8045000a033c46a805f0021011600880451dbe0114008800905f20044004815c808b001401e804480bb02bc02bcf891f9e45e202ac589058e086c29f40118022001401240458d7a3fcc03b403d816a00140224011819a001405f800d0102206c24386ab0d52033c008803b007a015408d83da80ab0ae42628a8a807704d43b44011800a033c04086a9001a00ec046803d00fe3e44008898e8077001406780810d56121c01d4049964250c4024403b91aa4acc7f94019a5fa0154044801700b2006401d801525a2305201dd2fd01120554036803a80ab) (ReplayFast.packedGroup 1 0x400d800f0002002c11780050106005c001927325fa575c1d3835f0042007c06589b510e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40617 : (runProg 6 (evenMask 217) (s40617,get4 s40617 0) p40617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s40617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3265 63),(R Z7185 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1774,(R (R Z5464 u100 100) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z158,Z3465,Z7376,Z158⟩,⟨Z971,(R (R Z4821 u26 26) u90 90),Z971,Z971⟩,⟨(R u104 Z2010 104),(R (R Z5581 u26 26) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2776 u22 22),Z6747,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3661,(R (R Z7600 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1168,(R (R Z5024 u76 76) u102 102),Z1168,Z1168⟩,⟨(R Z2186 u108 108),Z5819,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2976,(R (R Z6858 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R Z562 u76 76),Z3848,(R (R Z7848 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1471,(R (R Z5208 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2390,(R (R Z6152 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z7012,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R (R Z4410 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R (R Z5519 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2653,(R (R Z6612 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R (R Z7448 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z987,Z4877,Z987,Z987⟩,⟨Z2089,(R Z5679 u102 102),Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R Z6765 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3703,(R (R Z7681 u44 44) u108 108),(R u104 Z386 104)⟩,⟨Z1235,Z5071,Z1235,Z1235⟩,⟨Z2318,Z5852,Z2318,Z2318⟩,⟨(R Z3014 u90 90),(R Z6884 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z3878,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5234 u26 26) u90 90),Z1500,Z1500⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6220 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3197,(R Z7045 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7268 u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4678,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1893,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1893,Z1893⟩,⟨Z2684,(R (R Z6683 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨Z247,Z3574,(R Z7521 u88 88),Z247⟩,⟨Z1038,(R Z4916 u76 76),Z1038,Z1038⟩,⟨Z2119,(R Z5770 u100 100),Z2119,Z2119⟩,⟨Z2863,(R Z6796 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z447 65),Z3749,(R (R Z7759 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1363,Z5123,Z1363,Z1363⟩,⟨Z2347,(R Z5976 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3057 127),(R Z6909 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,(R (R (R Z4068 u26 26) u76 76) u90 90),Z690,Z690⟩,⟨(R u96 Z1644 96),(R Z5279 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2527 113),(R Z6360 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z7093 u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z7310 u88 88),(R u65 Z115 65)⟩,⟨Z940,Z4772,Z940,Z940⟩,⟨Z1932,(R (R Z5562 u26 26) u90 90),Z1932,Z1932⟩,⟨(R u113 Z2727 113),Z6728,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3635,(R Z7545 u88 88),(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2154,(R Z5798 u102 102),Z2154,Z2154⟩,⟨(R u49 Z2920 49),Z6828,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3799,(R (R Z7803 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1402,(R Z5164 u102 102),Z1402,Z1402⟩,⟨Z2364,Z6043,Z2364,Z2364⟩,⟨Z3108,(R Z6957 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z710,(R Z4220 u102 102),Z710,Z710⟩,⟨Z1712,Z5307,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6428,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3270 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4386 u26 26) u90 90) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,Z5484,Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z162,Z3491,(R (R Z7390 u44 44) u108 108),Z162⟩,⟨Z975,(R (R Z4825 u26 26) u90 90),Z975,Z975⟩,⟨(R u104 Z2065 104),(R (R Z5585 u26 26) u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2781,(R Z6751 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),Z3670,Z7630,(R u79 Z346 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5032 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2212 u44 44),Z5824,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2989 u26 26),(R (R Z6869 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z586,Z3859,Z586,Z586⟩,⟨Z1480,Z5221,Z1480,Z1480⟩,⟨(R Z2398 u102 102),(R Z6184 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3162 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R Z7245 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R (R Z4415 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5524 u26 26) u90 90),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2661,Z6624,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z212 1),Z3545,Z7488,(R u1 Z212 1)⟩,⟨Z991,Z4890,Z991,Z991⟩,⟨Z2096,(R (R Z5753 u100 100) u102 102),Z2096,Z2096⟩,⟨(R u127 Z2834 127),(R (R Z6774 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3719,(R (R Z7707 u44 44) u108 108),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R (R Z5102 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z5857,Z2328,Z2328⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z3882,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1529 96),(R Z5249 u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6264,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3201,(R Z7052 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨(R Z2694 u100 100),Z6695,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z260,Z3585,(R Z7528 u88 88),Z260⟩,⟨(R u86 Z1051 86),(R Z4925 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,(R Z5774 u100 100),Z2131,Z2131⟩,⟨(R Z2882 u40 40),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z455,Z3760,Z7763,Z455⟩,⟨Z1370,(R Z5151 u100 100),Z1370,Z1370⟩,⟨Z2351,Z6007,Z2351,Z2351⟩,⟨Z3068,(R Z6915 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z694,(R (R Z4135 u26 26) u90 90),Z694,Z694⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5283 u102 102),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2531 113),(R Z6367 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R (R Z7123 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R Z7317 u88 88),(R u65 Z126 65)⟩,⟨Z950,Z4780,Z950,Z950⟩,⟨Z1942,(R (R Z5566 u26 26) u90 90),Z1942,Z1942⟩,⟨(R u113 Z2738 113),Z6732,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3642,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R (R Z4975 u26 26) u76 76) u90 90),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2168,(R Z5803 u102 102),Z2168,Z2168⟩,⟨(R u113 Z2940 113),Z6836,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z3814,(R (R Z7811 u44 44) u108 108),Z512⟩,⟨(R (R Z1416 u26 26) u32 32),Z5174,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2368,(R (R Z6083 u44 44) u108 108),Z2368,Z2368⟩,⟨(R Z3118 u108 108),Z6972,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z714,Z4242,Z714,Z714⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨(R u49 Z2548 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3248 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R (R Z4391 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z179,Z3498,Z7397,Z179⟩,⟨Z979,(R Z4860 u100 100),Z979,Z979⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5615 u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u86 Z2792 86),(R Z6755 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z359,Z3682,Z7650,Z359⟩,⟨Z1189,(R Z5050 u76 76),Z1189,Z1189⟩,⟨(R Z2236 u108 108),Z5838,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2994,(R (R Z6875 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z590 u44 44),Z3864,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),Z7032,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z4574 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5528 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2666,Z6660,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3550,(R Z7498 u88 88),(R u65 Z226 65)⟩,⟨Z1006,Z4898,Z1006,Z1006⟩,⟨Z2107,(R (R Z5757 u100 100) u102 102),Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R Z6779 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3733,Z7727,(R u1 Z423 1)⟩,⟨(R Z1282 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,Z5868,Z2338,Z2338⟩,⟨(R u63 Z3035 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3886,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5269 u100 100),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6280,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3210,Z7080,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z88,Z3394,(R (R (R Z7285 u44 44) u82 82) u108 108),Z88⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4746 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1918 u102 102),(R (R (R Z5554 u26 26) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2698 u100 100),Z6715,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z271 u22 22),Z3593,(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z271 u22 22)⟩,⟨(R u86 Z1058 86),(R Z4933 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,(R Z5779 u100 100),Z2136,Z2136⟩,⟨Z2886,(R Z6805 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z470,Z3764,Z7768,Z470⟩,⟨Z1381,(R Z5156 u100 100),Z1381,Z1381⟩,⟨Z2356,(R (R Z6012 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3093,(R (R Z6941 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z702,Z4176,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5293,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6380 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3228,Z7134,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,Z7340,(R u65 Z130 65)⟩,⟨Z961,Z4812,Z961,Z961⟩,⟨(R Z1950 u40 40),(R (R Z5571 u26 26) u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2745 113),Z6737,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3649,(R Z7562 u88 88),(R u15 Z315 15)⟩,⟨Z1133,(R (R Z4981 u76 76) u100 100),Z1133,Z1133⟩,⟨Z2172,(R Z5809 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2952 113),Z6844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3827,(R (R Z7834 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1429,Z5179,Z1429,Z1429⟩,⟨Z2375,(R Z6103 u82 82),Z2375,Z2375⟩,⟨(R Z3122 u108 108),(R (R Z6987 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z718,(R (R Z4315 u26 26) u90 90),Z718,Z718⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5422 u26 26) u90 90) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2568 113),Z6503,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),Z7172,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3297 96) 127),(R (R Z7214 u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R (R Z4404 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R (R Z5515 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3510,(R Z7407 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z983,(R Z4871 u102 102),Z983,Z983⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5643,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2806,(R Z6760 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z377 u40 40),Z3688,(R (R Z7673 u44 44) u108 108),(R Z377 u40 40)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5063 u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨Z3005,Z6880,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z621 15),Z3874,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u95 95),(R (R Z5230 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,(R (R Z7039 u82 82) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3342,(R Z7256 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4610 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1879,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z1879,Z1879⟩,⟨Z2671,(R (R Z6675 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3559,(R Z7510 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2112,(R Z5762 u100 100),Z2112,Z2112⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3742,Z7744,(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5111 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨(R u127 Z3049 127),(R Z6901 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z679,(R (R Z3996 u26 26) u90 90),Z679,Z679⟩,⟨(R u86 Z1546 86),(R Z5275 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),Z6327,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R Z7087 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7290 u82 82),(R u1 Z100 1)⟩,⟨Z917,(R Z4759 u102 102),Z917,Z917⟩,⟨Z1923,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6722,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3613,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u86 Z276 86)⟩,⟨(R u86 Z1111 86),(R Z4958 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2144,(R Z5791 u102 102),Z2144,Z2144⟩,⟨(R u104 Z2899 104),Z6819,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z492,Z3773,(R (R Z7788 u44 44) u108 108),Z492⟩,⟨(R Z1390 u95 95),(R Z5160 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2360,Z6031,Z2360,Z2360⟩,⟨(R Z3097 u44 44),(R Z6951 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z706,(R (R Z4200 u26 26) u90 90),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6391 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),Z7144,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z147,Z3460,(R (R Z7365 u44 44) u108 108),Z147⟩,⟨Z966,(R (R (R Z4817 u26 26) u90 90) u102 102),Z966,Z966⟩,⟨(R u104 Z2004 104),(R (R Z5576 u26 26) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2761,(R (R Z6743 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z328 79),Z3654,(R Z7566 u88 88),(R u79 Z328 79)⟩,⟨Z1153,(R (R Z5014 u76 76) u100 100),Z1153,Z1153⟩,⟨Z2182,(R Z5813 u102 102),Z2182,Z2182⟩,⟨(R u113 Z2958 113),Z6848,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3831,(R (R Z7844 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1452,Z5186,Z1452,Z1452⟩,⟨Z2381,Z6135,Z2381,Z2381⟩,⟨(R u63 Z3126 63),Z6998,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z722,(R (R Z4372 u26 26) u90 90),Z722,Z722⟩,⟨Z1770,(R (R Z5427 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),(R Z7180 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3266 63),(R Z7186 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),(R (R (R Z4383 u26 26) u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1775,(R Z5465 u100 100),Z1775,Z1775⟩,⟨(R u49 Z2597 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z159,Z3467,Z7385,Z159⟩,⟨Z972,(R (R Z4822 u26 26) u90 90),Z972,Z972⟩,⟨Z2015,(R (R Z5582 u26 26) u90 90),Z2015,Z2015⟩,⟨(R Z2777 u22 22),(R Z6748 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3665,Z7606,(R u79 Z341 79)⟩,⟨Z1174,(R (R Z5025 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2187,Z5821,Z2187,Z2187⟩,⟨Z2977,Z6860,Z2977,Z2977⟩⟩,⟨⟨Z567,Z3849,Z7849,Z567⟩,⟨Z1473,(R Z5212 u100 100),Z1473,Z1473⟩,⟨(R Z2395 u102 102),Z6155,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3152 127),Z7014,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,(R Z7234 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z4411 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R (R Z5520 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2655,Z6615,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z201 1),Z3524,(R (R Z7479 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z988,Z4879,Z988,Z988⟩,⟨Z2090,Z5694,Z2090,Z2090⟩,⟨(R u63 Z2824 63),Z6767,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3704,(R (R Z7692 u44 44) u108 108),(R u104 Z392 104)⟩,⟨Z1247,Z5072,Z1247,Z1247⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R Z3015 u90 90),Z6886,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z3879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5237 u100 100),Z1510,Z1510⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6240 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3198,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R Z7269 u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4694,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1894,Z1894⟩,⟨Z2686,(R (R Z6684 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨Z249,Z3575,(R Z7523 u88 88),Z249⟩,⟨(R Z1045 u22 22),(R Z4917 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2121,(R Z5771 u100 100),Z2121,Z2121⟩,⟨Z2872,(R Z6797 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z449 65),Z3756,(R (R Z7760 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5148 u100 100) u102 102),Z1364,Z1364⟩,⟨Z2348,Z5991,Z2348,Z2348⟩,⟨(R u127 Z3061 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4122,Z691,Z691⟩,⟨(R u96 Z1645 96),(R Z5280 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2528 113),(R Z6361 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,(R Z7094 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7311 u88 88),(R u65 Z116 65)⟩,⟨Z941,(R Z4774 u100 100),Z941,Z941⟩,⟨Z1933,(R (R Z5563 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u113 Z2731 113),Z6729,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3637,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4971 u26 26) u76 76) u90 90),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2155,(R Z5799 u102 102),Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6831,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3800,(R (R Z7808 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1403,Z5166,Z1403,Z1403⟩,⟨Z2365,Z6064,Z2365,Z2365⟩,⟨Z3110,(R Z6958 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z711,Z4224,Z711,Z711⟩,⟨Z1723,Z5308,Z1723,Z1723⟩,⟨(R u49 Z2545 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3242 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3272 63),(R (R Z7202 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4387 u26 26) u90 90) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z5504,Z1787,Z1787⟩,⟨(R u113 Z2621 113),Z6563,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z164,Z3493,Z7392,Z164⟩,⟨Z976,Z4834,Z976,Z976⟩,⟨(R u104 Z2066 104),(R (R Z5586 u26 26) u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u86 Z2783 86),(R Z6752 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z349,Z3672,(R (R Z7638 u44 44) u108 108),Z349⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5037 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),Z5828,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2990 u26 26),Z6871,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),Z3860,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1482,(R (R Z5222 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2399 u102 102),(R Z6191 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3163 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R Z7248 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4416 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5525 u26 26) u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2662,(R (R Z6655 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z213 1),Z3546,(R Z7491 u88 88),(R u1 Z213 1)⟩,⟨Z994,Z4891,Z994,Z994⟩,⟨Z2102,(R (R Z5754 u100 100) u102 102),Z2102,Z2102⟩,⟨(R u127 Z2837 127),Z6775,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3721,(R (R Z7723 u44 44) u108 108),Z406⟩,⟨(R Z1260 u26 26),(R (R Z5103 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨(R u63 Z3023 63),Z6891,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3883,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1530 96),Z5251,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u104 Z2494 104),Z6271,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3203,(R Z7054 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R Z7280 u82 82),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2695,Z6700,Z2695,Z2695⟩⟩,⟨⟨Z262,Z3586,(R Z7529 u88 88),Z262⟩,⟨(R u86 Z1052 86),(R (R Z4927 u76 76) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,(R Z5775 u100 100),Z2133,Z2133⟩,⟨(R Z2883 u40 40),(R Z6802 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z459,Z3761,Z7764,Z459⟩,⟨Z1371,(R Z5152 u100 100),Z1371,Z1371⟩,⟨Z2352,Z6008,Z2352,Z2352⟩,⟨Z3071,(R Z6916 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z695,(R (R Z4136 u26 26) u90 90),Z695,Z695⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z5284 u102 102),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2532 113),(R Z6371 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3225,Z7128,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,(R Z7318 u88 88),(R u65 Z127 65)⟩,⟨Z951,Z4781,Z951,Z951⟩,⟨Z1943,(R (R Z5567 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3644,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z305 15)⟩,⟨Z1129,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1129,Z1129⟩,⟨Z2169,(R Z5804 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2943 113),Z6838,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3817,Z7813,(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),Z5176,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2369,(R (R Z6084 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3119,Z6974,Z3119,Z3119⟩⟩,⟨⟨Z715,Z4250,Z715,Z715⟩,⟨Z1737,(R (R Z5418 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u49 Z2549 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),Z7167,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3294 96) 127),(R (R Z7211 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R (R Z4393 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3500,(R Z7401 u88 88),(R Z188 u76 76)⟩,⟨Z980,(R Z4861 u100 100),Z980,Z980⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5618 u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u86 Z2794 86),(R Z6756 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z365,Z3683,(R (R Z7655 u44 44) u108 108),Z365⟩,⟨Z1192,(R Z5052 u76 76),Z1192,Z1192⟩,⟨(R Z2237 u108 108),Z5839,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,(R (R Z6876 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z591 u44 44),Z3866,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1492,(R (R Z5227 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,Z7033,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z7253 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z4578 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R (R Z5529 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2667,Z6663,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3551,(R Z7502 u88 88),(R u65 Z227 65)⟩,⟨Z1016,Z4902,Z1016,Z1016⟩,⟨Z2108,(R (R Z5758 u100 100) u102 102),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6785,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3735,(R (R Z7736 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R (R Z5108 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨(R u63 Z3036 63),Z6897,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z669,(R (R Z3993 u26 26) u90 90),Z669,Z669⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z5270 u100 100),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u49 Z2510 49),(R Z6295 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3211,(R Z7084 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u1 Z89 1)⟩,⟨(R Z887 u22 22),Z4751,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1919 u102 102),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u100 100),(R Z6717 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z272 u22 22),Z3595,(R Z7535 u88 88),(R Z272 u22 22)⟩,⟨(R u86 Z1059 86),(R Z4934 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2141,(R Z5783 u100 100),Z2141,Z2141⟩,⟨(R u104 Z2888 104),Z6810,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z472,Z3765,(R (R Z7771 u44 44) u108 108),Z472⟩,⟨Z1382,(R Z5157 u102 102),Z1382,Z1382⟩,⟨Z2357,Z6015,Z2357,Z2357⟩,⟨(R Z3094 u44 44),(R Z6947 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,(R (R Z4197 u26 26) u90 90),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5294,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3229,Z7137,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z139,Z3455,Z7353,Z139⟩,⟨Z963,(R (R Z4813 u26 26) u90 90),Z963,Z963⟩,⟨Z1977,(R (R Z5573 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2750,Z6738,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z317 15),Z3651,(R Z7563 u88 88),(R u15 Z317 15)⟩,⟨Z1135,(R (R Z4993 u76 76) u102 102),Z1135,Z1135⟩,⟨Z2179,(R Z5810 u102 102),Z2179,Z2179⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3828,(R (R Z7835 u44 44) u108 108),(R u15 Z530 15)⟩,⟨(R u96 Z1438 96),Z5180,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2377,Z6107,Z2377,Z2377⟩,⟨(R Z3123 u108 108),Z6993,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z719,(R (R Z4316 u26 26) u90 90),Z719,Z719⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5423 u26 26) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3298 127),(R Z7217 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R (R Z4406 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R (R Z5516 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3515,(R Z7409 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z984,(R Z4872 u102 102),Z984,Z984⟩,⟨Z2083,(R (R Z5663 u100 100) u102 102),Z2083,Z2083⟩,⟨(R u63 Z2808 63),(R Z6761 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z378 u40 40),Z3697,(R (R Z7678 u44 44) u108 108),(R Z378 u40 40)⟩,⟨(R Z1205 u22 22),(R Z5064 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨Z3008,Z6881,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),Z3875,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u95 95),(R (R Z5231 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R Z7040 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3345,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4656,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1880,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1880,Z1880⟩,⟨Z2678,(R (R Z6676 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3560,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z238 65)⟩,⟨(R Z1021 u88 88),(R (R Z4911 u76 76) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,(R Z5763 u100 100),Z2113,Z2113⟩,⟨Z2855,(R Z6793 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3745,Z7746,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5112 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2343,Z5955,Z2343,Z2343⟩,⟨(R u127 Z3050 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z682,(R (R (R Z4065 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5276 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3216,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,(R Z7291 u82 82),(R u1 Z101 1)⟩,⟨Z922,Z4764,Z922,Z922⟩,⟨Z1929,(R (R Z5559 u26 26) u90 90),Z1929,Z1929⟩,⟨(R u49 Z2707 49),Z6723,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3620,(R Z7542 u88 88),(R u86 Z281 86)⟩,⟨(R u86 Z1112 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2145,(R Z5792 u102 102),Z2145,Z2145⟩,⟨(R u104 Z2902 104),(R (R Z6824 u44 44) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z503,Z3774,(R (R Z7789 u44 44) u108 108),Z503⟩,⟨(R Z1392 u95 95),(R Z5161 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2361,(R Z6035 u82 82),Z2361,Z2361⟩,⟨Z3099,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z707,Z4206,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5300,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6396 u88 88),Z2541,Z2541⟩,⟨(R u63 Z3237 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z148,Z3462,Z7367,Z148⟩,⟨Z967,(R (R Z4818 u26 26) u90 90),Z967,Z967⟩,⟨(R u104 Z2006 104),(R (R Z5577 u26 26) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2765,Z6744,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z331 79),Z3656,(R (R Z7573 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1154,(R (R Z5016 u76 76) u100 100),Z1154,Z1154⟩,⟨(R Z2183 u108 108),(R Z5814 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2961,(R (R Z6851 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z3832,(R (R Z7845 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1453,Z5187,Z1453,Z1453⟩,⟨Z2384,Z6139,Z2384,Z2384⟩,⟨(R u63 Z3127 63),Z6999,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,(R (R Z4375 u26 26) u90 90),Z723,Z723⟩,⟨Z1771,(R (R Z5428 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),(R Z7182 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3267 63),(R Z7187 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R Z5467 u100 100),Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z160,Z3488,(R (R Z7388 u44 44) u108 108),Z160⟩,⟨Z973,(R (R Z4823 u26 26) u90 90),Z973,Z973⟩,⟨Z2029,(R (R Z5583 u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2778 u22 22),(R Z6749 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3666,Z7611,(R u79 Z343 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5028 u76 76) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2188 u108 108),Z5822,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2986,Z6861,Z2986,Z2986⟩⟩,⟨⟨Z576,Z3854,Z7850,Z576⟩,⟨Z1478,(R Z5213 u102 102),Z1478,Z1478⟩,⟨(R Z2396 u102 102),(R Z6175 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3153 127),Z7015,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7235 u82 82),(R u65 Z29 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4413 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1828,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1828,Z1828⟩,⟨Z2656,Z6616,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z206 1),Z3525,(R (R Z7480 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z989,Z4888,Z989,Z989⟩,⟨Z2093,Z5698,Z2093,Z2093⟩,⟨(R u63 Z2826 63),Z6769,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3706,Z7694,(R u104 Z394 104)⟩,⟨Z1248,(R (R Z5088 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2326,Z5854,Z2326,Z2326⟩,⟨(R Z3016 u90 90),(R Z6887 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z3880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5238 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2477 u44 44),Z6255,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3199,(R Z7050 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R Z7270 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1896,Z1896⟩,⟨Z2688,(R (R Z6687 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z251,Z3578,(R (R (R Z7526 u44 44) u88 88) u108 108),Z251⟩,⟨(R Z1046 u22 22),(R Z4920 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,(R Z5772 u100 100),Z2128,Z2128⟩,⟨Z2874,(R Z6798 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z450 65),Z3758,(R (R Z7761 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1366,(R Z5149 u100 100),Z1366,Z1366⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨(R u127 Z3062 127),(R Z6913 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z692,(R (R Z4133 u26 26) u90 90),Z692,Z692⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5281 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2529 113),(R Z6363 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3222,(R (R Z7102 u44 44) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z117 65)⟩,⟨Z948,(R Z4775 u102 102),Z948,Z948⟩,⟨Z1934,(R (R Z5564 u26 26) u90 90),Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6730,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3639,(R Z7556 u88 88),(R Z295 u102 102)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z4972 u26 26) u76 76) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2156,(R Z5801 u102 102),Z2156,Z2156⟩,⟨(R u49 Z2930 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z510 u90 90),Z3810,(R (R Z7809 u44 44) u108 108),(R Z510 u90 90)⟩,⟨Z1404,Z5168,Z1404,Z1404⟩,⟨Z2366,Z6067,Z2366,Z2366⟩,⟨Z3112,Z6965,Z3112,Z3112⟩⟩,⟨⟨Z712,Z4232,Z712,Z712⟩,⟨Z1733,Z5309,Z1733,Z1733⟩,⟨(R u49 Z2546 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3244 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3291 127),(R (R Z7203 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,Z5507,Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z6564,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z165,Z3495,Z7395,Z165⟩,⟨Z977,(R Z4840 u102 102),Z977,Z977⟩,⟨(R u104 Z2076 104),(R (R Z5608 u100 100) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u86 Z2788 86),(R Z6753 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z353,Z3679,Z7644,Z353⟩,⟨(R Z1181 u95 95),(R Z5047 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2229,Z5832,Z2229,Z2229⟩,⟨(R Z2991 u26 26),Z6873,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1483,(R (R Z5223 u26 26) u90 90),Z1483,Z1483⟩,⟨(R Z2400 u102 102),(R Z6192 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3164 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7249 u82 82),Z35⟩,⟨(R u15 Z762 15),(R (R Z4420 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5526 u26 26) u90 90),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2664,(R (R Z6656 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3547,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z221 65)⟩,⟨Z1004,Z4893,Z1004,Z1004⟩,⟨Z2104,(R (R Z5755 u100 100) u102 102),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6776,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R (R Z7724 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1273,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1273,Z1273⟩,⟨Z2330,Z5863,Z2330,Z2330⟩,⟨(R u63 Z3024 63),Z6892,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3884,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1534 86),Z5256,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u104 Z2495 104),(R (R Z6275 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3208,(R (R Z7063 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3392,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4742 u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1913,Z1913⟩,⟨(R Z2696 u100 100),Z6713,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3589,(R Z7530 u88 88),(R Z268 u22 22)⟩,⟨(R u86 Z1053 86),(R (R Z4928 u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,(R Z5776 u100 100),Z2134,Z2134⟩,⟨(R Z2884 u40 40),(R Z6803 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z460,Z3762,Z7766,Z460⟩,⟨Z1375,(R Z5153 u100 100),Z1375,Z1375⟩,⟨Z2353,(R (R Z6009 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3082,(R (R Z6927 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z696,Z4164,Z696,Z696⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5285,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2533 113),(R Z6372 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,(R (R Z7132 u44 44) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z7319 u88 88),(R u65 Z128 65)⟩,⟨Z952,Z4783,Z952,Z952⟩,⟨Z1944,(R (R Z5568 u26 26) u90 90),Z1944,Z1944⟩,⟨(R u113 Z2743 113),(R Z6734 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3645,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z308 15)⟩,⟨Z1130,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1130,Z1130⟩,⟨Z2170,(R Z5806 u102 102),Z2170,Z2170⟩,⟨(R u113 Z2946 113),Z6840,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3820,Z7815,(R u15 Z517 15)⟩,⟨(R u96 Z1425 96),Z5177,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2370,Z6091,Z2370,Z2370⟩,⟨(R Z3120 u108 108),(R (R Z6977 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z716,(R (R Z4313 u26 26) u90 90),Z716,Z716⟩,⟨Z1758,(R (R Z5419 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u49 Z2550 49),(R (R Z6476 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3250 127),Z7170,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3295 127),(R (R Z7212 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R (R Z4396 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R (R Z5513 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3505,(R Z7403 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z981,(R Z4864 u100 100),Z981,Z981⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5621 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u86 Z2797 86),(R Z6758 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3684,(R (R Z7662 u44 44) u108 108),(R Z375 u40 40)⟩,⟨Z1201,(R Z5053 u76 76),Z1201,Z1201⟩,⟨(R Z2238 u108 108),Z5842,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3002,(R (R Z6877 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1493,(R (R Z5228 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,Z7034,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3331,(R Z7254 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z4596 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1874,(R (R Z5530 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2669,Z6667,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z232 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2109,(R (R Z5759 u100 100) u102 102),Z2109,Z2109⟩,⟨(R u127 Z2849 127),(R (R Z6788 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3739,Z7740,(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2340,Z5870,Z2340,Z2340⟩,⟨(R u63 Z3037 63),Z6899,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,(R (R Z3994 u26 26) u90 90),Z671,Z671⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5273 u100 100),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3212,(R Z7085 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R Z7287 u82 82),(R u1 Z91 1)⟩,⟨(R Z888 u26 26),(R (R Z4754 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6719,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u22 22),Z3596,(R Z7537 u88 88),(R Z273 u22 22)⟩,⟨Z1075,(R Z4936 u76 76),Z1075,Z1075⟩,⟨Z2142,(R Z5785 u100 100),Z2142,Z2142⟩,⟨(R u104 Z2891 104),(R (R Z6813 u44 44) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z483 u26 26),Z3769,(R (R Z7782 u44 44) u108 108),(R Z483 u26 26)⟩,⟨(R Z1388 u95 95),(R Z5158 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z6019,Z2358,Z2358⟩,⟨(R Z3095 u44 44),(R Z6948 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z704,(R (R Z4198 u26 26) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5295,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z141,Z3456,(R (R Z7357 u44 44) u108 108),Z141⟩,⟨Z964,(R (R Z4814 u26 26) u90 90),Z964,Z964⟩,⟨(R Z2001 u40 40),(R (R Z5574 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2753,Z6739,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3652,(R Z7564 u88 88),(R u15 Z318 15)⟩,⟨Z1136,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1136,Z1136⟩,⟨Z2180,(R Z5811 u102 102),Z2180,Z2180⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3829,(R (R Z7836 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5182,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2378,(R Z6115 u88 88),Z2378,Z2378⟩,⟨Z3124,(R (R Z6996 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z720,(R (R Z4369 u26 26) u90 90),Z720,Z720⟩,⟨(R Z1763 u102 102),(R (R Z5424 u26 26) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2570 113),Z6519,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3255 127),(R Z7176 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u96 Z3299 96) 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4408 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R (R Z5517 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3517,(R Z7410 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z985,(R Z4874 u102 102),Z985,Z985⟩,⟨Z2086,(R Z5675 u102 102),Z2086,Z2086⟩,⟨(R u63 Z2811 63),(R Z6762 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z379 u40 40),Z3699,(R (R Z7679 u44 44) u108 108),(R Z379 u40 40)⟩,⟨(R (R Z1206 u22 22) u32 32),Z5066,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2300,Z5849,Z2300,Z2300⟩,⟨Z3012,Z6882,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),Z3876,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u95 95),(R (R Z5232 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R Z7043 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R Z7262 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4660,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1891,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1891,Z1891⟩,⟨Z2680,(R (R Z6679 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3561,(R Z7518 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4912 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2115,(R Z5764 u100 100),Z2115,Z2115⟩,⟨Z2859,(R Z6794 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3746,(R (R Z7754 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5113 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2344,Z5957,Z2344,Z2344⟩,⟨(R u127 Z3051 127),(R Z6905 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z688,(R (R (R Z4066 u26 26) u76 76) u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R Z7091 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R Z7292 u82 82),(R u1 Z104 1)⟩,⟨Z934,(R (R Z4770 u26 26) u90 90),Z934,Z934⟩,⟨Z1930,(R (R Z5560 u26 26) u90 90),Z1930,Z1930⟩,⟨(R u49 Z2713 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z284,Z3632,(R Z7543 u88 88),Z284⟩,⟨(R u86 Z1122 86),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2146,(R Z5796 u102 102),Z2146,Z2146⟩,⟨(R Z2907 u88 88),Z6826,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3793,(R (R Z7790 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),(R Z5162 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2362,(R Z6036 u82 82),Z2362,Z2362⟩,⟨Z3101,(R Z6955 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z708,(R Z4213 u100 100),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6400 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),Z7150,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z150,Z3463,(R (R Z7372 u44 44) u108 108),Z150⟩,⟨Z969,(R (R Z4819 u26 26) u90 90),Z969,Z969⟩,⟨(R u104 Z2007 104),(R (R Z5579 u26 26) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2767,Z6745,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z334 79),Z3658,Z7591,(R u79 Z334 79)⟩,⟨Z1155,(R (R Z5019 u76 76) u100 100),Z1155,Z1155⟩,⟨(R Z2184 u108 108),(R Z5816 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z6854,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z3842,(R (R Z7846 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1466,Z5188,Z1466,Z1466⟩,⟨Z2386,Z6147,Z2386,Z2386⟩,⟨(R u63 Z3128 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4376 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1772,(R (R Z5429 u26 26) u90 90),Z1772,Z1772⟩,⟨(R Z2593 u82 82),Z6540,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3269 63),(R Z7194 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4385 u26 26) u90 90) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1785,(R Z5469 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2607 49),Z6555,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z161,Z3489,(R (R Z7389 u44 44) u108 108),Z161⟩,⟨Z974,(R (R Z4824 u26 26) u90 90),Z974,Z974⟩,⟨(R u104 Z2064 104),(R (R Z5584 u26 26) u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2779 u22 22),(R (R Z6750 u82 82) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3668,(R (R Z7625 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5031 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R Z2988 u26 26),Z6862,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z579,Z3858,Z7852,Z579⟩,⟨Z1479,Z5215,Z1479,Z1479⟩,⟨Z2397,(R (R Z6179 u82 82) u88 88),Z2397,Z2397⟩,⟨(R u127 Z3154 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u65 Z30 65)⟩,⟨Z758,(R (R Z4414 u26 26) u90 90),Z758,Z758⟩,⟨Z1834,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1834,Z1834⟩,⟨Z2658,Z6623,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z211 1),Z3536,(R (R Z7481 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z990,Z4889,Z990,Z990⟩,⟨Z2095,Z5703,Z2095,Z2095⟩,⟨Z2829,Z6770,Z2829,Z2829⟩⟩,⟨⟨(R u104 Z397 104),Z3716,(R (R Z7700 u44 44) u108 108),(R u104 Z397 104)⟩,⟨(R Z1257 u26 26),(R Z5093 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2327,Z5856,Z2327,Z2327⟩,⟨(R Z3017 u90 90),Z6888,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z3881,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5248 u100 100),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2478 u40 40),Z6256,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3200,(R Z7051 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R Z7271 u82 82),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1897,Z1897⟩,⟨Z2691,(R (R Z6688 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨Z256,Z3579,(R Z7527 u88 88),Z256⟩,⟨(R Z1048 u22 22),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,(R Z5773 u100 100),Z2130,Z2130⟩,⟨(R Z2880 u40 40),(R Z6800 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R (R Z7762 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1369,(R Z5150 u100 100),Z1369,Z1369⟩,⟨Z2350,Z5999,Z2350,Z2350⟩,⟨(R u127 Z3063 127),(R Z6914 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,(R (R Z4134 u26 26) u90 90),Z693,Z693⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5282 u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R Z6364 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3223,(R (R Z7113 u44 44) u108 108),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7316 u88 88),(R u65 Z118 65)⟩,⟨Z949,Z4777,Z949,Z949⟩,⟨Z1941,(R (R Z5565 u26 26) u90 90),Z1941,Z1941⟩,⟨(R u113 Z2733 113),(R Z6731 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3641,(R (R (R Z7557 u44 44) u88 88) u108 108),Z300⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2167,(R Z5802 u102 102),Z2167,Z2167⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3813,(R (R Z7810 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,Z5173,Z1414,Z1414⟩,⟨Z2367,Z6072,Z2367,Z2367⟩,⟨Z3115,(R (R Z6966 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z713,Z4238,Z713,Z713⟩,⟨Z1735,Z5311,Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z6455,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3247 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3292 127),(R (R Z7205 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R (R Z4389 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,(R (R Z5509 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z173,Z3496,Z7396,Z173⟩,⟨Z978,(R (R Z4859 u100 100) u102 102),Z978,Z978⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5611 u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2790,(R Z6754 u82 82),Z2790,Z2790⟩⟩,⟨⟨Z356,Z3680,(R (R Z7647 u44 44) u108 108),Z356⟩,⟨Z1188,(R Z5048 u76 76),Z1188,Z1188⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨Z2992,(R (R Z6874 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z589 u44 44),Z3863,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R Z7251 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z4556 u100 100) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5527 u26 26) u90 90),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2665,Z6659,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3548,(R Z7497 u88 88),(R u65 Z225 65)⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨Z2105,(R (R Z5756 u100 100) u102 102),Z2105,Z2105⟩,⟨(R u127 Z2841 127),Z6777,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3724,(R (R Z7726 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1274,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1274,Z1274⟩,⟨Z2331,Z5864,Z2331,Z2331⟩,⟨(R u63 Z3025 63),Z6893,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3885,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1535 86),(R (R Z5268 u100 100) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2503 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3209,(R (R Z7077 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3393,(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z87 u82 82)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4744 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1917,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1917,Z1917⟩,⟨(R Z2697 u100 100),(R Z6714 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z270 u22 22),Z3591,(R Z7533 u88 88),(R Z270 u22 22)⟩,⟨(R u86 Z1057 86),(R Z4930 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R Z5778 u100 100),Z2135,Z2135⟩,⟨(R Z2885 u40 40),(R Z6804 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z463,Z3763,Z7767,Z463⟩,⟨Z1376,(R Z5155 u100 100),Z1376,Z1376⟩,⟨Z2355,(R (R Z6011 u44 44) u108 108),Z2355,Z2355⟩,⟨Z3086,Z6929,Z3086,Z3086⟩⟩,⟨⟨Z697,Z4174,Z697,Z697⟩,⟨Z1659,Z5288,Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R Z6379 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,Z7133,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R (R Z7338 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z960,(R (R Z4799 u26 26) u90 90),Z960,Z960⟩,⟨(R Z1948 u40 40),(R (R Z5569 u26 26) u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3647,(R Z7561 u88 88),(R u15 Z309 15)⟩,⟨Z1132,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1132,Z1132⟩,⟨Z2171,(R Z5807 u102 102),Z2171,Z2171⟩,⟨(R u113 Z2947 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3823,(R (R Z7833 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),Z5178,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2371,Z6096,Z2371,Z2371⟩,⟨(R Z3121 u108 108),Z6980,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z717,(R (R Z4314 u26 26) u90 90),Z717,Z717⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),Z6495,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3251 127),Z7171,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),(R (R Z7213 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R (R Z4400 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R (R Z5514 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3506,(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z190 u100 100)⟩,⟨Z982,(R Z4870 u102 102),Z982,Z982⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5632,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2800 u102 102),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z376 u40 40),Z3686,Z7665,(R Z376 u40 40)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5059 u26 26) u90 90),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2240 u108 108),Z5843,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3003,Z6878,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z3873,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1494 u95 95),(R (R Z5229 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3182,(R Z7037 u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,(R Z7255 u82 82),(R u1 Z40 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4606 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1875,(R (R Z5531 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2670,Z6672,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3555,(R Z7509 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4906 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2110,(R Z5761 u100 100),Z2110,Z2110⟩,⟨(R u127 Z2850 127),Z6790,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R (R Z7743 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R Z5110 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,Z5871,Z2341,Z2341⟩,⟨(R u127 Z3045 127),Z6900,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z676,(R (R Z3995 u26 26) u90 90),Z676,Z676⟩,⟨(R u96 Z1542 96),(R Z5274 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z7086 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R Z7288 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4758 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1922 u102 102),(R (R (R Z5557 u26 26) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),Z6721,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z275,Z3601,(R Z7538 u88 88),Z275⟩,⟨(R u86 Z1110 86),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2143,(R Z5790 u102 102),Z2143,Z2143⟩,⟨(R u104 Z2897 104),Z6817,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z484 u26 26),Z3771,(R (R Z7787 u44 44) u108 108),(R Z484 u26 26)⟩,⟨(R Z1389 u95 95),(R Z5159 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2359,Z6028,Z2359,Z2359⟩,⟨(R Z3096 u44 44),(R Z6949 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z705,(R (R Z4199 u26 26) u90 90),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5296,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6387 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z7142,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z146,Z3458,Z7359,Z146⟩,⟨Z965,(R (R (R Z4816 u26 26) u90 90) u100 100),Z965,Z965⟩,⟨(R Z2002 u40 40),(R (R Z5575 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2756,Z6740,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3653,(R Z7565 u88 88),(R u15 Z320 15)⟩,⟨Z1148,(R (R Z5013 u76 76) u100 100),Z1148,Z1148⟩,⟨Z2181,(R Z5812 u102 102),Z2181,Z2181⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,(R (R Z7843 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2380,Z6123,Z2380,Z2380⟩,⟨(R u63 Z3125 63),Z6997,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z721,(R (R Z4370 u26 26) u90 90),Z721,Z721⟩,⟨Z1765,(R (R Z5425 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6535,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R Z7178 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u96 Z3300 96) 127),(R Z7230 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R (R Z4409 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z5518 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2647,(R (R Z6611 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3519,(R (R Z7429 u44 44) u108 108),Z194⟩,⟨Z986,(R Z4875 u102 102),Z986,Z986⟩,⟨Z2087,(R Z5676 u102 102),Z2087,Z2087⟩,⟨(R u63 Z2814 63),(R Z6763 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3701,(R (R Z7680 u44 44) u108 108),(R u104 Z383 104)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5069,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2313,Z5850,Z2313,Z2313⟩,⟨(R Z3013 u90 90),Z6883,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z643,Z3877,Z643,Z643⟩,⟨(R Z1499 u95 95),(R (R Z5233 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R Z6219 u82 82),Z2454,Z2454⟩,⟨Z3196,(R Z7044 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4672,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1892,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1892,Z1892⟩,⟨Z2682,(R (R Z6680 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z244,Z3572,(R Z7520 u88 88),Z244⟩,⟨Z1023,(R Z4913 u76 76),Z1023,Z1023⟩,⟨Z2116,(R Z5767 u100 100),Z2116,Z2116⟩,⟨Z2860,(R Z6795 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3747,Z7756,(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5114 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2345,Z5959,Z2345,Z2345⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,(R (R (R Z4067 u26 26) u76 76) u90 90),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6335,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3218,(R Z7092 u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z113,Z3432,(R Z7308 u88 88),Z113⟩,⟨Z936,Z4771,Z936,Z936⟩,⟨Z1931,(R (R Z5561 u26 26) u90 90),Z1931,Z1931⟩,⟨(R u49 Z2719 49),Z6727,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3633,(R Z7544 u88 88),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2153,(R Z5797 u102 102),Z2153,Z2153⟩,⟨Z2912,Z6827,Z2912,Z2912⟩⟩,⟨⟨(R Z507 u76 76),Z3794,Z7795,(R Z507 u76 76)⟩,⟨Z1394,(R Z5163 u102 102),Z1394,Z1394⟩,⟨Z2363,Z6039,Z2363,Z2363⟩,⟨Z3106,(R Z6956 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z709,(R Z4215 u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6412,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3239 63),Z7151,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z152,Z3464,Z7374,Z152⟩,⟨Z970,(R (R Z4820 u26 26) u90 90),Z970,Z970⟩,⟨(R u104 Z2009 104),(R (R Z5580 u26 26) u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2775 u22 22),Z6746,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3660,(R (R Z7592 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1167,(R (R Z5023 u76 76) u102 102),Z1167,Z1167⟩,⟨(R Z2185 u108 108),Z5817,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2966,Z6855,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),Z3847,(R (R Z7847 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2387,(R (R Z6151 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3140 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1773,(R (R Z5430 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3264,(R Z7184 u82 82),Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40617 ok40617)
