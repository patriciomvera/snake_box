import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326259) (lf 747687702123823140) (lf 90117)) (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 12175328513094859710474) (lf 837769598329110582) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16980484301) (lf 105015306502194) (lf 16980484301) (lf 16980484301))) (node (node (lf 684626317392527492) (lf 3473761) (lf 909824986230259762) (lf 684626317392527492)) (node (lf 58827831894059) (lf 136349106503696) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898653840) (lf 9298276011418640646208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023543) (lf 129756331606111) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 10939924496) (lf 1062958371496099910) (lf 13892706439)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 74774576095240) (lf 778327) (lf 778327)) (node (lf 70926889558077) (lf 828737102253850632) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1253401) (lf 12483584058) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 131953610063926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040927463) (lf 129749620613140) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 909804095509331980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3375425) (lf 936857585150640164) (lf 1335435)) (node (lf 4362346513) (lf 1008918477656555596) (lf 4362346513) (lf 4362346513)) (node (lf 7315497035) (lf 113261777895496) (lf 7315497035) (lf 7315497035)) (node (lf 16175194287) (lf 108864469516348) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 3260781) (lf 114361155616818) (lf 10403029131)) (node (lf 15906152589) (lf 810733705034432536) (lf 15906152589) (lf 15906152589)) (node (lf 14430036119) (lf 9150666047623862812768) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 127558315049064) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 1116999919636250640) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 7527109337371195686940) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821457) (lf 122604942229516) (lf 17248821457) (lf 17248821457)) (node (lf 115457138689183988937637950) (lf 8707754990291166740488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780617) (lf 14631329882) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 114362028425252) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490065) (lf 76973599244300) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 936849888703348774) (lf 11074084997)) (node (lf 352291) (lf 1135026965952036954) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 1008906378532159542) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 129757338239036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 8560199078488010473528) (lf 9887580933094851559428)) (node (lf 1974447) (lf 138548666662936) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 122604673466376) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125199416) (lf 738665108095533064) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3422773267) (lf 963877532842246168) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058732695576) (lf 100067235512366) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 765688905285664780) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259950292996) (lf 131955086458956) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 97860561813524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 909820588183748650) (lf 13355835527)) (node (lf 30239724199943) (lf 85771570872336) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 918839882200711232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 122609506795594) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 111058459639868) (lf 7526974222789667537028)) (node (lf 102816485367955) (lf 1008889885857742872) (lf 102816485367955) (lf 102816485367955)) (node (lf 14698520733) (lf 1004411577682149384) (lf 14698520733) (lf 14698520733)) (node (lf 8255135803) (lf 8707610875103090622472) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 927848736091652124) (lf 1677910023) (lf 1677910023)) (node (lf 1116998273120764056) (lf 13691682892) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 958565) (lf 14965768212) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 6789167508031340363788) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361549) (lf 1008906383028650038) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575865442498) (lf 136355548954736) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930637) (lf 891817740988891178) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227943) (lf 7785119764) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 936842191987621924) (lf 155659)) (node (lf 1564823) (lf 1116998271643877440) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 864793395116638266) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 105015306780722) (lf 7584211047) (lf 7584211047))) (node (node (lf 83572548509830) (lf 3162467) (lf 1062947375842558002) (lf 83572548509830)) (node (lf 12550791339) (lf 1008905282241953808) (lf 12550791339) (lf 12550791339)) (node (lf 63228026183699) (lf 1135019264605519944) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 127556167467090) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 1044946171204354122) (lf 9346855575561)) (node (lf 65424767508519) (lf 810743600907665436) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827031) (lf 122604941901836) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619388) (lf 8560117987306438590472) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860061) (lf 12482838586) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 860278799299035172) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 76973599064076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3506497) (lf 8707773020082839044132) (lf 1089541)) (node (lf 10805813393) (lf 1008919579315667022) (lf 10805813393) (lf 10805813393)) (node (lf 1495254455082893324) (lf 138550545711176) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040911023) (lf 122609103093820) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3285391) (lf 1044932977870307378) (lf 13624270987)) (node (lf 61026049810471) (lf 95667712540696) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040023) (lf 14965792788) (lf 2040023) (lf 2040023)) (node (lf 66528440393833) (lf 630578715964833800) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805715081) (lf 10939990040) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 7600923335263932383260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 909832137485139980) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 8707773004689676255240) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664621465828) (lf 122606553022500) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227925) (lf 828752495148040212) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 1062940778772791334) (lf 1006706695)) (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 7527136375461634375738) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057856721) (lf 114362498408518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 1062963873617641528) (lf 9887797112474035109892)) (node (lf 1974417) (lf 819754098428919832) (lf 1974417) (lf 1974417)) (node (lf 16846119115) (lf 747672311309844488) (lf 16846119115) (lf 16846119115)) (node (lf 17249018089) (lf 114358336258056) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 112161863598126) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 105014366601236) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 909804095509004300) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1135014320159031342) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 131955220676686) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1044940128051331110) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 101159096746004) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 936857585553293354) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 95667175669776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353743) (lf 1116998268757803072) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 1044957722653294666) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3539327) (lf 13959594044) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 9298167903037351002136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843357) (lf 122609506254856) (lf 1843357) (lf 1843357)) (node (lf 16980598971) (lf 7305676339897124077576) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 1008913529384468508) (lf 5838659603) (lf 5838659603)) (node (lf 67624059232299) (lf 15033860192) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638241445) (lf 111063492804628) (lf 15638241445) (lf 15638241445)) (node (lf 17248821441) (lf 801717703512834060) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 1116999922186387510) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 864790096179101742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 1044940128319766570) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195179) (lf 108859436351508) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 7453313358275015016484) (lf 1204357)) (node (lf 1318945) (lf 112163272884296) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 1135009372759359546) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 1004411580903374904) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812045835) (lf 3309923) (lf 8560181060790966075442) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 918813493921644560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1522279352254488594) (lf 1117015860944044104) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 7986667575) (lf 129757338239058) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 927831143100301328) (lf 127557308317778) (lf 1224996691971784716)) (node (lf 65424633258007) (lf 864790094971142172) (lf 65424633258007) (lf 65424633258007)) (node (lf 193520556818464) (lf 860278797688422412) (lf 193520556818464) (lf 193520556818464)) (node (lf 140754468946156) (lf 909801896486076424) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10330428900450345598996) (lf 13690830883) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 123157785346106) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 860285396368900132) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 891789699818504204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73733) (lf 3195205) (lf 114360216092708) (lf 73733)) (node (lf 15100813465) (lf 1135020368882270286) (lf 15100813465) (lf 15100813465)) (node (lf 15906480331) (lf 1135030263480287328) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946281) (lf 12818464828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 114361557811256) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 105563317338136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711868569) (lf 122608834625599) (lf 16711868569) (lf 16711868569)) (node (lf 70926621122617) (lf 6789032397843495747592) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 7674566190327676371080) (lf 878304192119652376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 918820090991411228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 105012756365324) (lf 876579) (lf 876579)) (node (lf 2056415) (lf 1062963870396416008) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 16644333688) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 14630469704) (lf 12953526433) (lf 12953526433)) (node (lf 136355549880550) (lf 1062972118612672548) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375385) (lf 91263491948564) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 1044949473900167206) (lf 2617434119)) (node (lf 160535408844834) (lf 1135039058432458864) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405666967751) (lf 1008908577555415098) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177937) (lf 122608834723910) (lf 16175177937) (lf 16175177937))) (node (node (lf 13758472331) (lf 3219847) (lf 1044936276405190712) (lf 13758472331)) (node (lf 63225878470707) (lf 1116991673835913240) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126021967331803290) (lf 860285394489851912) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410315186360) (lf 6789140484234552836104) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182728842672787832836) (lf 13087506460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184565) (lf 123156980039726) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 105014769303572) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 6789140486433576091660) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537051025429) (lf 878304194132918326) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630687883271) (lf 131955757547606) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 105014501474342) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 1044936275599491092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 1044949474168602666) (lf 13745036271621)) (node (lf 127005338427527) (lf 105562780467216) (lf 127005338427527) (lf 127005338427527)) (node (lf 123709085556881) (lf 9298077853035035983936) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727597867123) (lf 111058459811914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 107214597963811) (lf 127551134302268) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 12080873500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2072781) (lf 1044940126038065160) (lf 2072781) (lf 2072781)) (node (lf 16846250171) (lf 765686711228645384) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 1135014318951071772) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 13959421972) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 8707664920497642422284) (lf 3195139) (lf 3195139))) (node (node (lf 516119) (lf 918841538850160698) (lf 516119) (lf 516119)) (node (lf 7047028745) (lf 7084387489496965791790) (lf 7047028745) (lf 7047028745)) (node (lf 16980484331) (lf 93466273767466) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 111058459639828) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 8707691955289546227748) (lf 1204359)) (node (lf 6509830173) (lf 131954482479176) (lf 6509830173) (lf 6509830173)) (node (lf 8634004080183119200394) (lf 1008911881727639616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 1044940129259290680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033287691) (lf 3309929) (lf 909824989048946738) (lf 5033287691)) (node (lf 11476967565) (lf 1116971880478736400) (lf 11476967565) (lf 11476967565)) (node (lf 65426781003799) (lf 8265105227498765598796) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130743) (lf 1062977062656868447) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 129756331671660) (lf 9731956873)) (node (lf 101717107957927) (lf 1080962877085319196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843409) (lf 860285394758287372) (lf 1843409) (lf 1843409)) (node (lf 1007735) (lf 1062924286098374664) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 12885491776) (lf 1581247) (lf 1581247)) (node (lf 66527500755017) (lf 1004411579561197604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326221) (lf 114358605201420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 765703200144965670) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 1117010368419266646) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 130306155323533) (lf 7896071254737473241142) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171752) (lf 127558314950716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143932939) (lf 3178869) (lf 8560181064089500958776) (lf 42333143932939)) (node (lf 16040452263) (lf 117657945423896) (lf 16040452263) (lf 16040452263)) (node (lf 16711950489) (lf 630578720997998600) (lf 16711950489) (lf 16711950489)) (node (lf 113643749955258445950943288) (lf 936825697433911304) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 918823944382414872) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 9298077833243826683932) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1044912086343999500) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 8707908112678497615880) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 878301994572759086) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 16912449608) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 1004400584578973734) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 114360618139668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 801734199945347114) (lf 10134560903)) (node (lf 12148056197) (lf 83572547584016) (lf 12148056197) (lf 12148056197)) (node (lf 8781650092566125297862) (lf 9298077849736501100602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 1062958370959122502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13758505101) (lf 3506557) (lf 108859436351548) (lf 13758505101)) (node (lf 11289920815357025861650) (lf 7600923333064909127704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794253) (lf 105012487749640) (lf 1794253) (lf 1794253)) (node (lf 8389615707) (lf 8560027915313891016712) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891726479364) (lf 864780749122306076) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1116998273120780468) (lf 12215287862) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047258149) (lf 122607894986772) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 8707601870102859120652) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 918841538581725238) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504451858438) (lf 136354072559706) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 68727060930667) (lf 860288695306485802) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309861) (lf 111055640952852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 1062942978333311018) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 117657408552976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322190992) (lf 9298122889031309770816) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1675407239156768882) (lf 127557309030504) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13892722831) (lf 136352529055779) (lf 1062963874557165638) (lf 13892722831)) (node (lf 12349513906) (lf 10469572636) (lf 12349513906) (lf 12349513906)) (node (lf 1135030266031079580) (lf 1062924286098661384) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 68727732084845) (lf 801715505965973512) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 1474723) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 113261912113206) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927719) (lf 14965948436) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 936849886958518284) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 58829979623499) (lf 1008901980485648430) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517101) (lf 97862910705714) (lf 16980517101) (lf 16980517101)) (node (lf 3162419) (lf 129749620506644) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 936839992964333604) (lf 155653)) (node (lf 1564827) (lf 1008911880586788928) (lf 1564827) (lf 1564827)) (node (lf 12175328519691929477130) (lf 864791196093382710) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 9298240007368016167116) (lf 122607492546610) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 684626317392527492) (lf 3490145) (lf 114361155158066) (lf 684626317392527492)) (node (lf 10994736881380318601250) (lf 138548129792016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 927853678659469384) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 13960208500) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892968591) (lf 13087408144) (lf 1044949476316086346) (lf 13892968591)) (node (lf 31339772796967) (lf 131951865233436) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 122604674252808) (lf 778319) (lf 778319)) (node (lf 70926889492541) (lf 7305739390291907379208) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13745439023113) (lf 13087752250) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 136351656640566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 129757338238996) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 114358605021196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3408193) (lf 8560181053094384680996) (lf 1597579)) (node (lf 6509830161) (lf 1008918479804039244) (lf 6509830161) (lf 6509830161)) (node (lf 5167996941) (lf 117659824472136) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 108858027065404) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3309933) (lf 1044932977064820786) (lf 11476770955)) (node (lf 129753781928076) (lf 7084252369413516525592) (lf 129753781928076) (lf 129753781928076)) (node (lf 16577650839) (lf 9298240000213807661152) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 129755190820972) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 1135014318145765392) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 8264979100320919928860) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206689) (lf 891817738975625228) (lf 15101206689) (lf 15101206689)) (node (lf 2105595) (lf 891787500795248648) (lf 2105595) (lf 2105595))) (node (node (lf 12416458905) (lf 15033172003) (lf 12416458905) (lf 12416458905)) (node (lf 35738222010401) (lf 123158187999296) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282196222757368004680) (lf 114360215920676) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522833) (lf 8707908114877520871436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 891803990382575654) (lf 11074117765)) (node (lf 417827) (lf 1080987066810892384) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 8265060179407863906358) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 12818743356) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8707773031077955321912) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 7084333434206809341976) (lf 16174669969) (lf 16174669969)) (node (lf 67626072629275) (lf 860277697908342792) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130793) (lf 828737101985120264) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570256915) (lf 981891931351760920) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719541) (lf 102266258800686) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892547) (lf 105012756643852) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 801717702841499660) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 14698111123) (lf 14698111123)) (node (lf 178127595175940) (lf 136353133035596) (lf 178127595175940) (lf 178127595175940)) (node (lf 16040960235) (lf 122609506500646) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 97862038208532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 114360618287146) (lf 11208417415)) (node (lf 56628540203047) (lf 7084252365015470014480) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573325) (lf 927847081589669952) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 111063492870218) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 3441023) (lf 13959315516) (lf 1171471)) (node (lf 133603213615283) (lf 8265060162915189489688) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980336797) (lf 909832137216704520) (lf 16980336797) (lf 16980336797)) (node (lf 16980599027) (lf 6567806576947399835656) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 13825900622) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 108864469516308) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 936842190377009164) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813389) (lf 1008913531129298998) (lf 10805813389) (lf 10805813389)) (node (lf 963883583311200390) (lf 138554572243056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1004411579963850794) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 114362497417236) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178809) (lf 801730901410463780) (lf 9518673074317735018500)) (node (lf 1826967) (lf 1116999922857476160) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 102266661568570) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 97864320278578) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572548509828) (lf 3195235) (lf 97864319991858) (lf 83572548509828)) (node (lf 15772016811) (lf 9297978747454954586128) (lf 15772016811) (lf 15772016811)) (node (lf 1522279352254513235) (lf 1008919572671742024) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 7986896983) (lf 127558314950738) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143082815497) (lf 864780748316999696) (lf 8707908148962381332554) (lf 18143082815497)) (node (lf 65424767508503) (lf 7084333436405832597532) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827023) (lf 860277698176778252) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227553852) (lf 8707691939896383438856) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31338296188949) (lf 589859) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311901) (lf 112162668904506) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 936857583540027404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3522881) (lf 114360215814180) (lf 872488965)) (node (lf 12953329821) (lf 1080977171206242382) (lf 12953329821) (lf 12953329821)) (node (lf 14027432139) (lf 1008918478797406284) (lf 14027432139) (lf 14027432139)) (node (lf 16040714415) (lf 13959159868) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3375473) (lf 1062947376379822130) (lf 11476885643)) (node (lf 61026049777679) (lf 12080840728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761433) (lf 122606552866852) (lf 1761433) (lf 1761433)) (node (lf 66528440393785) (lf 6051162634893771505672) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 909804096918732812) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 909801899304763400) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 16107462768) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 13690830920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465828) (lf 1044940127917113380) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 90163980304404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 91267250225190) (lf 1543577607)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 7600923351756606799930) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177961) (lf 122609506762822) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797112474236461060) (lf 3506553) (lf 114361558270008) (lf 9887797112474236461060)) (node (lf 16174817425) (lf 864790094702706712) (lf 16174817425) (lf 16174817425)) (node (lf 14698504347) (lf 1004393985495842824) (lf 14698504347) (lf 14698504347)) (node (lf 141303956185273) (lf 1044909887320129544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 97866870866067) (lf 1116999920173121560) (lf 97866870866067) (lf 97866870866067)) (node (lf 136902151184567) (lf 113261375242286) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 122606552645652) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 114358604693516) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 105565197197376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687899719) (lf 136353267253326) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 1044957720237375526) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 891813885987192852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8560181056392919564330) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 12080775184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573265) (lf 1135012667535720512) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 1062960575552520266) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 107212584542232) (lf 127550328815676) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 9298239960631389061144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980385997) (lf 105012487929864) (lf 16980385997) (lf 16980385997)) (node (lf 16846315739) (lf 936842190108573704) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659591) (lf 1080971123422527516) (lf 5838659591) (lf 5838659591)) (node (lf 32439015923739) (lf 16107602032) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676901) (lf 111057050353684) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 936846588423585804) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 7047028807) (lf 1008905284255219758) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314358860) (lf 1062942977796333610) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3244331) (lf 114362765885460) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 936849888569131044) (lf 1335429)) (node (lf 2214830105) (lf 113262784528456) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 105565196451904) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927759) (lf 114362028589112) (lf 7449927759) (lf 7449927759))) (node (node (lf 2885787659) (lf 3342691) (lf 8707755013380910923826) (lf 2885787659)) (node (lf 1400997) (lf 927820693310603280) (lf 1400997) (lf 1400997)) (node (lf 1761367) (lf 1135030259721961544) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 12818743378) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 927848735286345744) (lf 129756331606098) (lf 1224996691971784712)) (node (lf 93696104730989123407855654) (lf 98966516072476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337444088922144) (lf 747674510333100044) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056887) (lf 114358336585736) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 13691543628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 131953878499386) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 860288694903832612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 936859782563315724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 8707908128071660404772) (lf 1409392645)) (node (lf 12953329809) (lf 981902379597906006) (lf 12953329809) (lf 12953329809)) (node (lf 13758980237) (lf 7084387493895012302902) (lf 13758980237) (lf 13758980237)) (node (lf 70926084186217) (lf 6376013884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3482023) (lf 1044936275599523896) (lf 1155085)) (node (lf 11745452199) (lf 10201137176) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 127556167467103) (lf 2040033) (lf 2040033)) (node (lf 66528306077753) (lf 630578718649188360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 864780748853870616) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1008892084880998428) (lf 1515577) (lf 1515577)) (node (lf 13060808272824844976162) (lf 76972189958156) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2056383) (lf 114358337044488) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 16644595832) (lf 3959644171) (lf 3959644171)) (node (lf 17248559289) (lf 15033172040) (lf 17248559289) (lf 17248559289)) (node (lf 136355549880548) (lf 105014367256612) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424537) (lf 91267250044948) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 1062963872409681958) (lf 4764917767)) (node (lf 1315106069256880132) (lf 1135039060579942512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858267791) (lf 1135009369000837178) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248952553) (lf 1044943978019749958) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321394720901) (lf 3375485) (lf 114362497417276) (lf 86321394720901)) (node (lf 63225610002451) (lf 7084369463003828371480) (lf 63225610002451) (lf 63225610002451)) (node (lf 1843419) (lf 860288693024784392) (lf 1843419) (lf 1843419)) (node (lf 2056315) (lf 738665109706276872) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614280857) (lf 131953073193006) (lf 136901614280857) (lf 136901614280857)) (node (lf 7315726437) (lf 122606955347988) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 738667308729532428) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854519879) (lf 136353804124246) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15772246187) (lf 91267250511910) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 1062950674377408532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 1062963872678117418) (lf 40133852274697)) (node (lf 819750800901554310) (lf 9664266256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132505178579089) (lf 8265069192104676802624) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727597867109) (lf 13960208466) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301723143) (lf 112163272884259) (lf 129750157590588) (lf 5301723143)) (node (lf 101716973740197) (lf 100066027552796) (lf 101716973740197) (lf 101716973740197)) (node (lf 1679517) (lf 1044909887320743944) (lf 1679517) (lf 1679517)) (node (lf 16846119099) (lf 801715504489578504) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 11678277678) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 14966980628) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 801717707270930444) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 7527136368864564609070) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906726093) (lf 122606955954218) (lf 15906726093) (lf 15906726093)) (node (lf 3457327) (lf 127557308317716) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 828752499174735908) (lf 1335431)) (node (lf 2214797329) (lf 138551552344136) (lf 2214797329) (lf 2214797329)) (node (lf 8634058123378647646346) (lf 1080969475765698624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 1062954527768805432) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 3342697) (lf 114361155338290) (lf 2885902347)) (node (lf 1351821) (lf 1134986279256653840) (lf 1351821) (lf 1351821)) (node (lf 12618104422856248672278) (lf 9150593979034708475980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 1062977070374420584) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 1062977063193772136) (lf 114908697059465)) (node (lf 101717107957911) (lf 1135006072613863452) (lf 101717107957911) (lf 101717107957911)) (node (lf 2105569) (lf 860288693293219852) (lf 2105569) (lf 2105569)) (node (lf 1007727) (lf 74774575808520) (lf 1007727) (lf 1007727))) (node (node (lf 10268893321) (lf 14362632278) (lf 10268893321) (lf 10268893321)) (node (lf 1564859) (lf 112163071557696) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 909832139095752740) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 1044949472155336716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 172037) (lf 3162439) (lf 801731997163995174) (lf 172037)) (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 8265006136212335362102) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723052) (lf 129749620351036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559941) (lf 3228021) (lf 8707755016679445807160) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354475983000) (lf 1004379691844468744) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259515448) (lf 8559919828922833928200) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 918841536568459288) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 9150593952646429409308) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1044957718492545036) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 1044909888126124040) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 107214061240366) (lf 10537361547) (lf 10537361547)) (node (lf 5167980549) (lf 113263388508236) (lf 5167980549) (lf 5167980549)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 1044928579017981972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 7453313361573549899818) (lf 11208302727)) (node (lf 15369412773) (lf 7084234350616960499728) (lf 15369412773) (lf 15369412773)) (node (lf 8191291231262545068174) (lf 8855446063959214129210) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 1062972120894373958) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 3539325) (lf 114362765885500) (lf 10537246853)) (node (lf 102816619602099) (lf 7896071238244798824472) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072795) (lf 74773166522376) (lf 2072795) (lf 2072795)) (node (lf 8389615675) (lf 8707601867903835865096) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830532) (lf 107212853280796) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 9150449853405433594008) (lf 12483723322) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7852630117) (lf 4228349972) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 6789149493632830849036) (lf 17249050849) (lf 17249050849))) (node (node (lf 10477894764999764770828) (lf 927848737836482614) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504854511622) (lf 131956428636256) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129722712141) (lf 105014769451050) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326245) (lf 13959135252) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 8560118010396182773810) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360118928) (lf 8855446067257749012544) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1675405039932162148) (lf 127558315802728) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11745222795) (lf 878285499884830736) (lf 114362497794118) (lf 11745222795)) (node (lf 101167217918116) (lf 112160655638556) (lf 101167217918116) (lf 101167217918116)) (node (lf 1826911) (lf 1062972116733624328) (lf 1826911) (lf 1826911)) (node (lf 68727732084797) (lf 8560090965708674318344) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642887) (lf 1597620) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 117659958689846) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986798663) (lf 127556167467028) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 8560117989505461846028) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 1080966176089964602) (lf 1564833) (lf 1564833)) (node (lf 50032947060747) (lf 1116988373153153070) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175177933) (lf 891817741525762098) (lf 16175177933) (lf 16175177933)) (node (lf 3227955) (lf 1062977062656868372) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 6789167521225479897124) (lf 90119)) (node (lf 1826971) (lf 1008913531800387648) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694858) (lf 1116992775226589238) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1957999) (lf 1044940128856637490) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3514795) (lf 97862038290482) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 783705504831881232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 981896874993221704) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 13959594079) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 1062963874825601098) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 136349911810076) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 105012755857420) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 7453313342881852227592) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301653) (lf 12885426211) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 12818743316) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 1044912086343712780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3440961) (lf 936859784173928484) (lf 1597587)) (node (lf 6510092321) (lf 1117004870861127756) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 123157382692936) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 122608834625596) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3342701) (lf 1062947375842738226) (lf 13624254603)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 9298276037806919712880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 129750157590623) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114909770817677) (lf 878287699444989976) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 864776895194464284) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 891789698409218060) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 936859782294880264) (lf 2105591) (lf 2105591))) (node (node (lf 12416393353) (lf 15033720928) (lf 12416393353) (lf 12416393353)) (node (lf 70922862567481) (lf 131954281152576) (lf 70922862567481) (lf 70922862567481)) (node (lf 136905372803303) (lf 122609506484260) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178773) (lf 1044912087149379596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 90169349832837) (lf 3162443) (lf 114360349851686) (lf 90169349832837)) (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 12322848423038629232654) (lf 8265105215404137693238) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 14966227004) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 114361557991480) (lf 9887797105876965343236)) (node (lf 1581201) (lf 8264925054926368129048) (lf 1581201) (lf 1581201)) (node (lf 12765696389844703002650) (lf 738665112055087112) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905775456441) (lf 74770817384456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570453523) (lf 1008913529116033048) (lf 5570453523) (lf 5570453523)) (node (lf 101717107974297) (lf 105564793733166) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892515) (lf 76973599350796) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 828739301008375820) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 178127595208708) (lf 138552156323916) (lf 178127595208708) (lf 178127595208708)) (node (lf 16846266603) (lf 105014501195814) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 1062947375842476052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 1044928579018129450) (lf 13355901063)) (node (lf 56628540137479) (lf 702640711539064848) (lf 56628540137479) (lf 56628540137479)) (node (lf 132505178595533) (lf 1008911876090298432) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986896979) (lf 111057050419274) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973579) (lf 3473791) (lf 127557308317756) (lf 1140973579)) (node (lf 102816619585683) (lf 8265069170114444247064) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843405) (lf 1004413776705437704) (lf 1843405) (lf 1843405)) (node (lf 16980599019) (lf 6789167505832317108232) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 14362771542) (lf 33539064487979) (lf 33539064487979)) (node (lf 827429) (lf 108858027065364) (lf 827429) (lf 827429)) (node (lf 17248952545) (lf 8560054939110678544396) (lf 17248952545) (lf 17248952545))) (node (node (lf 87971467575436) (lf 1080963977066709046) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035941177349128326) (lf 138555109113976) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429734148749317144652) (lf 114360618573866) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326247) (lf 108857154650132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 828752495416639524) (lf 1106053)) (node (lf 1564815) (lf 1135012670153392192) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 1008908583192756282) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 122607492825138) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3228003) (lf 936857586090164274) (lf 1138699)) (node (lf 12550758539) (lf 864770298124697616) (lf 12550758539) (lf 12550758539)) (node (lf 1522266157846519826) (lf 1008923970718318664) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 7986896951) (lf 129755190755410) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 107212047974416) (lf 1044946172009840714) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 819754098697355292) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 738667311078342668) (lf 1843297) (lf 1843297)) (node (lf 16980599021) (lf 828737106011947016) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759285257) (lf 1335368) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656064114716) (lf 113262180548666) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781959) (lf 860280998322323492) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 8560181039900245147660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1044949473765949476) (lf 1409359877)) (node (lf 10805780625) (lf 1080977173353726030) (lf 10805780625) (lf 10805780625)) (node (lf 130306155323595) (lf 1008923976355545174) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855513644349823500462) (lf 13960208444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3408241) (lf 891813885987225656) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 100065759117336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711950551) (lf 122606687084582) (lf 16711950551) (lf 16711950551)) (node (lf 66528440295481) (lf 6272523563778688778248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14026940553) (lf 878297595049787416) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 114362028228620) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 114358336765960) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 16107724912) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 13825065032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033582820) (lf 1062954526426628132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293461) (lf 114360215437332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 936859784308146214) (lf 2617319431)) (node (lf 1351717) (lf 1117024659922944112) (lf 1351717) (lf 1351717)) (node (lf 131405666967755) (lf 7896071256936496496698) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347153) (lf 108864469614662) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731940491) (lf 3539321) (lf 1044936275599704120) (lf 9731940491)) (node (lf 131954281660560) (lf 98966247637016) (lf 131954281660560) (lf 131954281660560)) (node (lf 16846119067) (lf 860280996443275272) (lf 16846119067) (lf 16846119067)) (node (lf 17249018041) (lf 1062924286098046984) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496403) (lf 1135014318682636312) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614297241) (lf 117659421818926) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990851) (lf 105014500835348) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 1062926485121302540) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 123157383241824) (lf 1286173) (lf 1286173)) (node (lf 47833655336967) (lf 138552290541646) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943787) (lf 1062940778772815910) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 909828284765110292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3473751) (lf 8707755008982864412714) (lf 13745036271623)) (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 132505178595473) (lf 8265060184905422045248) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 107212852977692) (lf 129749620506684) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 9298275989428408090648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173917) (lf 74773166702600) (lf 15101173917) (lf 15101173917)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 16644472952) (lf 67623924949035) (lf 67623924949035)) (node (lf 129757943210148) (lf 122609103093780) (lf 129757943210148) (lf 129757943210148)) (node (lf 3162371) (lf 801717704989229068) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 4899528713) (lf 1135006073821823022) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 1062972119015325738) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260715) (lf 1044946171204288532) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 828752496893034532) (lf 1597573)) (node (lf 2214830097) (lf 119859854393416) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 918839889180065856) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 105015709155384) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3178857) (lf 891810590539431986) (lf 5033271307)) (node (lf 1400973) (lf 981863889644355600) (lf 1400973) (lf 1400973)) (node (lf 65426781003847) (lf 1135043453861691464) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 7785406546) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 963877532305375248) (lf 1062977069367787624) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 918833290499686428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 1004393985764278284) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 74772294107144) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598984) (lf 13691805772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 136351925076026) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 105014366797860) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 8560199054298754662412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 1044925281288912932) (lf 2483134469)) (node (lf 15100813457) (lf 1008923977362178134) (lf 15100813457) (lf 15100813457)) (node (lf 15906513101) (lf 7527109351664846848054) (lf 15906513101) (lf 15906513101)) (node (lf 13577380161132323242088) (lf 14965948476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 3506545) (lf 1062950674377441336) (lf 15944059559947)) (node (lf 11745452175) (lf 112160387203096) (lf 11745452175) (lf 11745452175)) (node (lf 1843353) (lf 12818743391) (lf 1843353) (lf 1843353)) (node (lf 70926621024313) (lf 7305541231908302716936) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1134992876326420508) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 122604942409740) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 1062924286098554888) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 16912769148) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231119008) (lf 16107044936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 90167738884132) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 828755793682972692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 801734196187250730) (lf 4765048839)) (node (lf 1315106069256880132) (lf 1135043458626453624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 8265060181606887161914) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175145169) (lf 1044957722384859206) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731940485) (lf 3391869) (lf 1044943972181000252) (lf 9731940485)) (node (lf 63225878437907) (lf 8264961083723387158552) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101288653) (lf 1004403881100640264) (lf 15101288653) (lf 15101288653)) (node (lf 8389615731) (lf 7305649318299359805448) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891927830546) (lf 837759151358033948) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 136902151184537) (lf 136351119769646) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852597349) (lf 105015306240020) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 7453223273088327909388) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477269) (lf 878307492667850806) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664488512367419398) (lf 123159932829786) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9224444023324234301610) (lf 122606687518758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 101162854842388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 114360618745898) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 112159850332176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132506252353681) (lf 9298086860234290741312) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936103172250681444) (lf 13959422034) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 117660831105059) (lf 936859786455629894) (lf 5301985295)) (node (lf 101167217918116) (lf 102265050841116) (lf 101167217918116) (lf 101167217918116)) (node (lf 2072733) (lf 1044957718224109576) (lf 2072733) (lf 2072733)) (node (lf 9298289549712696230074) (lf 7453286321284087955464) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 13087653934) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 12214403126) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 12818464788) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 963877535123947578) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 97860763222066) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 129756331606036) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 114360215633956) (lf 1597575)) (node (lf 4362346521) (lf 927853686511222860) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 1116998272784728128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 105015709433912) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3178861) (lf 1044949474705473586) (lf 5033517067)) (node (lf 1941669) (lf 9150593946049359642640) (lf 1941669) (lf 1941669)) (node (lf 12618104422856248573974) (lf 9298167931624653324364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 127556167565416) (lf 16577880247) (lf 16577880247))) (node (node (lf 14026940559) (lf 1080953530431176720) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669491) (lf 7084369465202851627036) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843361) (lf 105012756185100) (lf 1843361) (lf 1843361)) (node (lf 974959) (lf 7453376393276635529224) (lf 974959) (lf 974959))) (node (node (lf 12416393367) (lf 14362894422) (lf 12416393367) (lf 12416393367)) (node (lf 1564855) (lf 113262583201856) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 909817291058266148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440913) (lf 1062963870664851468) (lf 3440913) (lf 3440913)))) (node (node (node (lf 303109) (lf 3211591) (lf 801732000922091558) (lf 303109)) (node (lf 303139) (lf 1008926176385433690) (lf 303139) (lf 303139)) (node (lf 1062963875027697804) (lf 9298023804341949300790) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657395039200723048) (lf 129755190755388) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42332338626565) (lf 3277173) (lf 891813889074315320) (lf 42332338626565)) (node (lf 1581231) (lf 131951596797976) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 105012487421960) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 8707493781512778776584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422740499) (lf 927848735823216664) (lf 3422740499) (lf 3422740499)) (node (lf 1405158271937331224) (lf 9298167905236374257692) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 1062924286635638792) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 918841538044854318) (lf 12550643867) (lf 12550643867)) (node (lf 178127595208776) (lf 117661435084876) (lf 178127595208776) (lf 178127595208776)) (node (lf 7315742763) (lf 105014501015590) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 1062942977795899412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 936849888971784234) (lf 13355786375)) (node (lf 1026919682161262724) (lf 8264825971336519286800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125297806) (lf 9150593969139103825978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986913395) (lf 108859436556358) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 3359103) (lf 1044946171204288572) (lf 13758472325)) (node (lf 100617462112403) (lf 8265006119719660945432) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794205) (lf 122604673794056) (lf 1794205) (lf 1794205)) (node (lf 8255332443) (lf 747672308961034248) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 918841536836894748) (lf 1237015) (lf 1237015)) (node (lf 1116994424628740248) (lf 12886376512) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 893029) (lf 12818284564) (lf 893029) (lf 893029)) (node (lf 17249050817) (lf 747674507984289804) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478020867438799962132) (lf 963877534855512118) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792478797) (lf 93464864194602) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162407) (lf 127550328635412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 828760195756130354) (lf 84122371432583)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 9298167925027583557696) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1675407238955417700) (lf 129756331606079) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 8707908146763358076998) (lf 13892706443)) (node (lf 12148162724) (lf 113260167282716) (lf 12148162724) (lf 12148162724)) (node (lf 794719) (lf 74774575833096) (lf 794719) (lf 794719)) (node (lf 68727732019261) (lf 8707664918298619166728) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 119858981978166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986798631) (lf 127558314950676) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 8707691942095406694412) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 1116999922454822970) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063703115) (lf 8265060175009817395246) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16980484325) (lf 1004411580500721714) (lf 16980484325) (lf 16980484325)) (node (lf 3277107) (lf 127551134302228) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 7453250307880231714852) (lf 155655)) (node (lf 1237135) (lf 1080969474624847936) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 1135007173736103990) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 97864320016434) (lf 7584211051) (lf 7584211051))) (node (node (lf 83572078723204) (lf 3539297) (lf 1044932977064640562) (lf 83572078723204)) (node (lf 10994736881380117200906) (lf 98965710766096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63227757748243) (lf 1008918473160097864) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 14966980724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 878301992559493136) (lf 114362766229578) (lf 1187857)) (node (lf 31339772698647) (lf 138548935098396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 76972189450252) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227619436) (lf 936849886690082824) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759301641) (lf 12886237248) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 14966226964) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 1062926485121630220) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 8560199067492894195748) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 1135019269370642508) (lf 10805813401) (lf 10805813401)) (node (lf 7315496973) (lf 131953475846216) (lf 7315496973) (lf 7315496973)) (node (lf 16040911055) (lf 111057050353724) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3211631) (lf 8707908135768241799218) (lf 11476787339)) (node (lf 25841409253391) (lf 8855139800492854706200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843415) (lf 105012756471820) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 129757338304620) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 10200834072) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418967) (lf 7527136358968959959068) (lf 135801968418967) (lf 135801968418967)) (node (lf 876645) (lf 1004411577950584844) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 8560199052099731406856) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 15033983072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 105014366978084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195157) (lf 1062926485658894348) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1044926379994873894) (lf 1105927)) (node (lf 1368227) (lf 1117015863829921888) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 9298239977124063477814) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194321) (lf 1004413780866187334) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887797112474236461066) (lf 3424633) (lf 1044949475108126776) (lf 9887797112474236461066)) (node (lf 1974465) (lf 9297942723055982067736) (lf 1974465) (lf 1974465)) (node (lf 12765696389844702937114) (lf 1004392885984198664) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712130745) (lf 891787497707831304) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1080953530968047640) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 11677532206) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 122604942688268) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 76969840640012) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 123159127523406) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 122606687240230) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 97864319909908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 93466273480746) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 8264843985735028801552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858316945) (lf 1080969471201968192) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986896947) (lf 1044946177043005514) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973575) (lf 3506559) (lf 129756331606076) (lf 1140973575)) (node (lf 133603213631667) (lf 8265105198911463276568) (lf 133603213631667) (lf 133603213631667)) (node (lf 2072801) (lf 114362028195848) (lf 2072801) (lf 2072801)) (node (lf 16980599003) (lf 765686707470549000) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 3691175955) (lf 3691175955)) (node (lf 33539064422427) (lf 14631207002) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906709733) (lf 122608834625556) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 765688910251900940) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 1080971125167358006) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 837768498414829614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408012) (lf 122606955675690) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162411) (lf 1044943972181000212) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 7305739405685070168100) (lf 1138821)) (node (lf 8191210140627507527822) (lf 112155286896675) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 1080966177230815290) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960527) (lf 105015708975160) (lf 7449960527) (lf 7449960527))) (node (node (lf 1006739467) (lf 3260771) (lf 891810588257730610) (lf 1006739467)) (node (lf 15772115115) (lf 8265006115321614434320) (lf 15772115115) (lf 15772115115)) (node (lf 1522279351986053138) (lf 1080987063388209224) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7986798647) (lf 129749620613202) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224988445433233416) (lf 918841536031588368) (lf 1062960570519355466) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 837768497206870044) (lf 65424633258023) (lf 65424633258023)) (node (lf 193522637217886) (lf 1004392886252634124) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249050861) (lf 891787497708158984) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330320810210796666888) (lf 1597512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 119859250413626) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 1004396186398179364) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 8707754992490189996044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1062963872275464228) (lf 2483101701)) (node (lf 12953329817) (lf 1117005970372755534) (lf 12953329817) (lf 12953329817)) (node (lf 114912724082829) (lf 1080987067951743072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 13959422012) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3441009) (lf 909828284765143096) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 102264782405656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101255833) (lf 14965792828) (lf 15101255833) (lf 15101255833)) (node (lf 70926621122665) (lf 6567671468958578475016) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14027071633) (lf 878301993096364056) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 114358605307916) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1044949471886901256) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 16643981347) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 14362001480) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136355080093924) (lf 1062939679261450276) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326229) (lf 90167738400788) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 114360350031910) (lf 4764803079)) (node (lf 160531180961796) (lf 1117024662070427760) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912858300559) (lf 8265006138411358617658) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952557) (lf 108858027163718) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246859) (lf 3187075) (lf 8707908139066776682552) (lf 10537246859)) (node (lf 1466419) (lf 1008905282778824728) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 1004396184519131144) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712016057) (lf 74774575480840) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944596496389) (lf 10940022812) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288703129) (lf 119858445107246) (lf 106115288703129) (lf 106115288703129)) (node (lf 8929278100447367282850) (lf 122606686879764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 76973598736396) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 131953476264048) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 123159664394326) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 1062954526560845862) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 114361557778452) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3490135) (lf 909820591002435626) (lf 40133852209159)) (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 137455464243378) (lf 111063493148746) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 5301723147) (lf 107214061027363) (lf 1062977062656868412) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 95667980976156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980385949) (lf 122604673974280) (lf 16980385949) (lf 16980385949)) (node (lf 16846250203) (lf 8707628889501600137224) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 1134996726765027356) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 16912908412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 13960208404) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 8560090967907697573900) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 107214866546746) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 9297978763947629002798) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 105014769909802) (lf 16175177963) (lf 16175177963)) (node (lf 3309867) (lf 1062960569982205972) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 8560118002699601379364) (lf 1138823)) (node (lf 4362346525) (lf 123158389325896) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 963875885453852736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 122607895199800) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3211625) (lf 909824986767245362) (lf 2885804043)) (node (lf 1941675) (lf 1008885487811231760) (lf 1941675) (lf 1941675)) (node (lf 47834326425623) (lf 8265069198701746569292) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1062977068226936936) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 127557308416104) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 1008905283047260188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 860280996711710732) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 1044909887320457224) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 13825761358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 138550948364346) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 891817740586237988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 909804098328018956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106501) (lf 3293509) (lf 1062939679798427684) (lf 106501)) (node (lf 15101075617) (lf 1080981571400237142) (lf 15101075617) (lf 15101075617)) (node (lf 14027432077) (lf 864791188845625398) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161132323242088) (lf 127556167467068) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3539313) (lf 936857586492817464) (lf 42332338626571)) (node (lf 11745419407) (lf 113259898847256) (lf 11745419407) (lf 11745419407)) (node (lf 2039961) (lf 860264503768612872) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 7453115184498247565320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1812111379) (lf 107212584845336) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 8265060165114212745244) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1044940126306500620) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 74774575988744) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 16913031292) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 16643981384) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 122606553301028) (lf 7449976939) (lf 7449976939)) (node (lf 3522841) (lf 93462515236884) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 8560090984400371990570) (lf 9597689991)) (node (lf 1315106069256880132) (lf 5756068777307456864272) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 8855355991966666555450) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 1062958376529264710) (lf 17248952529) (lf 17248952529))) (node (node (lf 10537279629) (lf 3416479) (lf 1062958370958917692) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 864774696171208728) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980386011) (lf 74771019038728) (lf 16980386011) (lf 16980386011)) (node (lf 8389615723) (lf 936838891573641224) (lf 8389615723) (lf 8389615723))) (node (node (lf 1243006692703223812) (lf 878304192388087836) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 864792845495992472) (lf 138550143057966) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 860261) (lf 105015708942356) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 936838891842076684) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477261) (lf 107214598111286) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736546106405347334) (lf 131956025983066) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941613) (lf 860285396771553322) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 108856349261844) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 8707908131370195288106) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 113259361976336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670284) (lf 8265105220901695832128) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13724936103172250681444) (lf 14966980690) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 123158389325859) (lf 1044949476047650886) (lf 9731956871)) (node (lf 101167217918116) (lf 105563585773596) (lf 101167217918116) (lf 101167217918116)) (node (lf 16980222109) (lf 1062954524547579912) (lf 16980222109) (lf 16980222109)) (node (lf 2072701) (lf 936846588155150344) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1474595) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 112162400469046) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 6376013844) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 7453313345080875483148) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 1008908582051905594) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 9298023799943902789678) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 105015306321970) (lf 16175177957) (lf 16175177957)) (node (lf 3522863) (lf 13959594004) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1044925280483246116) (lf 1204363)) (node (lf 6509830169) (lf 981896882039767116) (lf 6509830169) (lf 6509830169)) (node (lf 1679437) (lf 112162266251336) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 122607895478328) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3244397) (lf 1062963873214988338) (lf 9597722763)) (node (lf 1941645) (lf 85772107743256) (lf 1941645) (lf 1941645)) (node (lf 16577650887) (lf 9298239989218691383372) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 127551134302303) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 837755297430192156) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821457) (lf 76972189777932) (lf 17248821457) (lf 17248821457)) (node (lf 909375) (lf 936857583271591944) (lf 909375) (lf 909375))) (node (node (lf 101715631349897) (lf 14631067738) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 1004413778584485924) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 114358605479948) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 828753594928267302) (lf 9463472261)) (node (lf 319523) (lf 1117012567442522202) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 963870381587365942) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 129749620613180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42333143965709) (lf 3309941) (lf 936859785516105784) (lf 42333143965709)) (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (node (lf 67626072694859) (lf 74773166194696) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417144) (lf 630578722407284744) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570224147) (lf 963859940656201752) (lf 5570224147) (lf 5570224147)) (node (lf 1405189058262908952) (lf 12081020974) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925351) (lf 1062926485121916940) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 738667307118788620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 14698127515) (lf 14698127515)) (node (lf 178125984563204) (lf 123158993305676) (lf 178125984563204) (lf 178125984563204)) (node (lf 8255266891) (lf 122606687060006) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 93466273333268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 891806189405831210) (lf 11208351879)) (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 9298167921729048674362) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255348851) (lf 122608835002438) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758603405) (lf 3383707) (lf 1062960569982206012) (lf 13758603405)) (node (lf 133602945179827) (lf 8855301930079440338968) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980336845) (lf 891817738707189768) (lf 16980336845) (lf 16980336845)) (node (lf 8255332411) (lf 8560036922513145774088) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910035) (lf 927831143905607708) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780440) (lf 1474632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315693605) (lf 6375833620) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 936839991353720844) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478020867438799962124) (lf 981891933365026870) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393151111) (lf 138553498501216) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 122606955495466) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 129749620326420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 891810587452342322) (lf 84122371432581)) (node (lf 32438747488267) (lf 131951059927056) (lf 32438747488267) (lf 32438747488267)) (node (lf 1080987069898670224) (lf 9298239982621621616704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1675407239156768868) (lf 129756332286060) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 1044943972986585158) (lf 11745222791)) (node (lf 12349513892) (lf 117658213859356) (lf 12349513892) (lf 12349513892)) (node (lf 778331) (lf 105012488208392) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 801715508247674888) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7896026202252887867526) (lf 13087719478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 123157516910646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 129755190755348) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 891789696731414540) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1135009371618508858) (lf 1269911) (lf 1269911)) (node (lf 12175256455500821782538) (lf 9150593962542034059310) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906676941) (lf 909832140035276850) (lf 15906676941) (lf 15906676941)) (node (lf 3309875) (lf 129750157590548) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p36384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a20cc3b90831106e1dc841a89a3141c26851238772448a1f4c3b707d148d61a69234a2f30e748bc45eb848e17aa92ac13905ae47840ac525390fe1ece46487b284ef164413b47c78f8e07ca928c03b0785493e9088158a49b04ec909486f910a21ba402c8c91009492e91f867aa4930a241bd5247837a0792922c27304ea003429a825ca48719ec920c3c3247f20dc45f523d8272484a91dc7ad117d17d62c785870da117b62f685f50a9d0fa6033859107d148e612586e90dc60bc207dc0ff01f6009a91bc543003a470291ac39d0d3205cc196451389fa1d54289523397322acc19a8b74a46306b40ee522f8ace16ba916c219110e07743e1c82d0f8548ae112920aa45308b40d352278dd20df228bc4fd0a2d48962c385aea447187430d854ea4430e740b98328a43f21fc463c8c9118d487690e8ab1066e2ab290ec33b06722dca90dc92b0676262290ccf171d76076476552178b0e16aa90ac421084e3e5a909c03b02ae484646983c297072e0c55f520f8376033c0f2520d8eb217e4388520b89fa1d5428991ab07590dfe1cd837ea41307d40ff81a697072e9c19a8b82a40f07f410581a6a40b016c13c52038b1e162c39f520185120df216bc24305ad47fe11381a6a3fb1ba41bf43b58eba0ed28fdc8990f1b21e43c651f9865e05cc0bc8086a3ef091c2c382748ccf0e6411783b48afb03a4158430f8afa199c187853304d21e04449438187360e028fac39b0dd20e028f9c0930b7a0304568cad1183947c62ab85a2a3df18a4312854e983b09040498286980b0fc42ab83c295a3450c3c84ac995922b44601833b18092b4619a833918392b265688ac9066e2b2a8f6c03723d147ae120809d050d47a62ae83c48edf109c2ae85bd0482024c01b876e906f21e441b51a5827600e48b6916302ad1eb643c87ac90c7194c322873e84ab08f443188a90fae0952469c8390f5f207c3d748838a7e150437a47f18eaa0e141c9887b1106237c44288131052469488e82cf06660be23f5c59111a51f86399872f0e5a09bc1988207057509c6399872f04e20aea3cfc3990ed208dc1da416784461d4427e860d072e03a41b1887b1102237c45987c50fe223743cf88b123ce0ac408881130c7618f413e8577009a024c01585bd0aa60a1c3f787eb10f2230c3bd888d0fc2002c299826902ce1a340f9872103521b4c1c051e78c1a0e5c07482aea3cb1d241d5451589fa1d4428a518d8ab646328f1c55f0b7a09040499187050a450c3e851e18ff21e928efd1c50eae1cfa8eec3b70a1614241f446cb8d8a1b2c39f51db813a0a123fcc8cf0ff1476611691d781f204c28eac55d0ac2446218ac395062901de01883c100ee474e3c48830a34f0e448d351d180620f0213bc24700ce0ae413b51cf814a105a8e6c1bf0376105a8e5c8df0fe147260fd820d0261471e43e87bb91ae1eea8a4d14910a1471637286e30a9d470e2e5862ca383091c13b51bf814a1062469c24711a54416882842308423e72882d105084e3e4a8dec5cf0832105401086eb0a9d46ee79884211e4946e61cc83b4a36f07b408851b5835e131a8d9c60d0c791176285810308b946c6052841aa35f3cc42138eb8a35b13f411291a70a2a46ae41491a9910a220a8d3c225075d469637081b706dd468e1cd86f10c361cfa8d0c50707361bcc39f51898a6646242f4519f827205628cec55904a9466e2bf805507b14666755919780f246563e9878991a21e228c9c82f07854646374873ea31f227c3ea47b190d2237c3d8518d8e0a17a28c5c53323132274467888884a308f41285187847a00d412b51858b7617928c1c5bd0bc946060c08156a2ff0f048bec5e922f720cc44fc8c3113d45d6382867c8fcf45d43f347798ef222f433e476f850e1f9c3b7882f078945e6351817d065945de0968084908b21148bac8cf105d094e01b82410aca094a8b9c56122e300ec1e2516f827605628b6c56304ad45ae10c916983e6144c3e288df10f5459e330813b092145960ac91638fae1eae45487aaa2c307cc43988d70f8d457e0b28687032a457635f915b8f6a22144655159872a058c34483170d7e022e40188df11890226045800d0111455e2d491558d861b2439f51538772454a2f5c587063e018c13c45e78bd6149c2f351538ba602bc20c51458b461f768a287dc88bb18ac22e51518a1618ac230514f82e60d140d347e58a1611723c0c7810fc945363f1883f90f220fa89cd1390fcd452e390863d11ba452646f88aaa28f233c422483b8ede20ea8a2c8cf1129401e2de85bb200d450e46787e6a2831de4431513f8aea0f5a44bc5a30ee71dcc44b47fd8ef21ff241ec77310791df63be87eea27b17a489dc8452273233c44e47df91a21f7a425c6550b591df63be884aa26f1f7c46887e8a26b233c3ee480b8fba233c40551338ff644c646187eaa25f15dc2d1512d822a44ae440912991661e7a0bbc17702f6009a893c17902ea009a0b7c17102de009a892c0e90225234e03382788f0b204c46f88d2875b0e441d647838c1a1d4427f80e90446145443d88810f0a1e0c438879f1162131c08884250c750ad605382b50521448e0dd81bf0835430e2118427218544861dc911f8846109c86f4eab847a094a754ceab1d5200ac0178f3e9d533aac76080351d513aae016803300723aaa88ec2250755) (ReplayFast.packedGroup 6 0x117299bc0bf1f054cd62b485aea6670a248fa533182c2057c16b87fd0eed4c060d69300a65f06e40dd8026a6030e24980532d82c606523e5d1290f95214e4398852a65722ac31d4783836e1b843c153298bd24c9e3cc88a4a64b0a441515323896a0222990c749070e4b1a34dc69b0e7d4c7e1fb931d8c2e111a335c66b0e7d4c6e30b82aea633168c98bc7730fa54c5601b80c8a627174414853118eda1f44755530f81d218348f6530d835a0e140ef52b387164aca985d28302214c268949306a59f0e24967530781d20442982c38b25b94c0e13e91e6a6031b6c1b852ff8e924bf61d6870b117a208a97dc85911254be6435849ca5ef01cc08952f5a51618ea979c22300e64bc628b9253032949b63a8926d24b14b0e3a992c2a5df07b496352ed9d564bae3ed8838a52b01cc94a52e9840e069a973c6e107ee131a972c3ab25220652971d127065d4b8619981a6a5bf03d422452dd842e482a96dc6f309a14b662fb854ea5af03540668026a5ab0f24969c69125a305b424e52cf8db606b41c98747043213f443d887d10261eec45e837106de07740ef870b0e12466404985bd0cc604e405f85e5113a450c3fc8889050a0b5c3478615111d4b360b9832ca59703ac22483ef0c794b2607492c7875a4a9408852c58c1a4b0e95492990c754b063dd87c6a57f1c2c3e1c7c311b549de0ef927702214af60b9832ea577016c8e051b7a36e077a95cc58723814ade0d28088a56b05940ca52b38e920eb2958c60b088d4abe2c883e6a55b080409851c78db2131a43bc55f24ae463c2f447b78432471a205c40b016118fe3db88768c7318fc38a8638a557086428b52a9842e4a9e3a983aca54b1e8441452a38eaa0eb2950c04104b9471e92c91c703bd4a4e9498112a53f44a4089529d916218f294dc1df238e145a94cc82b116d4a5e020925ea52b0454949d1291102145a948c7b510514a3e1fb83c921e90fce1e483f2a51b4924042528b8a2e4a268d488b4a50f46cc942c7a302254a0e428879aa5030b14044527f825a022293ec617056149ee2c39204a4f3077c08a9277a2521efa93ad141106949ce36c84c4a4e3056400480c8a4df145c936c70b24d722f443e5269a4b2499e8958112a4cb0eac4149263a352145a930c8370f99497e2b4825ca493015c02c820ea4371dec3e652018ace16aa896d12d24b147e60f98892a3db044431d87a38f4622da8f2c61f08bd476e00b8080a37b158492151b58c3e19628d6c6d911a146960758112a33f1d1c28b519d916218ea40dc81b110d4666384855b0e15059e1cd8166a32715848c9516b89fa45aa8b6c39d23f10c3e11f830ea2b300bc8cc51258ac645d288ec3912359301619c915897070e6c92448e9884e47b2473c0311809239690d89b28afb0e5c2be48e3873e4802470d21d1705237e1c891e491af08f48d248d58b82476a468c4ff2369233e01c916c9193158c75548c3847a4672459c3b92379221601d919e849f08f412743af87220eba157c397055d0a0e1208282850f0904143428584820a1243cc22122490c5e1ca831684d308fc1344267847e099a135c23f04d50ac61cb82b0855b0e5c1564313872a0c4a16cc24305b121d61c8911c87570e441d543a987220ea21d3c391074d20b601d83be898f13fc26344478a06111a3e4c82d0f9120ae416882a903720b440d4809905a20223fbc82d0fed1ede41687b68f4720b43d141f3910a07ca3e0c8850f8121664428858903f221443a47a1910a1e823dac8850f69002e40f800a8fb7207c3ed4799903e1e623c7c81f0f1d200640f88008ef721e43bd479790f21e5a432c87910c922c645988b090af22cc42b47f391661fca435c8c910d5210e4648842917b235c46a487391ae21ca427c8d7109d205646b8814911f237c447477f91be1dfa438c8df10e121a646f886890a3237c428481391be204a401c8df100522a645488bc903b22a440e481191522042424c8c310911e4e46187928c33234430c480d91a22032444c8cf11111db6467876c90bb233c42e472191ca1c8246ec8e90e41229e47087209127239c390489191c61c82447c8dd0e41186645386188a67223c299488d911a14ca445c88b0a65222644485328f9f224c29947cd912214ca0f9c7cd03e51f2e3e581f28f931f3c0f947c58f9207ca3bfc7c503e5002e3bf800a8ef71dec00547778eee002a3bac77500151dc63b8800a8edb1db40054257847a156c12b436f87260dba1b8c39306e1131627f84c48937140424d449d8a021272222c5030889112628184488a1f13f4287451189fa144292ec2250a25489e1cd9226876b0e641da5205848e48128fec39b23f9496e1a78666a4b3088c28a51a78eaa469a8f5c5c123d509c607f8270a39b0ee48e651cf8772473a8d8c3b92361495e2af9186a37f0ee48df42bb873e0aea12ec24504b911862858460883b0ee420e44178772105a20ac3b90829116e285845a88b3142c22c445f8a16117a195c39d06550cbe1ce832e86630e74198438387360e0a1bec39b06f90dee1cd837a84f3091c13c4275848e09d213dc24704f50ad612482b485d3092c17442ed84960bb2139c24704e50f9e1db83e6894b14242524329873a0ca2196c39d06590bc612582f085d7092c17542ef84960bba148c24905210f961db83e487c30edc1f043e3876e)) (q (ReplayFast.packedGroup 6 0x35746c283650cc6375c0a28d749baf0e6c1cf82911aa2090c16c87ff107e1dec1eb809d087e10646b44487806209ec9e482d319be0e6c1cf839d04ea14fc1398017052215bc0239427287237ec6eb8241078620bc41d83d707b210fc20c8dff0b820274444876d090e3802a1fc20903f6069aa1ec031107220c43c7877300f60ce48f847e78fce0f0266fc3eb07e2337a169c2d3053a3a5a169d439052637a4120827b1ca64f2467883ed009e00c41ce839f0b7a09cc13a9427002e14fc2b78e0505a6399c20c843f07ae20f444586691d1150e62ab85611d394f969f2941d8aae15946d553e5965e4f94a0e93c9287150ee40287c4a87309ec7298cf107da013c01e839d073e09cc13a9427002e14fc2b78e0507360e7c1488de91d5638dc3e88365228620ec8f583d71cce10fc20c54258a7e180aa0ecb2f284a2cbca0e93e4a86f4f245975433a2b606429f2cdab27ca50caa1ac62f0b4150ce13d8d9707d650bea139433285e3642a19c39d073223841af8d92a7cb09ec6cb8dab07d61a9c9e48cc3284e00c46c883c31b6620d433193e4a8631cac39c86d0a79f4f3c5ac542f9a9250b60c0923ca85300f4a148eaaa8574c5c2cf54298fa61dcc9f5542787360e741cf827300320bc42a08274a84b09ec61ac3eb07e230d2051c0a30521508e04980c4a8431464240541f8ee6168261ad3c919bd0b4e2de824307360e74210809d078220bc444876d05aa0b4c61a541d807a3622985c03107de1f6441b91d1084e10842ba83ef009e1f443ec87d310761e343b9913f00f601e42d0821b01d618c4985541b87360e7ca0cc5d3015e0a42a0bc02f118550562de8888a8274bb459754118b821002931c53f0831201e9c99263100d503e09d8661091d4c662ac93191185503621f81070c5e11eaa04c8650fb14f763bd87d884f70e741cf859100ce09ea976c39d073e47da6a6c5c723612cbe5978d4c9ba3020c6e7c01701c1372697683c49b8b195423b4dbd8896454a6c4d33d1d550f4e2ba83d29a2301741f34b2fa81e37143eb88a9165e362401c87d90f5a05649ee8dd11a22502433e838b1b79371659793b71b1134466de8dd1165e3624a068dc90ab2353401c8eab0fae22a43ec87ad281237148b781d9224a344414f8dce8cef1f5c4548676a81b2cbc6c48565281a3742a07c13b1b8950365978d891a9a00e475587d711521f643d6859507360e741cc94091b7a37148b788d70cfa19ec3808389180a30caa05c5c70c0550263308dc4a80f227c2f15405849e2c6c06254038002000c143913305b150063fb88dc965f0a6c59753ff82ae48ec33d4b2f9a9a34440fd8203053a36f40f281d927fe36f46e787330e560e646e887110e0a2cba9ffcdbd0e660e6c3958af5070e1c4458353fd8e0a0d945cb53fb870a30429fcc09301914fde1b293f58b7a30729f9c36505b12c6e3c987d4961f2c44587838716354fc61f7857527df013c1ec53ed80724f6a9f5c3eb0aea47c29ccc03d27314fa62c283e6a7cf19a40a2848ea7cb22a433d53e38cf64f8645487d6a7bf0e6c1ce82eb05d214e4008825ca7bb15846e853db82ae1eac3eb8eaaa7b3198c33d53d78ac6198c9eac67b27a723043ed8eaaa7a30e7c1cc812d0caa0b329e7caab066a2d729e6c4b706ad4f2e19b8b5ca7930e741cf93c780b609ca9e2c60d0c75479623691e4a7870e4c36d888ea783304c1c38c0aa77f200c41053bd8ea64b1e11092c6877b00f497683bc8cd719b433553bb8db61c2a9dcc51908f14ede01c824ea76b02fc10a81dea7671a1c35b531d81ea4c729d8d1410a654da6054809f0879215e11180eb26d2145a38ac0eb10da21a442b887b08921c549cf53af80f646568ca8eaaa75b087c9d5c1910f6621fc28b526b8e8e49aa9d4c07f00fa009a952d2a5075d4e9e0d686db06dd4e963508330a7471d549cf53a184464cfa9cfc2230a2d4e760b2868709354e6e16782fca73315941e152bf87124afa404c809110d4e5e893802705ba0cb29cac219035e4a6a9c4c33927114e4e19c81630d120c5a9c8c59b17b5467646281ad07121b6c8ce538f8b362f929c6c17d09494e2e10f8194a713058c9c25387837207929c2c74d25e3087c97852fd8e921b6497e5383873606f41075381837a0e029bfc07326594df6315810308bd102e07e840aa6a70dc4995c81510454a8e9a983c0a4df0894951519d90260dc232ec5e10e8a08648cf919d24dd16ce2b083bd106a20cc454889f0cea14bc32e865f0bd2223c99545b18b6214d42d951b7842a1e843e091b6a6f702fc10a9379a33e4dde8958110a6eb1f2c088529384464a4a8b4c4fd02ca45a29b9c04d04d14dc60398194a6df07ac1b8536d8432467a9b5c6d90e154da6223936190ae2202935c51724d61c22937c74724dd4be69b0819490ab4be442a53678f92216a9b2c2ef06594d8e94181128f871f0c0ef52bf835a1b6c95f81dea6c31ecc3e252c1a58207728cec8810e3646729afc39310261dfc1b7815d059e0cb29aec1b106dd4d6e06293598f3220e29abc287009a4d563bd87eea6a7168c9a8c77310610a3e378828f07014d3e9358516a69b03d413e931aa6971ecc41283aea69321ac43f530ba616111a9a3c87310f94d1611381e4a6870eb49a0c1df0f8220a299fc0eb02214cf697583c2a6771784987533987ea) (q (ReplayFast.packedGroup 6 0x46c46cd4ca7853e36b2564c29f0e2118fe31f8ac90cbe329c14d8d04994f1cac2eb87330e22329c14d813b0cc207ec1018d1d03ca355c45c88bf10ba20dc2489173097a107c27c85191a59329e14d8d3095930a7414d8d3c919744d4133465f8ac2062c6d9863f8536350a0c5c5650c7e062c5648d430c7e062c5648d051a6204ec653803d07360e741cc86611d56232c3ec87d70f5a22a40ab81590cf619f4109865e959333ac5648e891d3a04ec659803d1d56232c3ec87ad106e055c0ac9173030206340e6841f1ba233c2564cac90d4e38549f28d75083e00f475587d90f5a055c0ac8181039a374467f818d0d9e387270ac27b047e0e7c1cc88cf0fae22a4166867b0caa19847394d7584f608fc6ba917310721f6c4674d75807a0e7c1cc83c51066227c14f82cd052a3a8c31791831bdd2b2601e824d073a0e646ba8e8d1d561f643d6883722e63a4c0e6916f02b638540c082ff15913a4e20f824d07360e7472682ff05d13a3601e839b073a4f9475587d90f5a20dc0ac83c5039a107c7268d4d05e1374601f8dd09c9b004400f80e09c630f148bd85e49aeb00f41ce83991aea4f947184d7587360e746ba865b05e204cc01e839d073238c61af818127b535d601e839d07320d7c0c088d71c620a7c746912527c2095a6a6c5390a8216ba675cd75007a357475587d71152361433091251a9930ce3ec88370789062e0c58e931a09062e13d9175020e00f475587d90fae1eb43c688a91c9a4f240c5827b007a041c75587d90f1a393408f8cfe83170e6c1ce8399023e33ac09d866122de055c33d867d0316197e19c833b0cbe0e24619465f859e0e6c1ce839906720cec61981ad03be1ee4409836f274e197c33e53c9807a3aac3ec87d711521eb41ce83991a6204ec0ab81811a86198490e867aa2eb00f431f9175194e34c468288cb1a8545d601e8e9322ea4f240938e72a7933aac3e8885d0276232c3308501091d45d60938e829d27049c6b748cb9d56198409d827b047e0e3c3e887d90fae21743d688a9091e12448b781570cf619f434381650db206bc10987430d7e457c465804d103e07cc3b68099098d3936026818d00e9358e2de85e9071247aa6abc66122e9028e1cd839f0145348e359867a8c7f18fc682803d1a4632f49e488e69a4736146ba86611a45353614f8d7e9a4700fc01e88c30fb21f5c41b88a9078619ec1f586b31ade358c6ab812100ba32de0d280828c7f00f413d8577047e0e6c1ce88c30fa21f643eb87ad106e22a46a6917311ce0f0c1f58cb70c7e33ac7398e4d007e048402e8083030206940ab8e1502661acc178865b0cf518fe42e813b0cc245bc0ab8889091e124433d867d042605941fc86d911a21acc31f8194996f217413d823f1a6232dc6968d230276198402e8889091e124424983f907c6112c6944d4d9a86353414a8dee9a9b00f44618d4d1d25504e09094209a9b1f6441b87ad04f615dc1cd839d027605641e288e7039a107c6a682f10022007c0708127023e339a6a6c65b04f608fc3e887d910ba222441b84910b7a17041e284bd1d4639bc20f8d4c8b930e6c1cf85c901454f2641c8c358fb6230a597c7db04a116ce12882d3a31e179213dd413285a504c2d993c90ab20b4c20f8b2f04f61f6441b8c35078150b62d988c32791504e01e85b2a7932cbc9e49412a84f03641665413a84e504c2d9824d2839509ea0985b319e200bc75587d9106e16cc01782d3083e51041e04e538b7a16ec6f4941b1ccd16ce59793c90b66509c729540386ca500aa13c29b286e50b42d94e53806200dc65b4dd78aea168269bd3f719bf1fbc3cb93f88b67504c169841f165e09ec9e485b31ca636ac67883ed287247441499427053a0a6c4178de91c0a3a5c71b8d3722864fda2d9cb2f27920b4c20f827b07360e741cf83990aae337c1e088390f3209cc13a8047002e14fc2b78291285e0a7414d94430c5e0b340839445284634f43188633196e50f41cf829b05a6107c1e088390f320e6431782cd020e508c68e829d1a7a375c3538ca705a6107c1c78d430e0a16caa22c557078220e43cc8d171bb6032c0ec8d50a8870e7c597839d04ea15bc13d93c919be155c169841f283f0f04a0f88309baf2cbc14d829d284e0b4c20f83c1105e450c6eb8d051afe35749fb8d549baf0904597839f073a09cc023942705a6107c1e088390f32510c09c800b0126346c1ce83991bae0d7aa21cd191bee07649fc542f87360e7c597839d04ea14fc1398017052215bc2ab82d3083e09ec9e48cdf078220c43b988390f323634a21862f0b3a1a9ca175443883e0e7c1cc82cd020e0364a118d0aa87b20c43b988390f1e0e741cc943d00f647c419d8b72a883504c597827b07e20fb47294e4987da3922169cb2f25da0b4aa16c03d0062330a9f9c54705214f9609d8e929bff1a9c33d448780620f0c8e9807885a72cbc9f282d328724f2413d8247073a0e7c9229427090e334466f8cbd19fe00ec09c8dff1baf06049094487873e0e74a138247248a0b4ca1c93c904f6337c01884871bae37fc9f986691d254fce1cd839f073a09d429f8273002e0a441e1882f0ff236146f78e4302724fca6ffc39d0732198c17c835f0d4e490a6ebc18104f64f2466f839f073a09d41398017008e375c91e8d629baf00c41cd853f073e0a442b7942d1aa2) (ReplayFast.packedGroup 6 0x142428583f107c6017466040f390621dcc41791350b461a0c4498859089203cc07a8266a5f710d46b945bf8f2a142c2848d6707d2353ca368ca909f651ac66084231b0e1554026802b012a0fc41e0882f106244d48a3877304d2099c20183ff0b46168434480f50c1a16fc35792fb089151b6284850b0aee15d46a783e91acd4d9e9b38446879f12141e7876ca8d714242859342a89303ac949542f80b6021a6eac5090a1637541f48e5e9d4304b423f4e8b8a0a142c24385a1020e18bc23e4e7ba51218ea734c8390f32032272ac431285d37fe9fc935923d1372e283850b085e473a6bec6b71a77231c4484cf58866473a1ebc0550afe0f5a460c661247645ba3cacea10ac21e540c085050a123a2c3308dff1afa395420f94491cd234ec67a8e8b02763a8433080310ac222e445f88c110ba20dc24883c307f60fb46e54d3b9caa107ca248e691cf6142c28284231a7651a60908478a8cf049c23c545fa2821ddaa2cc7751092300272ad4591d4215841e2883511523a2c330945f0cf5372e6e58e54a8cb087ca31c74d28c3145c90f86bea8bf141428487950302517635384baa8b7059410f874727551e563ca88390f5e35f401d945aa3bb1d348b54dcb8a12142c1f483e31b96011c11f800a9d3701748ee47958f2a3a6c734842123d2516601d8d7ca8a701343b647958f2a514c69d47798ef220d271cc42307891e56a2c8d7d1c721e52a2dce8b0276055aa2cce9b084639a271cc1d91c711e560198e9b1cd2025406487950f56056a74dce8b0a16141c74d8d3b239e10bc73d4e9b9d3635f2a2bc0b305455156283850b22fb02bc2e9841c9d3745f474d942f085a39ea8bed17d289700cc09d944b11d145f60e6945728aa45f2a2bc5050a0e1bdc27c9455885639ea2e4c13b092f00ec8b984958b9220e2220c497092a110c22091f89bff37fc25d40ef81de03cc3b65453853e3a6a6e4c03d1b9151460ab923ba47619f28bec5070a16473c20a942f1a7616d474d855d289245f4474531b81ea4c6aa27c219289b510428b544b91a6054aa24c5070a16473ca178d3b084e3a6aa23c7530c160884a22d29d075d510e3a8925928834a2431e543d8eaa447294ed29d104d369e3318139078620bc41c88350ff21ebc6d354398ad64a82a1bc2c506c1345669383e91a2950be283850b285b171c20a534380ba0f8a977c0bf042a1d141c592ef2685504e34381650e9e0cec1d788250f6621ac4638195281b12741f786bea7cb1bcc0e48380a79316ec718c55d1c614e3690f8516a55f019c95751918eb246429b9c1390cc6055c8f0d1e105b14ab60fa92aca643015413353118d9e16ba8bac2b3238144f62c283e49d4705643d587949d2721743d24e8d8e6a1962744c1d922dd38760ec8e15a2ca3aaa704c5c7083138062e9841a9bef146423b4d918b7610946008143281a17920a1c095084a0312048c14301221db26aec1a3033a083a600c0950b7630026aac57507de013c1eb4d519aae076445f87ad22dd341618c8278996b1ba43884c118aee4dca604c57507de168a603c7df0ee13006212840097cf0c6417645c98f5e055a289c42707810e3e39687250e210d6e351938c861b14dc29a844b07ca098e00b841884c302542dd8425227a1002076c0a30316159401e82fd1a0a03b47048eab0fb21f5c3d688a91bee35541308e0122de19846c8426187362d6a076c565007a09ec1cd838f073e0e641ad8d851c8632d409c8eab0fa21f643ed87ad02b207340ea81d118020c341318c0917ce0e2c1308c1101da139c3e48c0d110e144a131c1cd18020d941318dee86b70e6c1ad8d5d0b92301c6a8435b8cc6159401e827b073a0e6409c8e151d561f443ec87d70ff21eb445482d702ae19ec18181810d4e0d6c7074e158272198c2b2803d1c2a3aaa682c565007a34646828d1d1a8604e475586631c2b1f443ec87d70ff21eb46d3c8a91b2f0b644428d91871219f26c6c56504a135fe2108d3c9aeb4acc3bf88209a93085c9a14d31918e1ef2130c565007a08fc13093108f9f10842dd85e884c709ec11f839b073e0e64168838517d2098c13087cf0eda16d404682909867002416c45c98aca00f4a0d85c91ad235fc75584211865342e21b941297db20ac46640a38316364468582fd1b2a0e6c6988d95283617240518d9b1b5a16d46d984210aba198c5f64d319b1a301e1b28b5a97db09ec11f87330e560e741cf87050e222fb48c48263180d228645488a099e30b6440087ce99d71d3c35d88cd194f20ac1d74c038e9e0eba600c39b073a0e646008c03070a2c323c0c0e90cbf0884990463f8f0220e20c5c18b0c7e197c6d94865824e038232fc18b0c7e342c653818b0c7e369c32f8d0b10ca35241cd839d05e204cc00c8ceb1aae3652675c661117222fc454885d091e124c6788ceb194d33c613d823f0b6a14fc29983e70afe365a45dc76d0f49219665385470146363429c85411b4e198413d823f0b7a21940018d950e0a19f467888b9117620dc444889f078a15fc2f1841f0842365c3178da11b36049c659c44b08f521962a380a31b1a16f429c85411b4e19846ca87050cfa33c445d8865113e12448c684bd083e32ca675c661106e33ac20f917299e309ec11f88a3117e1f342f186750aee18bc35385a91b5533ae4328837092245cc25e8cb38842)))) (q (q (ReplayFast.packedGroup 6 0x521e331813905b1521609c82d6a90714e429a83191a0a006417845b38abe16ca8b4c21f22d14a5610d9294a2ff15748bf4d238aaa348a71cc03b1c7135462ad8d50a79310849e4530b8aba4c2aa14c55728514dfe10d937ea58b1d4c96252c984424b22a36c58128d946060a491809bab088c6ea548180723aaa9d3c0371c7134562ab8d14a3230e6c8c84e8980663a223e7c55d0f9d4c7e07a931ea5cf06dc97352b384424c1a92dc223241549161229244a3cb0e249d34a0d842e4aca46ac24111a9233e11e88ce90eb1d5443a49ff81f247924b7c75d24b52556506895513fe0e144b74955870e0e2c4aa4a0d93da28341c489588f97155c3e54dc98aca3722a3fc0930b7a0a12a3ec5810b061cfa8bac58722e951ee3448314a8f30a249f254778a2e4d842244125886e007c008812503c60382a3ac5430a7616a2a39c59b135551c603283e2a8df172c20e546d8b86159c2a7546b8b120f92a34c061041d4f6e07584449e3f47c478f530d868e09d2965c3eb2041490e87d83eb222d48162bb8266a3e30fc41f690f69e3f3cbc1f58f1ea30308141018e9b8cd60bba72dc50b01f2083a70ec21d0321250612383b70b22471249fc93f1282153a70ac2170442087452b4e03870a2c5a6fec60b01d620a441387a110b222c496581129bc7188c2a74dd581d24ddc92c4dcb81d6182c2244dc78856370605684cb083536fe11591b89b77182ca214db9843207726c4c21726190b5e33182d69a2b0fac9284ccb8a0a142c65bc12708fd166609d81391c0513ee01c8e14898321a44624081807e016c08f808087d3073437b84f882a714242608ccb11ce20c43b988390f5e165427d844326a21664016850507d2054c0c08d1509750fa627d84430b2a4d4465b81d907d134562608ccb07e20c4c35391f088871424285844289f7165402985990982332c01785591d561f5c45485050a124f6c0c084bb0d4e375427d867a996f14242858dbe898351ac725812d28d6392c6e0805b098214fc28285070a1611fc23c862f083e19440428e5b001e00a420e93c91c8d32b601c8e1c8b3304ec6e344fb8cc2371a260c5951d36370402d84c10b3232b46e38dbb09f636649a880411baa1acc330813b0aae00ec33d88bf010e1eb48c044fb8ab23a6c01e8eab0fb220dc27d8d151c7223a47238e551cb513ee01e85591d36141428583c5083e51a472544c19d36370402d820b0e6e0b3c260832d04f1130674d8dc1240a4aec26084fb1b3132c601f811f010913066c480390ab20a946e08cb11a2a0acc6f180931d561f448a187f9050a14bc2604cb1807e370402d811f196d32b674d946c91230c6417680191a091666284850b1b710c4e2ba857706263752260c301063237f409c82d68627362401d85750aee372c2b785090a161664260831307e20f8466584fb9b820694020942e8627362401d8599098215d42bb8dcb0ae615c4292852d0ade142428592430d5e0c4c1f08dc087d30a6c68a431380760f0c41a88a90cfa490c1998cad0a1213ec28583e9196222444028e251bfa0c4c179831916b1389601d83c3105e1fe409c82d72726484a658c50b0a120fa437d8e24995b14242858cb107d232b22ccc5250b3136262ca80528b333624292852d0b324f52a36cdc100b634126dfce2507d236fa6dccdfd07d236e26e3c5090a16371c1f48e509b971ca439b85950da2372ca0ac5050a12481c25d4dcb8e52141428487370b2a372c36884ba9b9715d4a358e5128da00ec09d85771b7606040ab87ad117e3754292852d1a45332e284850b19c20fa46654dbb8a12142c70883e91b753456284850b1a29362e89a87868983142428584c09adb1e3c420405380a634246b6829f1b0535b60298d091b961e546c593511a9608f46b68d87282a1e54a3685590f9a20dc01e8421078135b62dd85bd1aa735b4a2a8d529b9735b46e58d72a82b19846bc53518536014c684512d844644b2930c2410aa65052678c1450cd233c2029c0531caa014ca2a87951b06154ca368d53048216f46bc92611b0d4bee9a891f0a4c3198493088e89d17198433d4e69809a45626c5d46f07d6359a6a7c8390f32508a654c7970fb23aaa642c14505b1283e73483c48f970fc48e847038aee013413346dd87e20fac725946b19d119d60968478898315dc2ba84439b160fa46cc43cfa3564972079d3590781014e6b680f31ae619d421a8d79006e1e542ab842307d60f044179147012a360c2dd8403098251b441c8799180232a40628053079e08f41208d4b0526354a029c0370f2a155c21183eb078220bc8a38c01088620e43cc883b012a13ec1ec804f00a6032410a87cb022519d601b87950aae108c1f583c110621dcc41a88a910721e6404a946d0a0a141c2858d871af2198436e859d0cea18bc37b847d09f2041c0e680c28dbb00dc2ab842307d60f04417883b012a51b428386a70d6635642df8cc1009e35541ec8c85141e0f3a2dfc5050a12069425d44898eda122444440f38f2a359ca378d6d084600dc2ab850b0a120fa46a7946d078a20c43b980f309e251ac660804d1d1635ca079cd6d084600dc3ca8557078a20bc8a388371ace51bc2df850b0a120fa46a7823f28da32a427d8d6125f6360c2dd8c010f9a45fc9e486dd0e0618c407952fb8a0e14140fe82050166079497d84f8a8df) (ReplayFast.packedGroup 6 0x5582aa5d5532a951af63a786bd075d510628a859b2881565e2cd863c9417089410e8ae0926b24d45054db9835e36e2ab0c753075d0ef62b283bc926b558419d8934ab2b1d4c31d5593a9ee4a2694486389f1b0fb47c655918496378aac7c75125e918de3a98636ab1b101c22d4c5fa5324a9a59ec1f7040e04c2552d553043a085c5524b23967a0e1c1c58b22967b317c1c28b3cab17036421e558985124e02ac3c53905dd206e9b6881b260156160e184d09417282c4a55583884642faac0c1ff040e02c40b7473b8b96113420a45cd8e7a1cec2e682912ab6029c107557f844602fc94d46bd97da1af2abec05504d155ee2f093ba8f0b1e1498055798e5e1cd4171866e98fb1d3c63e5577807e0382531c21d0426298aabac5c30c0555ce1128516aae317f42a7556f917a1c1aab6c5f9032d51863a6868728c13c361f68f0caacf1a1cab350fba1f60fb4799553d85b654f41bf556b8d120cdca6054eb80aa53aaab4c03f010551de3a39476aacf088ca3143df87be01a2a6dc74d00e64bcc0f794daaacb004c01080e09b9f00346e74c858cc63212973c50325cd558e1f58dd6aac324d419b892e98fb1d0c63e4a0b94160cd44f4555f85be0bdaaaed0cf084e3deaaadc0ab2aa153d62f094f498b31d3c1d54c4f89a646c259ccb2d189e0e2463e4b2198b22ce41c38b2098b354241c28c58963f0e1c58f555981f2116a607cc0f183531ee3a6874f18f553063a794c0aaaf03dc0345555809e4562aa9c2250432087c55155518b9a0a42aa7d30b282d55362c483e0aa9314d4aa44c3f82ca058c61f554b95ba084c596550b8ace542aaa4c5370c59303e58c8385181d551e2e58418aa8b028404f820eaa8700340078104aa8301841f254f38d0e0f24a79849caa7f4a24a7b51fd85b647f4a9ec1ff065954ee3a1851691bf0cec46f47858f0a4eeaa9cc1af22d554de0fb832caa6b21bc4144d8b8a32439a403c21f2a3e21fc463874d02c6201c6c59388a9430b8ca5049d589b6072a49ac93506722752a95c3c92a56145aa99c5810b5954ae9b092dea81b0d14a9550298a82151c31648df82ca1a1c10e874f0716237c814882510d6231ca06543382c61a24a1954cd865a0cac0bc91c08f8b53343e24cf1848633c2a98c24704960caa90fd21f0d79533e109851710fe21f43d987bb299e0642a85c5810b51465e0179197282d378e3138de28987130c22354938436542a929d253031d437ea4990deaa5f02cc0ed552d82da52a242ac8552a01362e6c580c6aa570b7c96646e18dc206dc262502387da408a42ac68710d2231435f47138abe3aaa360c0eb10a91af636087130d7954a634386bea6cf1d1c28752e787ee4d9a429d2e710a64c7aa93c0f510ab05b442a5525902a1f1a9a7d34f277552b619d94ac90ab0f243488854aa470d6c25d52f18e8e4bc2a90c3f9111142de86383eb216d542e039950aa86750cc35d551f8e9a145aa8ec2db22f1546e1f89070a75705f41984d8b9b164eaa916d22d0a2d54661a586d0aa2f087c10d8a7caa2b1d345f0548b8ea2522a6b6c04f27e235b403c55139f361acc7cf549f8b36527aa88ceb907e23e6aa87c2db05f9215642a8448aa1b4b2c816550b82ca54043d8c7b1032954261c58874a70b1acc9c25507843e456a7bec16306723df4063549d8e965272a82c3eb20d1540e0b192f0aa030594a7e478982c651ea3b8c7890ee153fe2cd822522b553f61e494fb8d0e1272a7cc21f100d53de3a8850ea9eb166c8ad54f383de1122a78ced707e240b28cad19500e953be01e83c4a9bb537479854998d120ce435f515b8ea2526428b4f7da2b606527bbd0c31efa10847bb54ed8df2223aa75c57f07b553a621091e8a9cf04ec247548d885e5232a72c02f282e0fbc02791968f6b1ed40ca54e382fa0cba465c8cb0fa1538601780351d793e3e7d18ebd07de3e3aa6fc74d29b543f679c83ed21f9501ea0387d4a9bb0fb487c54db8446145c895810ca64315fc99054d99e0e0fb485b54d7a0d20fb477554d5a216108c7d154d3842e0e2c46f487390e6208a654c0351952508aa68c6cf0ad91f0e0d787c326d5079e36785b0832f1cbc39387108327065c0f38192a99f07ac0ee54cd900a51eaa65c4a5097553265d283371701531e3a79028a98b2af45d2833517014b9686783f11e1540a610e92e49eb33d642119028a9870164252537f80ce47028aec68922ba4dfa3eec5770e061f742d054c1a9820eaaa58d4b11dad53065f686be9e473c8c1f58f3aa97f019425083e6a4cb2f6c9328ba49b1700b46c554bd801e005c04354bb8d12058c8fc54b980b6016419854b78e9a52d610f8516a95f52bc76854b38c7e34528cdd17b23d144de89b8266907f1f8c41f919aa3b7003c8ed54b187da4082a57c3ed201d527e3a5949ea95b087493254ab87c23c7aa54c3c9093921d692e91ab10e949963aa9264a3f747ec03c54a7896611fa065c51908fd031e34486be8003032c00080c6a94700c4a5154a580ba44f2186c42b0619528e03c91d3a3a64742a50c1bd06fd34ee69d86bea93f1a24a4ec6350d7e526e46388aea93322044588634a92f10847c04f55884e10847aa5495884e3d5aa49c4231f0d22ee45d8158a923443c2118fa69b1701343818d8b00f1523e11481e4a91b11348df548b82ca4bc2a44c05d07c9)) (q (ReplayFast.packedGroup 6 0x16bab42c2b326fd232615f937e8b8300dc1ff88450781101601a88c8813b140c27f809d0b821012b41c09305095a06317859eacff1d7c32c567d8b7a501c467554188ae55028c9c3d31076464a1ffc50309fe0ffab3dc3c324ea122ab3cc041010d122e33084ff0a02122ab3bc8670fb6233ab3ac0a5004d59ce27f85010cc247a493a848aace30a6c6da43fd8a0613fc2dd83fc87a7140c28083d2acdf0a7475243ff812a0ffa246c4ff0a0204ec246566d853e3512b35c29b1a8959a68a1809b050e06c43b656678b76100a03cc02b00f159963ed9416a69314549a4849cacc71c142ad85e2a7db03d49f65661a54214d495d47c5826e04d409c87c4acbf010402d8084acbb50643f2565b873a1a6439f52d98bde4b62700c0af1c0159560339654acb3169c2d2854ea0471a5c3684ed59daa0fc4811565794d601cc55556558b220f9276aced907d63b52b29c53f0a6e16bab28c66b05d5593e2b193d4ac9b161c13c564ba3621bc42e98380a4fb03d493e5649871636e2b23c6950d26153ab22c3af03de20943d99370aae317c4ab856438ec60d446df45ed8ebe17b434986d08c77182c31d52a584424a92b20c3530b6153ee1a692bca54b4a94089528b82ca53ea8d9d28b23654dc610d9370ac7f1d2c9cf887f1102231c45886b72c7b1c7431e563b8042106ab1cc561110a198c91d4dff884e37fab1bc3e12a9a58d62c6873ea17b14d412e4f0d9e1a42f2b19c46326f958c62cd8b6aac5f091c15d562d80c20f8ab15c60d2b2d58a611083acac4f166c8d9562596364fe26fec2210ea637f41d655978e96565a9f6c617263a4fb415854018a060e5c30b940105615876305874b0b3618f445788b510d65872b11d2a5022158860b981a69fc73f8c7f9561f80723aac8b18150ac3b2164a795615ac2a1162b0dc60b2ba55866042805700ba117ab0bc3e12c2b0f9c03087e4ac27017404256118b9e1052a20c74b2881583e11783b4a23b1d3c88e560d8b4e16948e2560b82e60d829f6c8590fe9056e2b2813b27d905560ad800302a958262c285aca7bb4f74127544f8ea2513ab03c3f70c161d142f086d90c6a22d440f8859098e07b42235605870e2bd27f1c3eb1fc5580e5c48af9070a2e62625cb2918960e2463a4b3995ee2ea41c48b8696472c8c59c4c7f8ea21d1c63f55f5992631941c58b329aaf156c6ab4d5180663542146c28d2be940ce2b2903298fb1d3463e4a638436298a63dc74b18f5542e371920c8c831904a85478986721e2296fc61725bd503634e940ca9431bb4a5054e38d46538a9bfc59126fd52362e5948c8883140c220533182c64cc2a61c05d298556b632095ac95931cbc3938ac90e21580686484271ef12b2656495ce9a9f353c1e05253843e494a564c2c9159157fe0088019010d57f6aa882a295932b240cb55fb95f62e2c1c28b9aabf3172c20a537386ca4dcaa35c0ab06e605240e5401b8026006c0434ca780ba51aa316c5810c592b262738ac90666175c0d282c50c0a329a9f0c25127c219fa948c19525220e9aafbc05b2b7557d60e28380abe700ec01e8facabe3015413552418ac200ec920867e95930b242738ac8a9ef08d423591d6971f06bc0d68b8e9cf71d4473d94f6abdf0e1462a55cf853a0bfa2c5c58b04e930e60b28c388c6f18dcab055a183b234da564c72f0e4e1c4414e8ac8ab232dc41c28af2aaf32e645db833716e953fe5cc8bb706762aca75dd5cf2ac12b2617f872f0e4e1c4419982c50c0a175c5648353194f3aec5d18bdb157656543a9821d194e22da75dd43d15624bd45d24ac98c022b2423b82970bfa175c19982c52bde0d1427a86050bae53fc75d92272af25642a7fc98f136626b44c494ff134d3aee30295e31d764994ad055ef866618141af95e109ea57baaf0c2db244d2b265648605058a0ccc2eb95d50e5e0a5c95683812bde08b4ad695e12bc557be5528ebb9d765694ac795eda87a2e92ad4d5a9174957ae01b91bcabd31604af3c5690b59416e2dd85bd20b557969158bb2abc304c48eb95e11e3d578e5cc943d1765578607b946aabbf2ad45cd833516ed57765e18b9b066e2ddaaedc427265157665cd95d7a87a2efaaead2ad291d4a662c484510c5918de94c8636aba7573c95355d187e23ac2ae6cba316fe0cdc5ee5265844a086457b4ebbab9a499275aceb507d63aea87fc3f107da43faa09c21d2825573e94c9594a8230274a0855cdab9a563c58055cdab1e4b0c5d155cb84660ed2ae4c1d91181571e0b79228a67b36342b2803d267956f6ade835eab8b04ec909c561242540d62b09034ab871b3c2d555c1956a2f0c19d8b9a95931cbc3938ac8ab7f0bfcadec31905f940ce2ae8557206556ee2c591c0ab7340bc2109024ab6f15dc98c55b5806246f2ad9c4df039556c633086631df156be330867cab5b1604ad5c5670b5956a65c983851605569ea91835eab370e14acd54c9a9922f82ad2cba316020e145c8544d8ea25132647cc67287a323aad1cf0707e2431aad0cb7f17ba527c5ed551baa363baa8e1cf1307e2439222ac4552385567e01d91bca80b024ca02559d9636093aaa5c46723b14ca62de809326520312502c969140a0e144fc4aa5954a552a94ec753253a4aa298dd1cb2635566e0d68d48ab33085cab55433867250ca97ac751043e4bd2aa9c21d0676) (q (ReplayFast.packedGroup 6 0x5d624e0c3b713720d6c4e053098e8e249449692ab043207641628881261223eab9ec3b7133a0d6c4bf56a1876e1a1c344973caadf55bc43e526bad4249ac10f8924a5cf06bc973579f858a2622bcec38b2da55e6e1db83b92f3311dc240979781f21182bcac74925495e4e1c883972e7e270abc8c7530c795e3e305860d2f1b28a496a89c2a2b708648ad576381d603a4bb1578b89d225828adc60b22b55e26274896caf0f13a44ad42f5869e0bd29dfc34f0f3d0c569df8314af0b02fc6ea5783905e5dc2bc0c3f723595dfe10b81af03b95df601a96e2a6574cac8f2577b85860212bbcc2050e7d5dde199922111ca5dd634c832aa2670d9416c913323d54e9e8a3882f274d5dce0de837aaee315949d3576f872a0e4419e53fb858e2622587cb0f27f554e63a39538aedb18bc21f847e8a4b00d429242d38abe0b4c755576b8e8e4a6a4ddd73f13755da64ce83c913315d9e2dd84210bc95b5616d832b06521cb4b6a5765857e26eabb1c9bd25aa2872bb0c55d0bca45ec8e851d3a3a601eabafc425256155f62bf957caebb1cb43884a3986b628e2badc3ed1f155d664f5835b14755d5e1dc8659220a18844de5755925a4e244dc5753872a0e5c4dc52dba5b61182ba8c0e90223088c088574f876e0ee4b96537784464ddc28b574d8c1a39ea8b0d16109895d2e233955888b30edc1dc861f08d21162ba4c32104f15d1e4a186ef126127be1dc89ef0dde2852ba2c3b702c605944f18a3586b628d248ac8930d121a1c483835b1229243648f890d0b36244c00e8015076e11fc87b8f1f0792020c2558914ae875d0c5248751149d5d0e3a5874d14895d06111958eae7f0af44c4573d92a60d6c4b1573b8c16563ab9cc0bf26595cde16d82f6a29303ac21184272562452431d573587124eea934c22324d15cce894888124b15cc605f912ca5ab18acb98471587921c5496a5731876e0ee40818460ae5f0edc1dc861f08c15cb630f8458a2a3040c8a8572b85b65acab94c561226d17d634c832b0bea5332b90c5e12b1d202610f953b10121e227acd721177d3d567aa8f58961f0e2c58753fba7f62c3aa8ec3472a395c9e387870d0e7d1e161c487849c13112c7045725ae3a0cbab91d50915f15c8657d950917895c7e16d8360ae3b16343518d10ae370d24910522d843248b2b8cc387277539ae21384231cd54d865a2936117395c5e3ab86d0ae2b163434b8d10ae272d1496f8b9ca6c34d8496f4ca78c3e329a2e1c5c30b8a1cfa9c5c16306724e2ab88d50914c15c3e9f284f8ae1b17fc2f9854eae172e9c5ca838717c942fe21090beae13029c05485d4ad8b5b147cd535b91d200dc9ad5585ab0a13e2b83c09501895c1601d83c0ae07198c16c5701806e5bfe2ab8577283d5bf6538833714d95bee5d1833716fd502e0e8813702b130ce1b28c33050d1df6a08877d11a94b46218940a8f6305943d8928a88db03e430f846d0fc91a461fa869125a2126c1e384bf08c2181444751b38ea246caa8fc2232a3d48469088154a7571a8c9d552fb87e24bec3e54cdf99be4fd2b7cc22f2c415bde14982baadeb005c0078084ade7112ca3856f188f20b2423b56ef83020222b76c5cf0992106ab75c44b2ca95ba61aa82cc9b8b107c6e256e789925842b72c6550b615b8e330964eadc3112c1f256df8caa1202a7dc69929f55b7616d9234a877058ca1d8788a61f085405f930ea5530e14954549f8672527ab6dc3351d754cb60d6838903bd0d563b1835485af0cd499642658ff208fc331813911121db413282d68d37142434d53ff8cd60bc215bc5390c0507a6330813b27fd045615b91c0821f043c0f48114ac7b1d2c4128827118e22c4b1e86beadb30e540b187c8adaf19cc2ef8706adab07fc1bf56d38e9206bc6a456d187ee131a9b1c22101d64d8c6e553478d3a0cbc19882df06c1131e28b9347098d4d4e1c292a9035a4d4aa3bc61728ed55ee3a2957aad9f0134243c55707e2121a944d28924b15b3621a8602a6df4dbc18b56cb8686538ab63c60d28854d2e29f854705de533249dd6c71f3d24e649d8939004d064e0c9821d26955b2620f96b72d5d40962119024ad8f109c88c56c5884e4452b61c7352bee0cbab60c5c708355afe396837eab07560c7bc56bd8492091415156bb8aba155c2b0911aa06b155c81a56b9884e40ba58dc0351d562c6c06056b78a9214ec301562f849258bab5ac53f08355ace34c832cad634cbc0f256af8a324412603cc0704cd529622594a4ad5b00cc0ec80c8a4af157c1699256ad5715dc2d04a5d843a088452e56a982e60e7439f92bd06620d141bb9180aa4f185ca9356a7aae21c42b52c5bd0bd15a8e99393f8a7a70904049876ca62f4d6c8e85137a74e48fcad748cb8ac64f4cad745278cc21242292c0931196149c29291370509232e75588cb0fa214ac8a1828498131564a0b93171811232e4658eaaad430864935569fa4b246acab04629873e18a439f41c78b0a0f820e1c1c7038559d601f9674ad3b0d0c3cf569b83921bcc1bf435586aa199ab4cc5851a215a5e31383dd08bd070e0e18026ad2b08a48eb563bac76153ab49c7bb10462832b48c45908b61cd496dc20709491bbe0e492da8117526404587888dd71bac377854ead1f187c3f2568d81f2117ab3dc5612cf55a2e25485aead130174b3c56878b0a) (ReplayFast.packedGroup 6 0xeae25384e912c5061603980eb04360594a7e929f10d904de04c84e912e1026601283b7039a04dc525894d14aa084cbac84e5144e02644c4839106761d3c0c289230756294c2538a1b28ea28ec2cd915f10aa47c42358a30875711641618a3109a6272407a8a410c2e4b9a0c2ca270046005408380e1030a1164518894d1436524c2538a3a830b0ee4b644137804a04dc0c289451492288c262891b07a2270c2428a2901ea185c1d54485876e0ee4ba543d1898a246c3a182132e8a23dc96a973f14520e2c19d8485104a20a441187b30f82207c45e8e1d029a053c1618a452f1e0eac0f680ef0f220f448d6936b0286077a262d74504fe0eacbc78a45098a28a430b89c32e7e0e2c19d94c700e6285a262c4652e9d121619d94d287570eac1e8c4d914790eae3a182132e8a5e4c1db84ff0db206bc0f994bb1126278c3438a3484ff03ac074978c830b04dc2728994826f00940c2813713120e2c10b83b9094e09fc1e884c50bae5abc05981df035e0eac2698484898b0e2c10b84c525fa0eaa262c3b9098a27bc24286ef13fa237c4fa44c587161d2410b83b926d61f0c46c88db0166207c41596c92f02534c22c833b145d12164f78a3311be28fa1e8d69313110eae1dc974684ff009409b898907561eec411827e875700940c2813713121d241dc8d8901665abc2eb973511b620ac13fc8e529a5061609b898907161d2410b81cd128a292419d83ab1052208c3e088bd030a27e4b9c957b12360b245224185883e0ee41334137839a02645248743128a084c0e680990772107c27c86ef13f20e2409b82c7083e2914b5b85e122423e1a09bc41f039a008c00a80b301c24afc16585e11489026620f8023002a0ee416382c501c25b22012c3b90a1a04dc0e68025083e099c01289b7026e1d1c10c851710fa22f43dd898307124cb4b9a85d72241009601289b7026e1d1c10c851710fa1eec43d8813039a13f41dc8099030a5cfc4c483d111e626f450f83970dde27c41c486db265a479498081ad032249ac019866304fe4cc43bf9763058a243a1e8c4d9134107c61a182db05f106461c49230830b542419d8a2509b228fa04cc7470432145c443882b013228344c4409987425cfc0c8814f029a1b643a382190a2e21ec43881af098a46b443f886b09fa07c41e884852ea6061407181ef013203a407580e711de26e44df800b10121a4443393e6890b1d1c10c851710f6204c1a182f9059e0b6c8f28982830b08643a38517110e13f4b6c814f029a21fc463975311e245ac0b28161030a060c332848f10ce537c04a800a87a30b1448141f187425cfc4e3839703e203a4162892083e3086428b888709fa0edc8b596d902ca28e44f441918e8e086428b887d0f7659246dc973f13120e240c888f9138e27f4162892102ce0b1c52741918e8e086428b887d0f7636e41c4964913125cfc36c887f0f6607c41e8848502c60ce40c844858432145c47889b913a2059c16389e687a31d1c0d782190a2e21f43dd96492e7e36e436c898903e2076c05d887b10e246b404a8389098a22f443f886b0f660edc180835b058e0f440b2928b090612140c7806d021245ac1cb871f11de2714a21958f0ef65b5c2ba85bb0f990f4647a89f5146e059c4e041f183e20b14163891e83e31d1c28b91a909fa0edc1628905072e183448a4025936e04dc3a382190a2e21f43dd887b10e2009400e8023002a252c0f8893909b2250c36c81af235a184426288fb07a25924bcf43d192960f441c5979e87a31d1c10c929b006602541e846118e8e086428b887d0f7621ec43886d9035e46b42628611017602d41e896491b725cfc4c4892d0ce60e24498467391d6059c163894887a323ac3a382190a2e21f445e81cd027607640ab926b0e1646643d287a90ce216ec42e88890eda227c247868502d60f449a491848c231d1c10c851710fa1eec0d781cd272a076c1c5973f261226220f8c7470432145c43e87bb039a14341dc841f03e223ecb9c893104cf1bbc27c41f184320edc0f8893d25aa27fc496893712921834a7a41f18e8e086428b887d117a1eec43d887110a20ee4bc089430dde24c41c4932d2e6a55ec2128949263a0b0c4964137925626cc09b87b310fe52da09bc9b7076e04dc1ad850d097504de09b833912fd04de10f874709fa0edc28b887f10f6231c09b8871271606544a988f102ba07ac0f8816502be13cc26e89dd13b2277c25286d9238e49cc340888f07f2199435d86bf0ae2123c33993b0826f087c3a384fd100a04dc332826702c61a243c494992726064435d8243027215542bb804d005a45bc3d291350ff2222428b920512ae21ec30893c284cf1d1c09b866510d6254c27984dd13b2277c133813b005a05643d287ab10ba20d4247928b1a2a54a2332c6650ce21aea133c21f0e8e145c43d8871076e0ee40c8945b02ba07ac4ee91c7094a0fdc4eb873513b601cc23080f9120d04de402821f076e04dc0c881631fca0fb44eb4137843e1d1c27e802d0a2e21ec4438267026e05643d287f911da5e840db81b512ae23c43b6806f13ad255e34487892e061aea476c3b90dde13744ab88ed12a606cca29939284cf21c401683b924e65e8437784dd12ae5a844a993c30d7e1e24b6c9393055615c409c804904ce05643d687e2af43277ca4c83f114295d661db816502c6))))) (q (q (q (ReplayFast.packedGroup 6 0xee419980150a76150c34c82cb131208744d385ad13065c5c36b89b6858719cc19982cb0586269a165c3a10e150b0e10f83b705960c0433989890eaa26b4b9e898f13fe26640c282c312e90b2e165869113110b2e33982cb13591c2e00a89890ddf1d8c119c23323711b5e1c3920a8d230cd44bf46738ce60ccc34889890d770b1c481898f12ea26b410d807301d2044c894888124b21e7c4d346918ce648dc199801507420cd4166973d1206263c4ba897f092601cc26182072e5e2664bb492df250621e2339d2d52e7e0cd44cc973d1206263c1e4807326c60b044d64611896600522a6c80d0fa515261f8906a88e71d8c6df43b987720cd4239897e898b44ac43c44bf8bc239ea239c015066611cc4bd972b05b607fc5c1447387720e841b1847312f512161c881af1ae90ee619980152e7e26243b191b9046612141dc890301d225d2242c0150ec646e40fb923709850ee6199973f1312121400a87631b7e0ee4377879f12a25d4c25f8163134e0ee437789b72a72268225fc4bf13c5130e34c832e897f00544f589df2a7212a40b289dc890b00544c487630dd246e40fa8381052e1c4223ac03123a511ce91b898305b65dda236c6d70daa222a222c59b2d8d0eae24d81eb24e509fe3a6850e83671ba49064099a42a5242012c3850759008e3b8807a803b0874ab040159366008c00a84ab1339005626289a70046009426d83b7077215341ad8099002a24aca5b887b10a200740d9810708da11cc13f83ab296e21fc463874d07e252620d9d4b710fe231c4028887043e1d641db835b0e9a13f437b847502c60ce4a7c93ad047e013401684450f12526419c83b706b6142496a972f0c3e1524ba980e3041a1cfc34096d90d761f1433185550cfa22e43fc876d0366255a23ac9d700e6241a00ec025004613144d383b70a9a0d6c04c8015125652dc440912927120074483844525aa5d5443c93fa888b13c423c401d89b64e244ef94b710f621441dc846d08e600721d5c9df003b276c4ec931f057e270200ac53b0a8616bc26283b70a9a0ee4b488025013213c4317835b134e1d3401184db003a00541d58083088a3c7c43f887b126e28544eb8a131422231c42883390d1253e4a4c9389263e1aec2aa87dc8757007400a83b7020e121413fc937098652da04cc3b70a9a0d6c26289a70046009426d83b928ea09fcb4883ab020e1d34287874d09fa136c1db83b910fe21ec3d984c31e3e01ac04c8943125e11d44a4893d072a166c3059111220612fc447409989b60ee49c589df13ce276c04c84f113b1130e43d885110fe231c3a6893713ae284c0b1833929324e249d6802d100e35b496f43ab8e9a13f400e8015076e020c222890d1e3e21ec1118937143228541d589d7142621440b186890c1603ac3bf84c3111d15261db83b90e5a1cbc96d4445a96e547c47d427f876e15341ad84c5134e00942788481058a262449a943c813352dc43d885107ee4ac488181ef270a441a011c0990a92008c2228025096a136c51e891b04fe13d42788969144602fc0d7821524ee483416386e91409026604c80250a9212d422284f1090102660128549096a008c522978f2e865e4c26d8a3d0d0e14041dc8a1728ea166c8819111097e452a011c02509e21d34222802509b6184448b890f0a1e221c4158549096a263c04c89130dee008c00a84f501c223fc33982190eb217e4ba786550d2118464c7874d088a00942a484b50dee14ec0118543002a088c9cf88871056184427a80e10ce61d642fc85af0d23007400a86912e5e07e410382c71312021497091a68d230ee423c91052eae061450e4673876e0ee4a3a84811e3e490c0d290b72a261acc8819729222118462788024888b11142a484b5134d11162a4802512f61d3426d84f512de2b244c4957309e221fc43d886b10a218444ca89a10ce625844ad83f729fa0f240f784448ce706bc3a6957310f6214443f886b044a19ccb68931f0e3653ccbb24673959218445098ac90c221d34ab987f113e61ba415f920d137e28b42cd86658c1a513a308c3b707725e5a2a6c4c5097515262628493097513162738024890b021c78f4025804a25ea23ac54d0a7615242a183b70d0e1a2449f835b125d04de10f953a804b009425a813688b31834a204137826e26da0c2c6172a5504de4d380250956007400a8747030a089c26e89b313421b644c78459010a240c8a7939f12fe22044588137066e447222cc98f133a1a1c113847508b221ec2874459931e267434384fd003a0054428886908b225fc0b98345090a2664bb494f325be182c4ba977b135912161db83b925aa11b424295592d865e6a22cc869076e0ee41ca845888eb13f41db83b9229e25fc287839510fe21ec4358459911e54b43029797133106164a889a70e8e086428b8881116206141c5898f026e26ca0c2c9b3134e1d1c10c8517110222c44c7922b026f5cfc4c48975058e589c4d64099876e0ee421f83f7079211e487a4025804a269c04c83b7077204dc0c2845909d225b44ad896b0b36134c272851912ca2574aac960712c1116604c8185003a00541db9475010613a44ad83d18a323c7a1d5c391072e26ea0c2c185075613a447f43ab88b20edc1dc84e908ea13944b0895b12ba134c2538965251e258a0c2c18509d224920c2c4592f165e1c1d581852f11) (ReplayFast.packedGroup 6 0x21fa009c01309ce0bd2009c9a5055223f427e88eb058a08ec1408013120a092c12482f5244e0fdc1cb89fb123a0d9c1b280e9139e197c4b78a4d2876251a154c8eb058a09241fb824505520a8c0598dd512010aa61fb860d11fa175cac7423b8026092c12482f5244e243411d894e8503092c12482f5244e0fdc1cb82470ee20aa414082c70592274c4ac891b12164eac0748a011396241c1a28347126628240b291dc85531dc44f08a0305522732140c7710502279450389cf05530d0c48342818ee2261c00989050496092417a9227058a25f41258247275623fc480875107ee0e5c0748981133624a41b3916884770e144c04013855225f4125824905ea489c4c0890505ea1bdc1fb824b048a08ec12382490502240c81d900105a2004c3068615135617e416482a3209255942af841f2311004e1258247120640ec482836d06d60fdc14089a511fa13f41cb882300260ac43fa831103e61d3436b8163060a0b1c499903f088e272a188c7f50fe607cc18887208027269447e82f507ee03a400985d70bf2243cac7891c921f0b144884013848e091480082f50dee41242af80130bd2219645280218fb63632009c24504920a8c01082470026107c4329044920724141fb89a5054e243c1fb88fd05ea0e5c16282c7129e26ac48081ad1206058c494896f12f12436163898691fb0894111821912b20b1447e46d78eaa1d343a88a07149a197c4e742a984920fdc122890d122e280c4b382a912320b24521860d0ea61b5c05982a30bae4b0a36bc24b04920bd4913959b13ed0aa648b890d1406259c48f8a210496092417a922713ee24141fb8245048e041c05f95651eba0a8c15485f914861b5c954491f8496091c10b824905ea489c4fb81ad048a180415180b301b2246448f88292c520e9c3a783332eea291a48fc7c103bd246e4f681ad12b1245e486890e92271834ae9491187ee256450382190f01243e9158986921b092c12393ab04920bd491383f7072e23fc16282c71302253c4d289ab133624a448081ad0ea203a48b449078496091417b490389fa1dfc481490591d60b1c47583f7134a26ac162890111e3479c3fa91a924b123ae4c387718ee2208c1c2894e904748ac4d247818c1a563a3b8c24b04920bd491389808daf209c45888290f420fdc12282492b2a2414959454b86de23c41b842f58dae0bd41fb854b0ee2261c4da898112220b2448686db1356175c96289b505ea261c48989a5044a4bfa3b8c54b0dae0bd41fb82a5059a23ac17a8955130e26d44c08907129d152e17a89870f021b5c17a83f7054a091429e854b0492208c16686030546035c4aa877121cd208e36b82c9048a09244da8981122224043a488f3104622f448782a30bae5c62487c90107ee02cc96447818dae0fdc1228249121e245c32889b513020b24151890101661e0248bc2f507ee0a94122853d0a9609241668603122b049c1514913848a14f42a582490592253c06b82a309da180a488c9b5070e2602487c2f5130d24361fb82a5048a0924a1382a2920f283441188bd0e9206b412282492e3224146a446d7936a092c124837b037a0bd448386d6921300dc9fc4907930e0e2c4a746d785ea092c124837b037a0df436986d7048a261c4cf894f042e5b4c48292fe85eb0b1416382f5134a0fdc1228249120226ac111860d1baa563c482c5d728ad23fe12582472e350bd617a89b491eb216496f48f185020c3a17ac79f06660b1c25989792d3a25f417a89b113561d144808929131a51cc8ae42f58496091417a465f849609141a882f6888f0d4c50443f792e60fdc15f890087ef0fdc4b982bd130d0fde32f8223241625cc47880eb11ea25cc32f88ff070a0e1c30589b5129e0fdc2238851120721ec92c43f789c6267c1fb84f7132523fe16089aa91eb23d44b948f191e2265a47ac8f51301197e32f89a491f703ac95248f9844a563a47bc2212ac1197e272865e91eb092c124837b06fa0804397962e91bf135420e465f92e6264c16082bd057e23c4125853d0a96092432f85d70c06489c27788df11ea253c05f891d121624243058385258523d648880bf12bd237e2eb824b049214f42a58603244e26ac4808987129e26041c288f48cbf0af415f88f12d7a02ccab288df09de23dc48e8a2b140e27ec52880eb0cbd23de05988f1136a23dc305899691ef17843a289971202261c075822123d923d611093bd01c6574c302962e91e70e1cb1448f1820618acb1748ef8bae18e2476c60b2b2923ae06f85fb2d79239641491a9273d237e12582492ee51b5e0e486d691b7092c12492269117189415d486d8e9e4a9242ac0152c1a218a224c3c910a221a4224871d2951131626293a2900f20149cd87888fbb18acaa344c1aa52130494547c3a55e1ea6b8e92bc8c431884b614771932626ac2f089b48e3f1a542c9470b984a50f460946f1802a1bb437896588cd356c477f86691e6d1bce10c8217042a2a3a36bc24b04921bcc1c146bb82fa1a8ca6546918ea651122a1c5670c050b0e1f683eb1e2d005600a84b3134e150c161973f131225ec00a835106aa1aec49546738ac20f0a308c4b7010d150e161979e8a773dec1f58f7485870b0ca1e43b99e060fac78443b787da0fc485c42cb88c211fa161c2c3125612dc00a42c38c220b0c33986912f3d0b0e161862f0ce6)) (q (ReplayFast.packedGroup 6 0x1a9c4e98795134e36646db83ed134a567a221c1531a9511060c4833328290fa6ae28da88313054c4ce8cc70b32062435386cf0f2a36dc1f889a52b6906260a9899d198e11f468781890f2a269c6cc83ed1a9614142848db71b5215844df924c8313352c0158cab131e0fc42ab89d303120fa420f83c31b6e36a44178839106a269409d914710ba1ebc454959f29ce124433e815927a61abc0d786d91b1e51546cf80950eda14c411f84010882110a4cec599133a26ac99e85050a120fc41f684bb0f2a06044d389c51ca2235c6b349ab805e1a9c367879506260fc498c499d88fa32ec4ce977111d2339472a8cfa88fb11f4674882d886e1414285946688fb27242cc815313561e5423e89c11b4911f60a98599139226ac3ca8437105a014c23e83e98a0a141c2ab88e71b6e36a441c8835134a04ec3d788a90cfa0fa40ac49d38aae0fc49268da89357141428589a713b236946cc843713a611dc02783ed1356041c32481811b62108403b49d9934e4cf41f687311c95274e282850b086e11e24e4c9c902a633946cf8e6108fa1cc43ca447d8aca263c1f89159020e11f24e4c5070a1633d223ec5650a0a142c1899417077a1f4c20f8773286a11f24e3c7d30ee6375a4dec2b305451cc632a8cca8b33082c0fe8cd5034e1cc20f4c5612479054e0a981e90b323354398ce1f0e52141428487370976385c6ac86a70da219844d3959f07da3842102d21103b238d20f4c73702a61ca439886d1134e1a9c102882d0b3214242858ab9156e2acc4e283c91ace39442b081e88f6335cc74395c51ced081641682050b32054c2828509031a26f49a88d79134e19846b383ed28ba46f2102c1530e521cdc10286d10e6316642828509097508166818cef0cc215844d38ce1105a166428285090a160a6c65d84bb0d4e274c33d89b5117e19546fb8435106e08122ccc153240d122610987b082a70a6c2cc8795053a054c65d8d471a8234d447388351152355c69041538b324d4401d829d0f2a1224417815328aa1cc44c789c71bda3a4409d93d2938f16643ca829d091220bc398898f10721ebc9a8803b138e379c71a81d91bfd271e09d815927a607646ef47318626340c6778cfb199e1984930448991ce08164748cfa82a716649a88795053a00ec39887290a0a07f4102850703ca1c444e384f9131e0fc4473841f105e20e43d7879902a607640ac80092d59054e42e91470aae00ec1898caf1c8238a47228e35180202542dd8661027644dc8b7852729ce1224acf81570e861be410981cf047e11040a949c799ba33bc6728e8911a627222ccc29b0d9e2764179829d0a0a14244df89a70a0e07f410281e50a0a1ca4398871109f2107c41685b10caa10f4a2a89dd138e16644da8d6693bb39144ee8d86938f19cc419889f0b32358468489c71b0516662cc849693b315a4398820504ba0034008829307021b3c4ec49dd9c1a3a9c6a395a11be527664ec89dba5720b0490b49d984161cdc4ec83311a9a0bba4ecc35913af0b1c2d849d3a37a340a4e8d4b32af9273e21383bc939b401c4e5c70522fd27262ab8e38938f158438284270f9e5a946a949c3938609724e2cd0307da397a4e1c00d238127061f8933c937b387c4de8d868c23016c3089224937f060425d49bd831a340a416c03b0062330224ac03b092a20b24ddc2c9011126e629f92ba936f107c6e449b587da33a24d9c03b242126b615d82cc877f00ec0ac88d3077d26ae28285090d9e12ea4d3c5090a16071a4d2c6611b51268631785b0933f19f4297918c933b4bac6c6499b825a4ada4ccc59b160926064c08b34932f4f341ac49958aae45c24c9c561249653ba4c7c04d009e054a4c4c39b0a0a1d6c3748948930f0cbc198834505dd260e3a392f293032c7c592497f86a2572a4bec6630ab61c142de867d1172450c3fc8c3292f706340f44979a7ca0bc24bac7492b3525ceb05833092e31d142f093c492db1e449fc496b8ea218f24b4c0e924d1259e032946892cb1d449554963817e46da4b0c227241207924afc101004d034e069948e92bb25141c7495b835e08642634959858250624abc5450b0e1614034802692ab31cc5fa8c3b2a4e31da4a9cb0b163a2ca4a938b2a92a31cd439386d0929f08f49ee494d843601cc9429596907f20fcabe494b8b0e16b24a4c5892c69251e8a69320802b0054b864945802a55c24a1c0152ce924fe00a96a6927b0054b1d46eb802a1baa0e1c015038524e600a96b0926f00549974935802a58322f6c0150bd924ce00a964692630054971492f802a5962496c01525b124ae00a95c692530054ac04925802a378a491c01528d9248600a93a8923f00549cb491d802a47ba48dc01525ad246600a9222922f00548ef4911802a4712487c015224d05be00a816e82ef00540bb4027802a009a2a7c0150a9d2436218942c921718bc8c14907a59e4db2482c4b306c1240e0b2890080ef157403b4901843a4a4247fc2032ef10c1610c830491fb0864bb548f38e8a4cea475c74911e5208e30697908fe70e8458745c1884617023b8c2252d3d1c861a3972a8daf159481a465f86925be230ac22514b9111e3aa8c7e81f7005415283f701f50c461ca94ba860b1d1c9a742f584864cc2168c0352809004e00984f505e90aa607c87e48503059497c4249858e0d7a11dd4b7100e) (q (ReplayFast.packedGroup 6 0x2e4436d8bde9a071d2c35f4ca38e9a1d0c6514cfb9dfa0fb48494cf58ac215942ae903699df0294230469f831a056a1fcc39b07960fe434f4ce98e5a33a256dcf0b07da42ea56cca0b23b52b4e7e790c5219645cc93a940e95872b4c56d8ac32a4e2b62674c5d5163933962e186f4870707041078147070505fe00b817e8f6b1d8c3da4ce180a60f9a66ec99304e533560fc914e999f2c741e54ccb9d6a0fc47c64cc780a60f8a660cb9917725c8c5d94cbb973221d45d94caf8d320d1cb8b4cab8eae16720b8c17100d131de63b8a5898ff0d149664c77866a29b2639d33d1ead30ee19a8b849867171434fc6ed0a9d1a6e34d869f0a9d308e10f8a5a95a314fc5684bf5a2321acc88a4b359ff60fc47664b2b88463fba594cf4d08423d22592c73f07c92c7e58f8ecb07da3f9a58fc3f107d63b1a58ec6a10d3a153a587c5cf07952c2e92994b495a3151c3524acda02e0fac8074a5d9f160fac7cd417f803e05fa251c4a30975295636386cd0795286650c8f8494a7004c4888a2494a33c041f690ac949f3ac41f68f74949b538c25d4a4b806e067a524c44b2399291e66c83f11c6d291687283eb21a5290e83283eb20bd290691d8158947f54148384a3da1fa0fc41f58f208a9328f42a48ee8947b0fac1f68eec8f1f1e3c85a4a3b87d642ea51cc75f146f24cc3684a1b8586286a51ad5131ef128ce3f296551e3d28c6ae88f7a945f454c8824a2d944a1cb4b8b4a2b8dd22892514c58f2e91289e12f827b0a120c942e1854e8f1f1e3c8774a258eae1c4249bc279126e243c1074a2389524aba510c72d0e461b420f1c1e303c2083a50fd5bd06c128760bf820e89f704ec27d4a1ba1aa0fc47874a1987e23aca50bc575033d285686983ed1e25284e4998440942312841f1419f8aae507a0ccc19f033219aa505c19b0342083a504c937041d281e0918117041d2816568942294073d5c80480332845103e20780b09403182c94e49ff8dd6279242bc61710ad27f601987ad0f2e49c24fdc0352e0d27e633093e293ef508c9e9879093eb0d144f649f3827607640198ea3000127c61b982a293df142417649eda57a53ec2c185ae93d730c41c58c1893d31914a9949e78dba16c24f2c5cf0839278e163835893c30bfc3ca49df896e022238acb6516c62d645af8b690e2a29aa1bcc37905211bc61cd86f10795277616485b0838b07140e0802693b302b420d49d38ace4b424e4c1f925d127161ce8173041d26feb469618936b0d148ff49ab89561aea4d3c5672c1126963a187190df61ae24cec56529dd265607d82ba9327018c02f820e931f08048e691230c46117a4b3c2c506bd245e02d91750545130601c85631d56056c46587d10e862174260940e8f1f3f7c86b8f19122e1e3c41c8d14922f013c1f78916929315548974917831a00b403d48638252083a42ac56124a1214e44288d30ce520b6055820e8f6b1a64a8c47b18abe09423cacb5927962db2029c05312cd1cfe02989488e6f014c42a473180a659422e1c0530b851ca602997268dbb014c8aa46cb80a63572357c05327fd18a602986288cf7014cb54467580a63a6a335c0532a89184602996368b7f014c946459d80a6596a2ccc05328f914c602988628a17014c8c8450980a619aa283c0532705141602992488923014c901448980a61b2a220c053122d0fe602991a287d3014c8ab43cb80a61cfa107c053041d0c4e5d68bab168e2e244298bb08417014c4b383e48007002400180c4840b4aec1984153867650f2029c20b040a1e5436e882d0a1614240a9934307d6349c2208e470846155c029803b00d6265472f8e51105e20e441a8661027621743d788a91a46125ca73916f091219ea105c50b0a12054c10293430a0a141c1058e4b1ae600ec74385611cee198409d831309761a9cb27867b1b4a22e445f80410ad2217441b8611297a539c29383c51b860f2c20f823f1112105c1fc8e608627082c6b98e770276054c74386610ac200ec283850b030212dc46b849702ae369420f87a5008215a442e86112ca616bc2938dc3082a15bc11f95211cc1082e0a985050a16195475042058a0a14241898491040a12ec0c087b0840b1414284882d097606042cc820b040a34d4ae28d468417385cae28e1e840b00dc2cc85050a1212ec0c0820b0f2a155c92682048417054c2828509097606041f4804104161cdc298459982a6141428484bb03020fa4020820b0e6e014c6ac85318ad216c4308853087d30fa4b72805287d34cf41f48db68a630cbc163957889230c4c2df8152862712dc35387290e6e0c4c36884911ae635e46c387310cc257ac684449182a61244acf866124fe39da248c15324fe3a1a189c3330d4e054c03585050a121b3c3ca80530626155c01d83c310621dcc2ce849106a20d1c2988ae118ca282c3a983af105232340b287b48a63054c035943d0ea22b5ca818c368923054c03585050a12308c612948b159911f602d92b88887076458d444182a61414285842b0ce907f62a085390b5906262bf888882a7110422181531a060624199820b0e52141428481fd0e6e142c0d384bb0d4e1b4467789a70cc233844c98dc51369110e0a981890666082c39485050a1207f439b802f0882069c25d86a70da2269c4e2856327aa19841f68e5088834cf40a9c153198e06242208443031a) (ReplayFast.packedGroup 6 0x220e441873e88bb380422e527192b20a8a803c1ff200d188e22d968d0c463702935cda5160d378e3518de2a4a71a6419883472b0e4a82928d38105e1493e39a8ce8a4972db45ac8339155540a617790290ce9485e01d924e945328a495d95f711060f2a5f8c14717e1187630e859296572d6c90b8b6896532ca42138b2aa493172c20a4dc396ba50f45b441498292051c6e182eaa47b2db4b188b5ea4772eac5e0859b178548de2e5841aa46346943d1863a9cc35ae47ab4b0f8eba39822e5c5cb161d488e2e585cf14a928162de8a04a42f2dbc1828af0a20f441c2118f9ea42b0ef481852119b92404a905c229248d468e8d19102a40f4d0c6888627055148165558b5d06762db2901ccab06ad456e5788b6316d6456c5b451f18dd20a428f7c59d06ad47b629a9424a3bf17f451b51dda2ae150a8e9cfdd203e43c487588cf239b5024a074e939d123a4ca075025a04a2e928e2c71b25fd46de22592632911333e1ce8ccea347108c7cd5199959255d28cac5f1163a4642826cf5f084641328c8cac90e5146263a5930e987730ec5d4517186e645ae9f982f0a2d31a6448f515f97162e6c1c38bc4a2bb1a8495d5035957a40d45d251578a7e14dc2d65155973e54045ce514fa97a50bc4984de7806e379a529cac90b26294a8a6cac90b2611024ffc1bd18911c7e52a871f2d1a27fa89bc7052651449e8939418a25f3804b4d941893fb07644fe5127ad3645f2890c5192a4543f65a08335155143d655b8b79066a2e7285fc387172142e65578387158142b643a8ac2a12708a40f282030e523392835c1fb03c9417e30692f493332664581504396062f8c5ed8305172540de492845ea06b0cec5f050258b362e9a1bfc2db06fe1cb46d250239106124215bc547056d405e3a488fa980f04e4603500783ee0792378c75f0de1261e0b98986890b085c2425001884e401a6ffc21d200124e6009893890a700ec42946ed806e37fa171c6ed05c5328e3a58ca2936b05cc4da4c6b8cda31aa248c25f0921301e11f8c06a01f00c498b448589fe1212803c5bd2ec1400630696da9fdf0904b3447c5872a1f1247cc60b11f13f9e3a596d6923f54c448f4a2f883e28ba7f2d0bf2191237e46f843c9b33366421e441d887a136420e4f8da972311258bcb9f07922e724f5c9eb162d348669082470651178e45085e29eeb0cec57b4f59ab8237127a4cb5f1e7f2c1c5224f2197462f7419d8aba9e1b4cf48094c818e9a3202781c329065e092c58e4931aa6224c2626d17b0bc5312e5fb820e97e305241074b2196422c8a171c2e306f9254e4a98b2296732be45dc838b17312c9e3af86d095ab109c785495398962b544a983890e8e08645f8818518992c865908b26960f2ce45834eed970e2dc419b8b94987730ec5604c97992e3192701cc191c0630325cbc2172ad653043438b7a96732ce41c58385172d2c1e583960515ed3ba6170837a85cf0b9c1be4bfd97fa321a570cac515c1133626684f898a721d44c0c98107160e146294eb7926a2b9a746c0f51d1931c66388eb708423af2638c42708463ca2624c0ab05212c9e6248b27071231c2765cb9f173a2dcca938b449d8f2c4c609838b18511fce3f98b389d6b134427c4c398e8e55bc28b4ac395aa2b0c3a392f12a0630e2095c2cf23c9046e095811b041d1a6e34d83ca9d4f24d4244430587120c12751c0ad082d3a861fc82f09d37264c8e04e918e0a3cca528ca510e0a3c32672c1bf19c93a3636d94009d0f0e747438e8d03c24ab2746c22d023e01f403f89389d0f05cc50393449cef1ba45734e618dce0f2a72fc6990da117b62f68a2c99cb080c47f81bd19c939561bb86749ca3439c2138f8287531d3c1d44921938a02b44904e178736385a725d37f2e49391ea038eaa8bdb17b434a97169c8b097c13a849184f61242720c4271b9138e6a38937f274a0f82362c75f0c8a1b143784e358e461cbc32c42e785c60b9c1ab4e2987de3b5a70fd1c1002e27fa70ec2350261385e04381c5141502c60ff80b1121d31e600f80ad143931d66438c61191254245984c6b86ee05241784c45873a243c013820f02920cc261ec17f041d2fde0e189d895af0bf492382f095ab31ac63a8c3d18f2549c5fb490192022b52561cac315ad2b5656a890318893846a1588c29203058c4804e0d95762e8c19a8b7e943b141450e4c7f85b631fa6fbcba317ba2e445808df38e9e566a6f6c03d1ea1379e01d8f3e9bc7139425d4ddfa04a3d5a6e2cf591735370e1cd820e9b7f0fc488a4db9805e46526dbcb0515e60cdc57b4db18e561cf432c4da98e4a3a326d2c32f2e3e0cc26cfc03d2dfd01de02780769b33132c20e4d8fa1f20fac88a497b805a25ea6c4c4cb082d361e027804d2085360e1ce854f163a1424a664d79985650f460a4d75abca2e626b9cd7315ae31949788c6a9ae72404a1e8ae09adb109ca4b4d6796ca2d6459f952716c535865ef922b175135765df922b173528460298a11041d356651090230c21354e1b08a4c9a973c641f890ee9a9359541f094712749351e5c28ba9066e2f926a0cc872456318269acab5177e2f0c0a98b9a95cf1d643884ae58a120bf2562cad515ca2b14a938ae6992f3244620959916652ff66218c9917fa549c64b4d2798c250f46434d23867229b2690cb1d0659343e58e92cc9a13)))) (q (q (ReplayFast.packedGroup 6 0x2a0a7b0ceb11ec200c49784ad595aa3ac2526c2c7149a416a96dc037279243041f88f049eb73d6c7bd505ba5b60a7497092db059218bc97492eb25ce28c416382c105264b9482d92f3884e395282dca31083e10ac82d8e31806e38c2978c5bd1c614bae16395e2a5d34b8494d92e785364b6a970d2db0caa192c14d92e0a5c702a420d52e18976124c9704a4d949a238247dc07311f54b86b008ad2a5b70b1c17f8a28a5b338d478f91b516494a6e31795a32c024a6a96bd4d91a4d325eafa8c96a5ab45ec1e05253a87a2e9c53892532a3d28a65b492051451410631790c7202615648208250a5a318bc94d528d8eb24a325c5cbbf178a2bec1828b8aa567081c0584f5b9d6200c49598f5aa0831f4c3b985a10aee4102967c0a9041d4ace2bb92b2a58b142417c52b3833e3dea958cbdf255350f45d4529ba18e4104b808f78a3a72b9c26d96108b272384b6a920487f3164c1fc503f8e5a164a6efd0b31e0240fc01896fe9b3f40348598d9f207d2e3eb008dde94af474c27c48fd8446086452b4857971e23f2170c3bd20250a365b68b63167e2da4535874d10ad01a6146837d05c20e0401381ff040201a2948c0172dd94a0e160937ea1fb43d4b8992df21f9494e895920782224e840748b4aa3e3036c0678930a3a74f943f951998cd60382856c25b0ad941ee009891124193e3685c8ab09e935dd49e74bb197622be45cc979d177137ce05f8df280cf019c4984e738086497a626c55d189a0f0a72acbbf173629d45a48ab51bc701cc2624ddf94ea2efc5e195671779362614d82fe98ab006462a454d86821534755458dacaa16326b9c22f0ece46e2674cce908bd34b6b7e8a8099d31614670440f804e103c2a74ca188be327e08092b898f72c74197458da9c60f84a38858d065d29de53f8a5914fa29dca8b973a98c318ac08182ba98b7192c32a910498af0f2c39f86a498ab005c0e58992987f53348fb4c319fa243440f4907a8cff2fc417846798396014a1b9c373039514a633f85290cf1305e0ba84c2981b264c95c4b31a57200649a54b238caa3c1a570c60d2a0d2b165f882ee94a74f948d844478ec646e2102c447073a0d7c2598204930326045cc420580365a24223820d0e7a0e741af8089025a117c14e8733144a07ec14d820303ca0ccc254839b073a0e7c0358205193e2c8a492d561075e31ec650471fa0c6439c3768f828cdf30341c38c30888f022400d8293088e0d8412d801b06c20bcc1af9689025a04a408c829d00820914a5e9679285e243c28294b9268e1cd46748de3206e3622223c6c70d9e006cb448089057e04b409481190592010414e8245066601ac337835709525984a5e95ff2cf2243c7c6850524a63954283819709661c2c5528a4513d6111ca1e8517159621fc3d992b5182d19be36386cf00365a2404482bf025a04a414d829d06660d1c12d93c714a659e4282866f124a12cc38f4925a446370238fd1051a4e363c52292430e0a2f12337c0890252006cb3c8505297a0a7415f8347278e1b1cb4486cf04b60bcc096829b048a10f4911871f1b321cbc337892480370224096811f00360e741af86a71a5a3684741977d1ce5006e93f801a93cb10f426489e4943b3224630838b1661006e00d836105fa0ccc00d835f06c20c7418d8089023204a4107950f059216c415f811f2bfe52f450e82a328325544148958b220a16d42e8923b07962b8427484d315892b863b591151f3640b437b8876943b543c044811f2bfe52f450e84e909a6072a50ed1910bae0b243b585c30b6212ec2498a1d1b822b848e9923b17fa4cf46ef4ae18b622b844418bfd234530b61c38c5a97fb4094a1e939117b92b8691d8c572b26315250ec4f3120713640e5488397722e641c38b888863220c1f3401b8112006c15f811f297a1b3457086cd08620d5c34c801b0666287425484b300d628a461689eb1832240c5674a29a87a2d7250ec35701120afc08f95ff297a482c26e8a1d2972021c514833103fe034a570c2a30e2217448f84ac58636083c4f881ca943b57f433a490197720e2c57c4431868e006c19986cd096612a40448129023257fc50e82bf023e52f42188f4903962b1426d8900958b022402e920707ce132439f49018112047c7a495ff297a072c26c82bf023201ac0e586230996327c8828bfc840b2b8410290ad12022b12570cd73215a30fc5704f4993e20bf2218d20b2bfa2b9456b401b80360174b8a8089297a1b342e184a9240e0f9c39f84c90862106a72ac6cd1caa2952561d43d17220e1c5ef4955a78230a2102cac312a9006e259801b068e1b3436783330d32081437b86a72bc6490ca86856327c1081604495ff023e046415f8205052e46647a484f8a333107c8cc4f49a7ca3d228ccd2910e150816164948f241613d40ff84f30c4647b4814820480371b3c25484b3011204a408c95ff143a0d5c15f8297297a006c17e82c918d629548cc85392a9225e4b60845a8037022409481192bfe28741ab82bf052e52f400d806b0c0217fc17e84f318d6295494184d905c6072a941c41f0666249464f929b148a4a0a94dd5f525233724a864c9fa87a2b0a64ed33d2039315e62b8c6f070e327a62acc6d18aa0e1c64e528f8cb246d4aa3528d8bf255b432c5285823e0a8a941c3bd203949de874908327ae407293ac2df05f9) (q (ReplayFast.packedGroup 6 0xb0e6b08a1b05861634ae68d2d24ca48ac5a2843b173931de0c280d111be02c41648da9087a3c7c95e83f5078e57346968db71a8e4bd463b887b110e101c438882b235a28345d042a1830a034446f8ccb20c20b24232858d054141860c29510886706140688f5b083e18bc21995a308564b6c9724f5b89ca0b1c1954c77ab9a34b46db8d4725ea21ec443885110564f6c528ca0d1739215e2108f94887703aca3b443394623d6a150cd471b6e34b4ae6920722564db2118c5bd0b764182068c0b1002635cc63b80d10bde17dc15082ff0ede1e52068c18501a231dc0588d73087608c416480a501c2010cb768d7308662b9c00984f90ada0bfc3ca93b9257a10462088b1c886736a4219443b830a034463b80b11ae6482421d8231895e08c43b2851914a25884abc443b9ae610ec14d8ae70e5a4af44f044d1968a4c1c538443b9d6a1cb4219d2bd1b121e52068cc77016235cc90480b3030a004c21b8433087638d46d492bd01a2037414a816f07024a340d38db71a8e2c1c11884d110ae573263bc0b1030a31dc14f8d73059244e4052918f2772112c1dc919b8a32578a8c7d5a3251e2e643ac8901216144e66b991390a3236246e15139ab463f945d54c77830a02c46b989c9241202cc16480130c5e107c21b80d10bf603742198c771c6a05bcb4782950582069c1c0823124a656920c2c655030942e63a6938d1ec31d3435b482d905a2582741c2312c4136c64888710971f014c107820b01fa009a3b7cb1d25790cae5cc8b392bc9061605884b5030a0a4c2b4829b0c960b1c32986450162594c2d789ed0b0a0cac3b78b8f2bba4414a1f8415099216625c7d60125ad1dbe4e4845e865716143258d4d2ca6194c322862f083e13c426c84f3139250fc22f8599083a1bd40468363065655e48ea94d729ba16f48c19139050d0cae3b78cc0830b0614058864b05fe36c46a682c70ca616540c0801312c22e3c3ca92bd0e5a160c49f832a971f02c425582c9171d39568cd85e69b630b1c058818109e213cc17f832b8656213e5ae8af107162dba0c2c2c90162191416382c1109e0bfc2558013139220b46e793e908be370c5af8b5d16d22cfc5b28b63142a0e8c1d28184949b2d745b78af12f3a2d9a427c0b10c9612ac6c480df083e0a5416386530c8a4824a1f84f1109e1e545af9221257a1cb42c18381160e19d450a801907cd213e3179013219241742de85b2905b036c067816f23fd1ec6053882c8b27179c8c787b086573f6c80e815b21c502c605884b3109e17dc2f785f9149a02c43b280130c860b1c47092050b262c741958ccf05be134c37a4d9f84e20f8a627c3e719c2005c0e5484f816212cc4278a4d01621d9462782c711c2538c674c51914a1313e16394fe94a338d48da8db10c223c7a527c3e107c6098e29f826291bf1d94237843d236a36a46d892d90b96005c46f4a4d949a213c527884f149a194414e9040949f1944ad14a4d909e02c452685192b4529360588519149a213c058876517563f94b0080a5251d0ee61db83b8949b213c058846f2536213c058846f058e568c276841f0c5e0a6c6cf84eb1671213e325884f096602c2427c6550162213c1639653149a36245b09205189e3f92526d653094e191452696af2c02370428e84d311c2106c20a839d015233a2526cbc317362ad45d594131779213e27280b08edf4324527876f20b91a4e22584788853088c288887d1102213c8948429240e04441fa80e30fc902c60588a4d0ebe397c5288693058e4f3a6f1c44f041d294634982c71b851a4e0588a4d0ebe397c0588a4d286202c452680130ebe1b443498695125a29340588a21058e0b2400985ed14a20b0461d92331caa38349158e83066a0f7c6f18b409d0730ec1c590b9153e4e0473fc29305fd395655883df00e6086c5a280e9022644a444093671c1938c6039822324ce52d2528c0b1149a0b240098951058e17b41608d8914a2578c97292f3146129460588a4d0ebe19642328d592562578c52892e49bbf2a0c538838714dd31de8598f0107e2377a5d8c75f00261bc433a43df98ee29c20bdc17b07bd24be0398ab08883436c21090e6816329342d385a50ebe004c32a86450d861bc416382c1125e0e742ce84c31b0611043758175297e4d2c2e885cb016202cc8f88bb1160e2852058c2070162336612c8044925f0b1c32a892f279e384c52682c7125e4f3c32280130c961b0c37886550b4e16943af862f079611043758cd91caa0a4cb0090c920ba3d842de8e309cab293432280130c961b0c37882c7125e169c2d284410caa0b049e7875f07961bac66c96010546506421e8d7899b342c458380df019e48dc7f28d78925f0b1c526864b0caa169c2d2907b125e384c61d8e7f16433a0c3828e2c927b336467f870519ed24be52686450c96004c3618d890b4a169c83d82c70caa1d7c1e586eb164224bcaef8c5b0b964b1449e492f89e6169c00985a50ebe1b0c1e586eb125e13e2590c64b0592362416082c70caa580459084f31caa2eaa590ca4d0c8a192c00986c30de2362432a96010b4a169c83d82c7125e2c8485852f58446467a975c5bd05a524be009875f0d8610f42e592c5125d33be04f8ceea5d3109c71852e794da2a0452c8a7d047629aa970ca7114fa5c4454143df82020f7a4a3c94707ad416e5388a610716) (ReplayFast.packedGroup 6 0x10d46374ca59436291c1734c6f89020b145f94c2f8c1a224a616c23b18e64b9c8218b8b15af183405f8aee94ef32745838f8d2baa545c1668a77256226545d186051d7630b24afd09309991a4e9c38ad6863f328c3a38751194903f607e895e85cf170c94c83ca80d301a425980690d9e0b9c16280130be217f4034893300360a5c14f8333063e4ab48fa86932bc52516ac7860d16891a4e8e184f522060b0a18fc069002617c42fe893305ce0b1415f860100360a5c14e829f0bae0cccaf1870d08ee1d5c66784510796291c18f80ec85cf01a4367870d05cd0d2e6308d9e85cf180400d848100d2004c2f885fd12661d5c25482e70bae0ccc1a590ff0c530d44166434b852e318431494ab25b50b9e2fe806900360ccc4a584a9255e0d2c16282e708f33c7caf142e7858a0afc300829708ee04bc08e82e6869701a42fe894b09524abc300801b09023c7c38687570666124496d827506960b3218fc4b708ee1bdc19984f5199e2a947548451089629541cd941d08f2108c63742e780261d5c300825f26fe09ec25b82e70922189c37384612d82003c00b8693063e09ca173c25f04f617f400989451222470417384db09ea315248ed1eb1ecd03de88b83f11e6501a6273829f003601a496a85f10c0217f4009829d0bae03dc16283b3057a24741a1834f09761ce427a87290c0a08ee9838c2f1cf62f8455e823b1701247607b8313857a0b142eb90fe8573088cb9d40f7853e006c03492d50c020a5c15c891d057e4ab48fa8e0306be12ac36581e701ee136c1f18f1f0625380e48e8bf30026465248ec2b9053e006c03492d506660b3448e835f0956079c386870f0c223c7c96d491d859a0a7c14e801b0bfa17c40348bf325aa004c58e80130e5249d448e42b9853e006c0348bf300260ae416691d9232a0d7a15cc29718c24df43f580130bfa17c458e8297057231825f9c3331b8511e65f9943d08f101a628c80688fc31f841af4069a5f2079c2f886010bfa006c0098297053a0a7c24082bf058a01a41ac839d163a333c94c872880d3180497c8481020e11dc0f3801b052e0a7414f80690896286c6b4cccb251a31b60ec8b1e80d3180497c8481159201a408e812f03ce1bdc00d8013053a0a7c38791951d520bf4636941d01da291c6378423247637246d54c6f9cde35a4ae48e6298db2fc43574c2fa3122c025f9cc6f17e61e046364beba87a30bc88f8bea981f303c701943d2b1e18345f452f98c024be416284e709014c1e5df8e7b1781462653e8bdb16a246245ee40698036004c14b829d053e0e6c17186e9128a0114387849100d14be627392f58666578a830d06114c14b561cf92d492e725cc1ac4b4b8c1a182c5a54de39b82378a792d1eb1e494b561cc92d4a5e742642118f72a5b70af4af152d9975629cc5da8af9176e46245a345838b061ca28cac39d0bfa465296bc093201d19de2b186771d55440e8e491908573097c13d91910e520ae41664f25a2060fc47924ccf9e3e332c06885491daa286c58f85190902158c0498107088509de3f58277199d4b568e482cc86ef083c1bb8ac4a5a3243c198529bac7a0072811d02323814a366658ed501a21524049856316351f863f082cca4cf53dc929cc610599481e4ca82cca33754d4945518fa71e2f8a89cc8df059919be3378c18a17f2f7c85f8ba2a23f183475d4a77859a31844ca860514ee50f4111958f17490b2e21682ca80d31cfc034510baa2e1e0287fcb6b16d229ac59f860d2e814186541838914dd410605f810e9eb73d1c2118fd88037006c95b4f23886a120200dc29d003533a60d28c4a98ef07644cc4c4ba502081200dc2c5034a006a59bc35106a6006a39cc72d0e6a1ce434d49d98b8e27620a4c14905d928669be87eb18c1237e63087eb22a11a4e2e3844f189519e60578375052117de2118427221517be54e80bf1675134616d8c7f0e5a0df223ccc6d2bde2cda219d2d50bc90b0e5ad8af1070a2d72146cb5d030b48ac5b440d1a1fe3c8a058c0d1096e02c2068c013016220b414680b10bf21d64068975d2579034616482c7030a0a34161928d0bf214640688479277213446db86f32bba0b040d98433017e34b2219ca191bee36dc7768511070a10cc44044d18772112c7bb95d888f313c414642c3851a02c416182c70bf255e41c792bc886744a426842c3858e0a3406881850bf2466c161443195ee02fc53842c3ac024b42146c0d1030a02c41648013051a194416184312b460b1c2f785f70ede57746db8d2d017e5442218c28d0ca206140588013058e17bc2fb829d0ede55e482042c38bf60a32150c431002e006433c428d830a02c4150828d095e1d94674428d854210cc14682c1058e0b2421d80d1030a0b0c583905b04ce11e405f8ccb0d26418223ccb071b6e5b5457842c38586470c50d8a190896447a21dcb9b177e2f149828afa88670a340c280b1058e034416482a12b460ee425a84791b8a112c7bb42a181620b1c25a832a851b061405882c71eb610cc63b846505820a8406888df083e0b241618b0720b60a3414993e508764af43969209070110eeae68db71a8e4db41c5887b168a2e745b98ba123960e5c074927d060e54e2146c2c7030a2c1c06882c90c5e0a8c13e843b0b1a5b5451e8ed524ae16ec146443bab9a36dc6a3936d071621ec5a2931b1739))) (q (ReplayFast.packedGroup 6 0xb2472d8b1108ee3c7c5178d26a23f12d45f94d218e0a28f2490c2dd124126e691089b91a410dce0558372a21712242d84f2796022d445d18f2717b5410e91e903e875332ec8218bdd17462f6c1d491038b3658f247acbb31e4a23d287fd18f204a0e2c4cc4b97972e32ea765cbcf287a3b2a5e7cb51179e2dfca938bc6a09b23d4932943d128a2e9247acbdd179e2f6c34388f4972f2e5c821d26510ea2e7c5d3902528c140fe88b9111205a235c7f94b9797662f745808ba317b6166c5cb4d679ace2d7a7f5cbb50bc22ee2701c20f17e2380a7a9ce5b01f2188c6f184609e4f183494e4b8b8c6253b256ec61517152a3e30a8add04362a3a568c1bb22462b4491b4f2597b62efc2f08bde9e3b29d453f85e1150503f6103814b01f923f647e951715753b0616383609d0f16f49744add8c2a2e2c56e4e6f8e2240fc6d84e6385fa380c1514e159f3a3fd40ec90e698474cf47a94b8b8446308a4f7cb8b13dd30f678981d91d712a8e70a8aa28e0f1d0c3834c2b834a0bfa053c2911892029c61e4c15982a21d46154e49831a3cba71cc0a9206d387e5ad8b6f070e2d72704c5f10e1e477a2b5c5690ad52c4e6e78b129c0702ac8b84dbf868e45a233cc5d30cf10c7e286831e9b3f19540f34b0f87322c3a6b4c0d7241535662168e088a971c642a54937848e24da682c0131d0d289ea188d588ad715ac6df4921845a24824aec2471c3d092e1258a2691b7236c4ae493f802624fa304c6070c122222670c8a90a5130ce6199380999f1c9c8dc4cc781ba0112652cb7f06722aea22ec45d18c12fae4ec92cf2d812fa6359894895bf150434e94cc8b872fac5f485c318311ce63928738954f4cf481840fb81f60b3231ac74b0c6923f6a8b88fc92c72bac553838b15bd1f964b188288c4f1f9422d862707cd14963f591510a4931be637803300723d5a637cfad006a3d2a171c2e306b131b60088be797ce15046824c538a323c8a616c5210ed530a62e68460983707647cd4c0fa7ca106a605c0fd08bd2e2e1cd82e89633372480e4b0996122c62589c0131c9a250a588ce5b198d2c366368cca96132c245888aa11bfe2c3203ac02f00e92b5e62a91c094ef3c741f58f2692f34eac71c49739c92339a4afc38717251f867f983f11d911a967a584231fd518fe007825c8c232c1405f8a808c0700c401d8ec08b871e0460d455197be2ea45f281531581009e06780db004d0b9e6058c13070a2c4a171cb1d12e509c66148c13184a5424589423b8c7e3042034c20103f2079200ac23b09ca1f8400a834307660ec41cc823b09d2129c2598297003601a40f382e7053a47b415b86a50b86180c2a885191e3e53c4a8d8ce1007a134c6e08eab054225e43e84015853e0a5c00d80690476079c17384b3094e12d44af82710be617fc274801306be2c7400a8f1f255e499ca38926a802b08ec25a84b3052e006c03481e705ce129c3f0895f04e213a42388b0706be004c14b82e305b600541be4271a386286c523852108e2118c1f0861107c609c41664979a2860d8c792495f80d247b414f823b094e0a5c00d81e705ce0f44957926707c123d62cd86392936340a3f0c23b09ca1f82030c39d07c238e4308947107c6150403083768fc308ec25984a7003601a40f382e7053e47b491e8b610a32134c78f83e7002e5b048d146cd86360c741bb88ff041d0b9e11d84e9047612cc2eb82e7058a0af427292d885cf01a4173823b1d8e260425a84b3053a0dfea87835e802b1f8400a434b857a2d72189c8f511690b9e173829d19390b9e28c823b84760b9c1a8831285cf08ec36792f5053e006c17392d5047601a414b829d1e3e470ca78803d06fe0d2c16692ad291e1b5c58393e51d561f6427c8837099b107c4ce434b98c212a4366861106960f821bfca231e3d0b9e17382c51e450b9e11d86cf086a0a7c14e8297003601a411d895f06fe0afc09782b705ce0d1c34984cd2e1e2c1a266d1ed1436291c25486cd0d8e33842668ca485cf265c4af847700d20adc8f6829f053a0a5c00d823b06fe0afc4bc811d025e175c199834d0d320b9c3668a77199e11448494a77954a13e49f28c0e85cf1a641ce8a1b0d9a52fc1738377066125e64bc8567129525e69bf810714364dfc6b4437f86fe12024afc23b25ea0b1415e83550bae2d1c5598bb522162eca292d37f04e6162c02f846086ff10b414b847f059a3184511915084770a742d8801b12be0dfca7889b704750dfe2eb837f057a2d1c5da974d17650dfe11d84f300d20ccc660423b92be01a400d8297053a0a7c2eb91ed056e4804629837f07620b1415e834f06861a4c27c93e5047630b4973904317162b5ca88437f92f20d7c629897900d247b4900895f00360a5c14e829f0bae0ccc25d817d0a4a4ab4aea95bf27560dfc16e804514ee2c1c8e1452586660b341529523008a56fca8782fd18c20b741f2899514ee011c00b87dd29e2546ca8895d90a4a41324bcc29d053e006c629806923da480415b8297068a0ccc17e84ab03461a4c4bc4c538bae2fcc16282bd21fd257e21a8c6f00d2006c14b829d053e0ccc8f682b709024804162812f12be259c255869305fa25e627c93e512f200641f38ccf1732314c5d9495f80d21204162876b025e0afc23b82b718de0a7c1ce83450976548c0be86a308a2396c4af82e698df) (q (ReplayFast.packedGroup 6 0xafc000835f02f60bcc28c8521925625e20bdc00106be049c15f801305fa56fca8782a3008a0c6c18e811d025e1734107837901563114290817a92f3000425d492b8d764dfc9d54929a6fe25e247fcf1b07e243c22e1c0010592170c23bc477159e087460c45898e3a518a22ac58908a911de10f8225159505ee00082c908ee05ec25d42698aee09a247aceaf084e3bf2208c411249d1cee0cb8e6e8b4747ec2d1422d8b62455c11685672b5a477449987288cdf2ff4af146278652457496645458402556cb2e453d8e7e0f9a267c379041d11362678baa86070c0c5b8407d889a02b403e88fe899f2f0c5e08bbd2c3a2eea1bcc0ab11fe17441bc43e187c60f8400690bc894b266457c44798b7a0baa1d4cf3d07da4402116c5450a7a16b20a2d2272b6501feaa4953280fb133c20d40618e721292000c00100fa08b4030807f01ae24e2000c06101ae0b2425b85b100c2258425b84b50752018426e84ab03020b24083833300020d141a782f3268a13cc10192ad09ea30b456880150526051458895e3204a50f447a41458cf648ec0a2400187520ccc25b84b500c213740c082c9020e0a7427a8d69058a0a4c1ac876b268a13cc682862708f21cec8c089210cde2554a1e8ccb204a0002490ca1b197511e61648107124219bc4aa943d147a332c81285f708f1248650d867b183d189e52486270cde2554a1e902510ae35e2313c67b18290ea625a80610752197c1169621136a2fca1d4c06112c20184022822d12720b14164801900c2265c15f80151cc64d12150c349257a1c948dc406180c2047c15042eb8ab617a48bd91728543018406a80cd002624ac25b84b509560a8416282bf00c20a7c14d8117024e033400980d502de03640598181066603b450395e3059216c40098f1f05d6070c1f183e72d6a189a175c047059216c4a7883332066041c6dc82510fae22a42d880f7209a355c79642a180c20a6c09382c9096e16c403bd1c3193901860308077040e0464914407780ee0184ae782ea80ef018417582c5059212dc03b85b100fe004c03e8e17033612ac083812d057e24a412d82a10f8626e4490958b220a2eac91d8fe3148a3e6c4f99110854312dc25a84ab059216c4030822d030230c46b684f109b21dac1d495792b9a2c545838e370542291258acb07245640921d4c5b107522c52618c5b12c025b146db95792b9a409491583851dd924a6175806105fd0bae03b82eb287212dc030812d052e0b242d881070dae2db491e8929205a41c4a8990e51fe6024c22149298b6248f486342eb80ee01fc009807d1c2e12dc2558061045a0604164812d057e0b144949661254214d429c8d1105d60e74562922085d716c43ca82eb216e2c3691e8c3092530afc096807f002601f470b82a32832562c098d10516c101de03080772b9e01dc2eb822d00c20afc1629621059212dc25a84ab0f2a4134af14077858a08b409884b7096a12ac0308cc1138a0afc72d8db1030248a403b82c908ee16c400982ff05260964494844b1ada380c6db8b0d2af101de16485b100ee5bcc33d923b2bba42ca6d8d229059216c411689c50302552c6d894711b6e55e458680769cb7018411682bf1982271409884b7096a12ac3ca8db1059211dc5b08e038b623ddcaae844b1c0536c611689c52a96281203bc2c90b62041c03b8a1b2af2380a6b6c5b12476577458a4cc180c248225cbcf2724562bdc5a2866517492c5686890cd0b923f42561d11720e2445484e897d21c901860d2806094af132c7514953a55e0aec630954c8cf735b486f400194ae19ec01b88e926b200023bcc5610ef119ee52b8427158501de50d807680c30b24030964112a60bcc1a2834f096e12d425583330302041c00a82930cf62e5c588ca57158623a401b88390f32109c000d423000207647dd4ac39eca3e944be8f6e94af41dc7d18ffb2236429c0199372940b3b2caf1467b859219ec1d4c3a921fe578a33dc2c90526489c1d495e32b4a50f481241459fba43c484390eb028a125a030c2c500c111e6474803710721e640a1800103b23fb2030c2c9002a254c199847900c20a4c16484b70b6212d42558a05162a380c33d8a571d8e109c7c24a5794ae286a502c2c9096e16c425a8107083e330450d8a0506c61fca33dca3d1d8e43ba030c4b7059212d43b58997073a08b415f819d09560ccc9578b1100c24ab414984510cf61cb418e837d0fe60ea223cc997059212dc11682bf002a067425a84ab12a60ccc27882931586065c11682c9096a12dc23c839d0b6209140838f530a7e14dc2a38db104ba1c940068011005247044c383631cb6332c3854e5b8e16152450d8b1f147a07648f94e038b620ea4af18ccb18ee2c7a23cc5b108ee11e258ac2c90b62349c6658a1b163e076458a4ac3932e0e7416485b116224ab423b844b158648f442bd4d50bee215a561c3332bb101de7c290ef1e2e43542138076940b332c58f80330a92332c5028a3c92a7254c1648015223e59041a2834f045a067425a84ab06662b0c1518e5b0e561ccca0d87111d692b0e15f82c9002a380a4a9c2c9002a447c1a2834f057e12dc25a84ab0666552c2789169054613648be958b023a45c4365839b13022b0c4a9517186660b245cb5169a23e0d1411682bf059200540ce8e038402080c1518e0305f9447e162911e9cb7) (ReplayFast.packedGroup 6 0x508211ec0871b1a402a03cc04f07da01e204dcf73010e402c84c92f313f5024602d8cb0800b024415282b320b200148548587058256ac85585bd01363bfc2d886a72116021c805802f1f8e36343e887d90fae450c3d688110d9e0a14141907d001206341a0838502a1026e048800521520b0415f927b0b6248d40444005800a021c11e8eff07e20bdc5af4005810e402c11e8eff0ab202441599059054a382c70382c1282e00543e890ab228620ec2de8eb511aa0a1484c80050136025c1f889b5232e086c850937502ca4fc4b759094847b024404382c1057e08f4855886305ee022491e923509722b2a11ec09100b60acc82c82a5010a021c805803f23c63dca048cd0f01223b2c77f4091938e3c9c85480872016382c7038ffb209a505c3e8883b005e156411e8575009e53946048fbb1aaa4fc408581090e96182c3438165012222d4449863b0b72109c44486d510ed024643781f30122126a7fdc08720163c9c85494170fa220ec0178e0b1c0e3dcc14f8295215641642de937f212a013ca728fbb1aaa4fc47f7821b01d605949ba49c79e4e42a4043900b1ff63bfc4e3904da6fe42527fdcd0f1d95271e2ac941707de271a687c08720163c9c854824703024dfc84a8fbb1dfe4aec9e385350a7e06946874fed8ab2271ca404fbb8ab20fbc02789b49ecb1a64b8b4f27a572018c2c382751e4e367c8504f27ad665b948504eb5854a0acc75a4087810e0a6c7b94e6387821e4c41940879e4e3bfc731929721520104042805d212a0fac5af4085810a00040434f53808245da793cf27084e3d4a793c2931e4d3d4e14e90aa9e4f4164015908b21420a74855855d0f2620cc3e583c1215215a432a8f269e9315a4b04484b8b0a212a793c3ed0b5a161484a4eeda94600148074ecba4fe4282731ce6305f13ad6a3f9058810701740414e63853a398c77f8ecb1dda42a41f68eb49ddb3b2c73183f11dfd3b2e845829b1f8e42ac7b9842703b2157407980930526416275ad0951cd715a42c293109cc742ac73190a90aa6422c149829b20b23dcc21380370f2620cc47441998332476a731c0d3256d218e14e900b18963f1c0c0829f1ee6422c0ec8d8d22c6055208cc11910c51e4e04991310f26227c9fa80c907125a924c9c5bd0b7641ba40ecaf107162d7234dc69b0a791fb64c9964c871b1fb440e838c9cb700ec01b8f4e9c2f12048634e038eb219626a8cec91d723ccc6a88f309bcf487ca5b49ad852a26b26dcc20320d5255e14992068d731d3c35c41b9840206e44ab4db180e629d2360c95322a1185e30b86c09aff4fe499396a48d9b3bf477987051dfd05263668148912314e429a88909af300ec2b088c09adb034c694c0412c2534160008ceb89721202660c22f088d317e21b89989863440c47b49838e8e30c44c14c45910207bc94f4a418cc604e45204c3183de4a4a616c4692369307e0b2937098330874343833b19d52536074860d129930563a285e10c752f3e19d929a8f37086c039874f06765914952444981d64694224879a962b086c039928695432a843a8951495432f6c3a58bdc937f42f48e040d38592034cb4c84a90b6118b616295de8a0f0b14470425187320e7447040d38592455c069862d0b621b0c0f381fd000252f4aff8129023204b415f847d04a24a5c02096792bd245b44df80590832141c4b1c2f105f1141e28384b304cd094615f847d058a0b242d881e722ae0004a5e80d312c60a441288aa105fe12cc6bc4aa1abbe5b545b042518592455c096811f01a618b42a185b119ea1a9c730893b007a09443eb88a92c9e14a433091130e0a438a4b1c2c922ae034c3168543250918b616485b10d921b0c00094bd01a60464096862d08be556439e84db246d18b64b182c90b621b0c0f39157000252f408f82bf08fa18b455086dd0dd20a44aff82a3252e01048b6923905f12a86096811f058a00044b182c922ae52f40698419220a079c1ce95df1c25258e16481e7000204b414e82c515420e7417f896295430b24ad685b10d861ca2069c2c922ae0004a5e80d3025a047c20e80d3023e0a7416481e70b620bfc36486c303fa56b484985d7059216c42ca84b30592456a143c5bd050d29367a4920481e700dc079931492c74f3c709418f807a379a0c2c001058a0812069c00118962f3c096811908be0b24af485b10c0a4df423e958d0b2a01ac58a84c302ba07fc17f84f101a6305425983a100020b24552818513d6497443f87b3031e258ca278aa0831f0e840c78af103b2293260ac2c516b92ff65ef8b9116024cac5064b15825a046422f82c92bd20bfc16485b109662c525e7c001010e0004625812d0232117c02c82c90b6212ccaf4937d2d860bfc58ac2c500024f3c6e14b1198be208a060ce6b1afe34a201ac0352b3a0302565cb6914d601ac5888b3f01d22b2a588c089057a370c25b879495a30b0459f4acfa256043a565c223022644a4440851093e72f3c5d949b98b0a5b824dac02f275d266628c96f0932f0694102497980220064042410580ae04124b3c4b3096a0d7a495c32104e91486328801489bf085405f81da86f32e94a1e8bda86e70dcc0bd892b05e60afc23880010a410dce093892b068605ec17e82dd05b60c6c18e847105920a8c15f811d025e173410783790ed613dc26f8372925700044b3417b858a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d66e48faf0c9a3b3c01a8fff0aba0c347df89b51f6611d47fe8569053616b47a785851fd20fb44e38fe088eb0134018855d0f960fc42bb882f2dfe528c23a92fb226a18cc10d9433182126d63268ecf061a37247d78ad11ffa1f2c417914704be26d47f4829b2caa2b7c7a74ad18ad2252a4dac0351ffe15741f691d11066227c417883b228616f42ba8d5527e2498414d868b1e9e26d4a3f8c1d0c663a34b5246d5a4c23fbc36a91f8933b10dca1043e992220fa235ac44b2911075e1f885571dd900d614e85d7061a3ebc7fb86b5020e049c7a78015052e0afc7df8fe105fe024c01a8b6b167e075c3c0851916d11ad658c86b51d9e3ebc4ce8ff70aca00f45688567052e3efc75587d11076451c186847b129610fc56f8fb31fd20fb41eb4ad18d6a3b3c6048fae933b10d47fb46b5933a3ff47fb8faf0aca0c3400a829f052e3f547a78fbf05fe461c3e887d31076451c3b98ad11f6630d47f483eb2852558c1eb83bd150e1ad48a44c35861a2b7c9a184a708fd2b7e21f844b1fe2108ca084ad1933a3ff4186808916be48f41f58fe909624aba4dcc4b30b61160e61a884c861b2b447df8ca31f5e160c4dc8fff061a3b3c317900107e22b7a651c30d1d9e3fdc32a8c0993823ff2568c9b91ffe0c347678ad11ffa0fc41498faf139e0a547a74b1d85263eba58cc29f1e9d26e63288ff6861b0c34326c9b91b923eba186c2c916323fa402e8ca7061a3d3c01f9612861b004c2138fff1fee19341864b1993723ebc4ce8ffd0ab218bc1f589fb93f6558a34dc0a5002600fc589892b02de078a186c41f1b0a108c7f8830d0b8e112cb73869a95bf3ff4568c6551fed283e000943693f7226441b9398937326747fe829d1ffe154c149829b1fc23efc7a789b9138f396c4e2c4271cc526e6020808500ba3fa44ce83eb1ff926d62de8e5b0865267636b8ff692a7192c00a46d78caa1a962d8864181a6277a2d4c42b22a1160e14d8f4e84d3159c32085a90b0647b2003c269000e2c6486d84231f0509a67d686a51b91001e36b80071eae3e7c7cc91cd1d55001e36b800720623a4c81540079d5632b43e88007027644d48278269222124aeab48dd100ae01640f1491b84be09ec6e7805f00c6078a485c54100262c749d2850b05dd234e26984ba90df35bc0ec8e2c849745e412594e290c74abc630962d12a5210e95c80b0901b0d9477847ed9eea2c123d3d24f25991b7e74e87051d2d18ee8a28c108b7331f41638ca285ab1b7c16a935c8a1300dc50744cd8076056446983c4891f06f41cd85bf007e491a241c10d16bd0fce13d8d9319a6507473441b580020b240da8ab0879b42c487286b321d10eae2b0867c86930b2400a41498a1205220f5c5bd2316460a0e2c1c523e906d65d28ba3173a087cb9d416b85be2b7a086c10d096a2da2086c10d09ea2dba086c10d000229ac111851110f621c443f886b096e2db42558b650d0e0eac266410d821a12dc5b6410d8692133409d81cd030205543d2885d021a120c247410d96c200045358349099a25dc0da816b03d607bc3a6813b039a06040aa87a504461444440912910f621c443f88c707761db405b83fb021a471c1f88d79276506d60008a6b0446144443f886b0d0e12743a681cd03020d240aa87a510ba231c0da916707d64eca0dacb61000229ac111851110fe21ac343849d079a1d341a4813b039a06040aa87ab106a1e9c40687a5118e221c27e8977077634543b686bf01ca06d4bb787c88693000453584b5096e12ac5b48b6d16ca1d34a8f868710fe21ac46383f30666069435f8595163e0f1c9698b590692370a1f9c00114d612d45b484b716da547c43f886b09562d9434385b900d60fcc31d83c70f864b4c5ac463b96d229ac7f18481058e2d742628ad087e700045358b6d00d6547c43f884304462d9411385950b62594cb4c946107e60b1c5b18b5d0f2a131459f810322a2448c4e245b9844e47fcb10943f2412057424e83c7163e16c43f680b08907120c2558b64899b13745b344918e5a1c94248892a863b1c9418e89ee8973004c75b449ba2e6338441a423da566493c197409bacca20e2043c1071236011c8ac40798b6248940584005a142021c805823d0fb220dc266808720160014855855f047a1f643cb878d0936041c09681271dfe3dcc03c8427212a026c6548dbd20b1126e043900b007a0014855855f047a1f5444f87d90f2e1f448a3849b1ee6273c6c8909909723bfc2dc909507d642a432a927f1a0a16c22dcc23d0fa2451c24d8f73010e402c01e87d90f2e1f5444f80052156157c6c89099084e36f42259059121611ea25cc3f107da42a484a86551965126e043900b007a0014855823d0fb220dc24d800d007e3bfc25c94e9213112e6043900b007a0014855855f047a1f6441b83c307e20fb485489b92129126e043900b000a42ac2af823d0faa227c3e89147052a416424d909908425d9ca08862f087e11ea24dc295014a0384bb9908b014a021cb7682fd284248341638e1e800b001414f8f72800b0014083849a800b12e485480051dfe02cc11e87d90f2e1e3403c809b212a356400b89b8893708f43ec8651010e402c41b849b13390016328823d0fa244d4002903d01a649fc43185b1134e425499082a519820b3225cc651047a1f6441b88e71dfe04b4629449b883e) (ReplayFast.packedGroup 6 0x2c1799082815b02b414e96bb0006030c0058ce905e6001407b8778818f45cc41a88a9105e1fe409c8663290a521c9ec849707561d0c10980c71a624cb2062c3f12dfd030e179800319d202b4005829b083e031406141358526419a062cc3d00761f2c1f888390f3203147c1908321d2090c09c81e9083a0a4ca119062818b20d445488390f5e20bc3fc81d91f3e266c7b540c398364392005c29b00060a7467480ad018a0bcc0028243027204d406196bb0856002c7d28ebf02a30fc490b400b853a02b4b5d841f19d2002c79580950a11002e00182f3000a04e4121803b083e002c8708d37133d002e01d8095001620e48f4400b8f5e1e6400540c38076107c88d8f3d0f9610dc21588391f4e443c3d78799012a002e0a8800b00da030a09ac13521e6076421b8fa6826b001409c824300765aec20f829b085604d447f8f891e364384b828095105e20e40059147009a013c600904b21b210fcb2a413583b23e5c7d28ebf0f9620bc4199143113e358c1498f66818b10dc20f800322e620e43d7803b05e60314442916f1eda000c20f917310721ebc01d815900121e6498a40c5883e000c8b98835115220e43d7882f0ff200ec14e80ad2d7633a417980c50212090c09c8663290e266c9ec849707560c1478c8e3d1f0e352c353841d06e6362c54b4109a11207647b840c585e6000c14e8ce9015a10ac20f91731066227c41a88a92d761bd406289931ed1031620f800322e620e43cc882f228e00ec14e80ad2d7633a417981cf03b2074c6fc8ef31bea421c84083f1012a16ecb3380c502120bac4b986f9092a493409a916092e700ec0a6898b0839228614990548deb45cc41a88a910721ebc41787f90076090c09c8663290a521c4cd93d9092e0eac1ca868902c61bfc10981ad0dea077c68f8f851f021ee45c593c88deb084c36d81ad0f321bd405a841d0016336c7888f1701ce47e431893c88deb06b406294230286023c9808e272a49107605a806d001509262558a04833b0b0450240ad9cd60a6c056414b914214a2056c56919d20bcc05681e70d9e3074b298d4d0b5e052c275846f0eca25cc26a859913fa1bd20a5c56905e6079c3679225029612ec9d5824882970674122856903ce0bcc14e8ce9015a1b3c60e8d4d1232594c0a58d9f12e61b2c9b4841d04b2302a60ec1e709ca1b3c2788c1d059230dca918248986f07342ca8333069e0d144e386f3192e145c43f88c7138e30dca1e80c718d130de620943d186d30762798af8966b5bdc166422b84560792466d6d9119a52624fec29306f502b614e89fd015a367c21e49fd9b3e08042b4829d13fa15042a38d9908be187cae149fd8ad2080c14e843d09960804122903728de27942448d990a7e16ba4cfc29320dd264e382855b133d24762f1852f05d51fbe0ec80330272198c1b291e102b117a609c80990fde264c01d855d23d220bc41c883322861ebc44f81590bd207641c4891d1f2d1fbe83c8fa7221e0d944fe87ef23d5266e2b081390cc6365a3bcc139242d05063bc867280070a6c001829d1e9a0a4c14e8ce90282000c59a8ecd05e600d401586731fbe3f147de8365006a20bc3fc8c851ff10c3e20f8c5b099230720a0c0031b3e254c7fa4003806a000c3828141061e178e2ad867d247e23a2187c29b006a000c1798f4312fa0a4c7a04141806a0bcc33186611f8504f62ad85e30cf9000e14d800313363f6a028c2931f6d000e7a382931f6e3b1401a82f31f82000c1b6836b0126156c7ed84271ab6357c09e8051201d04f61f8813c80a3042c08480930ab6109c2de802b0cc6090c8e8917f01e610cc41786ff03ba18248a187b928fe472c3bf888f0afa0144187413d9b3e3f72001cf471d8a00d41798fc10cc6356c6af842711d220bc41c87f90f320b64004813d0006050498a810902164b02670c67d247e239a660c5052cf12ca67bb8c71031a2ca2158c60d056132ce1a384c2972f2e5cad495932b49012e049855d0b7a074c0e7802b22fe10cc8e8900f0e8a20bc084914328fe183431e88b503e604d402593d2995b22a489242558abe0952653c0b10599328e09c866328a12a3e2108a8e992b07fc0fb820717e20c6c8fa82e898cb04e43319132951f2a3c7ca85d70bed2b763238480951f437414d9027221a36343eb88a91aae4422449d67722cd071600981c4911b1574bb346c182061b021c1c39b07050a8611782a086ef1ccc1bb431d8e6a0c723f4c42b0c99045602f81148383070477447df951e143456e468d81a602222edd25910f6472c8f38dd5110222c43a893c50f064fd489885db0c1a18f42a9857d047e15dc3f487df01d249a4608839709fa46a4449868d111924968d3892496632cc48fb4277848e09da336c42b1bc510ce2ae843286ef19b41bb46238402188a61ac06b1059307620d8e39082930263a587451929296e1098215042e296a58ed02d1c52408258cca1b1ae92b7e59f8af115562dac5b4860d0426563a39cc739126612ea4f3cb612b8232bcaef47a382261e8c4b546298d4e5a0431449c7938e1d343a78c64938f32443aa8c68936b15942ab902c88eb0b1caee430d9b9240b201acff7006a3ffc1868d8508ea107c21384211e9e3fc4a4680a51a165bb4767864d1fd226d44f38ffc936b00d47ff829b2a9e3eba326c44b133111d623a8dc91639)) (q (ReplayFast.packedGroup 6 0x198c0168139084e23a42f18497099a20bc41a86ff0ff222a4a42948727b203c41f8806f29324f4c8ce408d8092025c002800b19d20a7400180ad10a6352c1f6808c815b02cc8738e3b1c7e15843318139048607340e980ad017219ec0a087e90dee435c1f68108828300b46c587e909f2435c87684bd009e517c8b340ad8cc600b409c9173092e20bc41a81830ff222a4a4393d90a1219f2024c29d00920a6c7c3408d9cd6435a024c003000a198c0a0800b012e02b473581cd00921b3c2b4855b005a04e4121817b244a16c42b78d8705920232024cd1f1efe0fb4024408d80860a64070808d014a08c490d417b828215a49884141815a156c0028003012e33a4199814102f603c41f880c7818e1fa4547417b9c5e470c0244141943603c601680492cf638ca024c55b0cc600b40a088552b3e1bfc37c882f009220c2056c0ad0b7a09f42ad80050cc6000c04b813904860a74179888510a613343d287ad07e20fb444488bf0ade4f643539335151e43543f48ac2815b156c00286630006025c016813900160ccc4299255099a0fb41ca8421015a38bc6ee8e271b7a388a056c55b0cc600b409c82432c7222144299255099a1bfc37c87a50f561eb41f885dd0ff214cc45f94870d1e4f6469d86bf0af22314401881326dd025e001800519d20ccc0bd80971e36336c66b8561015a09f404782991d65023e01d86630272109c2f188e9092e133437f86f9105e20d410981cf0ff222a4a42948727b2058c9808689102e206440a880503e6229c18b808f0b6e0992056cce9012e05ec78d800300760014331856119ae336c09c824306663b9c2de80ad22e6125c266882f106a20cc10991430ff22224454889f290a521c33e93d902c60db41b586ff0502077c9e9918328fe03c4304831085031a3c3de87b9100a223c2bc8316815b05ec04b8ce9084e02b204bc09702f7002c0028ce9053a000c79e8f1902f63bbc14088850f4a1eac42e883522e60a646388e01097a459c79a417b853a33a479e8003001615840028cf71e320d943f794871d7a1ffc3fc80430f5a22e444293d9039a1a9c6328f29014a03840bd8f308503076414c8ebc821300ec0a040c9884e133204bc003000a04e467482f30cd2042479b80971d7e00cc0ec81590f5620d4474409799d233f46808003000a04e419980c905b2200443393e7055604e416c87fb22621ffc3d685bd28060a1c0ab81592816025c10982808193001467480c885570a647784109800a000c2ad870501de0a6c002897d19d20a4c75640ef8066076452040c985322032002cce905e60324668829d0d9a3bcc08480ef000a002c00185a105323b8c23c84211dee186477a82c9019a52342d896ed0911032606480ef05e6367c1f68e6b2119032600182f3000a0424077833301920aac7358df51bf200b42ad83c3105e20ec2ca907f009e0f549f786130a5a15ecacf81410dfe1be469d42ab80060bcc002802d0212156c1e1882f10ba0324a07883b0e0a050429682ab27de423a155ce6b01dd03261798005000600b4084855b078620d445480c91aae0bcc0778d9f2135032606481cd05e60014001802d0212156c1e18835115220bc42e800b210a04ec29395af097a1bdc27c851921050326001802d021203bc2ca82f3000a0ccc15582f3000a000c084855b242e0024016829b000a156c1e188390f323da421380c88557156c4d983c310721ebc8b7870524820504343939d0a5e21a44628d031899042614e82f3000600140778ce91dfa39ac67d8109005a15841e188390f5e1072077c2f3001633a414e800306e203bc8538efd000a1554473882f10ba20e43d7883511524294016813b0a4e45bcad784bd039a1bdc28c84f881df0bcc00280ef0e0a0dc40058ce9053a000c1558efb1c0a00b437a86a706e61de47b7842712391de600287050ab6010c14c905708f22a3c05280e1039a230485146f5a48214a41f688bf212220dc3f48a8f22e50aae179800501de0dc40058ce9053a000c15585a1024e1866021803b000a1c142ad82991dc611e42108ef5014a03840e688c11df116863828eaf11ea2472155c00305e60014077870506e20fc492086a70b42146415545a186e233a414e800106e60e641ce835e855703bc1798005000600b41f8855b078620c43b9870519c214b41b8800b0b4218bc24040ef86e20bcc0028ce9053a000c1999089210e3bcc1f882ab0a32186407785770aea40ec83f87eb068632ea077c67107e200b4844855b078603bc417461987e200b42ad83c3106a22a47459084855733a41798ef3000a0a74844855b210e0aac670437180060bcc6748371053a5aec30c813b242e1bd4084c29b02110dc61b8909c8deb0014330803b02821c14841461985e6426a1b8c3f11ded0aae330908481df4984450404990a607a410987f9290e06b4a4286630272090c01d80ef06e216f44448049119a15c418840498092025c3b640ef8d120e540b18139048600ec40b8819102a201446381f3114e3894a4c80ef0ae218c42db82ab0c3114263a18495835a4eec95f878511b24f4c02481f2883b45bc85243058ff2521a061cf9f1a6e41d2056c29b1d65002e00582f3000602b4061841f22e620e43d78885053a427c1828003015a107c8b98833113e20d44548992860b000c05680c3083e45cc41c87af110a) (q (ReplayFast.packedGroup 6 0x3b40838001018601ac13d839d07320fc405c921d07e5030e0618e188147023405181090a4239e2084c0a30182006c4e085211b41006e051810902ae00543288ce70146042400d815799a6384c0a0c12d02690426060810906660e741cc89e0821312dc08441358ca2314a084c333011a50c412840ed84f6097c1cf8399194d030ea18800104a1030614e80a28173013401885570aee0fc42d140a38146062c076872b0e661c441cd829b0526347468c8d3d1a864ff468b40a3811a0e6c1cf80b30146506414980c10172030c74b8dad19ee0fc41de40c38166030401b80c3016603046c683bd0faa291c44f81091cce0fc467141098f9e1b7c4e0893c818736ac6cd8d951b66330c1f885bb139502e6059839f0736028ca0c80c105260e6405c899701660e7c1cd9419018202340618e531b563a7471b80c98e0a21da061c08d286202cc39587330e220bfc0618b6d1c1e1acc72140c3873607ec101839903ca0bfc3f940b99b9236b2051c0b3011a5aec39587330e220e6c1cc82a3014602e40208427018637a474e8e370e0a11e46bd40c3884e00dc1cf83990186376c6f7870501920b3431785e7114620dc1e083eb2c263782064c39d073200040c28c3b1bb1030e21380370186041c0968b212651030e2de827b0aee109c01b823f07360e741cf8399059a18bc2f281eb0866227432d83eb228625e4b098108814702cc151808d2d761cac39987110146030c21380c9199a33fc49e847919790326213803707360e640648de91d3a38dc3828d7f039a2c1a064c427006e09ec12f873d041a0e64062862f1669030e059872b0e661c441cd8399017338f46dc8b0681475aec13d81070186013405184871d2d028e01b842703ae37a474e91371c6d023613d825f0e661cf4106872b073a0e64051808d01920a7414980b90caa4f4459a95e703fa041c00087110b0a030c0a081351bb637646f781518e0a30ea0a0c39d0732386c72b83ed246504d6213855d04f6013401b839b073a024ca1189f7201e1e4409983ed228604261788e2127ee37ea061c037199a33dc49e855d2bb502e604680b904f6097c1cf839901860b34058868d096e02e4061827b04be02341cc80c9073e0b340588979252e0e6c1ce8d4d12c50326064808d1b260e741cf839902124f3c00082cd0caa3682084c2ff011b03240848d950212032405c839b073a0e7c1cc86cf06be000416686550c9639841519419087a0232084c39d073204d2051c0c901720e741cc80a31a3a062c68c8109026b000c367835882130a4c68b836504f60e6c1ce83031a35032612680ed049a02e41cd839d073e04d408480d327a2032432582a32832441421e96f512f245ac17b8b60821304d4084827b04be02c46e48427084633dc6718ce713a613d42ca839b073e0e6428c8b96826b042409a8d9f19cd04d61cc8996821302e403581090e660e6c0fd82030732367c96a8e2d03ca4834583410984f609341ce8e4104be01ac05880b9041207ec101839f0732079417f81a7161221bc28c8ade81930e7c1cc80d30599030e06991c8817302cc14d80ec812f4bb4606408d873236e4afd406f8b0e30fa021c18d2425002e09d88ba800b001416381e6800b000c36783610346060400583590636367c9ef925f001a00445f38569063a39ac02180051ce64a5c12285b113d2594c99a8d4d0ca614c40a4890b061e01a4037917310721ebc0aa406f87523b1c879400b8d9e000c92f800d0ad209144ed85b12ca6002a021cd9f1fe9002e16382e2800b000c7398d9f1c29000e05c808d0086000c04b802d000a002c14e856101e2079c16480c92c72328c0ea81d100e601bc53a8a830186136c27384b915ce29ec53e8a810da60fec3a684c6819302e40018005012e00b4021808d01e2079c164813901921ffc3d6888502ae0e2c03982c714e10326021808d053a02e42b480c90006001404b802d01e20fb42b08139290e0e240ac87ad117e4f6435385af0b0a367c87c40f18ac2369a077c3950d1234ea064c003000a025c046855b00861c1405c8663005a0eac65188b903021fe4a4283010d9e275c1af40c78592000455e40b9853602e2061c13904861db43bb87a511721ff44cd40b9800a02340218003012e002c674829d2d7602e406181d90272485c26687ef147a0fc4b6285f71b7a41da061c663005a04e47d183f1242e0f0c05681d5105e1c0495f83048173010c0468705053a5aec0028ce900060ccc05c80ef0e0a198c08496391996031ca8840b98086023438280050cc6025c00180ad87e20422046c08d053a0a6c00180431f4e076404b8005027202b4046829d0536000c0218fa703b2001409c8ce91cd60ea46cf893b077d02b688d96bb02a1023614d808d0526010c0018005053a02b46cf96bb0fd202e47b38fa51f220d942de857519e23e8205cc13903b20322056c29d1276010c1498003012e00b40028f9f03b2030a046c293053a0a6c02180030bd20012024c5691095010e0248ce9011a23fc14e90f30aba000c0028139001602b4213842121d23e248708043014a049c07081cd242d02b602480ad05363e22056c049012e023487887cb105e33a447f8003005a001409c800b066643a428c80ad009a013c82590d90fd60d0c69340ada7a604d2046c0491b3e43a2024c003000a025c0248561011a) (ReplayFast.packedGroup 6 0x3a42ec85df09fa37549349259005621ec8e5881323ce0ac466f93f9009a4f0c3c88fef0a9518ce6d48b268c63401c2614629884e406230cca8f2229079614a89ff03c9184e11096228c1300fc0f0830482f7004c229805d02f517de02983e28bd3503446d8c7e86df06b41b745e3950e30846099447184d17765d3943d17b9172e7af842720a516fe1008a571b82151c81b401b803633022dbc01b1929168e00d867e8b43006c56c4599803631e22c8c01b0d350fa600d83e88b13006c4954269803609a208cc01b023114f600d853c8293006c0a4422d803608b22bdc01b1d3515e600d910a8a67006c5f540a78036029a298c01b2331149e00d8ad68a43006c33645098036313a0f1c01b03c5141600d8b8e899f006c96244cd8036315a263c01b158912e600d8c54894b006c91b449980362fc2244c01b244511e600d9028883b006c8a644038036172a1fdc01b23210fce00d924887b3006c753411b8036046a1e5c01b15c90f0600d8a10877f006c50543a980362c921cfc01b14a90e7600d8cdc8737006c50943998036281a105c01b0415014e00d805286e7006c39f437180361cda1b6c01b0e610dae00d872886cb006c36e431d80361b2a18bc01b0d5d0c4600d8674861f006c3354305803616fa181c01b0b310bf600d853085ef006c28242f380360f2a107c01b041d09de4a0827685c7497c006884285af017465842ab97662ed415582d714e6088c1798b8905c61452179cbb305ae29cc11182ab17720c7c8cf8bb7176621ec8e591a90db629cc1118bb509fa0bcc61c863116be4f0c3438689175e2dd4b65825f057a15f45a342f38db62ed43548157057a2d1a171c98b057a059c5a342d7858a0aae5d98b9905560004a7f943c85572e645dc8bb314e64c1425282ab01660b5c5c482d9870e496a16bcb99176e054c5598227248d0aae5da8bb917322ecc5399305094a2edc0a98ab3131a578c896833318690a9e00d87b105210a0610d92f684f706841bb4265843a0b5a128d37f2b765a32121c70501a108c60688d211435084e1338b06841b19843318f6d0846425a003c4e90ca20b0432582c9058e0834044800716be3c7c9bf8bf30161001e00d829f041a0a743278643058217e42fd8013058e2b94496800717722e645d995e324560e1c19992332e6e2e22003c65118de192c4da82c9011253c475587d30ee61f643d68f1f26fe02c43f09511238615bc0348e89042612ec1af84dd09265a5c180942d000d084e05889b5059218a4888420d853e089c9a285fb0906006c14f85f9053a193c321801315ca24b467286a10d2508268128b988333006c0cc957683d7006c3228bb083bf51042cd858883bb0b3c08441d5867631620bdc01b044e2822019c59b1bcd002e019800a82d3112c5274159a83230a20a1c4270e0a2472092c00311220972084c2fd00060be2040c0032541015630f937d194101467ed81431d8a0424028965f00aa3f747d581591fae0fac0b4853f077a006c0a18ec500a2016c0bd8fdf0026107c21084271fb23d1c01f8081014a250c8df816f024a19b20b4c01b00aa3f740ac8fd707d6050c7628051007a016c084817b1fbe004c95d8115054a0acc7db81691fb20ef420f84271e8e00fc05289431626049449b41698aba10843f388d482b3050c762805102f63f7c2c8937f0d6a5954b4282a51fb210fc7db84210ef901560a18ec500a204240bd965f0122245a028c1431d8a056402882930ad20104084868d12f227a47ed89952dca1954b74405182863b140ac804102123f7402883eb2c263f5a028cfdd02b2077c08481431d8a056402096131fae05ec7ef855d03aa00dc1e08833113e20e43cc882f10763ec42bb81591ab6357c02a83d900a2450c01b85770aba16f48c1947f1212508c93093d32d4a18c431982a7042a1a2c0b486d483ab05640bd8fdf084e077a0accfab02b24cf20e7c4b508fd062e41788e882b3062c7ee81d502b1062e7d583eb1fae3f6c0e78dc8828701ac0f58fab02860fb41f88fd71fba3f6c73581dd0162062a101c4ad08fd077632a8ad0828705ec7ef855d04063d1c21391d11066227c41c8799105e451c41d80311ab6357c1048fd90b7602546008143111a1f3c20180f301d6182c0858745035e1b640ee87b90f7e2144438877f111e22c46e5927309324fc431e42099fb605ec7ef82031e8e109c2158baa840707ac14d8faa83d7080c7ee83f102f63f7ca0b83bd261607ac7eb42039b920756084841f1fb6074628c96de821305ec7ef81070aba07547d581d11d8a04240fd8fd68213006c0e88ec5057e0b140ea8fab02f63f7c2ae82c9020e4dfc7d88e691fb60fc4097811d01863f742d8858522ae1b2436194bf0212133a0fdc3ed2aa907ae0e78fda83ab07ac0ea8fdc83d70b240698ec5031605ec7ef855d020e0a6c1498f471f6e109c96b41d583a23b140ea81df85363d1a0eac17b1fbe109c2ae810707e2403c14980931f6d07460968fda839f05ec7ef84210fd23f620c5c3f107da3f747a48fd682f705ec7ee829d1f56062c4e08ec4831705047ed417b853a0a7c3258fdb003605ec216822c82f73d6c0accdc91f55055e1cb8c2e8213191c94c40ed8aee18ea061c2a3024e0b32060ca53054502e604a94588147296c5318aa2811b155c951401b811a030400d806b0146)))) (q (q (ReplayFast.packedGroup 6 0x4cc8b245238da2288434c8e4484cf114c0f1417b8e9e184a0a4c74d26ed051e18b810880cb10dc25996f108a60b240a3806503c6373a0a3c43709665bc422984a902d24abc164817b0ebe193c29e83e70a8202c419982c909662b7425b875f00260a6c16381471c9a148c0a481091b8505262598149068e177c91c8266828f009c06780db0cd6051c0f1466b82124b441ab466980262464750465b8c8e0bca327c72d0d2e14f2321c05708c118d60e5820e8bb7072c182451f95e22cfc5b5850d2f0a12fc5358001058a28a225fcb690a3e2d9c2ed84e3097e2dba2edcb6916d62cfc57889652f0a220453588b10002176c5b782c516ba370c4118333279e16547b245db96d62da459f860d15e20864b90451f96d22dac3a8850f110222c459f860d097e2dbc3ab8e7b12d6175c2ca838f196a5c5c5ad83330f06370c1628a6a897f2dac59f860d097d12be59f84af167e1a9c36c8b690a3e29ac2ed8b6b0c6a0b1c1464635967e2da436c86a70a3e29ac2ed8b6b083e2d7c13f8881225218d455584830c8518d659f80e90501147e164800116d648f455585e115c112be1cb87430d4e1b6428f8a6b05922dac91e85b10bc21834b03863516c622ac456846b095e22f43838a0f0d56431a28fcb5f01d20e5c25384b516ca2aac0b2821b129a2dac2748af10c8606bc9da87bb0a3d190e163881c8a47148c11c44cd893e13321b8c69906e118eea86961f1fc5055e0098918809301240ab40ef809203ba24ac0490929012e024804a811f012404745c1809247e22d0c0492295164602496d88ac701246be455b80921f12296c04926bd147e02487c683e701240f9450180921dfa27fc0490f9113f602488dc895f0124447448d8da2288434c925087ff06942c4417b84a6048400983ff007e05ea245c1cd02a905ee0b79577096a05ecb7843ff80ba55a21fec0131245095621783d284a7027c05085a083a3195c179418b860616ba04ec42b08960174129404983a20ffc12a848d09fa027405287e92dda012465f83ed1ac9012612a948d009213fc0c583eb07da33cc676836522ce224c42f8cc5107a15a425792251991062e12a87e90316012427f8e591c9e459c42e88b91aae388a04ec3ff03a213f402484ff013a0ff46b58e6511260a6c6ce43fd89160ff204ec18b1b0239b40c5804909fe3a3c8b3886710c21f6c42488cf013a36bc14c8dea89fb095401f81210b12066c0d086090a61123612a85190a0213f424681210b1212ac646448d84aa14640c5804909fa122cb3d851f1c9e1fa4643848d08423a3a28fc049091659ec6bb8855105e20ec3218cec891700c401d8cbe87a704842c48591096a113cb7841d183a2341c0e8818b1a7e00ec02483fd1a56095427f87e91a4a0f4c69c8d3322ce59ec42f889307da20f46868cb9095e034cb2f8d1287fb0ff442294e887ff09540e8818b0092107c21b842b1a7e34ac1fe9147105e45cc68342558092062c74083ff1b4639d401e82550915140e08f8b1287ff074414d8d2e83a30744024818b1d0239d401b850283a3012438b850109fa07442ad8037084e59cc1e283ff105e20ec732842b0a321fa464c8e4f06b612a425583d3095e310c64d8c0515c5140e2139672895f140c28094ea83a3062c0e88e59009215841ff87e91cd9074601b80490ac2062c2578e990a3e0fb467c80d31d1e122c8a08835078a107c0e8451f831600dc024967b1d1d12be01b83d300911236b3d8e6487ff108c9d383fe8873158433991bd106214b444b418b853a062a1e9c3eb2325062e0c5829f07a604d469743d3831601241e984050fa2217424581351ce90f4e09a8da283170a7c14e8297059200540c5829f0a060bfc1e994f716c50f4e27e8b688317041c0968da30092158c6978de51c5e024c2218d7080930124752818b2cd9094eb7896e70a3e0ea20c5c253031636d2129c2531be2012414b8ea484a710e473883d31a02123472e864310821f6c129448d87a634040248ea51d0a35642258017227a270474f443987a634040248ea51d0a108c1ff8847228e194441e882f0c861f2c72e89a71d3d0f4e0248ea51d0a062c6da83d31ce2123420f84391a8a0ffc8a39782891b3a141e98e710a0213f43348d45084604b40448bbd095e2efa1e9c64f00923a941e9829d1b690f4e72e80491d4a3a14281850107a6107c21c842d1a8a39c41ff848d108e0fac41e8e9f0ace19244a594eb1ba50f4e0248ea51d0a0f4c74f80d30c9218ea1e9ce5d07d60f4c41d882f273112362b285c0831759bc024ce850316196c738848d1b6a0a6c6a2842708960124281842b1905196e024848d1b6a15742e0966a8093062c2468db51d0a012474f865b07e2340232dc18b091a36d474283db80ba3d4a1eacc01227622320c5ce5d07aa062c1f58e9e831712346da966b1cba0f540c583ed1a01062e72e848d1b6a140c280804101a60214b2f80471ba615fc1ed883b03150f562468db50cb634041ea883b105e19a46a28513806e144a1eac0410a0614041ea8047010919a62469670878715741e1465b891a36d4b3585030a02013c1ea883b105e00ac289c55d0a25193e3f48e8485fb127c17e46438a06140402783ed07a90ff621083fc8c7b00bc389463b8d1a33acb72448d806a3a546c687d110ba12322efc10905fe0d1c2d1454b8c1a) (ReplayFast.packedGroup 6 0x874272923b0bc2471496146dd857e2d52140c6dd0b361e7c19982810f3a1ecc60f84a717a50a0614080e90de30af45aa46df850203a415e8b528dbb2af455f859b15651b6655e8a7f00e62ed236ad65716bd1b3640982a323ca000c16782f88d9706f416d8b828d6b557c8fe86a111b511262248bbc8b572efc39287670eb22e6c6ae8b6122be50f4aee8c7f1a69156e08f82532aed14ce17f835516d9125691782a287ff14cc1edce0105450f2698982a286070ffc5c3424b8b1a4abc1ee824a83d315d4046417f9b821294971817f041d074e2b483030b55060e4cc923321ea0b24a6288e108e23834552851510f6214487e83c909520f6c5bd8335173d04e634c89308217042c2ad40ad8cc600dc09c80ad10aa214c33e81e9105e074c3a181830ff21254a43464f95524b7c55b46499fd62eaa2c5d37f0b16117a2e9d1530ba61482321c9f9119d18de02e86428b5f1614a5f44398d6610e211dc23b11cd16062b496868947010402d808485970b2c22f44518caa3c4a1fdc03d2dc5046eae580010236004c387870d07f619248ca870d0e1e0fec08d95cb0002004c70488e087f70b2418195aa8317130c9e7411b89ce128c00084f52b96062c0098e090bfa17c4228811b0bae1ce45528c8f06d60fec3028c13247a18da251c11b09460a7478644a38b021146386920c86e749943798b2c83171c3c38683030ace1ad42d7411b8e1e1c34364811b0ace062a08dc11b216e1c3438783732b46344424986f7053a128a08dc6010bf2266428c8f230236114432744a3a19643148098ad30776232a24fc45d0566286208dc36b086a120400086c90976128c26d849f07725e644ec811a8d93004c704870d0d6b56b41b246af82ce4962354c7250e5a1cd49c0831085f70bec5b646778a5e19da34dc2c115a1180e01e86028d2f22cc75184172bf25c241074693975636c455a468f86ca062a32ec2c1150919269028f65279d12be2578b6c89330bfc084849906360bc2257cb6f16c212bc5b345ad8eca30b218fc31f0a2d162690183608b0700040638ac1153e2ad432e8aba88f712d412444018006497a1edcab715662aa455c952715590f4e5608abd0bc22ad21e1c2230f450a2e14582cc82433d2c2138ff48197034c2b480410b590276b51918281373f3c04d8fd3013a03263248435045902767e88557013a3d1404d8fd30d1e3b0c47388390fb60a748c38fa8813b1abc04dc0c91d86032c7e8809d1e8a026c35440cb9f9e02747a281270caa2672064cfcf013a3d1421b812101923f441e985890122195414a96e508f60d54a7d913881933f3c04e8f450b2a048414d869a813b109c7e78fc907b61a4c761809d01a60f0c93f85b122ae0d5416680c90196066c0d0852122a103267e794a501923f3204ec6931d860f6c7d48427006e3f3c7e8869707d63f2c04e8fcd012a16ec2c18401087e04b492b862f01951a4e7e786931f9a1a5c1f687e91f951a4e21383db1f9203262dd8fa9019200d21edc0371f9e0f6c76186b5025a01042b486550b5b1a344a595330b6225e41aa895687b700dc7e783db1fa215a432a85ad0b0a3f2c1f6869287b700dc1ed46b59fa20f6e1ed86928d373f4401f96131f960fac34d43db9f9e0fc41f58ec307b63f2a357c29f1fa51aa614d8fa88d1f1aa435a80010d5e12d434746b5a4fe3f3a357c6511f9d1aa620f829d1b923ea234dd33d1f511a5e2138037077a1a4c7d443c38caa3f3a04dc3f10062026c1e14693853a0a6c1498fd31f923d147da855d13891a3e2408fce8cfb198cacf45cf95820cec5d445a58eaa1d1c640436d86660db434680b086db0db419985a50b0e16bc2b482fe8b4b0db4163920486db19143298013066616942d3868f0de2173c16086930cfa191400986f10ca60db460b81ea8d270ccc16382c1299a4f3a2e7c5a5066613d4164864b0ca619142d3868f00260bccb2186930d2e1bc4044865505824a0c6c185cf05fe0a6c21e91051756457c50a4697a3e218c2349c333059202242d282c104ea02c2347c2c90112194c199872d0d320b0472280b08bdb004c2f6868b8026192c75b444982ca086c0398448855b09f4156466d926a0d92327c12d077116a611181de83271d3c0c9458189ce3c8a2bfc57f2be111de24085a908fd0ffe557833516e10fe625f8b6085cb54fc4b5407f80fe049c06994f705ca0b140008d9f05921604af382ff08ed0b966cf82c90b02579c17282ff16d50b966cf82c90b02579c3028595289a09c617f8b6880ff0b2415f807e80cf005c0334101959e547a07ec82b09f9019621b806509665bc2032c29f0536195481980650c8e33bc234866d0d8e0b1c4cb839f07fe0ccc1fc84370ebe004cb768461020212dc1ab80fd234213743278a1b04e103f60808201132e0ccc27c80db004e03f4172864f12410ffe3368333058e0a6c14a829f0caa0fe421b8065059218bc37b83ff0a3240cc3858a3d01a22c7c76a967d0a9119b633680b1096e49fa33fc46122a2327a1fccd89086e019414f875f0592004c1998353068e0d4400182050caa12cc363899915ba15b4677839f2dda149439d83f92bc619fc50d414b8e0a052cb31467f9bbe42fc7c68073287a260c5d4467d84ea2cc46c1467589522812336c6550cae19ae16085228c9f25543f98b1f1daa073401380391d56)) (q (ReplayFast.packedGroup 6 0x3c7c2518041044a139cb3c914f00b21c9411984e9079a1842112c225216d082e85b820b044b0004283420b8002548a0ead37f00a90596074814880cf111c9e3401d858a0b2415f83c70002007455e8ba516a60874033846b046a11c42c68bc9170203d496f885b105616440d485f7041612b48f6821909ea2624ad481d480cf0b2415f801d16a62e940008abd26fe0f1c5ed8755296a21fc43d886b10a24b7c5e4846700ce5314394406780020b2455e89a7078e538c5e88165093a4a2c340821900ce5c5c8f683e6803b0afc1e385d7044a00745a2864f20be2e8a327c5d7078e0894235864f0b1a2dca00ec5d7057e0b244d3801c8c9f0b244d385d708d62d2ca4f82190ec2289a00ec3c7058a4dfc00e815d88d611c44cc401d844a057410e800116a218344898ebb1e422da400e86992e2e5b5485f415d843a49740a98781287a563c43f8219066a1c744358b410986538c0ae849d169908960008aa915621834aca88b523522164327846b1576089428a401dab2a0c4c00e4729859257b200ec60d2b2a22dc41588b523521d4c00094b51bfe0074706846b16f11c5e50f82fe824b000c092800d18d91c4e2de8c4c8c2f29845778aff15f22bcc30b8afc8e1f1e6c55d45e98bd22aba386d15515611c1e25982188e03283443991ac8dff2f345288afc855f15f49ab82ae8df30bfc16146f5868a247a378d4d307164d020c5c18b24091b86b2992252af21dbca7f445b8442300c41288050e9e0424167947b03de184a197c2a3000e0052115c6f1065e0be400082270de2004c41691b90e4a1b8415e86f5257a1824034822b091e25e490782c706aa12d48b582a3008224e4b0994c309e612044c7845b220a113237ac09109461be2197c0130de220b40cd822723721c9415e86e10dea0cbcb3080910df34aec151853f03c91bd600086f1002620b425a8aca8de313cc1a784828dc30b1c00a801300ba20b236ec6b3206106de0db8c7e8ba710ac2e94199823e0662062c0310189062611f8188837307fc0dc4067801a019a313c12d2c25075610e81d48b33000c59b414589ee0512299c0131cdd02a60548598837306ec0dc44038666293203ec40300f9111e0b98626880b004c61943cda40a2384194c2db0651050633790c680bb017400081a503421b7416391b92c1e1c943b4814123da0a7415e82ff25764af45654141853a01740d281a10dba107c22382c7028216c414f829705fe14cc91e8c6f146a0f3481691171fe641c420281d92c491b760a086cd853a01740d286cd0bf617e417f810d80022d745358b5f021a2dbc5b082210e92213c57883ad8fca0eb2366c05d00021b3414b82cd0956218a366c29d00ba0694000806b0bae0b3417f937d16d62d745358b630ea6088491846a18d66468a02ec08924fe0b14164829d18961a3402e82ff247a4814863405d98961a34510895101120afc93f82c505920a74a5e85d705fe2d7c59f8b6b0c1a017435093cf0b3a146c73d8b688d432d7c5108dc3216e12b43b0853c8d3b0e04595405d801a017402d8139279e42da308cf3f29fd135616489de879f4abc05842ad976a19245398af9175630249878b46850325c447988ab0166472c98182a2843308641568b5505021b32156c2bd04310a0610c83cf176e03a426a8abf055a2f9410c813f17ba18bc3a282811629135609f84b517b908661568219027e2f7427484d48a974714ae9421984322c1409f84e917b9086616082ad17ca08645e182c9039a18445d3838b0e922a049648b54855b04fc2738bdc84331b7409fc13f04322f9458282ad172a152c34e8be10d421b361628a808d431b6c0d683890f6e49b492c80b30bae2db440d887b04fa1b3234ec2c70a972e9c09f821917ca4c1458242ad827e08645f28b05055a4c145d342ad855a2d544d782c515021abc1e7c2c717c10ab610c813f057a0b0426a4219827e2c1428682ad1542152c10c8a81079e2e9c34e9333051207d40ff92ab287a2204199912916da578447084f11786410403581a68d3b0f3c156821905990f3e10c8a810a960ab45f089af057a1abc5aa4219858a2e9c156813f160a0864286854b0bd20f3c49245e9858a0004199920511c217768fe86a10d3a236a2a5cb950a9613c45e1454b855a2f842a58ba7058a2a0409f8b052f0a1bc22a5c13f160a13861c2922a855b04fc58282c915020b1c5d3875503662e541c288e524dd06de35085e8827f07344d784f517ca1d1c1568be10bba0b1415e8a8116aa088c1cb80e90c1a5c845e184e117b2467c6ea9269289a5d0443d81670056154c2a591cb10e22e548f382b1036e1b840498793009a140409f87748bbb2db415685dd059a2e9c5f084f517ca13cc5e185e1287a48ac47c970b179606f414494790d96237c470964b268917765d38225055a2f8427a8be5057e2d54306972109e62f0a156c2c91502088c27a8be5233e2204894887b23960b1c5d385dd13620b04a1e922b16aa5c2c074887916da01ac41688e12daa0b6c12f82ad2ee517762868333058e177236ec4e517b913565f28ba7160a2f8437c8bb709aa000455f86f50716085c58886dc89ab2f845d3838b150228346fe92ef10522f2c5e1881f09aa118c5ec91ad26720b3237ccb05174e2f949828bdc8deb2f945d38b0507161bd49158bdc8deb2e9c5f28be10716) (q (ReplayFast.packedGroup 6 0x17ec2fc810c82db50f4580405f84e6017c2c5416596d229ac0b28b3e82a3120456e81d0826704ccb0f413781d6182c1e140c781b6033c6df40b796d606bc0c28abd02a22f6c05b8be3026e031c53f89a9120e12ac5c98bd103e22e041ca816d057a2d4c074937b2a722f0426c8bd6830b05445ed80b717c604dc0d781850432031c53f89a916d6241c5c981f1170207960ee8808835f04dc05b8be3035e2e920edc28909a104de58181e5157a04dc0c28151018e004c27981db0666532441684ab176a16c424087c30035076e09b81da83cb2c0c0c28219026e2e9419d81db82a20de209bc185043205445ed80b717c6031c53f822304562af409b888122520af41054185830a079405b8be302a22f6c9b688812252076c5d280c714fe088c15e835504172d4c07486d90225076e0c281db03cb13cc58141db816e2f8c0d7c151260a2f6a0c2c0b717c6031c53f815117b6088c5e0919f1102221c894882b030a2c0c05f81af141a2e920d7c0c714fe0af4ba88b52830b06145d284b702a2031c2408a7f17b6088c05b8be3233e21fc3d98abd0db202241328b6b1702042416d895f1e250616b218b6a816f05445ed80b709e213d40638b0309b62f5c0d781db14fe2f0405f801306aa061451280890db212043728eb9236246ea0c2c4f10309076e5818bc1018e29fc0098ba50eaa55fcad486e9144a061611680151c1102de05b84f1178102de0638a7f043205445ed80b7157a2dac4b78ba5021213d458180bf245656a416d8b812992116a05bcb6b02a213c40c283330006031c53f8bdb0432547c43f87b3178206045da80890db212049b894db1dae05840af80b7017a253a0c2c151018e13c40c0818501121b642408f06830b031c53f815117b60864278951f10fa1eec5e0822309ea2c0c26d80bf17ae04040d7818d03b5054627284e909ce2c0c5f1815103ca06145eb41e5818e29fc5e080bf174a5e745f14185818e2f040a88ba514fe06145c994790599061605f897482a312cc5b593bf157a5a745c0879f000608640638a7f176a201c3ce86de818f05440c28b03018e08741d0800103ca2f6c1bc922b066640d4a6295a907162dacb6a869905b60afc5f1806f2e2d079627284e709a62f045f18bd7031f0e2c380979d084a4bf20c2c4f51ad22e4c5f1838709d248ac5ed4151858a2e92094c21d2336300a08cc4b7043102a6006801704da24c202cc00914b9006e00d82a526fa0164094401b815200e400d82cc80b3002478f805d145e046435380592a1a40cc0c7823482533c7c02c950d00ba00240a88d8e823302a478f801b256e022402c950d0336017401c800902320b341528d8f0252054651f91e314b904a6166801305160acc2b68c7a823300e478f801b256e42dc3ca805905fd02a678f801b256e42dc02e803900d602a430f85ad236a117cb3f874101c6046469692932b990466054861f08be080478f805d00724df4701972d1b52016400d808903424adc95e857b0a7e04644ac81e5148a5cdc42741199e3e017402c8009054502a678f801b011206840548305077e0b04aa140a99e3e006c95b805d0c66046478f801b001200e402e8089256e42dc191819b0152188432c87650b55046678f805d0c5e006c02c950d0012063cb7a841f1b3216d41698d8e80b33c7c020808500ae006c04481a1060a128c95b90b72dea017401c800900b20b3459a937d0c4a1cd44a88d99257a02a202cd24300363c7c04481a100820c1425192b7216e5bd402e8039001218cc6d492bd00b2187c30d8d9901530c8caee405980723c7c00d92b7216e0224251805d1b524af47018d8f148a1c146a34039801202a400d8f1f011201746c78fe3148a35cc1aa818100723e6c0ec944b222100e61f58f8b045631da004c009074202a485b8fe300363c7c129803f05360a7c94082c7052a0af4a8689b51b1e06040d0822b06aa29143cf91b9147e00e49db854d01c22a8439385bd0fae1f5420f961905a6204444f96a5231a2d2c2cd976f067a1bf43448562801302a408c81290c5e0a6c14f8d8f052a28fc2de8a451fc654349db87d12286060400d82cd054a0a14141800906c601640e686f882530a6c08c8295147e3f8ca868039030204a4975829f1b1d04a67f1950d1e3e4edc3ec87ad0036094c01f841f0916038208ccf1f00360222054cce91e3d01664da863a80373c7c08f818501520894119843d003613648be401b820e3c7c08f8233083e046478f8225030a01646c7820b216e04a400084a300360b140ff84c3145a490c0a88a448467089478f81850152016408f820b216e04a4000823305f6128c020801b027218b4191ca5722090bee1128f1f030a01646c7811f04161a9ca86903318de3aac92187d9106e0fec4748f98846b3aac3ea889f248631bca868d8f148a4634382867684670004a5e8f1e80b33c7c0c280a909660b1402c422580ba3c7a08cd50d136a28fc6548a5c81533c7cb46811f12a2089202ccf1f00ba3c7c08f8059041604a485b8001094e13941198235220a146c4698ea307e6105c17d8119064e02a211ac0012b8108ce27284a7046a0004164844d09ca129c78f96c5220a146c46983f3082a105c921853f0a6e02a4359869706465802112c2c50002082c16490b7206a3c7c02e90b70432166c27296c52b8101661058001216e) (ReplayFast.packedGroup 6 0x5400194d10d8e0e7c20e80c30dca1ba415384a1014d0fa64bf8ac906ca1b9c374859502ba000416482bf09ea02dc5528247289a14443068b4f16862d143f88aee848f2d445d195a51621018e207824715920b242c3806307d1103e207801504f1103e093897f02ba04b465787eb145a0ccc00195e319963b547208a3c80ff01fc4a84291852202da0dac15d00020b2405b81b524562aec5e3821d2c350fee1f582aa87e7576405b85e125523c921f5c59b043109e6009827887cf000491943d9a5be20fc93e428580e60a121e6d0e50e0a445a1e1c553205d0e6e151801726250e467988e911e250e363f9927686f30b2405b43718d561ac435985a0835f024c0d78cde86d7024c9aa947e8217006c53940f194e224bc5cc40ad805600541998e7d20e644547fa91190ad60904049810b20a6049484f80f10159042e42a88310ee620bc89a802b009a1c0c11d8949090e1db4074810a86c709bc16e840e869320dc8b9433d884e4d6a0d4c1a92a5e27c20fcc979060a5bd40e54131857a0b1c3678763237207dc09884c30dde1e7c2ca8ad105fe0cf2098c6cf058e1e7c3778131090211fc3b191b903f20d2417f85692bd25824215846086931b3c37782c7069104c636782c706aa11cc377879f06c60dc473f836b02610d8e14e82ff06c5012e0288a1521ce39447158f1320c63e0c025871e86e31b3c16386a70ec60d543cf86ef08e61a341b891b903f20bfcaf385852bd2117c8ab80130ad207dc2ca8061016e2d2c17289f286e307f436a8f131e663b247988eeb0e0a25f424d8ef7083e46bc72682ec8263506414a843d02610dae53580b716d22cfc4bb86ae86c7175c56f43599aa23cb219ec33d016d0d2605b879f0b2a0cf659f8a6b2d8e2da2193c6291ea10c863ee8454856307cc3fa82b0861f178494442fb802e003c0424291969651320a2c60d01d20f0a08acaa92d8e296204bc6b917da300a046c55f1c8d01be001836080c715a403182ff00c60c84a41810880c7159c1c78197064215a429c8537067a01bc04692b900c6005c32a8291018501be29c832109ea01bc04b82ee80df159c1c7806f05820bea046c567057e14e41908197071e0cf404684f509ce068c11c408d8bd615a42b382b305460c842c3811509ea023404bc4f1064d023618789d5041d018e29c83210ace065c1c7833d0ad214dc2c384f5257247dc00b801900c60a44177832d0546023404b8527028a1b9c48d80010b1102362b3838f23ee14e419092b900320bbc031832d066615a429b801705220a8c0cb833d001a048c04684eb0e150cf62c384f5057a2c3c95c91f70a4e006403183b126c90236046801712364c92193c5690ace004400f8019257245d415f80e105450c862b381b30dd228942d8400d82520034193937e801b04a42d88757048e079c36183210692003400c8197144a0cf460586e908f201ba1a4d2b9067b04a4193c1e705f50c860f38ad105fd0bee2d88225857e0892094c129058247dc17d92250ad256fc094864b0c8a0b1c3ac82c105f647dc95c8179003206cc27a831106420e3c196432186420d8417981a30dce12e217dc129058247dc009837082934ae40ea801713c904a609486450592004c336864b058e13d417d833305360a2c05987590366136c1c784f11c9a051c4c3836106460b4c27380e3043237dc88e814914e1051e0a3835885f704a405884f505925bd44bc8089007e06840d984db0bb50b4e084849905ba0c3c31a412989e21a2cb29864b071e1d6438884db02520b2405896f512f2022420d92bd18b648e40848b6082530b2495b84f10c8a004c1ec96530c96195426d8e770252285417d82c705a6316c27a95fa85f7195416492b7025228543258e77071e13c4322801307b213d417d820708be474c62d82c72bf50bee27394ca8253192c73b84db059204a427a82fb0647147413242fb8c96191400983d909b639dc09484f51cd616bc2c282c9256e192c02282c700260d841af810905ba1414a3582a28253068c255858509ea04a49f442d39b824b8c18e428b8a82151c29c839b1a99061672891b1088104a600c8508809f04a495a804f03090a1611194b5188a2c2a13cce091459094e2968820843f087ca2641858e920e44a94928b18321a1c2aa8dd70aea19c444a877310762224236913f0c1e13f2046c2cd257256ec70140778aee023200ac015058e192c003805d0bf601dc1a485f90ca20a7414f818504a6470c5398af9175602fc611425384a6543c4b34185830a241403bc077002909961d8823880ef19442fd85f90692254c14b829d000e061404484f927ca01dc129c2c7160d08d61c58bde844b08cc27a8757032e289426d86e909e2508425486a5057a08949be96e7046a161c56882b30546373c726827905fe0c4491a8b5f16c2595c8dd4235a6fa1a9411a8252844b08940e3425384a644145d542538d4a165414d89ad040e130c17f89c92466178a11aca152bf6441414d86f8846708ccad595ad0d2a0daa119c0131c110896957845c84170a2463041af8bc20e34143416ba44a47dc3af816b02ae16720c2c1af058e0ccc0c28345058211ea0d7c651035d074625a84f8835f12d40c2861f068a0b0400083530bf217ec00385d7058e0ccc97082191b8a06bca1e8b7f160202fc22d41af974610c42144185858e))))) (q (q (q (ReplayFast.packedGroup 6 0x34cb6282c9016e166c49d85290c861784889412d8082128c069801d00020b14625829d2d1252f4b00801b025904fe02d91c104a2498a097c1271b9200740698001189604bc08f8c6f027e057416480b7058a041c81690311f5a0fac8b99715107220d4419805d0da21e64454889f205e1d8450189931cfe0a320aed215077a0b8421c902c827f006c90a83bd205a404c81086b303d104be00094bd1896047c16280d3003a041c14e84a32d12010414991d5003604b47bc807f20b904b600083e7027253fa093c12d003a04bc8d781271b923b5a097c01d025a3ae40938ed70aca041c14b8eeb1e26024c2218ec8825b0a7c00e81271dae3cc479983910aca00f412b87d7115256bc7964127853600747998561020e3ae4149829d006e0e447758f31235e4ca208ed02f203a40c4adc89cc81f3007408390032d9e40b207ad01d205e402481880ab8e0a1c4a04ad0f926fe414a03fc0371a9d00ce049833c803b00cc00e815d00fe0afc16483f880ff0b14019815d000228a200ec127058a0074019815d00020b24083807f015603d450796e50cde3dec867833d012a10ac86040f5895201fa055c4a9240901fe26c82c5000205742798aa508ce0afc01982c900fe16541488b6880ff04bc08e80f500fe119c1e0803301562d7a07ac01d2d76119c20f8127006604b4083829307c22d7c66580d1147a286c58f85490e0a00ec99440ab803a04b40688a3d14361c1407a407f82ba000427984bb08ce0afc09382c5003a02ac03f83e30032072c4f88929030502ae00e80ab122901fe279815d00fe0b14019812d109e2c6207ac07f00662dba053c5852d16071a03fc2c500660004053920501ea029c199801d006605743ab8a2b09e201fcb788cab01f21b8c09782bf098e17d207ac001014e0b1401993ce814f0b14053803316b9029ea1e80a68187105420b85370c7d029e019815d16d1018e28f8b68803b00742b38297002a00cc00082c903fa455c4a582c500c6062c20181ff03ee081c26391f50369018e15f82c50bae00cc0ae85c2803b0b140ae801d2bc600540968062803b0afc019829d024e0b1414b801502ba04b400082c9020e48145af801d1996152476a84bf05a1018e00e83b8806700cc2788063002a049c00182c5014e0ccc37b815d0592030caec8cf51eaa026442b80b72bc6166c9f040c380662b2416480a700c60054093812f023a000c0968ea900260a2c2d885790d4e0d1c37485a301863d5404c820d2c9d030e031803309e20b14199815d2bb1029e093803300c60054215800309b60f6a031c2ff053a029c0ae803300c613c416485b12b961bdc09696bb024e5bc421f95e30b620ee451892e50fd2430c130923b2181029e0ae803300c6000427896f1059216c417f80c32b962a94790903511c20a6ca7f89e70a2a0fac44088b111de215c225952280c7018c019c0c30066029c06180f502d20de42ca82bf00022a7c577812b8c1a087a07ac12b0b2a03d2095c0330186029a07ac2c501ea030c000815d154a0de40b482bf23662d5a07ac169260a0b141bc80f51736178415f82c502d20004061815d154a25141bc40f582d200041628ab108ce2e740958b73072a058c15f8b4501ea54e426c8ba0825700cc1628467173205a49b6887b10a2204c0958b17057e5c4a095c3472a3a45e40958b86806705a41bc80c302ba000409f81b904260b145528ab1296e21fc43581e500660ccc5cc82291eb2119c2c686bb0e1908a6a7a860d057e2d12019c13f00022ac4a5b887d117a08a438c871d0d061a147f38af7027e0004558898502ba2a943a882c917320824a7a80332a0e176438287cd0692533a114c00115620b24104946483cb2ac40f28b7284270b145d441b982ba00041d0855102d204fc061800103720e2c0a98a9e837305a409f80c3000252b496e8a9e82d30b140ae8ba302ba2f7c0ae80c316020e2c0b483790592283441388b104263c942338bc703722802109c0c30c7206e62ca80a682d305745d180c306f200040ae8f21154a05a434883eb176505a6000815d154a3c84ab0860d02d20afc5ff41698002057479091031765030e10980c30372035c6b482c502d213d4ae780011f1a107ca47812d165229244418a3d084e332a0b4c2c9016e084c20f80c3025a035c66c82291272011ca4781bf241e401c6b482bf020e0054001816907fe1734989885718e23d548cb839f07d5084e2798212870f2d1493e8b9c865f30ec1c38302842706e46b482c509ea457a061c0d7200e35a406141b982ba0b140dc84f31ab906e613c841f01ae523c8038229025a0b2433d85d31b8e29240b4915709ea286c324878e836b159cb6640c38592455c09680d719b20b1411482bf291e0a9c0dc95e72b56030a0b4c003065d029e0b482c500c60574096832b036a029c50d41b5858a018c58382bf03060d1c34c8a212a79060e0ae84670002060c33a40a7859202dc0ae8063058a35843a28467036a0afc0008aa5025e04741e39655078207fc6598183014e145c43a936082d3018c25482c902ba09e4162832b2de213e409683e906660fcc51e8d4b02d2084a1f4c2c904f20574162843b016e049c0968e7f27ca2c1c6b085830bc22ca42258a3c84f30054ae740a782ba0b2479284670ce9018e1f48caf00c625fc5648001059204bc15f82790026) (ReplayFast.packedGroup 6 0x20dc339951113ba595a07cc0d901ae1a9c0c0868d09465a247cd8f5f1f1603e47bc800306ba0c044e840f9aa26035a06ccf570aca060406c80f91e95036606c81071d7200547ce80d70d4e3e7c639951100e6079c4ee812915061c147c141078302312a07cc05d290237243eb933d1152057404440d781ae060434680d719d23e6c7cf80d703023de407c8f5709463d7c0838be9113220dc42a8f4a820f5a2400d40f99f3e158401e88c30fae22a408340d79d7203e406b41079f3e3a2c7cc40f981f2041c3678218820f3d5c75c89c11f3503e67cf80d901f23e6ca888f4b10aa19f44188f6b0ee625240928f5e81f3036400186cf16d9036675c80d79ef206347a54095817e4cfa012c21700490006a7f84b529fe0254abc8173066647fc00080d71765000606c862b29fe55e404a8cd502e60ccc8ff800101820a6c1498b35053a134407c8bab0902580c72840f984b6503415283f704de153c136825919aa10243d3920906c503665d994ff2af205cc199809523fe000406080d70526134406c8209151a319c6dd8c6281b32be42708b8881af2e6457c930517721ad4b01922a812b025404884a300ba26f204ad57929fe00040608333257a1ea439a8095138e035c081847708bd035e0358a73175a51245d940c1859229cc06094ff012a271c06b806b01b235d45d9810128922eb42328bab017e2be4113848f09ea220a06cc0951922035c164806b173229cc92e8881225221e41608bfa81af0254abc94ff02e60ccc8ff80d7175613c419540d7973253fcabc8173066647fc57c8095138e0b2453980bf24122d7ca7f95792b362e2463f82db2d7d035694194e281830ccc5af80c105fd033600382a2818353fcabc8b5f281a05cc00980070666096c0ab86e11b52196470192bd0eca128c8ff832a812b12d4a7f408b81d213f42e087f7060e15f2043c4c909f101fe21a8998800f01fc16485f90bf6021c328864b000e0a7c1638b3915f22eac99b810a810f017403f864b0ca23c7a03fc05d2506005405840758ab2384202fd37d00bd011e0af81610ef500ce0d681f280630074600976d230900be382808c801b047c006806b003a0b1415f802f006200cc16480b70b62165459e8001008e475cb4a821100ea5a34154836511920fd436984c9098601fc5a28af70cca2e8a03fc75300fe18345778b5112b62d3a03fc2e51c1a1a4203ac2c9016e00bc2d88595057e0b1430295ad289a2d445d1824716022c445158234808f2d2c1728bb316a22f1c5d183ed0626208a019c2c9137100c616481e7005f007401789b5023e003415f8107006200cc1f88b4700ea53948cb8e69077a011c2e58095084209449f68bac80eb3d5c817949503ad00ce018801d001a5b14017830c8063007401789b5023e01ac00682bf058a4ab416481070bae005414b811b006653c41f8951b2a2200c4654841f23d900ce16480b700022acc5cc8b47043a244ca4789008063007408f806b001a0b2401780b7136a0b1400081071f3640b431c90c720e243940fd88b51952024c58d90f72352468c0e688c92a822594583884f2daa3874706402f803a047c006829d0526041c8ea802f006239447c1807f20c500c6083801d023e00340358293053a00bc018801d2ba900c600e811f00d6003414982c5255a580c8fa8b38805f01ac1f8951b2a2200cc88a400d801a047c15f829b005e4dfc07c82bf005e4dfc14d800d003a0b1400082c90b621614a5f86cf20260bfc0c5402f8536003400e829f203a0a5416280d9019a035c08f806b059200bc2d89157296200c408e80c12dda28944c0402f803a0a6c006901d052a0b1406b80d5023e01ac58e802f1672580c0e291f503fe555a017c2c901ae0364162829f003a0a6c006901d205a047c0358b1d00ea004c15f80cd01aa00bc0918399121e0e7203ad5fb143a28ac91d402f803a56e43118a56801b022c06c80cd023e01ac00e82c9020e003401790e529ca156486988c9208a470c734402f8b62455c1168185088215940fd84c921a60c841b2400d8026035c08f82c5022e048c14a800d0ab20fc4b018b39010e1ba41c1400d859202dc16282bf01ae00040068aef15ee2a7c306821d043e1a44580833b0e0d0036164801d016e0a7c14a82c5057e047c017824d01b20034302860d0c0e2d2c5a282a9070a2d0c12780c10fa2455c8a1828320e1003616480b7053e0b1415f8001001a2aa45a2821d07160e143488b57168628ac093400d859202dca2782c5001a2e8c259801d058a022c16480b7053e16c488a85e109ce2ea2006c2c9003a02dc14f8295058a047c01780cd01ae0354000810707160e144118217049e22d434887d90f821e340938013001a213c5838c3b121e1c82006c24d001a071491391f5008e06a40c68074801b0ccc18182c32c0604e40068cae824f0b2405b82c5000208642e78bcf0bd1022e06c80d700020b2457d8ab5057e0b1414a829f169202dc5d58b9b0c1a1d4c09395fb07162f145b086e9244e578451282cf16ee48ec0458218824f007406c80d715f6047c035929d0b2a470a08fc127025e047c00e82c5025a1b34882412d800252f462582c5057e04b420f801d027e1b3400e8c6f01a626d473096010b9636343eb88a902d104fe00e813e82d3007406996c5000205745598b99067656da0aec01d0242)) (q (ReplayFast.packedGroup 6 0xbfa067cd4d05e2042202cc0c12bc5014e14982c70946014c1648979137600bc0038059257a48841c786a9015b213c1464059859200bc5654053937612dc12d89bb05f201040d082c9060a34a44bc82c105360a4c251805318d6483402c861d000a195c32384cf0cd10166164897913760b1c0d0802f000e01ac39287351b520c5c92393e503a2119410c8c7d049234b4ae68d471b6e08548cf9449110e20ac37f405384b626ec1648d2905820a6c14982c70342128c020802f0026001c03592bd09a208f43b7838f00a607e40e682190b72023402c8ba3217e34245a88bdf2592088497f86ed14862eca02cc50f1102221c894882b00b102366ef807880b3088c08980e916ae2d144758b4280a7004c0038411081a00d2025c00708ca46d201ad6f1000900be1649322804300344ef40098282001600480590582001420f82c7005e004c02580b3052a008417f803500a62c1c36293e52a1e07441af4053801201640038005005e107c16382c1009602cc01082ff006a06641648dcf0ca632742208a15014a5bb417e853c806b016400391d5039a00d480e805109f6438a01ac0050096036c06780590012001c017841f058e0b04059802105fe0a54164801309d2014c1a9816f0432078c63e80e3040202340e093e52c960a3cadc8035267902366ef9377217d014e274800900b2001401782c70582012c059802105fe004c02986c506fd014e0048059000e001401782c70582012c059802105fe081419982c9217e50f45d480f1072100861648b3f16ba2dbc53580e904421d249bc92c70c262da4010884e806b0eec025841f0026001c3178027044e137417b8053030a43eca6e8107296100be163800909ea04a4002800705921a2c73b821917322be45398df3171100166e48007005e18bc01a80050e0a395402c95f2800b0024317901d00a2001414c803b25e2418a01ac0090c5e40c401a8005053200ec9789074809702b4003804b1cc100be02c902e801300240039115005e41c43178059205a00f42de83cd011903ce1a29522818b4f949c084f8805f002402c902d052a012a010c4b506d90026062804b0b2a03cc010800901ee546c2de802e81ef4cf406240098b2a0314164933d007e584c00440f5acc62cbc452402f818a00f401085950c5e03dc01791c281e70a5402580c581e6034c02c80c51dae00ac01080070c5e5ae41f884330a56292a079c05901e6165496582d729e103ce02c8295000e18bcaf980f4804301640038021205d016614d80ac8043093401080590666012c07982d7016103ce126928300b100861268059000e432481780f301f24a0c01040f987e233a47984021800e414c31780212d55016600390f9205e012c059859500b203cc31789fa8043008444d404b81a6390402580c5000e44544e08f3080974cf408b80ad009603e41998595018a001c06982191c823fd479883ed0982444a08bc00701a6390488c40f9a67a0b0406280b126fe001c0698e4129b9031606280ad01a603e46e48fac81f3001c6e4902f2062050c80e40f38ab20f0a062c007015a0b2406996b9084e048488996ef02b502b6003862f01a6001406280ad006e475421380f30a2620cc44f9183052610cc295819f20e103ce16480f8815b001406280ad058218bc06980b1052600dc213937f003610cc2de9071142e41a2062c0ad000a001c864863317ea0862056c2c7132e034c0038117000a0a4c839809321ce38d457382c7222a4754001862f1e620fc405680f3018a073482987f3024a0df2056c007000a045c88a8f3107e20a4c00180d3023602b412e411b800e441420f8117000a0b1c8ea8003001e4a3c7fa8e150ebe0d840c089b2822f034c21380370c5e045a002c595000901e6538922b14f9012e1608641009647dc36780b080971b3c34c85a70c8202c408d92b9003207ac32080b12572005c2d3811b02d60b6c98980cc800b0b24003856901b20b0400282e3016201e408d81d50b0e4dfc8fb92b902d60b6c00b931312ba052488284b700961a4c1ac411b816201e48fb875f0be90016003862f01a6001421384010052045e14992f11f7241d40a1906282171fb454f40d98582194c322847d252e15a4040804105920be4346810b03421a3c635830481a73e7c0698f5701b23e6446b8f4a820f095c01787d70a5e32b2069cf4b001a041c0698f9b0aae036408b410781a6544407ccd290035034e0698015000610040028f4b001e00447cf80f905263e0c7b1897d0e0a16f47b582eb05da0ba420f91050a8e303a07ccf9f020e034c7a5856901023ae4006801523aa000c06c80f92cae045e9268f9881f3034c7cf8015000a0d341498f831ec61c142de89a10279034e069858701f2045c95d40f99d7203e47cf41178d36034e0698f9e821715a44f6868c81a73d2c7af8569048a03e475c80411ada3e0c06981078cc23e62069cf8b01a6158402e868d03423e741828705075622e445f8189106e16ec8b98f93083e16fa07ccf991ef23d2c2b080d912f6493435385812eb503667a580d901ae1a9c0c080f91d7206347bc800306c20d741808f9f020e3dac092831b1ebe08ec7cd925f1cd600347c583ed10aa20bc41d913507ae15fc21f82a52a860ec41d982c706ee074a083cf9f01ae1a9c0c08eb9031a3de406c800306ba0c0401d94850ffe) (q (ReplayFast.packedGroup 6 0x3660068a708197003453740c98026153a051c00d14bd023e0068a9c8113003453e4077801a296202bc00d1505014e0068a8a80a300345334041a1e641242aa80ec807b1aeca65872d1c8900ce1c980328013002401cc00d011100c6a7184c309750026251800900620a8425a800d159500c6020800904ba14e40428057001a25e401881a50302128c0298b350e6a254495e879505da2c340068d290062006c0d284a300a6049c0e740098062069402984b5006200346948009016e25bc01e84a300d6014401c8bb314e60aac0a2813721ee251c8284051801206840068041010a069423f8481199e066c0d0863708121482004c4b5007a01040428057001a34a401881a50946004c14982cd024e096c445847f0ede002400d9578807b0104042805700620694251800d00a60d544a88b3480630364065401d81923acc09180151e3223a4419889f084e00c4769803d005a155c00e91830235007609180311da6032475980151e3223a44179147000600f40168f13003a18bc0288a1b07d6028c10183e080a3048c0188ed31e36014404780c91d66005478c8427006e00f4016867d1de6049403b8edc811f03247598123002a3c64474882f10ba20dc2138037007a00b40288f1b1e2a459c33084bd011e3b9c978859724c1023e09180151e320ccc0188ed3007a00b42ab80c91d663c4c66b827d011e3bcc0928edd047e15dc3e685bb1e2210ac7004123807a00b478081230d663c6a091cf0100623b4c0648eb3006e00f40168f13003a0a741498f191dce109c47492f1105e20c431791470ee64fac78780a308fe1634a53879f096a2382051c0c91d663c4c21f844b024500c64db80c9007a00b405187db1d663c4c28c81351e32109c4e780310252286a09acf130243007409a40c99e2600744ce82c70c5e3c4c14f8f19052a3b9c2de829b1da600f42d984211e22146462f844b163100f60908ed31e2600f42b2813b1d6636343ec883701923c6421383c482773c4c228812f803a2672094c64d1e21048e6008f10824304843178f1315a2007409141278526494a091d6e502620b341498c61294d048614e8f1905363acc1498e871dcd046e1498ee6820f19e489740a38ab2505c8c38eb2812b13541e7404b8272139c27a82c9009613c46e7404b81461d640038095086e012c71a83a90035025614d810709b60bfc27a81b32a160b243ac8007058e0a6c002806515ba00d47268147068a099450f82d308a60252083c2c9000a019416080b302ca2db2051c005009e019416395792bc502562b68532809f0b1c5cc811b17660e8400681270242028c0278333000a11bc234810709ce048c04a9129104e0e9c6018ec7068e086204ac09515f1041e002846908de0e8400681270242028c027833315222a4c08381291532300c414885909ae2a5498f865c82530d1c543410788de2a445328a9b020e134c54a4121809e0d340904127823613a45d94123801a1a4c64190171911047e0068a72809f046c180800d025e047c0938bb314e613bc5dc800508d20e8435380c10442300c41091cb1052216441288c710d61ecc415862f0582262c5598bad168e013c1ec411f874204bc35380c10e9e047c08d8005001a04ec95e92cd0252097c1678221180620848e58813027a2ccc09f8c8b24fa048a09fc221000a187c2328c87017e184c0f686f119261d6428582f318a21b4c1c2836e827b11bc234812c8277046c5d9812f07421a9c060800d0146300c41487a1000a11bc234813b0d262a448d28c82827720a43d0800d15f229cc04ac095175904be10c811b025d04e632a8004825f12cc5d94129952e00bc741411f8236001408f84691765049e0b98128823f1a640938005025a11bc08f412d896a00d2093c0050d321a8c28c84ba823750f408d83a1000a0ccc06086551ec9046e093811b02e650f41998129819e47fa08dc3a10236049c3af8699287a0ccc1b686d0824f14341d0832a82470b045fc4121896a047e1d0805882370304a1e4117803a1202083c217031d03e600a82fe81ef001cb1982ca81c7101c3808bd4810728841c0402d81ee3c5c071808321660054877802d203e109c872863d02361f6c50d85190fd200c486e40f7810633a485940e39f0a038c87287e901ee03e2071c29b203e020c859801521de2a3c6e440318aba213445280308107020c016c05121e200b48754083a03e3724041805121ca109c5478f850536407c12a90eb0d3e3c5a041d0ef21ca10d400390e5023e5082021d6eb143500b62b0811f005a3c5c87280e319d242cc021841f084e43bc0039420808715840168f1722e620d4454882f226a010409d811f092e3a2c0c083390946411cabe808321a900b607181170b9200b4035813b084e108c87290ef21ba005485981070085045e016811f03020634859801501c643bc2138692805b00b409d841f22e620bc09085c901c6048c03693d3022d048e8598003083e45cc417885d281e20d4454811f1d1613943439465151104860c68496823f0074872411b877a407a08bc29320c9041e3268a1a81f3038c99e901e81ef095450d40e385363e12067c0e3083e26ec067848281c7033c2798b60819f033c4dd82270946001c16482c10122123c95d82a3268a14fc62440cf859226ec4bc8227091e0bfc12d80e313ea135406740e380a6) (ReplayFast.packedGroup 6 0x4be768812f1c823ac2097c1a71da2372499e84211e0a3c1cb7583b9164604ba0d3c0b1025e3c1a080c101043100f61498ee51d6200dc2ae85d715aa23a44198793003900c63cf81e3006204c401887631cbd00c600285b1006200f411781730456069c15e8e4b0036079201ec79f000a16c40188061016e00f41fd9114807b001405b80390b6219241e987e12b460fac72440318f3e1d74b0791b9057a07dc0bf84bb00624dfc01e41e3858e045a0d5cbb915f24bbc5cc405f8c1a03a41cb82230a2a49a43c096c700be21ec443806d00e2472c8f3857d0b7a024c0238fef00f625b2023c5910a02304402387e280f703a40d681ab055d008e2de8093005601ec01187870f16450c444879305aa0a1a0f0c465000906fe32380048327496443e88bd0f7621ec40988870e8e0e4cb9a91e5035a4cb436d881b016a1c2433182f503fa064c28041a58772013a0c9c0e706d5061638e869082ff05fc2f68233145a04c4112813e82ff005451286e50dc605fc5158003068e0d4c27a84e709e207ac08485df24720ad40a482a282ff07840bf8131037e04fa0bfc1e3034a06143da84f5144a28840c984b700721d5c26d86e5071e13c4254817f03f246ec5b041e383c2139c2788116830b13c40d28a2503c212dc27a803909b6139c37286e9022e078c5d582e70309078e16191c283c3139c1638bf30bd906fe367822483770b9c2208d40834b005436441a3800e474a0c9c1a303e505de002813e82d7001cb3f415d800e46d20acc0070b5905461078060828b0cec0c9414180e6260a099d6c507e246ba07dc13703ce12dc07d813309ee120a099c219096a04dc05b833300c213cc08b95e30b36445479285a9037103ee279834f026e12d408b83532c82000c199822701f607fc0df81e107fe19bc03086192bb103ee1a78137096a045c1a9964100060ccc03081cd03024d1406d9033063a19bc07d902d02663fca09bc4b7000a04dc25a84f3006a078411381e3063a012c163833308a61954030805904624ac209bd345037612d403081370006401c0348227248e13cc01a861f068a0a8c160931313fe05642a281510a8e195c266413789e6120a07bc65501ee069450d411180ca001207cc6570cb503161cb830906160ac2030c0f904f2003202fd7330221009e0b5802680bb1d8c098817680a3045455d4027a4ca0144013400d801a083c06285ff0be60af414b829f053a017409b807f002a331c0a284bb0282017c9bf806080bf01fc006820f018a0a7c14b805d053a005409b8cc7028a12ec0a0805f000e17fc2f98f03043202dc0da8b5f16d2492c0ef414183fe102c0a04145845e48240d3840b0289017e10784f30189003609b807f001a0844109805f26fa129c957405f80fe04dc28c800d800e0054062876b052e04fc05385ff0c560034125805e826f01fc00a84b3018a17cc2ff815d026e1b443b180a70406005425980c50be617fc0ae81370da21d8c10840a7800e029a09bc4b3018a001c098807f0bfe04da109c29718c1080e511800c826f252c053c29718c204fa03fc29f00fe0a740038015014e12cc27284d316da09a44868202814f031402e8137083e17fc6e494b1014e53c209bc0070bae02dc09b8c2505723082108c007027d083e11b80150ed246e20aac26f027d017e02f8c608207166cac940f98c02031602e829f053a001c08b80d3018a03e4081811f017e13d457c4103818a001c00a8233016e175c1f5959304e103e60038117002a031411985b117563724a7840c5853a03e406281030b8e0a5c2eb80871b821a72081c29d000e005408b829f052e084463785d700ba040c05b8137184a2a9c78684392511040e0e689b501a6546ca7880931b1a2c6c3ec87ad0fc213ec0aa80731e5903160818007053e0a5c14e8211022e0adc8f6801504062db42548a2112a2585406282bd0f6a359a081c007022e0a7414b829f0422001c8f68015041e080c081847316d9084600382b723da150c24a83fd0b8a0d92081c1030036080c5b684a912a2585a107c0152702101439687230ace1b445b682038406372488386a12b05031663780c52b0a0bbc1c6410392aa327202fc7eb000e017c292842d022d0036003937d0c56040c0068116841b12641074207a48a02c2102d4b710fe20140ee8788840740b436e901283fb0e5c07484fe80a3088402840f7809e278a006c00d01ed0236006808c80f3003403c41fb801a1c52078c00d01e10456006811483f3003436a41f3801a0c8a0a8c00d02a107ae006826483d3003430b40fb801a03ea0f2c00d0559009e00683728027004c01341e3801a18220ebc00d15b9075600987a683a700344d641cf801a385a030c01300c1071e0068978820b003408241c3801a1f7a0dcc00d1e3906d600688fc8367003429841a9801a17ba0d0c00d20c1067e0068430833700346964199801a0f7a0c7c01310590636006905a83170034349418980262fda0c1c00d1a4505de0098a3682df004c51c416b801a1bca0b4c00d0c29059600986ea82bf004c0e1415d802624ca0adc00d1b9d055e0069516829300347264147802624420a2c01302dd0506009817681c30034070413f801a0b3209ec00d08fd04ee0068238826f00345434135801a29e2094c00d14d1049e0068a74824b00345354123801a29b208dc00d14c1)))) (q (q (ReplayFast.packedGroup 6 0xbe4cb8018803f1d7c09c82c1003d006609c875f0582006400fc523016100660bf8019004204e40888333005e286c12192b080331d7c0df80252caa00d401c80b106ae007c25483e31a920f8400c831106ea033201ac0252caa0444a7d84b103f5008601080348087010ca1e8749178e2aec47d808880872e8c558814101b1008619981110042370a017c3330222578a010c111000e00bc01080350666000c1a980431db500d601081390222001c0bf8075147a00d4af1407582721d7c0128a26805f13540174055804a1a9c088833f06820c0402a922b058227ca02ac02507160b040f44045a56235845ef8ba900ae2f341d29448805f093401281110096001c017804502fe35845ef8ba9179a0e941d1851710f6472c16082a3269a2d5a022c17f02224ac2017c4a902721bdc01780350666001c04a8a3c806b0ccc088804f0656063c919402f822204e4af1800700965384012875f0d4e18bc2b2824f0fa21f4c8a18773008a0d4c017856f0b3e00d2022ca27007a433c1f790ba805f044409c95e3000e0d4c0178035806a3ce2017c353022204e4af180070096538401286a70c5e01d429585770ae615c42ba802f2caa4c341598f8f20da0a94b41402f8222070c0df80071b9a3b841cf80f10da61d2407e83ae804b078400bc017000e012c0178025220a33a463885190272067442b4043abc600d603c8073157650f4078402f805e12d41638b9b004a0cccaeb402f858e062c16080250666033a012c017004a02c402180350a4a00140eb804f005e4a0c21f804b000e18bc33f8a7719960f5451e402f800a005c012802f008600d40eb818b008a27242304045804a4a0c0584043804a00bc0028469058e010c01e84b50315010e25a8ab5175657042568bbb0892049a017c017005e012c0038f76805f005c012802f01621654002804b000e195c04c86b30cd60862017c0170096001c62d8856802f009402280b1250600bc00b865500a900be00b8045004a012c00380b1250601f40ae802f199628f402180d102862c7a017c07d009e0114012802f016101f60228017004a02c494181590c3e012c003875f0ece1d6432b845f00360804060803d2c02062c9a28c74808b011416080170c3e0e7c083807d0006033203ec04502fe005c09c82c70c3e05640438357026e01f2043c045002e04e430f816b08961d7c3538025000e18bc2ce804f2dda02bc50d8a3d0a9203442de814a80fb021c1cf4045800a195c16080170272056422582c72b4e04dc227808f004a012c18e804500fa12440b8815f031214fc29b907b03a1023e0028003011e097400b82c700de14dc2278dc70639023e00280170896000c227800f13c65bb48908137063a132c6e3865703a214fc2a3893e8103163c95d404180f2067c05f816c802f005c003915300960a8a00fd1ef06c1005e0478003003e0b040208419001e005c4df40418a7e14dc4e1401f858e023c001801f001e1064096848906c1007e0478003025a020406191530096001c317925f04ba5aec29a85370a72106400b801f058e4f940d1836106ae0bbc35383010d320cc41f290070fe600740168a1b008203b481c90011eb90206040853705f61062047c139004a02c494182c1011e00d41e8804e811f09d4131827280f30364a1e8088805f0b04722929104e5009602580070c5e01ac17d8009015633a40b28025013658047bb8327025e46dc0f381a7084e42ec0908fec804b0b1c0b2802f09aa02ac0128ba300d6067c08080d8804b01ac0558ce9005e13540b2807900121d540138517110e20ac44091290582023c0cd811b004a032cb9b8124811f13148208aee80f333a426a802f0156002403c95cd16d25cdcad2407999d200bc26a95cd0156009c0b2800900d601e45b68b3b011e06a4b9b8c5d035a49e203cc0270e9e01e41d68b0082cb33a426a802f015600240b2847500622e6c5b081f724562efa0fbd7372bf5059601795d7058e2e6a07ac0e70225033e5cd8127169203a44369795043205fc5e240cd819a012e025803f05f6033c10180e0819f012c055c039026e033a025c1390095019618b83430621012e05580f5000a01940fb811109760b1c1af817d040600d402582672241012e0888203000a03d4055806506be00d4003856d09761a8c025912109f20f740b280f8840710dc00241f7858e01ba088c519000903d608880ab026e03d4163804b160e0a549f281d081eb02ac07a801d005a0676163833307e2578a07ac0ab01ea0d141638966822312d40028465015603d41a282c7066612ac0ce40f5800a10dc163804b021902ae08880ab058e030405892830272001c14d9033052a152451e8ed50b7a001c51e8a1b0c5e03d406840ab81624a0c14d82950c0600f4003862f03ee080c80d94af200a02ac8064203a67a04e41db41f7a0322b6c99e41f38abe21948c240a5814a03820f3d55d219e140c54740df827e0acc06f82a283c751e409f41a78a764cf47a84037883e01640d380371bd9069e003862f1b9240649e49010824328ec8674059825e00f401f8627034e00bc0328121083e0b1c02c8dc91599048601e8121034f00f493f81e3085e069c01e803f0c4e32c409e863722a21c9c333813e83c7045c0d3c03d096a00e2097c6d700790486067855a807b3c1c01e81211e1500f6097803d0536) (q (ReplayFast.packedGroup 6 0xaf45ae925b00fe387ca3c806716d249645ae8881225221ec43882230ea212dc0fc8113021e03d40f681ef01ca25dc5b78aab16ce4c14585800b24e501fe03f8b6900ce4964443882b00c2001c05082bd16ba496c47b817f240a13d4161828926660a8c0fa80092c4102865b4806724b2221c415833311ee0d2a03fcb5916d20af45ae943d066e2db425b93ce8093496443e87bb0446064c0a781908057145443d91cb2352221c306958f289a1d446ea896923ce15f401581af06ce0da40fe804900fe061c356833f1016304204fc0bf26ed02769c98789179e15dc6034099807200f204ac4b316d9023e098802881170024615408783924cca03fc60d01d20e5c062808a801b09e4006801500c21e7c03f937d02ed003600a829d010e0bfc0064087802a01843cf85fd0be201843ad827704f2029c03f408584a64a9a040cb7916c606dc5c6407d87d6019a002c00501bd01e600281e280eb00140aa4063800a018a033c005016d019600281e480b7001418f4055800a0f4a027c0050555012e0028ad0808b00140e74043800a2a8201fc0050cdd00ee0028208806f00147924035800a06e2014c0050b610096002813e8043001409e401f800a045a00dc00515d500460028c46801f1c140164007853605fc27380610036003c0088029007e037406d801f071e136c0108025021200d43ae813b06be1c5c93a950f0636072c1068007239e115ca6540078666001a01ac061032e0424199817f0536129438886e924720194adf8007852a0014030829b027e31840038035005e16c43378f2e804b02cc273801f02fe00840128360804302cc14d84e7003e0bfc0108025857a0092010c2ff02fe28a200fc0050302006c06e84e702fe0a6c2d881172086001408b85b103020a6c17f834f066619bc81f401b800a139c030817f05360a5400d84f109ea056c07080a5038a027c00f80212c1e065c0e9800505fe018408b85b1146606ea010c01f09ea13c414a815b038a052405284e700c2065c1c78021006e05fc92592050eba0ed41889536806f0014030829b022e3f9490840219b12007e27a84f1052a139c0bf829b0042042400f81eb06ba06cc0be84e702fe12ea01ad33d0239007e27a84f1003e0382012c005016e2cfc0928dd516d1008607080a1013e0c7407080a1013e056c0e2806102fe07ac0d985b7063608341af81970eba0f2a00fc09f01420c7200dc08509e213d40ad4019828e17540644017800a028c5758aed15d211145634007996e001609c8005000e0064088801708ca0b1c2788021004e007c035801b2b9a169428b819b1102221c894882b234a1bfa00dc00900d6006a00fc021000e00d4058801f0fd60ee400b84f1058e0444195401f800e00d405887eb04be005c27882c1058e119400c811100960304ae6819b11c2332c11185a5031e145c58f8db710f607648e5922b070d006e01a8017085600da003c0350032044400394e3250626aa003c01b006a026c00396bb003e02c495781a4803f006c0888019006a12ec0c08017083e00243e18dc9202a2b34926401b804a0084163803b007205cc01a80450f86071c17d801f0032005c060801b08ca010c19482c1020a240c1df40438076010c1608080808700ec01a804500721f0c00c80c10036195c00f8c7f0582016c00b84d9204500ee0218019058e030401a801f002e107c02580070c5e28f46658b1f2d7600ec73f8549013a076450d404586b600d406a4043806a005c0f0858c806b0b1c1608019006a0d7c002801708ca0ccc0888248806b00d400f800300860b6c00b804b000e49c421e4043803e0d1400c811109764eac9418111003203cc00f40358222007c1a183450032012c003800305820a8c00b84bb0d4605f427995bf01f236940f585d1054d00be10c80f1287a1c3c044401f802e0784163801f066600640888b6d16ba44745b4401f806a02c4088801f006a006400282c71aa64884160804b005e001c323865705f6071c082831113e20efa01ac02f000e04e400b80050ada10ac2329655003e006408882c7006a00940229179008612ec03382b303a901165ae801916da04441998361223a03dc09b89ea806b001400b84652caa0b1c3238657003e0c9402181c7006a142c1884043802e007c0278139005e107c003862f1daa28f41188592806b044405580ac805f04e400f804f0012005c20f804b000e18bc0178a3d1996286c11882930bce152445180930f2e5ab458f402f803e001400b846500320f842c684ab1d8100962788016803f005c00284650032278c0258007003e1d641638795004a0b0401a82a30c8e02c4035802e806b1d6402580071c8a09cc374839a805f071c01b89ef224d009600c89e30049007e00c89e3003e009600482c1040d007e00c89e3058e1e5400b800508ca04440128b5f109e007c0174025802e107c003862f216a40340f9842b215d00661638018804313cc00b401f809602ac4b0401982fe00640128111003e0ccc1a9802f2bc5007e00f82c1003206fc3af804b000e00e400482fb00424f1c2ce96dd0791008601c8139002e00642cc84b1000e00242b6903303020444012806b008a02ac1608021083e18bca7d816f140a16d402a85e5113e203a017c043256100660df80250582006401c82fb096204140178d670ebe111c2ce817304f5) (ReplayFast.packedGroup 6 0x12cc018403b803e034a017c02f006300445a3402f804a04a40338751168e00bc5778355155200e494a8073050a076400e402f82fe2d5c5a38129045611cc5548333028100b60068e0d065e48aa007cbb900ce013c944800f2c7d006e008811e8033019c4c8812700be2d2200ac4b70023005c25a80170052002c008806707d6086400a800d0032005c0058011005209e403383eb0432005400d800d09ce1e6c560802f0026042c1c5802c805f139c8679447218e00bc02a401b801a086403383331862006603b9413094e04d200ac0670e96139c15e879f005a5a74199801500ae048c09486890c1a03bc37e949c802b019c3a5807315822aa455683972c56183434488af0b42231c4d240118432002c01c8017005201f479d8019007a00540018f391db20044012800d06be0a94018800f001a01dc2738c31003500c6180874f007a051410e88cf18061f4441291350ff21ecc4639485032a1afc77d81610d0a0c641358ede802301f40148039003200f400a8f391e76002c00b84e70686007438282bd1582004410d8056802301f40088f7d0e96019a008c01100a625345f74019802e00e400c402f88c62ada00cc33309ce1e7c00e800d0026173c1c5810a802f002c01d8031005e00a410c807d003200e402884f1057a00b402480611e72005c3828f3a8093086403e801900a200ec0188029005e00b4024829b057a00e42788f0900f2019c05181f10342253490c8aee80a300bc00c8079043201f403382bd036a0144039808908b204a2018c02f003200e410c807d0052007c01880451e5e329403382bd022a01cc0c1403b803200e410c807d00520ccc001803b005e006410c807d0122019c15e80508093107c01c80291b923b62017c019007201e410c807d0052009c790802f1e1201bc01dced9005200e479789b7003d009e0068153223a48ac199920511c2042c1c583850aa217745574019807600340128079004e086403e806700320124005805b0e3a513458096fb00b24a7202dc00d00fa009c0338049001600a401690b92df601660ed95a48093061404b401980160064033803b001a01e410c807d00520124016805907161c140818b0080b300345ef8d472239012600c82190076009403c807d0052076c583802c8033019c01d800d004a01e4013821900fa01840148049066e002c016838f00b24974a20887b0e36182c438805b15fa0064579405b801a002c19b8025070a020400c95910116021c1fa88d116f900660308197071e0ccc95e80a900ea0acc03d940d04b2096c37a80c90826006202cc00b06665bec8fe95a480930124601403b80760d3c005403b8052086403e802d2c1e016410c807d007600a403090cf0086197c0508bdf0e0a025202cc03b0052086403e90c700c2433c016818100d6002402c809b1ef6076402d403b80760ccc32f960f0147010c033821900fa00a40508bdf012a2dfc15e839516a200b430686fb06e10286033807d04fe0b94081887f0e3a18344638f61001e0af45ab409580ce01f45bf82bd0d122d4435b949b2c5501e603c822b00f2086403e82bd012a019c0288073011204ac0944095807200a479784f3003d0246039806702ae077c0444079843200a403e801300f200e4017802d00c23ce400681690d7a1c1427a92b080f303ec279804480b7026ca2590cc8093019c88182188027016c00984b500f2018402440138122016c00584f300520ccc25384ab00c2007c01c88e129fe57040bb9179026609b416e801280b70ccc02d94e30956238202dc00b0666016c048c4e90975022e14488de810705d40bc8013200d01e6199818e80b7022c0c7404980120244041400d801a2ea427a800d1752139c00384f11736007c0cf80d280770ccc004807a801b012425a8049001a1a9c01d802901e200e428c8f2e80932e8c033800d0d4e00ec06c82230dee016c44088b1005258fc0078638801b019c08c8095175201245cd85e10e0e03c401c801f00190126279806701b2261408c8ab100f22e1c04a8ba915ee2c1c0248707174501260d68745009102560bf821880f301e404a8ba0801b00347984095843202840338095173a0364075811915621d447188b98812b036408c8ab104360864033809517361c1c5d18515110222c40518af709ea2ea44b88b450416288c00f937c8147036408c806701e25cc204ac219012a02862598ba2812b028404a8b9e8143019c06c841f02322ac44c2849324b2017c43d8b4510e20a242788ba909e62bdc8d683f50d8102562548218810726f4012407d8d4e01f203fc109001500860108407003d01ee17f800a80c74db443d881323ca0774005404d837a020a011c0ff002601a2005c00b09ca134c00584b309ce12bc1a5800b012a04945af879b155612d4005c12500160094033804d00c62da41158af12f0a008c2788b6080c7018c011c02316dd018e026817f16da019c0058b6912ee2aaca5b816700be2d6c031878309c62d9a026c00b167d008e0058b3f16d2088c033860d2e42008c115897700be2aaa011caf116d2088c033860d2e4203a41cb936d2d8e37544b4974110f6221c2a980bb016a17648e5881312ee01ec8f3857d008e15dc0268aab004612dc1f5404980920534916400b80ce2da492c8887105601fc15e8b5d24b623dc0059205109e13cc086400b96d2))) (q (ReplayFast.packedGroup 5 0x2e4416781ad26a645e4042827d01d203ac017877d178e038c3604031805a00da015c00d043a019c018833b066a002c10c803b031a00ac8d592a68077003410e80670ea6145c92d887b160e472c0168037170a4c14579403785b61c840ff837a8063003410e80672ac220a48d4802b801a019c10e87530a2d009e2798019801a001c005802700562f14aec93052bbe2bec00c915f2455006600286cb003100ae0138005001a087403380070a2a21ec8e5922b00562c1c0c6970f005b09f414491e7005d00ae0058007000a003410e802700620cec1998335043248ac01b81cd00ce00ac017803b005a1a6405480c70a2a21ec42880610082011c01e8042808f019c2f096f1179a035c075975e807b1a6405480c700d218ac04184c3056600f2020c005001a087401381cd000e00c419d922b00ce00dc015802f00160ccc19a8219007600b434c80a9018e01a428a888111620184ba088ed0c0a01045e68043007a0acc3184043800a003410e8027039a001c018833b2456019c01b802b005e002c1998335043200ec01686990152031c803832c8083019cba08605043a145444088b111da1a6405480c700d20b645c68e7f00fe00f616f86990152031c15182bb0012096c12c826f1b7e2ca420980c88077019ca5081bd0d960a24ac48b83170a0704391830f0b2a123201bc005001a001c10e80270062002c04681990d960092018c0670a2a221c41595610019009e0058005001a08740038067006e2efc5ef808925de00942a58b01217e06f4365828906f638345bf82cf1d7623dc0b1871d0629001e003800a803300645df400789ea009c0bf821909ce010c278800502ae001ca5b820510f622044439129057a00bc00c801b00ce18341cb91cb11e203a4ba896c70afa0904049809f24d202f4608806d0fc61abc023877b03622bd2003c4e71602001c273808909e22efc05f803a804f13d400684e709e20014033817f043234d419d8027013200c40448b012aa601b403880bf02f637dc412882903da03a407285dd100a1f0426f809d16fd00c60a9800c804f139c278817f1a6a001427a835f001a05fc10c833b09ce00940a980411bee1ba416d88e2803f03a415e802e800b00140338077007a2aec493803102fe2b0400f8a9f26da018c5578023857a059c017401f800a00c4009d6430015001601e8abb00ee019c0068ab3000a08646188013004d0016006803d1576018403b892700ce05fc5609305153e49643b8922b11020ccc7c68aab11621abc017947905121b2cac481c10e5e008c15d8005003e2ad424f8c15156d0016002804b009900f6259803180222aca017c02f16a2) (q (ReplayFast.packedGroup 4 0x47a002c4b70005000601280110001000e0068007000600142598011057a13940324005800600340038013000a005a009c0671766047c5dc8af913164db40318023171100160038067000a2f7c3a8801a800b00340338745003600141a88b68800b000c033874500362c04002801300e600343b1806100722da4047801d23720e240fa80191721006e009800d000a007c7184013801a0184001800700ae022408d80630196023c009800b0ec646e40fa8019851e42b402e401386a2002a001c00d000e0014033800302ae004c04482bd005e1e042798034802700340018013001a023c00382190022003c5d94003801a001c00280670966006410d801117720af43cf84ed02a200bc5d582810006002a00cc4b30035003600c84b3003600342748018801b019c0028219001a1e6c003802103562eaa010c4e5003300140068007004e00ac044801904321e6c5d94019800e001400c8027001600ac5ef800d1602283441091cb10521f041c589a301120874033803116fe058c010802d27ca2f54bce87012efe121497e80bb029a039c07580b880432f7c50688290112107c0338d0917224d4c019827d01d203ac017877d178e1c0450c8c610a4a00845ea403180562f7c0068b01141a20848e5838b0112107c10e80670d320d1c0188bfd1a12) (ReplayFast.packedGroup 2 0x140088029001a000c003800909ce00140148001001a13c401f80448013000c25a80050022002c004800d0006063c1954001801a000c007800500520004003d60f0f3e001a005c00d00f50006000800a801b002c006800b00060d141a980110666259caf1400f802a000a006c34f0005001e10c8bb3001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36384 : (runProg 6 (evenMask 217) (s36384,get4 s36384 0) p36384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R Z7177 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u33 33),(R Z5509 u26 26),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u86 Z2799 86),(R Z6426 u105 105),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R Z188 u84 84),Z3761,(R Z7580 u94 94),(R Z188 u84 84)⟩,⟨Z1038,(R (R Z4782 u20 20) u84 84),Z1038,Z1038⟩,⟨(R Z2082 u100 100),Z5752,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3018,(R Z6647 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3982 u20 20) u84 84),(R Z7796 u122 122),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5069 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6027 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3190,(R Z6818 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z565,(R (R Z4206 u20 20) u84 84),Z565,Z565⟩,⟨(R Z1497 u94 94),(R (R Z5244 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6163 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z6984 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7258 u40 40),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4606,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1930 34),(R (R Z5543 u26 26) u100 100),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2841 127),(R Z6498 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R (R Z7617 u40 40) u122 122),(R u65 Z225 65)⟩,⟨(R u86 Z1121 86),(R Z4907 u26 26),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u108 Z2224 108),Z5869,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),(R Z6708 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z392,Z4044,Z392,Z392⟩,⟨Z1376,Z5129,Z1376,Z1376⟩,⟨(R u108 Z2497 108),(R Z6060 u94 94),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3247 63),Z6854,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4236 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,(R (R Z5263 u20 20) u84 84),Z1606,Z1606⟩,⟨(R Z2670 u20 20),(R Z6206 u40 40),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3397,(R (R Z7026 u105 105) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7336 u40 40),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4708,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z5613 u100 100),Z1989,Z1989⟩,⟨Z2886,(R Z6528 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z268 u22 22),Z3849,Z7664,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4936 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2313,(R Z5960 u74 74),Z2313,Z2313⟩,⟨(R Z3097 u44 44),(R Z6731 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),Z4100,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5209 u20 20) u84 84),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),Z6096,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6886 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5282 u20 20) u84 84),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R (R Z7096 u74 74) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7436 u94 94),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4751 u20 20) u84 84),Z934,Z934⟩,⟨Z2029,(R Z5708 u100 100),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6604 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,Z3882,(R (R Z7711 u94 94) u122 122),Z295⟩,⟨Z1267,(R Z5017 u100 100),Z1267,Z1267⟩,⟨(R u110 Z2383 110),Z5996,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3140 63),Z6777,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4160,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1446 u84 84),(R (R (R Z5226 u20 20) u26 26) u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6128 u74 74) u94 94),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3296 127),Z6934,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u110 Z706 110),Z4454,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1812 u100 100),(R (R Z5310 u20 20) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2767,Z6314,Z2767,Z2767⟩,⟨Z3501,(R (R (R Z7127 u74 74) u94 94) u122 122),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7195 u40 40),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4546,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,(R Z5521 u26 26),Z1900,Z1900⟩,⟨(R u63 Z2811 63),(R Z6446 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3765,(R Z7586 u94 94),(R (R Z192 u84 84) u100 100)⟩,⟨(R u86 Z1051 86),(R Z4822 u26 26),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2102,(R Z5760 u100 100),Z2102,Z2102⟩,⟨(R u63 Z3025 63),(R Z6662 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,Z4002,(R Z7805 u105 105),Z354⟩,⟨Z1350,(R Z5088 u26 26),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6032 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3200 u46 46),Z6826,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z576,(R (R Z4212 u20 20) u84 84),Z576,Z576⟩,⟨Z1510,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6170,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R (R Z6991 u94 94) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7270,Z35⟩,⟨(R u79 Z786 79),Z4636,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5550 u26 26) u100 100),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z2850 127),(R Z6504 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7631 u122 122),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z4922 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5882 u74 74),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3073,(R Z6713 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4054 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,Z5140,Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z6861,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,(R (R Z4241 u20 20) u84 84),Z618,Z618⟩,⟨(R Z1628 u24 24),(R (R Z5267 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2694 u100 100),(R Z6212 u105 105),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3415,(R Z7041 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z7351 u94 94),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),Z5654,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2897,(R Z6574 u40 40),Z2897,Z2897⟩⟩,⟨⟨(R Z272 u22 22),Z3861,(R Z7671 u40 40),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4966 u26 26),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u110 Z2329 110),Z5967,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u108 Z3114 108),(R (R Z6741 u40 40) u74 74),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1426,(R (R Z5213 u20 20) u84 84),Z1426,Z1426⟩,⟨(R u113 Z2535 113),(R Z6102 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z6893 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4368,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R (R Z5289 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6282,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,(R (R Z7107 u74 74) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7454 u40 40),Z139⟩,⟨(R Z941 u20 20),(R (R Z4769 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2064,(R Z5715 u100 100),Z2064,Z2064⟩,⟨(R u49 Z2932 49),Z6620,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R (R (R Z7717 u40 40) u94 94) u122 122),(R u15 Z308 15)⟩,⟨Z1282,Z5053,Z1282,Z1282⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6004 u40 40),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3154 127),Z6784,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4176,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1456,(R (R (R Z5231 u20 20) u26 26) u84 84),Z1456,Z1456⟩,⟨(R u113 Z2571 113),(R Z6138 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3300 127),(R Z6960 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4464,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5420 u26 26),Z1817,Z1817⟩,⟨(R Z2778 u22 22),Z6338,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3519,(R (R Z7144 u74 74) u122 122),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7230,(R u65 Z21 65)⟩,⟨Z758,(R Z4556 u100 100),Z758,Z758⟩,⟨Z1911,(R Z5531 u26 26),Z1911,Z1911⟩,⟨(R u63 Z2821 63),Z6460,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3773,Z7602,(R u1 Z199 1)⟩,⟨Z1075,(R Z4859 u100 100),Z1075,Z1075⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z5784 u100 100),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6668 u105 105),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4018,(R (R Z7820 u40 40) u105 105),(R (R Z377 u24 24) u40 40)⟩,⟨Z1357,(R Z5104 u26 26),Z1357,Z1357⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6038,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6831 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4217 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5254 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6182,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,(R Z7008 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3633,(R (R Z7277 u40 40) u122 122),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z791 79),Z4648,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 Z1958 110),(R Z5583 u26 26),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2860,(R (R Z6510 u94 94) u105 105),Z2860,Z2860⟩⟩,⟨⟨Z244,Z3829,(R (R Z7636 u40 40) u94 94),Z244⟩,⟨(R Z1154 u24 24),(R (R Z4926 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2278 108),Z5918,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3084,Z6719,Z3084,Z3084⟩⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,⟨Z1393,(R Z5148 u100 100),Z1393,Z1393⟩,⟨(R u49 Z2520 49),(R Z6078 u105 105),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3255 127),(R Z6867 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4246 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6228,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3432,(R (R Z7057 u74 74) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R Z7380 u40 40),(R u1 Z102 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4726,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2009,(R Z5668 u100 100),Z2009,Z2009⟩,⟨(R u88 Z2901 88),(R Z6580 u105 105),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u86 Z283 86),Z3868,(R Z7686 u122 122),(R u86 Z283 86)⟩,⟨Z1248,(R Z4977 u26 26),Z1248,Z1248⟩,⟨(R Z2347 u105 105),Z5978,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3119 u122 122),Z6752,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4124 u20 20) u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1433,(R (R Z5218 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2541,(R Z6110 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6905,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z677,Z4424,Z677,Z677⟩,⟨Z1785,(R (R Z5300 u20 20) u84 84),Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R Z6290 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,(R Z7115 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3733,(R Z7471 u40 40),Z152⟩,⟨Z962,(R (R Z4773 u20 20) u84 84),Z962,Z962⟩,⟨Z2071,Z5724,Z2071,Z2071⟩,⟨Z2966,(R Z6627 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z317 15),Z3922,(R (R Z7731 u94 94) u122 122),(R u15 Z317 15)⟩,⟨Z1287,(R (R (R Z5059 u20 20) u26 26) u84 84),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6018,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3165 127),(R Z6792 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4188,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R (R Z5235 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2595 49),(R (R Z6143 u40 40) u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3319,Z6969,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z736 15),Z4480,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u34 Z1834 34),Z5443,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u86 Z2788 86),(R Z6347 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3536,(R (R Z7151 u74 74) u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7236,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4580 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1920,(R Z5538 u26 26),Z1920,Z1920⟩,⟨Z2829,Z6482,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R Z7611 u122 122),(R u1 Z207 1)⟩,⟨(R u86 Z1108 86),(R Z4866 u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2205,Z5803,Z2205,Z2205⟩,⟨(R u127 Z3051 127),Z6703,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4034,(R (R Z7832 u40 40) u122 122),(R u88 Z385 88)⟩,⟨Z1369,(R Z5112 u26 26),Z1369,Z1369⟩,⟨(R u110 (R u108 Z2491 108) 110),Z6050,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨(R u63 Z3237 63),(R Z6837 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z599,(R (R Z4224 u20 20) u84 84),Z599,Z599⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5258 u20 20) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2655,Z6200,Z2655,Z2655⟩,⟨Z3380,(R (R Z7016 u40 40) u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7296 u94 94),(R u1 Z43 1)⟩,⟨Z810,Z4688,Z810,Z810⟩,⟨Z1966,Z5602,Z1966,Z1966⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6524 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z256,Z3842,Z7657,Z256⟩,⟨(R u88 Z1162 88),(R (R Z4931 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2287 108),Z5955,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3093,(R Z6724 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6091,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z6881,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4320,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),Z6244,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R (R Z7075 u40 40) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R Z7422 u122 122),(R u65 Z116 65)⟩,⟨(R u86 Z907 86),(R (R Z4734 u20 20) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2024,Z5679,Z2024,Z2024⟩,⟨Z2906,Z6595,Z2906,Z2906⟩⟩,⟨⟨(R u86 Z289 86),Z3878,(R (R Z7704 u94 94) u122 122),(R u86 Z289 86)⟩,⟨(R Z1260 u26 26),Z5004,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5986 u94 94),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3127 63),Z6761,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4146,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1442 u84 84),(R (R (R Z5222 u20 20) u26 26) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2545 49),(R Z6124 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),Z6915,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,Z4436,Z688,Z688⟩,⟨(R Z1789 u33 33),(R (R Z5305 u20 20) u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2755,Z6302,Z2755,Z2755⟩,⟨Z3495,(R (R Z7120 u74 74) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z7488 u122 122),(R Z164 u20 20)⟩,⟨(R Z967 u84 84),(R (R Z4778 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2078 u100 100),Z5742,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6642 u40 40),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3966,(R Z7780 u40 40),(R u79 Z335 79)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u110 Z2398 110),Z6023,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3182,(R Z6812 u105 105),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4198 u20 20) u26 26) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R (R Z5239 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u49 Z2607 49),(R (R Z6148 u74 74) u105 105),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3324,(R Z6975 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1879,(R Z5469 u100 100),Z1879,Z1879⟩,⟨(R u86 Z2794 86),(R Z6407 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3553,(R (R Z7161 u74 74) u105 105),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7181 u40 40),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4538,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u33 33),(R Z5510 u26 26),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2800,(R Z6428 u105 105),Z2800,Z2800⟩⟩,⟨⟨(R Z189 u100 100),Z3762,(R (R Z7581 u40 40) u94 94),(R Z189 u100 100)⟩,⟨(R Z1045 u22 22),(R (R Z4783 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,(R Z5753 u100 100),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R (R Z6650 u40 40) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3984 u20 20) u84 84),(R Z7800 u40 40),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5070 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6028 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3192,Z6820,Z3192,Z3192⟩⟩,⟨⟨Z567,(R (R Z4208 u20 20) u84 84),Z567,Z567⟩,⟨Z1499,(R (R Z5245 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R Z6164 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3335,(R (R Z6985 u40 40) u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7262,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4608,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u34 Z1931 34),(R (R Z5545 u26 26) u100 100),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2846 127),(R Z6499 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R Z7620 u105 105),(R u65 Z226 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4910,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u108 Z2225 108),Z5870,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3063 127),(R Z6710 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4048,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,Z5134,Z1377,Z1377⟩,⟨(R u108 Z2498 108),Z6066,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3248 127),(R Z6855 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4237 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1618,(R (R Z5264 u20 20) u84 84),Z1618,Z1618⟩,⟨(R Z2671 u20 20),(R Z6207 u40 40),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3399,Z7034,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R Z7344 u94 94),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4710,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z5621,Z1990,Z1990⟩,⟨(R u88 Z2889 88),(R (R Z6530 u94 94) u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z269,Z3854,Z7665,Z269⟩,⟨(R u88 Z1218 88),Z4955,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2315,Z5962,Z2315,Z2315⟩,⟨(R u108 Z3105 108),(R Z6736 u74 74),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1421,(R (R Z5210 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u113 Z2532 113),(R Z6098 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6888 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R Z5283 u20 20) u84 84),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u113 Z2727 113),(R Z6268 u40 40),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R Z7101 u74 74) u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R (R Z7437 u40 40) u94 94),(R u65 Z128 65)⟩,⟨Z935,Z4757,Z935,Z935⟩,⟨Z2058,(R Z5709 u100 100),Z2058,Z2058⟩,⟨(R u49 Z2921 49),(R Z6606 u105 105),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3883,(R (R (R Z7712 u40 40) u94 94) u105 105),Z300⟩,⟨Z1268,Z5025,Z1268,Z1268⟩,⟨(R u110 Z2384 110),Z5998,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3151 127),Z6780,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R (R (R Z5227 u20 20) u26 26) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z6134 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),(R Z6939 u40 40),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4456,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1813 u100 100),(R (R Z5311 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2775 u22 22),Z6316,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3505,(R (R Z7138 u40 40) u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3581,(R Z7226 u122 122),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z753 79),Z4548,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R (R Z5522 u26 26) u100 100),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z6447 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3767,(R (R Z7587 u94 94) u122 122),(R (R Z193 u84 84) u100 100)⟩,⟨(R u86 Z1053 86),Z4837,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z5764 u100 100),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3030 63),(R Z6664 u105 105),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z364,Z4006,Z7815,Z364⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6034,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3201 u46 46),Z6827,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z577,(R (R (R Z4213 u20 20) u84 84) u100 100),Z577,Z577⟩,⟨Z1516,(R (R Z5249 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6172,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3353,(R Z7002 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7272 u40 40) u105 105),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4638,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 Z1952 110),(R Z5555 u26 26),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u127 Z2852 127),(R (R Z6505 u40 40) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7632 u122 122),(R u65 Z237 65)⟩,⟨Z1148,(R (R (R Z4923 u20 20) u26 26) u84 84),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5886,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3075,Z6714,Z3075,Z3075⟩⟩,⟨⟨Z397,(R (R Z4056 u20 20) u84 84),Z397,Z397⟩,⟨Z1389,Z5142,Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6071,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z6862 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4242 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,(R (R (R Z5268 u20 20) u84 84) u100 100),Z1629,Z1629⟩,⟨(R Z2695 u84 84),Z6222,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3417,(R (R Z7042 u74 74) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R (R Z7352 u94 94) u122 122),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4720,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,Z5655,Z2004,Z2004⟩,⟨(R u88 Z2898 88),(R Z6576 u40 40),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3863,(R (R Z7672 u40 40) u122 122),(R Z273 u22 22)⟩,⟨(R u88 Z1228 88),(R Z4968 u26 26),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u110 Z2330 110),Z5968,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3115,(R Z6745 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4116,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1427,(R (R Z5214 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u113 Z2536 113),(R Z6104 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R (R Z6894 u40 40) u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z4378 u26 26),Z669,Z669⟩,⟨Z1773,(R (R Z5290 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2738 113),Z6284,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,(R Z7109 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7458,Z141⟩,⟨Z943,(R (R (R Z4770 u20 20) u26 26) u84 84),Z943,Z943⟩,⟨Z2065,(R Z5716 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2953 113),Z6622,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3898,(R (R Z7720 u94 94) u105 105),(R u15 Z309 15)⟩,⟨Z1283,Z5055,Z1283,Z1283⟩,⟨(R u110 Z2388 110),(R Z6006 u105 105),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3162 127),(R Z6786 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4180,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1464,(R (R (R Z5232 u20 20) u26 26) u84 84),Z1464,Z1464⟩,⟨(R u113 Z2574 113),(R Z6139 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,(R Z6964 u40 40),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 Z1821 34),(R Z5427 u26 26),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2779 u22 22),Z6343,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3521,(R (R Z7145 u40 40) u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7231 u40 40),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4560 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R (R Z5532 u26 26) u100 100),Z1913,Z1913⟩,⟨(R u63 Z2823 63),(R Z6466 u40 40),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7603,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4860 u100 100),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2189,(R Z5785 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6670 u105 105) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4020,(R (R Z7821 u40 40) u105 105),(R (R Z378 u24 24) u40 40)⟩,⟨Z1363,(R (R Z5105 u26 26) u100 100),Z1363,Z1363⟩,⟨(R (R Z2477 u44 44) u46 46),Z6039,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3233 63),(R (R Z6832 u40 40) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4218 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5255 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6186,Z2645,Z2645⟩,⟨Z3375,(R Z7009 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7290,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4676,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 Z1959 110),Z5587,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2870,(R (R Z6511 u94 94) u105 105),Z2870,Z2870⟩⟩,⟨⟨Z247,Z3830,(R Z7640 u94 94),Z247⟩,⟨(R u88 Z1156 88),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5943,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3086,(R Z6720 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,⟨Z1394,(R Z5153 u100 100),Z1394,Z1394⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6079 u105 105),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3256 127),(R (R Z6868 u40 40) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4248 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6230 u122 122),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3434,(R (R Z7067 u74 74) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z7381 u40 40),(R u1 Z103 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4728,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2010,(R Z5671 u100 100),Z2010,Z2010⟩,⟨(R u88 Z2903 88),Z6590,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z284,Z3873,(R (R Z7698 u40 40) u94 94),Z284⟩,⟨Z1251,Z4980,Z1251,Z1251⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5982,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3124,(R Z6753 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),Z4140,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1436,(R (R Z5219 u20 20) u84 84),Z1436,Z1436⟩,⟨(R u49 Z2542 49),(R Z6112 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R Z6906 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,Z4426,Z682,Z682⟩,⟨(R Z1786 u33 33),(R (R Z5301 u20 20) u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2745 113),(R Z6291 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,(R Z7116 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3735,(R Z7472 u40 40),Z159⟩,⟨(R Z964 u84 84),(R (R (R Z4774 u20 20) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2072,Z5728,Z2072,Z2072⟩,⟨Z2976,(R (R Z6630 u40 40) u105 105),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z318 15),Z3938,(R (R Z7732 u94 94) u122 122),(R u15 Z318 15)⟩,⟨Z1316,(R (R Z5060 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6019,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3166 127),(R Z6807 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4194 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,(R (R Z5236 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2596 49),(R (R Z6144 u40 40) u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,(R Z6970 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5455,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u86 Z2789 86),(R Z6348 u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3540,(R (R Z7155 u40 40) u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7237 u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4588 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1922,(R Z5539 u26 26),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z6486,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R (R Z7612 u40 40) u105 105),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4867 u100 100),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2212 u44 44),Z5812,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6704,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z386,Z4036,(R Z7852 u122 122),Z386⟩,⟨Z1370,(R Z5114 u26 26),Z1370,Z1370⟩,⟨(R u110 (R u108 Z2492 108) 110),Z6054,(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨(R u63 Z3238 63),(R (R Z6838 u94 94) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4230 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5259 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,Z6202,Z2664,Z2664⟩,⟨Z3392,(R Z7019 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3642,(R Z7321 u94 94),(R u34 (R u1 Z44 1) 34)⟩,⟨Z811,Z4692,Z811,Z811⟩,⟨(R u110 Z1970 110),Z5604,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6525 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3845,Z7658,Z258⟩,⟨Z1181,(R (R Z4933 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5956,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6728,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,Z5188,Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z6092,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z6882 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4332 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u34 Z1725 34),(R (R Z5277 u20 20) u84 84),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R Z7079 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7426,(R u65 Z117 65)⟩,⟨(R u86 Z908 86),Z4740,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2025,Z5702,Z2025,Z2025⟩,⟨Z2912,Z6596,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),Z3879,(R (R Z7705 u40 40) u94 94),(R u86 Z290 86)⟩,⟨Z1262,Z5006,Z1262,Z1262⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5987 u94 94),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3128 63),Z6762,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4152 u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1443,(R (R (R Z5223 u20 20) u26 26) u84 84),Z1443,Z1443⟩,⟨(R u49 Z2546 49),(R (R Z6125 u74 74) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6920,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4440,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1791 u33 33),(R (R Z5307 u20 20) u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2756,(R Z6306 u94 94),Z2756,Z2756⟩,⟨Z3496,(R (R (R Z7121 u40 40) u74 74) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,Z7575,(R Z165 u20 20)⟩,⟨Z969,(R (R Z4779 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2079 u100 100),Z5747,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6644 u40 40),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3976,(R (R Z7781 u40 40) u122 122),(R u79 Z340 79)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5064 u20 20) u84 84),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨Z3184,Z6815,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4200 u20 20) u26 26) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R (R Z5241 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2608 49),(R Z6158 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,Z6979,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4502,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1880,(R Z5471 u100 100),Z1880,Z1880⟩,⟨(R u86 Z2795 86),Z6414,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3557,(R Z7170 u74 74),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7190,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4540,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1897 u33 33),(R Z5519 u26 26),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2806,Z6438,Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3763,(R (R Z7582 u94 94) u105 105),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4803 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,(R Z5756 u100 100),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R (R Z6651 u40 40) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z349,Z3992,(R Z7801 u40 40),Z349⟩,⟨Z1344,(R (R Z5071 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6030 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z6821,Z3195,Z3195⟩⟩,⟨⟨Z568,(R (R Z4209 u20 20) u84 84),Z568,Z568⟩,⟨Z1503,(R (R Z5246 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2623 113),(R (R Z6166 u74 74) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3341,(R Z6989 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7265 u40 40),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4616,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,(R (R Z5547 u26 26) u100 100),Z1934,Z1934⟩,⟨(R u127 Z2847 127),(R Z6500 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R Z7621 u105 105),(R u65 Z227 65)⟩,⟨Z1129,Z4917,Z1129,Z1129⟩,⟨(R Z2241 u105 105),Z5872,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3068,(R Z6711 u122 122),Z3068,Z3068⟩⟩,⟨⟨Z394,Z4052,Z394,Z394⟩,⟨Z1382,(R Z5138 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6856 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4238 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1619,(R (R Z5265 u20 20) u84 84),Z1619,Z1619⟩,⟨Z2678,(R Z6208 u40 40),Z2678,Z2678⟩,⟨Z3412,(R Z7035 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3661,(R (R Z7346 u40 40) u94 94),(R (R Z87 u74 74) u98 98)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4712,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1999 u40 40),Z5639,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z6532 u94 94) u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),Z3858,(R (R Z7667 u40 40) u105 105),(R Z270 u22 22)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4962,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2318 u46 46),Z5963,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3106,(R (R Z6737 u74 74) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1423,(R (R Z5211 u20 20) u84 84),Z1423,Z1423⟩,⟨(R u113 Z2533 113),(R Z6099 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z6889 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R Z5284 u20 20) u84 84),(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6270 u105 105),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z7105 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7441 u94 94),(R u65 Z129 65)⟩,⟨Z937,(R Z4758 u100 100),Z937,Z937⟩,⟨Z2059,(R Z5713 u100 100),Z2059,Z2059⟩,⟨(R u49 Z2926 49),(R Z6607 u105 105),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3884,(R (R Z7715 u40 40) u94 94),(R u15 Z302 15)⟩,⟨Z1273,Z5032,Z1273,Z1273⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6000,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3152 127),Z6781,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R (R Z5229 u20 20) u26 26) u84 84),Z1452,Z1452⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6135 u74 74),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3298 127),Z6943,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4458,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1814 u100 100),(R (R Z5312 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2776 u22 22),(R Z6323 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3506,(R (R Z7139 u74 74) u105 105),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R Z7227 u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4550,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R Z5528 u26 26),Z1905,Z1905⟩,⟨(R u63 Z2815 63),(R Z6448 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3769,(R Z7598 u40 40),Z194⟩,⟨(R u86 Z1057 86),(R Z4849 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z5775 u100 100),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3031 63),(R Z6666 u105 105),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4012 u100 100),(R Z7816 u122 122),(R Z375 u40 40)⟩,⟨Z1355,(R Z5102 u26 26),Z1355,Z1355⟩,⟨Z2454,Z6035,Z2454,Z2454⟩,⟨(R u110 Z3211 110),(R Z6828 u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z579,(R (R (R Z4214 u20 20) u84 84) u100 100),Z579,Z579⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5250 u20 20) u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6174,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,Z7006,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7275 u40 40),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z4640,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1953,(R Z5573 u26 26),Z1953,Z1953⟩,⟨Z2855,(R (R Z6506 u40 40) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3827,(R Z7634 u94 94),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R Z4924 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2274 108),Z5890,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3080,Z6716,Z3080,Z3080⟩⟩,⟨⟨(R u88 Z398 88),Z4064,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z6074 u40 40),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z6863 u40 40) u105 105),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4244 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5269 u20 20) u84 84) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6226,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3418,(R (R Z7046 u40 40) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z7370 u40 40),(R u1 Z91 1)⟩,⟨Z864,Z4722,Z864,Z864⟩,⟨Z2006,Z5657,Z2006,Z2006⟩,⟨Z2899,(R Z6578 u105 105),Z2899,Z2899⟩⟩,⟨⟨(R u86 Z276 86),Z3864,(R Z7675 u105 105),(R u86 Z276 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4969 u26 26) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u110 Z2331 110),Z5970,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u108 Z3116 108),(R Z6746 u74 74),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,⟨Z1430,(R (R Z5216 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u113 Z2537 113),(R Z6106 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6899 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R Z4406 u26 26),Z671,Z671⟩,⟨Z1774,(R (R Z5291 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2739 113),Z6285,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R Z7110 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3721,Z7459,Z146⟩,⟨Z960,(R (R Z4771 u20 20) u84 84),Z960,Z960⟩,⟨Z2066,Z5721,Z2066,Z2066⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3902,(R (R Z7721 u94 94) u105 105),(R u15 Z314 15)⟩,⟨Z1285,Z5056,Z1285,Z1285⟩,⟨(R u110 Z2389 110),(R Z6007 u105 105),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3163 127),Z6790,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1465,Z1465⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z6140 u74 74),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3317,(R Z6965 u105 105),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 Z1822 34),(R Z5430 u26 26),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2781,Z6344,Z2781,Z2781⟩,⟨Z3522,(R Z7149 u74 74),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7232 u105 105),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4572 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R Z5533 u26 26),Z1918,Z1918⟩,⟨(R u63 Z2824 63),(R Z6470 u105 105),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7604 u122 122),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4863 u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2203,(R Z5788 u100 100),Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R (R Z6671 u105 105) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4028,(R Z7830 u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z5106 u26 26),Z1364,Z1364⟩,⟨(R (R Z2478 u40 40) u46 46),Z6040,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3234 63),(R (R Z6833 u94 94) u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4220 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5256 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z6190 u94 94),Z2647,Z2647⟩,⟨Z3376,Z7013,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7291 u122 122),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4680,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 Z1964 110),Z5589,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R Z2880 u40 40),(R (R Z6512 u94 94) u105 105),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z249,Z3831,(R Z7641 u94 94),Z249⟩,⟨(R u88 Z1158 88),(R (R Z4928 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5951 u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3089,Z6722,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5156 u100 100),Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z6080 u105 105),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z6872 u105 105),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4250 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1655 u94 94),(R (R (R Z5274 u20 20) u84 84) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R Z6231 u122 122),Z2700,Z2700⟩,⟨Z3437,(R Z7070 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,(R Z7412 u94 94),(R u1 Z104 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4732,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2015,Z5676,Z2015,Z2015⟩,⟨(R u88 Z2904 88),Z6592,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,(R Z7702 u94 94),(R u86 Z285 86)⟩,⟨Z1254,Z4987,Z1254,Z1254⟩,⟨(R u110 Z2376 110),Z5984,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3125 63),Z6755,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4142,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1439,(R (R Z5220 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u49 Z2543 49),(R Z6118 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z6909,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z683,Z4428,Z683,Z683⟩,⟨(R Z1787 u33 33),(R (R Z5303 u20 20) u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2750,(R Z6292 u122 122),Z2750,Z2750⟩,⟨Z3491,(R (R Z7117 u74 74) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,(R (R Z7473 u40 40) u122 122),(R Z162 u20 20)⟩,⟨(R Z965 u84 84),(R (R Z4775 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2076,Z5731,Z2076,Z2076⟩,⟨(R Z2986 u42 42),(R (R Z6631 u40 40) u105 105),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3950,(R Z7769 u40 40),(R u15 Z320 15)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5061 u20 20) u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6020,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3175,Z6810,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4196 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R (R Z6146 u74 74) u105 105),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨Z2790,(R Z6405 u94 94),Z2790,Z2790⟩,⟨Z3542,(R (R Z7156 u40 40) u74 74),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R (R Z7241 u40 40) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4592,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R Z5540 u26 26),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6490 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7615 u40 40),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4899,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2214 u44 44),Z5813,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6706 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4038,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1371,Z5116,Z1371,Z1371⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z6058 u94 94),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨(R u63 Z3241 63),Z6848,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4232 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5260 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,Z6203,Z2668,Z2668⟩,⟨Z3394,(R Z7020 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3644,(R Z7331 u122 122),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4696,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1973 u98 98),Z5607,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6526 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z3847,(R Z7659 u122 122),Z260⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4934 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,(R Z5958 u74 74),Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6729,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),Z4092,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5189,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6883 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4336,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R Z5279 u20 20) u84 84),(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6250 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,(R Z7080 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R Z7427 u40 40),(R u65 Z118 65)⟩,⟨(R Z914 u84 84),Z4747,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2027,Z5703,Z2027,Z2027⟩,⟨(R u49 Z2914 49),(R Z6599 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3880,(R Z7709 u94 94),(R u86 Z292 86)⟩,⟨Z1264,Z5008,Z1264,Z1264⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5988 u94 94),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3136 63),(R Z6768 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R Z1444 u84 84),(R (R (R Z5224 u20 20) u26 26) u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z6126 u74 74) u94 94),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3294 127),(R Z6921 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4448,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1808,(R (R Z5308 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2761,(R Z6307 u94 94),Z2761,Z2761⟩,⟨Z3498,(R (R Z7125 u74 74) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,Z3759,(R Z7577 u122 122),Z172⟩,⟨Z1023,(R (R Z4780 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2080,Z5749,Z2080,Z2080⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6645 u40 40),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,Z7794,(R u79 Z341 79)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5065 u20 20) u84 84),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6025 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3186,Z6816,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4202 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R (R Z5242 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2609 49),(R Z6160 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),Z4508,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u33 33),Z5477,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u86 Z2797 86),Z6416,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3559,(R (R Z7171 u74 74) u122 122),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7194,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4542,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R Z5520 u26 26),Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R Z6445 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3764,(R Z7585 u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1048 u22 22),(R (R Z4816 u26 26) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2099,(R Z5757 u100 100),Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R (R Z6652 u40 40) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,Z4000,(R (R Z7802 u40 40) u122 122),Z353⟩,⟨Z1349,(R (R Z5072 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6031 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3198 u46 46),(R Z6822 u40 40),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z573,(R (R Z4210 u20 20) u84 84),Z573,Z573⟩,⟨Z1504,(R (R Z5247 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u113 Z2624 113),(R (R Z6168 u74 74) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,(R Z6990 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,Z7269,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4620,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u34 Z1943 34),(R (R Z5548 u26 26) u100 100),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 Z2849 127),(R Z6503 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,Z7630,(R u65 Z232 65)⟩,⟨Z1141,Z4918,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5879,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3071,(R Z6712 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4053 u20 20) u84 84),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1383,Z5139,Z1383,Z1383⟩,⟨(R u49 Z2510 49),Z6068,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6860,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4240 u20 20) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1627 u24 24),(R (R Z5266 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,(R Z6210 u105 105),Z2684,Z2684⟩,⟨Z3413,(R Z7036 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7350 u94 94),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4714,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),Z5651,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2895 88),Z6572,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R Z271 u22 22),Z3860,(R Z7670 u40 40),(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4965,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2319 u46 46),Z5964,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u108 Z3107 108),(R Z6739 u74 74),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2534 113),(R Z6100 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R (R Z6890 u74 74) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5288 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6272 u105 105),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,(R (R Z7106 u74 74) u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R (R Z7443 u94 94) u122 122),(R u65 Z130 65)⟩,⟨(R Z940 u20 20),Z4764,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2060,(R Z5714 u100 100),Z2060,Z2060⟩,⟨(R u49 Z2927 49),Z6618,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3885,(R (R Z7716 u40 40) u94 94),(R u15 Z305 15)⟩,⟨Z1274,Z5043,Z1274,Z1274⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6002 u40 40),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3153 127),(R Z6782 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1455,(R (R (R Z5230 u20 20) u26 26) u84 84),Z1455,Z1455⟩,⟨(R u113 Z2568 113),(R Z6136 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),(R Z6945 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4460,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),(R Z5419 u26 26),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2777 u22 22),(R Z6328 u105 105),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3517,(R Z7142 u74 74),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z7229,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4553 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1907,(R Z5529 u26 26),Z1907,Z1907⟩,⟨(R u63 Z2820 63),(R Z6450 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R Z7599 u105 105),(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),Z4855,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5783 u100 100),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3036 63),(R Z6667 u105 105),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4016,(R Z7817 u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z5103 u26 26),Z1356,Z1356⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6036,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u110 Z3217 110),(R Z6830 u94 94),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4216 u20 20) u84 84) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,(R (R Z5253 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6176,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,Z7007,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7276 u40 40),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4644,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1954,(R Z5581 u26 26),Z1954,Z1954⟩,⟨Z2859,(R (R Z6507 u40 40) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R Z7635 u94 94),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z4925 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2275 108),(R Z5910 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3082,Z6718,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z399 88),Z4072,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨(R u49 Z2518 49),(R Z6075 u40 40),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6866 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4245 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5271 u20 20) u84 84) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6227,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3420,(R (R Z7052 u74 74) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z7377 u40 40) u105 105),(R u1 Z92 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4724,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2007,Z5659,Z2007,Z2007⟩,⟨(R u88 Z2900 88),(R Z6579 u105 105),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,Z7685,(R u86 Z281 86)⟩,⟨Z1235,(R Z4975 u26 26),Z1235,Z1235⟩,⟨Z2341,Z5972,Z2341,Z2341⟩,⟨(R u108 Z3117 108),(R (R Z6747 u74 74) u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z470,(R (R Z4122 u20 20) u84 84),Z470,Z470⟩,⟨Z1432,(R (R Z5217 u20 20) u84 84),Z1432,Z1432⟩,⟨(R u113 Z2540 113),(R Z6108 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z6900 u74 74) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4410 u26 26),Z676,Z676⟩,⟨Z1783,(R (R Z5299 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z6286,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,(R (R Z7111 u40 40) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3722,(R Z7467 u122 122),Z150⟩,⟨Z961,(R (R Z4772 u20 20) u84 84),Z961,Z961⟩,⟨Z2070,Z5722,Z2070,Z2070⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z6626 u122 122),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u15 Z315 15),Z3914,(R Z7730 u94 94),(R u15 Z315 15)⟩,⟨Z1286,(R (R Z5058 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u110 Z2390 110),(R Z6008 u105 105),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3164 127),Z6791,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4186,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1470,Z1470⟩,⟨Z2594,(R (R Z6142 u40 40) u74 74),Z2594,Z2594⟩,⟨Z3318,Z6968,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4476 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨(R u86 Z2783 86),(R Z6346 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3524,(R Z7150 u74 74),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7235,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4576 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,(R Z5536 u26 26),Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R Z6472 u105 105),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R Z7606 u105 105),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4864 u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6702,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R (R Z7831 u40 40) u122 122),(R u88 Z382 88)⟩,⟨Z1366,(R Z5111 u26 26),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),Z6042,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6836 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4222 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5257 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z6198,Z2652,Z2652⟩,⟨Z3378,(R Z7015 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3639,(R Z7292 u122 122),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z794 79),Z4684,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u110 Z1965 110),(R Z5598 u100 100),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2881 u24 24),(R Z6522 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z251,Z3832,(R Z7653 u40 40),Z251⟩,⟨(R u88 Z1161 88),(R (R Z4929 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5954,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3092 u44 44),Z6723,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4084 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,Z5161,Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6090,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R Z6873 u105 105) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4252 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6232 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3439,(R (R Z7071 u74 74) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7420,(R u65 Z115 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4733,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2016,Z5677,Z2016,Z2016⟩,⟨(R u88 Z2905 88),Z6594,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,(R Z7703 u94 94),(R u86 Z287 86)⟩,⟨(R Z1259 u26 26),(R Z5002 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 Z2377 110),(R Z5985 u94 94),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3126 63),(R Z6757 u40 40),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4144,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1441 u84 84),(R (R Z5221 u20 20) u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6122 u74 74),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3291 127),(R Z6910 u40 40),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z685,(R Z4432 u100 100),Z685,Z685⟩,⟨(R Z1788 u33 33),(R (R Z5304 u20 20) u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2753,Z6298,Z2753,Z2753⟩,⟨Z3493,(R (R Z7119 u74 74) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,Z3741,Z7486,Z163⟩,⟨(R Z966 u84 84),(R (R Z4776 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u100 100),Z5739,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2987 u26 26),(R (R Z6632 u40 40) u105 105),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z3958,(R Z7779 u40 40),(R u79 Z331 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5062 u20 20) u84 84),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u110 Z2394 110),Z6022,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3177,(R Z6811 u40 40),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4197 u20 20) u26 26) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z5238 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R (R Z6147 u74 74) u105 105),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,Z6974,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),Z4498,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨(R u86 Z2792 86),(R Z6406 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3543,(R (R (R Z7157 u40 40) u74 74) u122 122),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7245 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1924,(R (R Z5542 u26 26) u100 100),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R Z6492 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7616 u40 40),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4904 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 Z2223 108),Z5815,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),(R Z6707 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4040,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1375,(R Z5128 u100 100),Z1375,Z1375⟩,⟨(R u110 Z2494 110),(R Z6059 u94 94),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u63 Z3245 63),(R Z6849 u40 40),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z608,(R (R Z4234 u20 20) u84 84),Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5262 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u20 20),Z6204,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3395,(R (R Z7021 u40 40) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7332 u94 94),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4704,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5611 u100 100),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6527 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3848,(R Z7660 u40 40),Z262⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4935 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2312,(R Z5959 u74 74),Z2312,Z2312⟩,⟨(R Z3096 u44 44),(R Z6730 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5208 u20 20) u26 26) u84 84),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z6095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z6884 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R Z5281 u20 20) u84 84),(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,⟨(R u49 Z2717 49),(R Z6252 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,(R (R Z7081 u74 74) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7435 u94 94),(R u65 Z126 65)⟩,⟨Z917,Z4750,Z917,Z917⟩,⟨Z2028,Z5704,Z2028,Z2028⟩,⟨(R u49 Z2917 49),(R Z6600 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3881,(R Z7710 u94 94),(R u86 Z293 86)⟩,⟨Z1265,Z5009,Z1265,Z1265⟩,⟨(R u110 Z2382 110),Z5994,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3137 63),Z6776,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4158,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1445 u84 84),(R (R (R (R Z5225 u20 20) u26 26) u84 84) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2548 49),(R (R Z6127 u74 74) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z6925 u40 40),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4452,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1809,(R (R Z5309 u20 20) u84 84),Z1809,Z1809⟩,⟨Z2764,(R Z6308 u94 94),Z2764,Z2764⟩,⟨Z3500,(R (R Z7126 u74 74) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z178,Z3760,(R Z7579 u94 94),Z178⟩,⟨Z1037,(R (R Z4781 u20 20) u84 84),Z1037,Z1037⟩,⟨(R Z2081 u100 100),Z5751,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6646 u40 40),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,(R Z7795 u122 122),(R u79 Z343 79)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5067 u20 20) u84 84),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6026 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R Z6817 u122 122),Z3188,Z3188⟩⟩,⟨⟨Z562,(R (R Z4204 u20 20) u84 84),Z562,Z562⟩,⟨(R Z1496 u94 94),(R (R Z5243 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6162 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z6983 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),Z4510,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u33 33),Z5504,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u86 Z2798 86),Z6418,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3560,(R (R Z7172 u74 74) u122 122),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36384 ok36384)
