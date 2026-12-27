import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8560117989505461846028) (lf 57349)) (node (lf 8929061901273685835922) (lf 1135024766928781398) (lf 8560172056890246201400) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 8265006130714777223212) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 1135030259721961544) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 129753513033766) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 864776895194464284) (lf 1062977062656868440) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 8264979110216524578862) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 1004400582834143244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990878240020267148) (lf 1135001675037114412) (lf 13288276038) (lf 990878240020267148)) (node (lf 565315) (lf 105557411659816) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 14227767348) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 16375513183) (lf 2105535) (lf 2105535))) (node (node (lf 8633913990596238000266) (lf 1135009371618508858) (lf 1044932977064558640) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 1117009263874179112) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 9298167921729048674362) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375413) (lf 1004423676336767044) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 115458653700116) (lf 2617434119)) (node (lf 65424633258023) (lf 819740897712603164) (lf 7674737350748855124028) (lf 65424633258023)) (node (lf 48934106587207) (lf 119858310889516) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 138552693194836) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 100059182333987) (lf 12616958000) (lf 1237015)) (node (lf 35738221977629) (lf 116558702215196) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 1080959575597318190) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 1004413777510744084) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 107214597963828) (lf 134154512400466) (lf 1237135)) (node (lf 15302435010) (lf 1008906378532012072) (lf 15302435010) (lf 15302435010)) (node (lf 16443613413) (lf 1135024762163740724) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 105015977410608) (lf 8658067521) (lf 8658067521))) (node (node (lf 130304812884109) (lf 116561319460936) (lf 1044938474622779440) (lf 130304812884109)) (node (lf 1513271053890756680) (lf 6715398563727063498796) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135039063399415980) (lf 138551351017536) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408193) (lf 1004418179181199434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7453250302387237781643) (lf 3187075) (lf 8560117993903508357140) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 94568469331996) (lf 936856480538820676) (lf 31339772813353)) (node (lf 66526426882133) (lf 8265105209906579554348) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7896161339924160348238) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 119857706909736) (lf 11946098738) (lf 6107144219)) (node (lf 139101174472877) (lf 8855419025868775440412) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 8265123225404600696878) (lf 1843423) (lf 1843423)) (node (lf 139105067180253) (lf 12819251250) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368103) (lf 123158389325876) (lf 6936777503711955402790) (lf 1368103)) (node (lf 48933166964805) (lf 954868679756480552) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 113261912113206) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 1004406082942500914) (lf 17248821441) (lf 17248821441))) (node (node (lf 131403384971407) (lf 14362894422) (lf 1098989367538040880) (lf 131403384971407)) (node (lf 120410819158163) (lf 11543150636) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 9298239982621621616704) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424585) (lf 120952655151192) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1695887) (lf 89620666974236) (lf 990873288056700948) (lf 1695887)) (node (lf 67624059232299) (lf 10469408796) (lf 990900775847395398) (lf 67624059232299)) (node (lf 104576584825608357357961242) (lf 95662343880750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 8265123247394833252438) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 864785697394393132) (lf 114361826410556) (lf 51131384569877)) (node (lf 1564847) (lf 1135001672419213352) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 12885426228) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 14094426194) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90068884532267570048622626) (lf 981891933365026870) (lf 828755793683021866) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 14227767336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 8855301948771138011194) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391773) (lf 1098983324787834936) (lf 3391773) (lf 3391773))) (node (node (lf 62126769446953) (lf 1117005970372755534) (lf 1062977062656868400) (lf 62126769446953)) (node (lf 51132995625029) (lf 9297978762848117375020) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856721) (lf 963886874261880904) (lf 132507057856721) (lf 132507057856721)) (node (lf 3227987) (lf 103363488743436) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 891789697939456012) (lf 155659)) (node (lf 33538661834773) (lf 1135026965952036954) (lf 936849883469054008) (lf 33538661834773)) (node (lf 117112149942421) (lf 11543314476) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 116562057658446) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 101166478721066) (lf 14161240211)) (node (lf 1548349) (lf 8855301932278463594524) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 7600923345159537033262) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968632) (lf 76972190007308) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270363) (lf 864786796906020910) (lf 115462277578826) (lf 270363)) (node (lf 1614019) (lf 116553870114856) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 16107044916) (lf 1597603) (lf 1597603)) (node (lf 2056383) (lf 1004418176765280294) (lf 2056383) (lf 2056383))) (node (node (lf 26941055131661) (lf 13087801408) (lf 909828284765110320) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 1135024762163740712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 963875879145504832) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359031) (lf 909835989198389318) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3506545) (lf 765693303735009300) (lf 2885787659)) (node (lf 101717107957927) (lf 10469310492) (lf 8560226102284798001212) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 138550008840236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 136353804124246) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237139) (lf 102265520603176) (lf 13959299120) (lf 1237139)) (node (lf 68723839311901) (lf 131951865233436) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 119858445107246) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298289549712696230074) (lf 990896931314827284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 10939334708) (lf 16375513176) (lf 1826959)) (node (lf 56630151028807) (lf 864793387331960872) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1135039055815114804) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 111063492804656) (lf 8657969249) (lf 8657969249))) (node (node (lf 1062952877763674252) (lf 123158389325896) (lf 936856480001851440) (lf 1062952877763674252)) (node (lf 16175079633) (lf 95669054717996) (lf 16175079633) (lf 16175079633)) (node (lf 7584211023) (lf 7896161332227578953792) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 1004418179583852624) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1206988891270258698) (lf 3416479) (lf 9002857866071852417044) (lf 1206988891270258698)) (node (lf 66524279136297) (lf 8855211860285916020764) (lf 8707809066472044118084) (lf 66524279136297)) (node (lf 53332287332425) (lf 8265123224305089069100) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 9298122896727891165262) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 131954482479144) (lf 103366441533496) (lf 12550643867)) (node (lf 1135012671898730668) (lf 94561490010152) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1843297) (lf 9150666020136072118318) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 12819333180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100067236438178) (lf 138551552344116) (lf 9002812839971183280166) (lf 100067236438178)) (node (lf 57730333745223) (lf 1116998268757737512) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 138550679928886) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 1004418177570586674) (lf 3219847) (lf 3219847))) (node (node (lf 1071961176664260750) (lf 16107462768) (lf 1098992666072973360) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 981879282806980652) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722499121) (lf 14630469704) (lf 62129722499121) (lf 62129722499121)) (node (lf 3195211) (lf 129757338239064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1171597) (lf 878297595318222876) (lf 9003001981259928535060) (lf 1171597)) (node (lf 94905178124558541550665754) (lf 1080949679992504348) (lf 1044949469739286608) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1008901980485484590) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950812216) (lf 9298167937122211463254) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 11544059948) (lf 127555966140476) (lf 85837127663781805736280076)) (node (lf 70922862534705) (lf 864786790262095912) (lf 70922862534705) (lf 70922862534705)) (node (lf 876611) (lf 1008911876090232884) (lf 876611) (lf 876611)) (node (lf 1056887) (lf 778328) (lf 1056887) (lf 1056887))) (node (node (lf 96218878664843) (lf 1135007172595253302) (lf 801734198066298922) (lf 96218878664843)) (node (lf 981897982089117834) (lf 16107044904) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 1080966172667084858) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 1004413780195098684) (lf 3490079) (lf 3490079))) (node (node (lf 32439284441139) (lf 1008922875703066708) (lf 891810588660383794) (lf 32439284441139)) (node (lf 46734814781461) (lf 7822257251347178405932) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1117009263874179144) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3424599) (lf 115458116829196) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 91269397528596) (lf 1597579)) (node (lf 64325524332597) (lf 1117015865977405536) (lf 1098979471933505592) (lf 64325524332597)) (node (lf 134705007206549) (lf 981879282807144492) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415221) (lf 131955220676686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 114360618450986) (lf 46732801187861)) (node (lf 68723839311931) (lf 927827290380369948) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 8855301942174068244526) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332411) (lf 9932890132) (lf 8255332411) (lf 8255332411))) (node (node (lf 778273) (lf 13087653934) (lf 13959364688) (lf 778273)) (node (lf 1613893) (lf 138546787024936) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1008919572671742004) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 1004406082405629994) (lf 1958111) (lf 1958111))) (node (node (lf 59926403964941) (lf 1008911880586788928) (lf 990893079265738800) (lf 59926403964941)) (node (lf 1712209) (lf 1135026961187029032) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1116998268757803072) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522871) (lf 122608834773062) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10403029131) (lf 3309941) (lf 936830091722620948) (lf 10403029131)) (node (lf 100617327796375) (lf 1116978477548240924) (lf 1044938474623008828) (lf 100617327796375)) (node (lf 118211661586583) (lf 9150512896649229615148) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 136354072559706) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 13086818344) (lf 15838576688) (lf 14429642899)) (node (lf 68723570745373) (lf 8855364982673246896156) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520860) (lf 8265069182209072152622) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 1099000914557960212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6510092321) (lf 113260637044788) (lf 134155988795496) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 981886979388424232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7896071254737473241142) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 6376063024) (lf 17249050865) (lf 17249050865))) (node (node (lf 26941189349391) (lf 136352529055816) (lf 1098986069003108400) (lf 26941189349391)) (node (lf 63228026216531) (lf 8264925065921484406828) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 9298113881832055013440) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 115455096979538) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11610988683) (lf 3359103) (lf 8707745989688981749780) (lf 11610988683)) (node (lf 66524816023593) (lf 6862972507520915324956) (lf 1062957271447437380) (lf 66524816023593)) (node (lf 103972048137830297584173128) (lf 9150593961442522431532) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880247) (lf 9298239990318203011150) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 138551552344104) (lf 12348751928) (lf 12550627467)) (node (lf 1135012671898615964) (lf 94562832187432) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106389051217826615441096736) (lf 954863182198259764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224522429) (lf 14966882372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1035927981531652258) (lf 107214598111286) (lf 8117414160427787976742) (lf 1035927981531652258)) (node (lf 57730333810761) (lf 116553870278696) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205487820872) (lf 9150539923744552026166) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260685) (lf 891817741928415288) (lf 3260685) (lf 3260685))) (node (node (lf 35737416622125) (lf 16912769148) (lf 1098993765584617520) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 6863008545114027376684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 16912449608) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3440975) (lf 1099005865245966440) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13959807116) (lf 878301993364799516) (lf 101166210285606) (lf 13959807116)) (node (lf 138001394393267) (lf 7084387479601361141788) (lf 990907372917162066) (lf 138001394393267)) (node (lf 138003407855771) (lf 819750794525327406) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 9150666047623862812768) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 114362363281476) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 954858784151683112) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990885) (lf 113254932742196) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 14967079004) (lf 1007711) (lf 1007711))) (node (node (lf 129204227498123) (lf 12483584058) (lf 8560226092389193351210) (lf 129204227498123)) (node (lf 1695823) (lf 963883575726948392) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 119859250413626) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 1004411581708681284) (lf 3162411) (lf 3162411))) (node (node (lf 102816619585683) (lf 1117009268907638868) (lf 7305757431078695960632) (lf 102816619585683)) (node (lf 51133264076821) (lf 9150422824656682041388) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011597586640) (lf 1080981565829988424) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3359067) (lf 134149814779916) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1409392645) (lf 3244397) (lf 103364025614356) (lf 1409392645)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 882808886963765308) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1135001672419442732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300533) (lf 119860995244116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537312403) (lf 95668450738216) (lf 129753781469226) (lf 10537312403)) (node (lf 33539064438813) (lf 1080949679992668188) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 954858784151896110) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 122605479002132) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 134154378182736) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 12214255656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1008922871206674484) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 1044940128319766570) (lf 2105473) (lf 2105473))) (node (node (lf 59927477723149) (lf 1335368) (lf 891816085010481200) (lf 59927477723149)) (node (lf 62128917192777) (lf 1117024657037197352) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 119859653066816) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506491) (lf 1044943972181205062) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 1098959680723877908) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9003056046445689634876) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 8265096202707324796972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117027414004498644) (lf 138553498501216) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1515669) (lf 116559171977256) (lf 107764085456946) (lf 1515669)) (node (lf 103916399599773) (lf 9298113862040845713436) (lf 103916399599773) (lf 103916399599773)) (node (lf 794719) (lf 8043735274921919152174) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 14966669354) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 417827) (lf 117660831105076) (lf 846767993437683750) (lf 417827)) (node (lf 126457663250626) (lf 1135009369000722472) (lf 126457663250626) (lf 126457663250626)) (node (lf 15638257831) (lf 954863182198407222) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 127550328922160) (lf 17249018081) (lf 17249018081))) (node (node (lf 91277957943850287122137102) (lf 14227767331) (lf 1044943972181000240) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 819749693805723692) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 8855446067257749012544) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 1044950569250971730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171471) (lf 3473791) (lf 945837291514511380) (lf 1171471)) (node (lf 16711688377) (lf 9297942725255005323292) (lf 936857580050448454) (lf 16711688377)) (node (lf 12691900407449987481672) (lf 9298276000423524368428) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9150697582724241866934) (lf 9150566961834990714964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 107213926858796) (lf 134152767569976) (lf 1286173)) (node (lf 516143) (lf 963864884028997672) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 1008908577555300404) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104127525053) (lf 13556768842) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728186064937) (lf 954863187500105782) (lf 1044926379995103270) (lf 57728186064937)) (node (lf 12175328519692063694914) (lf 131948912115752) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803301) (lf 105565599039546) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 101161445818424) (lf 3293461) (lf 3293461))) (node (node (lf 62126769446959) (lf 981897981551394894) (lf 134148203937840) (lf 62126769446959)) (node (lf 51133264076883) (lf 7822239236948668891180) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 1008919572671742024) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211601) (lf 91268860657676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5570453523) (lf 89620667236380) (lf 115459861659686) (lf 5570453523)) (node (lf 102816351084699) (lf 8264979100320919928860) (lf 9003002015344788996178) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 9150404811357684154414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 1004384090159480844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 1008913530458210348) (lf 129755526299716) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 1116988373152940072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 123151745351732) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 15839256684) (lf 2105595) (lf 2105595))) (node (node (lf 129205167022219) (lf 1008908582051905594) (lf 891810587452260400) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 1135020364117164072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 8043735281518988918842) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 1004418178778546244) (lf 3440943) (lf 3440943))) (node (node (lf 837769598262853778) (lf 1008923977362178134) (lf 9002857885863061717048) (lf 837769598262853778)) (node (lf 64327672045637) (lf 7600923344060025405484) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 1080983764853276744) (lf 7718199347) (lf 7718199347)) (node (lf 3318163) (lf 76971719917580) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7305757406889440149516) (lf 90117)) (node (lf 33538930286643) (lf 1008926174237950042) (lf 9002893914660080746552) (lf 33538930286643)) (node (lf 134705007206611) (lf 8855301941074556616748) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 1117024657037197384) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 134151559610406) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 105563585773596) (lf 1099005860212703320) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 9297996778346138517550) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 1004403881369075724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651873428) (lf 107214061076526) (lf 127556637229126) (lf 990895282651873428)) (node (lf 581699) (lf 4832264232) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 14362001460) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 16376389748) (lf 2056439) (lf 2056439))) (node (node (lf 8633913991695749628042) (lf 105564055601216) (lf 846777889042399280) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 1008923970718318632) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 12885491776) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 1044942872669577284) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3441009) (lf 9932832788) (lf 4764917767)) (node (lf 93696104730989123407855654) (lf 837755296490520604) (lf 891816086218522684) (lf 93696104730989123407855654)) (node (lf 65426915254355) (lf 123156845821996) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434676557187076642734132) (lf 119861129461846) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691175943) (lf 100066497314856) (lf 13153894448) (lf 3691175943)) (node (lf 68723839311925) (lf 117658213859356) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 1116988373153153070) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250203) (lf 1004417076045676564) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 102265520603188) (lf 14764703832) (lf 1564823)) (node (lf 125358554259650) (lf 1080963973643681832) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676933) (lf 1008926169741606964) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 122608163455024) (lf 8658034801) (lf 8658034801))) (node (node (lf 103365704237196) (lf 117658683621448) (lf 1062952873400696880) (lf 103365704237196)) (node (lf 132506252353743) (lf 6862972516317008347180) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135037413930598572) (lf 8265069192104676802624) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440961) (lf 111057050468426) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3219847) (lf 7231970434992514236436) (lf 1155085)) (node (lf 66524279136309) (lf 7822194192156302082076) (lf 9002947964452679057476) (lf 66524279136309)) (node (lf 53332287348809) (lf 8855401020266358947884) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 8043735292514105196622) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 123156241842216) (lf 127555295051826) (lf 6107389979)) (node (lf 139101174472861) (lf 8855446047466539712540) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 8855446057362144362542) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 14966734898) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30239724216359) (lf 131952334995508) (lf 7674647266661679644710) (lf 30239724216359)) (node (lf 57729259987013) (lf 963875879145439272) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 119858981978166) (lf 15503777959) (lf 15503777959)) (node (lf 9482761497348356702400) (lf 1004411580500721714) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 131403384938639) (lf 14631329882) (lf 114355115524144) (lf 131403384938639)) (node (lf 133604958691475) (lf 927836086473228332) (lf 133604958691475) (lf 133604958691475)) (node (lf 1974385) (lf 13825065032) (lf 1974385) (lf 1974385)) (node (lf 3457353) (lf 122610311200856) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11745222795) (lf 107212853018652) (lf 1044916484390453268) (lf 11745222795)) (node (lf 32439015923739) (lf 954848888547082268) (lf 1044943972181147718) (lf 32439015923739)) (node (lf 121510733439179) (lf 11677368366) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 9150566962934502342742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 115461338054716) (lf 51131384569869)) (node (lf 1581121) (lf 95661001654312) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 954868679756480564) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 14093639762) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90068884478223274941366282) (lf 1008906383028650038) (lf 846770192460939306) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 14362001448) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 9150449853951027707962) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490077) (lf 1099000916973879352) (lf 3490077) (lf 3490077))) (node (node (lf 11216124826914795126824) (lf 963886881576763476) (lf 1099005860212703280) (lf 11216124826914795126824)) (node (lf 64327672045651) (lf 7084387488397454164012) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347153) (lf 981901273039798344) (lf 141303419347153) (lf 141303419347153)) (node (lf 3277139) (lf 107761535320076) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 936825694213242892) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 1080987066810892384) (lf 945857082723811384) (lf 64325524299827)) (node (lf 134704470319253) (lf 927836086473392172) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 117661569302606) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 103365502009386) (lf 14161436819)) (node (lf 35738222026805) (lf 9150449837458353291292) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 7822284274044454305838) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 122604942458892) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 878307492130979886) (lf 13556711498) (lf 270359)) (node (lf 1630403) (lf 117653515960360) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 16643981364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 1099000915765919782) (lf 2023663) (lf 2023663))) (node (node (lf 59926672416811) (lf 927847087293972544) (lf 936849882931986480) (lf 59926672416811)) (node (lf 8781650092566125297806) (lf 1008926169741606952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590572) (lf 981890277923422272) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408183) (lf 1004413780866187334) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033271307) (lf 3539313) (lf 846758097833033748) (lf 5033271307)) (node (lf 135802102669491) (lf 963856087935942684) (lf 8707800054874742849596) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 7822347323339725979692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 138552827412566) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1499287) (lf 105564055535656) (lf 720944) (lf 1499287)) (node (lf 33538661785629) (lf 136349911810076) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520916) (lf 123156980039726) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 1004423673115541524) (lf 2072701) (lf 2072701))) (node (node (lf 999903581216882830) (lf 13086818356) (lf 127558113624156) (lf 999903581216882830)) (node (lf 47834057990151) (lf 102259413696552) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 864791188845625398) (lf 7047274567) (lf 7047274567)) (node (lf 8657969217) (lf 122609103093808) (lf 8657969217) (lf 8657969217))) (node (node (lf 129754989961356) (lf 131952334995528) (lf 107758045659184) (lf 129754989961356)) (node (lf 131956429430990) (lf 7600842279266732589100) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584210991) (lf 8265096213702441074752) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 122609505861712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887652997285959254020) (lf 3441021) (lf 7748515297854340235284) (lf 9887652997285959254020)) (node (lf 35737953542185) (lf 9150359765465805717532) (lf 9002956971651933814852) (lf 35737953542185)) (node (lf 66526963769429) (lf 8855419034664868462636) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 9150566958536455831630) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 136350381572136) (lf 107764488110136) (lf 14698127515)) (node (lf 1135012671898730652) (lf 819749693805658152) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555800657) (lf 837769590141796404) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719037) (lf 14966816828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1035927981531652258) (lf 837769597188259894) (lf 6936804525309719674918) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 1135012667535654952) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642281) (lf 7822347328837284118582) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 1062972119552196658) (lf 3285391) (lf 3285391))) (node (node (lf 1071961176664227982) (lf 16107724912) (lf 115454627168304) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 1008900880973856812) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129454063665) (lf 15033172040) (lf 62129454063665) (lf 62129454063665)) (node (lf 3244363) (lf 134155384815704) (lf 3244363) (lf 3244363)))) (node (node (node (lf 14026924173) (lf 89620667072540) (lf 93469628776486) (lf 14026924173)) (node (lf 94905178124558541550600218) (lf 1134992876326256668) (lf 1062963868517204048) (lf 94905178124558541550600218)) (node (lf 138003542139035) (lf 1080959575597154350) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643491687329514818043960) (lf 9150666042126304673878) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 86322065875085) (lf 13087637548) (lf 129754989428796) (lf 86322065875085)) (node (lf 96716463925156082222497824) (lf 95662343831592) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106994141370981130044981282) (lf 1080969471201902644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 1826904) (lf 1056879) (lf 1056879))) (node (node (lf 129204361732267) (lf 1135014320695902262) (lf 6936804527508742930474) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 16643981352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 1135009369000837178) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1004418178241675324) (lf 3162407) (lf 3162407))) (node (node (lf 32439150206995) (lf 1008922877850550356) (lf 9002902918560800620594) (lf 32439150206995)) (node (lf 64327135158293) (lf 8043618180232095678508) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1135023662652096584) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3490135) (lf 9395961868) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335443) (lf 3260777) (lf 9932505108) (lf 1335443)) (node (lf 64325255864341) (lf 1135030264486920288) (lf 7305793462074738245692) (lf 64325255864341)) (node (lf 134704470204565) (lf 1008900880974020652) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 136353267253326) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 1135014318951071772) (lf 115460130095146) (lf 10182981046450943836164)) (node (lf 33539064504365) (lf 954848888547246108) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 9150449847353957941294) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266875) (lf 14966489108) (lf 8255266875) (lf 8255266875))) (node (node (lf 221207) (lf 927848737299611694) (lf 120960238452816) (lf 221207)) (node (lf 11953940565910847266882) (lf 837769590141796392) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047258181) (lf 1080977167783411764) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 1004413778987139114) (lf 1958079) (lf 1958079))) (node (node (lf 33538393350157) (lf 1080969474624847936) (lf 1044936275599491120) (lf 33538393350157)) (node (lf 53331750412361) (lf 1080987063388209192) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 1135012667535720512) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 990900782491205702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 81369766428692) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 1134992876326158364) (lf 1098981670956761148) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 9298086849239174463532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 138553095848026) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429905047) (lf 1335336) (lf 16375513136) (lf 14429905047)) (node (lf 106115557187757) (lf 9150512887853136592924) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135028616763703452) (lf 8855364992568851546158) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419772) (lf 12819152934) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 113262784528436) (lf 134156257230956) (lf 1335331)) (node (lf 127008023109831) (lf 1008908577555300392) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 9150449851752004452406) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 14965997616) (lf 17249050849) (lf 17249050849))) (node (node (lf 25841409253391) (lf 138551552344136) (lf 936857579513495600) (lf 25841409253391)) (node (lf 50033618214931) (lf 8855220876281263800364) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194319) (lf 8043744292016778559552) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 122609640079442) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95118293049483) (lf 3383707) (lf 9002893894868871446548) (lf 95118293049483)) (node (lf 12953526455) (lf 7084333436405832597532) (lf 1098986069003272260) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 9298167914032467279916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781975) (lf 8265105231896812109908) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 783720904101576748) (lf 120958627840056) (lf 14698111115)) (node (lf 532543) (lf 11543085096) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 864793387331960884) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 13289119814) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31339370061863) (lf 12215148598) (lf 8560181054193896308774) (lf 31339370061863)) (node (lf 12101532535098593321030) (lf 117653516124200) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 108807456308923179341512744) (lf 8043744286519220420662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293453) (lf 1004417078461595704) (lf 3293453) (lf 3293453))) (node (node (lf 62125695688749) (lf 16913031292) (lf 120952453791792) (lf 62125695688749)) (node (lf 8929206032956583854226) (lf 7084369473998944649260) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 954876376337989704) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457359) (lf 1099008066416705644) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204243) (lf 837759151358033948) (lf 103365233573926) (lf 1204243)) (node (lf 103916399583387) (lf 837755297430192156) (lf 1044950569250914386) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 100067235512366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 9298240000213807661152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 963877534184423468) (lf 115461874925636) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 963865983540641832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876163) (lf 116553870278708) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 15570821224) (lf 974959) (lf 974959))) (node (node (lf 102816082649227) (lf 13087752250) (lf 8707908131370195288106) (lf 102816082649227)) (node (lf 44535523139655) (lf 1008919572671741992) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 123157785346106) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 909834883244310596) (lf 3309867) (lf 3309867))) (node (node (lf 133603213631667) (lf 1135023667417153620) (lf 846777890921480248) (lf 133603213631667)) (node (lf 64327403610181) (lf 9297996777246626889772) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1117010363385823304) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 846753699786522636) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4630618117) (lf 3309933) (lf 107762072190996) (lf 4630618117)) (node (lf 1499191) (lf 774704900767809564) (lf 8117450201319434911804) (lf 1499191)) (node (lf 1098995421161226388) (lf 113261241024556) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 123159530176596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 107214061027368) (lf 134151828045866) (lf 14295408787)) (node (lf 68723570860077) (lf 1116978477548503068) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 963865983540854830) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 1004400583371014164) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 14093582418) (lf 1269903)) (node (lf 11953940565910645915652) (lf 927841584031383592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 1080980466318344244) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 1099000916034355242) (lf 8658067577) (lf 8658067577))) (node (node (lf 103915460059277) (lf 1597512) (lf 909830483788398640) (lf 103915460059277)) (node (lf 12396716473473078771784) (lf 1135039055815114792) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1135039063399416036) (lf 123158187999296) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 1062958376529264710) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476885643) (lf 3449251) (lf 7231952420594004721684) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 6862963500321660567580) (lf 891820484265033796) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8855392013067104190508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 136355548954736) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12349259924) (lf 116561319460904) (lf 108863597101106) (lf 12349259924)) (node (lf 139100906021037) (lf 8043744272225569259548) (lf 139100906021037) (lf 139100906021037)) (node (lf 778331) (lf 8265096203806836424750) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 1564720) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368227) (lf 119857706909748) (lf 91265371078694) (lf 1368227)) (node (lf 126458200121538) (lf 105557948629032) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 1008906378532159542) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 129755190755376) (lf 17249018049) (lf 17249018049))) (node (node (lf 91277957943849737030778894) (lf 14228414548) (lf 1098987168514752560) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 837764092583641132) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 9150593972437638709312) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 1062964968028889170) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5301985295) (lf 3506559) (lf 8117513229723985657876) (lf 5301985295)) (node (lf 136352328261814) (lf 837755296490618908) (lf 8560226107782356140102) (lf 136352328261814)) (node (lf 51133398278219) (lf 819750793317351470) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 9150593983432754987092) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 819749701120606252) (lf 107764756545596) (lf 51129505521685)) (node (lf 1581247) (lf 1008900880973791272) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 1080966172666970164) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131228) (lf 14966931530) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920940896786848227366) (lf 963870386754863158) (lf 1098969576328855590) (lf 10920940896786848227366)) (node (lf 12175256455500754599946) (lf 136347495497768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 7822284280641524072506) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 122607895248952) (lf 3326229) (lf 3326229))) (node (node (lf 35737416605737) (lf 1008919577168183374) (lf 1044956066809086000) (lf 35737416605737)) (node (lf 48933972369477) (lf 8264961094718503436332) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107217) (lf 1080977167783411784) (lf 132507192107217) (lf 132507192107217)) (node (lf 3244369) (lf 93467883945996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134659219) (lf 107212853280796) (lf 11140792358) (lf 10134659219)) (node (lf 138001260109979) (lf 8855274910680699322396) (lf 1044956066809086040) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 9297978763947629002798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 12818939916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730837) (lf 1080958479508570156) (lf 134153572876356) (lf 121508719730837)) (node (lf 140750441922748) (lf 1135002771930857512) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 131948912115764) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 15838576735) (lf 2105591) (lf 2105591))) (node (node (lf 6862972516324592599178) (lf 1008913531397734458) (lf 936846584397054000) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 963886874261880872) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 9298113878533520130106) (lf 16846250187) (lf 16846250187)) (node (lf 3178801) (lf 107758515585092) (lf 3178801) (lf 3178801))) (node (node (lf 1089973376620322978) (lf 1080981571400237142) (lf 7305793459875714990136) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 7822284272944942678060) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 1117012562409111624) (lf 16577896691) (lf 16577896691)) (node (lf 3375457) (lf 990868890009862156) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7748479264659274694668) (lf 90119)) (node (lf 31339638579221) (lf 1008926176385433690) (lf 891813887195267128) (lf 31339638579221)) (node (lf 121510330785941) (lf 9150449846254446313516) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 1135039055815114824) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 11408900138) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 7822284264148849655836) (lf 9003056064037875679324) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 864786790799114286) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 1004406080392364044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282651873420) (lf 878301994572759086) (lf 129755660517446) (lf 990895282651873420)) (node (lf 614467) (lf 426024) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 14630469684) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 1004400584578973734) (lf 2056431) (lf 2056431))) (node (node (lf 1417261) (lf 107215269199936) (lf 882806686598234160) (lf 1417261)) (node (lf 113813078204559) (lf 1080981565829988392) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 927847081589669952) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 1062957271447494724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 127553281785876) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 864776894657396764) (lf 8560181066288524214332) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 131952938975276) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 123159664394326) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 100060054863912) (lf 13288128560) (lf 5838921751)) (node (lf 35738221912093) (lf 119857237147676) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928797) (lf 1135002771931070510) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 1004418175557320724) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 107214866432052) (lf 15570108504) (lf 1826967)) (node (lf 1630279) (lf 1116992771199516712) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1080987063388209204) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 122608700391472) (lf 8658034785) (lf 8658034785))) (node (node (lf 129754989961386) (lf 117660831105096) (lf 1098981670956531760) (lf 129754989961386)) (node (lf 15101206735) (lf 7084333445201925619756) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399366828) (lf 8855365002464456196160) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473729) (lf 122609103208522) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1206980094170578948) (lf 3375485) (lf 7748479269057321205780) (lf 1206980094170578948)) (node (lf 35737953558569) (lf 8043555121041219354652) (lf 945863679793578052) (lf 35737953558569)) (node (lf 66526963769431) (lf 9150548925446248644652) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 8265105228598277226574) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 123158389325864) (lf 129754318340146) (lf 10537361555)) (node (lf 139100905906333) (lf 9150666010240467468316) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 9150593962542034059310) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 12819300408) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88859811084653856798556166) (lf 131954482479156) (lf 8117369124431514189862) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1008911876090232872) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 123157516910646) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 1004413779524010034) (lf 3162371) (lf 3162371))) (node (node (lf 855780147877691534) (lf 15033720928) (lf 990906273405468720) (lf 855780147877691534)) (node (lf 133605361377491) (lf 954857684640104492) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 14227767368) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490121) (lf 127550328922200) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13892706443) (lf 774708756574732316) (lf 1062930883168370708) (lf 13892706443)) (node (lf 67623924949035) (lf 981870486713958428) (lf 9003002008747719229510) (lf 67623924949035)) (node (lf 138003542139091) (lf 927837185984856110) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943320) (lf 9298140915524447191126) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85835946946058649289785356) (lf 94568939323436) (lf 12617187388) (lf 85835946946058649289785356)) (node (lf 35738222010417) (lf 819750793317302312) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 963875879145439284) (lf 942183) (lf 942183)) (node (lf 9445872510601273245884) (lf 14966997074) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 90068884532266470469812234) (lf 1008913531129298998) (lf 990885382684278826) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 14630469672) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880548) (lf 9298023806540972556346) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522845) (lf 1004410481660166204) (lf 3522845) (lf 3522845))) (node (node (lf 11216124835161333678120) (lf 981901277938794580) (lf 6936804531906789441586) (lf 11216124835161333678120)) (node (lf 51132995624981) (lf 837764093523214380) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419314385) (lf 1008922871206674504) (lf 141303419314385) (lf 141303419314385)) (node (lf 3359063) (lf 108861046964236) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1044912086343942156) (lf 1204363)) (node (lf 64324987412501) (lf 1080987068958376032) (lf 9002956965054864048184) (lf 64324987412501)) (node (lf 134705007206597) (lf 954857684640268332) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 119860592590926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 107763548586026) (lf 7748434236364146507923)) (node (lf 35738222026797) (lf 9298023790048298139676) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 7896071250339426730030) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 1099000914021089292) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 107214061240366) (lf 127556905664586) (lf 270351)) (node (lf 1663171) (lf 123151745187880) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 16912449588) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 93464864096298) (lf 2023647) (lf 2023647))) (node (node (lf 33538124898317) (lf 954868685058244672) (lf 945857082320945200) (lf 33538124898317)) (node (lf 8781650092566125265038) (lf 1080983764853276712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 1008911876090298432) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 1004418178912763974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3178869) (lf 882786895388868628) (lf 5033517067)) (node (lf 101717107859607) (lf 1008892084880736284) (lf 9002947960054632546364) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 8265069181109560524844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028053) (lf 123159932829786) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1761431) (lf 107215269134376) (lf 14764703792) (lf 1761431)) (node (lf 68723570810925) (lf 138548935098396) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008927827197329564) (lf 131953073193006) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329366109) (lf 1044940126843371540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 1335348) (lf 134155183489116) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 12482723880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 105565330604086) (lf 7047274535) (lf 7047274535)) (node (lf 8657838145) (lf 114362027737136) (lf 8657838145) (lf 8657838145))) (node (node (lf 1433647) (lf 131954482479176) (lf 990899676335603760) (lf 1433647)) (node (lf 1728595) (lf 7822203208151649861676) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 8855392024062220468288) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 1062972121565462608) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1206988891270258692) (lf 3506557) (lf 882786896731209748) (lf 1206988891270258692)) (node (lf 66524816023605) (lf 9297933718055750565916) (lf 990899676335767620) (lf 66524816023605)) (node (lf 66526426865737) (lf 9298140892434703007788) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 9298140911126400680014) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 136352529055784) (lf 108863999754296) (lf 12550627475)) (node (lf 9298023808194401632412) (lf 837764092583575592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555800609) (lf 864791188308672564) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224653533) (lf 13154902084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 126455515504802) (lf 864791194952532022) (lf 828753596807315494) (lf 126455515504802)) (node (lf 57729796874309) (lf 589864) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 8265096208204882935862) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 1099000916571226162) (lf 3318163) (lf 3318163))) (node (node (lf 8781505959233624260750) (lf 16644333688) (lf 990907372917112880) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 1080958476085526572) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 16107044936) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293515) (lf 1062970465587028060) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1712271) (lf 107212853116956) (lf 11140464678) (lf 1712271)) (node (lf 103916399648939) (lf 100066027552796) (lf 1098992666073038928) (lf 103916399648939)) (node (lf 138003407855819) (lf 1135002771930906670) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445145505848) (lf 9298276023513268551766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186389) (lf 954857689941966892) (lf 134153036005436) (lf 103914386186389)) (node (lf 96718788228421268288241712) (lf 11677319208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1135012667535654964) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 14765514844) (lf 1056863) (lf 1056863))) (node (node (lf 102815948431499) (lf 864793393975787578) (lf 8707746001783609655338) (lf 102815948431499)) (node (lf 1053962173196812426) (lf 16912449576) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 113262180548666) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 122608163684412) (lf 3227943) (lf 3227943))) (node (node (lf 92487031301390908245950482) (lf 1080980471888609364) (lf 9002956961756329164850) (lf 92487031301390908245950482)) (node (lf 51133264076869) (lf 8264979109117012951084) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837136) (lf 981902372551442504) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3211609) (lf 127552744914956) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 97866467393556) (lf 1597587)) (node (lf 64325524299797) (lf 1117024657037197347) (lf 7674728343549600366652) (lf 64325524299797)) (node (lf 1098999269653364932) (lf 1080958476085690412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 138552290541646) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 94568939094056) (lf 11409227818) (lf 10182981059645083369476)) (node (lf 33539064504349) (lf 963856087936204828) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788973043740) (lf 9298023799943902789678) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255135803) (lf 1004393986301149204) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 963877534318641198) (lf 127557308317776) (lf 188431)) (node (lf 11953868501719538221060) (lf 864791188308672552) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852630117) (lf 963886874261880884) (lf 7852630117) (lf 7852630117)) (node (lf 1827007) (lf 1004418177033715754) (lf 1827007) (lf 1827007))) (node (node (lf 59927477755949) (lf 1080971125838446656) (lf 1098979471933243440) (lf 59927477755949)) (node (lf 62127843434569) (lf 1117015860944044072) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 113262583201856) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391803) (lf 1004423676470984774) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 990873288056373268) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 6420241642551826022428) (lf 9003002003250161090620) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 7896161321232462676012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863588) (lf 131956428636256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237141) (lf 113260637044776) (lf 101167015591986) (lf 1237141)) (node (lf 106115557187741) (lf 8043735265026314502172) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135030266232471708) (lf 9150512897748741242926) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658288700) (lf 14966636582) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 319523) (lf 116559171977268) (lf 801731996492890150) (lf 319523)) (node (lf 1035945575865442498) (lf 1080966172666970152) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 9298023804341949300790) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 120959097602096) (lf 17249050817) (lf 17249050817))) (node (node (lf 61026049810471) (lf 13825761358) (lf 108857557303344) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 9150368781461153497132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 9150548936441364922432) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 990907379560972370) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11611119757) (lf 3408255) (lf 909808494495481876) (lf 11611119757)) (node (lf 136902151184567) (lf 95667980976156) (lf 9003002007648207601732) (lf 136902151184567)) (node (lf 12691900403601495457864) (lf 9150666019036560490540) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781943) (lf 9150548947436481200212) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 878297596391964716) (lf 127555697705016) (lf 14698373275)) (node (lf 516155) (lf 927836086473162792) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 102259413696564) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527037) (lf 14966898758) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727649128487) (lf 13087719478) (lf 8560226090190170095654) (lf 57727649128487)) (node (lf 1663051) (lf 119852807815208) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 8855446061760190873654) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326221) (lf 1004418177973239864) (lf 3326221) (lf 3326221))) (node (node (lf 35737416622121) (lf 954876383787122766) (lf 127550328864816) (lf 35737416622121)) (node (lf 8929206034056095482002) (lf 819749695013699628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991730552880) (lf 963883575726948424) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490127) (lf 81373255860236) (lf 3490127) (lf 3490127)))) (node (node (node (lf 3422724115) (lf 878304192388087836) (lf 107763280150566) (lf 3422724115)) (node (lf 138001394393259) (lf 102265050841116) (lf 1062964968028831826) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 7822239238048180518958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 1826879) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730843) (lf 981879287706239020) (lf 13154058308) (lf 121508719730843)) (node (lf 141300197728441) (lf 1008901980485435432) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 117653516124212) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 15570108511) (lf 974943) (lf 974943))) (node (node (lf 129205167055019) (lf 954865386523361338) (lf 828760191729549360) (lf 129205167055019)) (node (lf 61028197556295) (lf 1080977167783411752) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 131953878499386) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 1004413780731969604) (lf 3359023) (lf 3359023))) (node (node (lf 133602945163411) (lf 981902379597906006) (lf 8560136028093227171896) (lf 133602945163411)) (node (lf 48933972254741) (lf 864785691287486508) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 1135024762163740744) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 882782497342357516) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 4630683653) (lf 3342701) (lf 108861583835156) (lf 4630683653)) (node (lf 31339772796967) (lf 783712100156768284) (lf 8560172059089269456956) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 116559775957036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389332) (lf 131955623329876) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 10939170856) (lf 11945787440) (lf 14295474325)) (node (lf 68723570860061) (lf 1134992876326420508) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 981880382318772270) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 1004410478975811604) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 1116999921649516590) (lf 127557442535506) (lf 1564827)) (node (lf 125358554259650) (lf 954863182198259752) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443580645) (lf 1135023662652096564) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 105015306240048) (lf 8658067569) (lf 8658067569))) (node (node (lf 130304812884139) (lf 113262784528456) (lf 936852081955274800) (lf 130304812884139)) (node (lf 1513262256791076936) (lf 1135043453861691432) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007368016167084) (lf 131954281152576) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3350935) (lf 1098987173548294214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3506553) (lf 7748461254658811691028) (lf 13624369291)) (node (lf 1515577) (lf 7084324429206577840156) (lf 8560181070686570725444) (lf 1515577)) (node (lf 53332287348821) (lf 9150539918246993887276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748884) (lf 138554572243056) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1269787) (lf 117658683621416) (lf 114361155321906) (lf 1269787)) (node (lf 139100906021021) (lf 8265105201110486532124) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 8855392014166615818286) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 778288) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 119859854393396) (lf 990883183661023270) (lf 1400995)) (node (lf 1035945575865442498) (lf 12885426216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1080963973643829302) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 134153237332016) (lf 17248952545) (lf 17248952545))) (node (node (lf 96218744414351) (lf 14228676692) (lf 111056580591664) (lf 96218744414351)) (node (lf 133605092925651) (lf 864785690750517292) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 9298167925027583557696) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 1062972121699680338) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171595) (lf 3539327) (lf 8707809040083765051412) (lf 1171595)) (node (lf 1531963) (lf 864776894657495068) (lf 9002947965552190685254) (lf 1531963)) (node (lf 67626206978131) (lf 837765192095268910) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077785) (lf 9150666041026793046100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 108864268189756) (lf 33537050976269)) (node (lf 1564859) (lf 1080958476085461032) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942032) (lf 1135009369000722484) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131196) (lf 13960208464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1400875) (lf 963877534855512118) (lf 9003001991155533185062) (lf 1400875)) (node (lf 12175328513094792527882) (lf 138546787188776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465828) (lf 8043645209526441345082) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211543) (lf 1044936275599810616) (lf 3211543) (lf 3211543))) (node (node (lf 62125695672361) (lf 1008919579315667022) (lf 1062970465587003440) (lf 62125695672361)) (node (lf 64327403610195) (lf 8855256905078282829868) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 1117005965339246664) (lf 132507192074449) (lf 132507192074449)) (node (lf 3260753) (lf 9395634188) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10403094675) (lf 10940022812) (lf 120957419880486) (lf 10403094675)) (node (lf 138001260044443) (lf 9150422815860589019164) (lf 1062970465587003480) (lf 138001260044443)) (node (lf 1810525) (lf 837765193034842158) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 9396019212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 1116987276527599660) (lf 111063962566726) (lf 121508719730829)) (node (lf 140750441922744) (lf 100059182432296) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 138546787188788) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 15839518828) (lf 2105583) (lf 2105583))) (node (node (lf 8633913991695816810658) (lf 1080966176089964602) (lf 97862440861744) (lf 8633913991695816810658)) (node (lf 131405666967755) (lf 1008922871206674472) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 8043744288718243676218) (lf 16846250155) (lf 16846250155)) (node (lf 3244337) (lf 122608700555332) (lf 3244337) (lf 3244337))) (node (node (lf 1089971177395601554) (lf 1117010366271782998) (lf 7748515317645549535288) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 7896071249239915102252) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 1080987063388209224) (lf 16846332147) (lf 16846332147)) (node (lf 3408225) (lf 1044912086343614476) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 882782498684698636) (lf 155655)) (node (lf 64325255864371) (lf 1117012567442522202) (lf 8560181064089500958776) (lf 64325255864371)) (node (lf 134704470319301) (lf 9298023798844391161900) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 1135043453861691464) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 97867943788586) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 8265006121918684200988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 105564793733166) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186360) (lf 1004418175020449804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990895282651824268) (lf 878304193596047406) (lf 134153707094086) (lf 990895282651824268)) (node (lf 680003) (lf 113254932578344) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 15033172020) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 1004410480183771174) (lf 2056415) (lf 2056415))) (node (node (lf 33538393350187) (lf 12886237248) (lf 891813885987192880) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 1117010363385823272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 954868679756546112) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522869) (lf 1099000917779185732) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3482023) (lf 134150351650836) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 85766739132444) (lf 936852082492309564) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 136350985551916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641320661) (lf 131955757547606) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777044238822162438) (lf 107214597963816) (lf 13556596784) (lf 10256777044238822162438)) (node (lf 68723839311917) (lf 123155772080156) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 113261375242286) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 122605479329812) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 105564055535668) (lf 15838576728) (lf 1564815)) (node (lf 47834058006599) (lf 1135007169977434152) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008067021611204) (lf 1135030259721961524) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 108864469516336) (lf 8658034753) (lf 8658034753))) (node (node (lf 129753983303820) (lf 123156241842248) (lf 891820483057057840) (lf 129753983303820)) (node (lf 16174948559) (lf 783720897994670124) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 9298086860234290741312) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 1099000918181838922) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1206988890263601156) (lf 3391869) (lf 846758099712180244) (lf 1206988890263601156)) (node (lf 66524816023607) (lf 8264916049926136627228) (lf 8117513256112264724548) (lf 66524816023607)) (node (lf 66526426882121) (lf 9298122878036193493036) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130803) (lf 8855401038958056620110) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 131952334995496) (lf 134152364916786) (lf 10537361547)) (node (lf 864795044787617948) (lf 783720896249823272) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827023) (lf 9298167915131978907694) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 14966784056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 138549404860468) (lf 8560090982201348735014) (lf 127005875364007)) (node (lf 57729796874311) (lf 1080969471201902632) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 136351656640566) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 1004417078058942514) (lf 3187075) (lf 3187075))) (node (node (lf 1071961176664260774) (lf 15033983072) (lf 1044949469739221040) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 963864884029063212) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 14362001480) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 129749620613208) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13892968591) (lf 878296495806578716) (lf 1098959680724205588) (lf 13892968591)) (node (lf 94902964506261946789871642) (lf 1008892084880834588) (lf 9003056051943247773766) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 954858784151732270) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 8855446079352376918102) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 107213927022636) (lf 120958896275516) (lf 85837127663781805736280084)) (node (lf 35737953509409) (lf 837765192095219752) (lf 35737953509409) (lf 35737953509409)) (node (lf 942187) (lf 981890277923356724) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 1564760) (lf 1056891) (lf 1056891))) (node (node (lf 102816082665643) (lf 1080963977066709046) (lf 6936777505910978658346) (lf 102816082665643)) (node (lf 1053962173398212802) (lf 15033172008) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 12482838586) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 1004411581171810364) (lf 3359007) (lf 3359007))) (node (node (lf 1466419) (lf 981901280086278228) (lf 9002839868166017318962) (lf 1466419)) (node (lf 64327135158341) (lf 102266124582956) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 1080980466318344264) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3408215) (lf 114358605185036) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1062926485121859596) (lf 1335435)) (node (lf 33538930286613) (lf 1117015863829921888) (lf 1044936275599753272) (lf 33538930286613)) (node (lf 121510330671253) (lf 963864884029227052) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 123159127523406) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 108863060230186) (lf 1220629)) (node (lf 35738222026781) (lf 10469572636) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 8265006131814288850990) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 12819005460) (lf 8389615675) (lf 8389615675))) (node (node (lf 516129) (lf 11678277678) (lf 129755928952906) (lf 516129)) (node (lf 1728707) (lf 131948911951912) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 954876376337989684) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 1004400584847409194) (lf 2023615) (lf 2023615))) (node (node (lf 59927477723179) (lf 963875884313002048) (lf 101160975794224) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1117012562409111592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 1080969471201968192) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506487) (lf 108858027212870) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3277173) (lf 891794094777827348) (lf 9597722763)) (node (lf 135802102669479) (lf 1080949679992406044) (lf 990895278289256508) (lf 135802102669479)) (node (lf 135804116164807) (lf 8855364991469339918380) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 131956025983066) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 10939334696) (lf 15570108464) (lf 12282159251)) (node (lf 68723570810909) (lf 8265069172313467502620) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 136351119769646) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366077) (lf 1062954525352886292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 1597492) (lf 129757942218856) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 927843783054671912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 7822284278442500816950) (lf 7986798631) (lf 7986798631)) (node (lf 17249050873) (lf 122609640030256) (lf 17249050873) (lf 17249050873))) (node (node (lf 26941189349415) (lf 136350381572168) (lf 1044942872669356080) (lf 26941189349415)) (node (lf 50033618231379) (lf 7895990184446622285868) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 9150539929242110165056) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 1099000918584492112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10537246859) (lf 3539325) (lf 8117450179329202356244) (lf 10537246859)) (node (lf 66524279119913) (lf 783712100559470620) (lf 1044942872669519940) (lf 66524279119913)) (node (lf 66526963769417) (lf 8855446056262632734764) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 9150593980134220103758) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 138549404860456) (lf 114361557975096) (lf 14698111123)) (node (lf 1135011022429847708) (lf 864785690750451752) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095537232) (lf 100060390408244) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224653501) (lf 13154115652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 126456052375714) (lf 100066497462326) (lf 8560118003799113007142) (lf 126456052375714)) (node (lf 57730333745221) (lf 113254932742184) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 8855392018564662329398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178765) (lf 860290895269298232) (lf 3178765) (lf 3178765))) (node (node (lf 26941189365801) (lf 16644595832) (lf 1044950569250865200) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 1135001672419278892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184944) (lf 16643981384) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359055) (lf 1062977062656868447) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1712269) (lf 819744752848519196) (lf 97867675353126) (lf 1712269)) (node (lf 103916399648923) (lf 8855256896282189807644) (lf 9003056057440805912656) (lf 103916399648923)) (node (lf 120410684874907) (lf 7084369475098456277038) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955257345633878072) (lf 9150593986731289870426) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572230805) (lf 954870334929666092) (lf 108864805060676) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 927837185984806952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 589876) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 14764728412) (lf 1007735) (lf 1007735))) (node (node (lf 129205167038635) (lf 107214866546746) (lf 8707755008982864412714) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 954876376337989672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 116560715481146) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 891820484734795844) (lf 3424553) (lf 3424553))) (node (node (lf 92487031319405306755432466) (lf 1117009266760155220) (lf 7231970454783723536440) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 8855274919476792344620) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731804368) (lf 1008923970718318664) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3277145) (lf 129751768203276) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 106663500726410) (lf 3195245) (lf 101165002326036) (lf 106663500726410)) (node (lf 11363716799950966136882) (lf 1117024662070427760) (lf 7748515319844572790844) (lf 11363716799950966136882)) (node (lf 990909030104334484) (lf 1116987273641525292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528305913909) (lf 117661971955796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371454885892) (lf 107213926793256) (lf 127554758180906) (lf 83418980840616371454885892)) (node (lf 68723570860085) (lf 1008892084880998428) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 11677532206) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 105013292957716) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 1008901984982138926) (lf 129756331606096) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 100060390408232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 981901273039798324) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 122606955724842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 59926672416781) (lf 1135012670153392192) (lf 882808885621522480) (lf 59926672416781)) (node (lf 62128917192783) (lf 1135030259721961512) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 116561118134336) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440955) (lf 1044943978019749958) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 1044916484390125588) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 774704901304713244) (lf 8707908141265799938108) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 8043735273822407524396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982863572) (lf 136354475212896) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1515671) (lf 113262784528424) (lf 103366038880306) (lf 1515671)) (node (lf 139101174472891) (lf 9150539909450900865052) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 9298086850338686091310) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 12819185706) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 352291) (lf 116561319460916) (lf 828753594659766310) (lf 352291)) (node (lf 117661570228418) (lf 1116994970222805032) (lf 117661570228418) (lf 117661570228418)) (node (lf 15638257863) (lf 12214403126) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 127556167467056) (lf 17249018097) (lf 17249018097))) (node (node (lf 91277957943850287122169870) (lf 13826023502) (lf 990900775847247920) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 9297942734051098345516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 9298122889031309770816) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 1004423677276291154) (lf 3342661) (lf 3342661)))) (node (node (node (lf 94568470126730) (lf 3441023) (lf 936830092259754004) (lf 94568470126730)) (node (lf 16711622839) (lf 8855220867485170778140) (lf 9003056050843736145988) (lf 16711622839)) (node (lf 12691900407449987498056) (lf 9298239971626505338924) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577650871) (lf 8265123246295321624660) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 94568939159596) (lf 129754720993336) (lf 8043618171440365453450)) (node (lf 516151) (lf 954857684640038952) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 954865381221548084) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664395965) (lf 13557555274) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999399) (lf 927848737836482614) (lf 990883183661350950) (lf 57728185999399)) (node (lf 58829979639883) (lf 123151745351720) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 864793387868880954) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 105015709204536) (lf 3277077) (lf 3277077))) (node (node (lf 62125695688745) (lf 963883583041880142) (lf 129749620555824) (lf 62125695688745)) (node (lf 1744981) (lf 100067101294636) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 981897974504865864) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178833) (lf 666609713886167052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 5570207763) (lf 864780749122306076) (lf 114360350015526) (lf 5570207763)) (node (lf 138001394393243) (lf 7822257242551085383708) (lf 1098993765584666706) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 8264961095818015064110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 122609103093823) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 127556503011396) (lf 103914386137229)) (node (lf 106115624304824) (lf 1080959575597105192) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 119852807815220) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 15571083368) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 129204361715851) (lf 963877535123947578) (lf 846774590507466800) (lf 129204361715851)) (node (lf 100949364644900102929465358) (lf 1117005965339246632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 138550948364346) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 945863680263340100) (lf 3408175) (lf 3408175))) (node (node (lf 133603213598867) (lf 1008923975214694486) (lf 8707709980683172020280) (lf 133603213598867)) (node (lf 64327403610133) (lf 105564659515436) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 1008926169741606984) (lf 7852679219) (lf 7852679219)) (node (lf 3277149) (lf 936825693676109836) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 4764852231) (lf 3285391) (lf 114359142055956) (lf 4764852231)) (node (lf 30239992635415) (lf 85765396955164) (lf 9002893916859104002108) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 117659287601196) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434528969722038816768052) (lf 136353669906516) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 116558702747794) (lf 13086654504) (lf 12348489776) (lf 116558702747794)) (node (lf 35738221977645) (lf 113260167282716) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 1008901980485648430) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 1004411578487455764) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 100066497314868) (lf 129756465823826) (lf 1826971)) (node (lf 14228693186) (lf 963870381587218472) (lf 14228693186) (lf 14228693186)) (node (lf 15638241477) (lf 1008923970718318644) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 105015708942384) (lf 8658067553) (lf 8658067553))) (node (node (lf 130303739125901) (lf 116559171977288) (lf 990895278289027120) (lf 130303739125901)) (node (lf 1513271052884099144) (lf 783720896652492844) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1080994218402152620) (lf 136352327729216) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375425) (lf 1099000917913403462) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624500363) (lf 3539321) (lf 828743701202665492) (lf 13624500363)) (node (lf 35737953558581) (lf 774704902646890524) (lf 9002902928456405270596) (lf 35737953558581)) (node (lf 48934106603593) (lf 9298113870836938735660) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 138555109113976) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 117660831105064) (lf 115460666966066) (lf 3959660571)) (node (lf 106115557073053) (lf 9150548916650155622428) (lf 106115557073053) (lf 106115557073053)) (node (lf 778319) (lf 8265105211006091182126) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 1826864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 123156241842228) (lf 1044926379994775590) (lf 1466531)) (node (lf 44535120453701) (lf 927847081589604392) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1116992771199664182) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 134155384815664) (lf 17248952513) (lf 17248952513))) (node (node (lf 131403384971431) (lf 14362632278) (lf 990902974870536240) (lf 131403384971431)) (node (lf 118211795902611) (lf 94562832252972) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040714415) (lf 9150666030031676768320) (lf 16040714415) (lf 16040714415)) (node (lf 3375433) (lf 1099000918718709842) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1433743) (lf 1335363) (lf 9002956945263654748180) (lf 1433743)) (node (lf 33539064487979) (lf 85766739230748) (lf 945864779305205830) (lf 33539064487979)) (node (lf 67626206978123) (lf 864786790262145070) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 9298276022413756923988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 111063291478076) (lf 51129237020685)) (node (lf 1564855) (lf 1116987273641295912) (lf 1564855) (lf 1564855)) (node (lf 140752589668560) (lf 105557948629044) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445872513900345000124) (lf 14966980688) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 32438747504683) (lf 981884785264377910) (lf 8707908129171172032550) (lf 32438747504683)) (node (lf 12175328519691862294538) (lf 13825065000) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 8265006138411358617658) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375389) (lf 1062972119954849848) (lf 3375389) (lf 3375389))) (node (node (lf 62126769446957) (lf 1080977173353726030) (lf 1098999263142838320) (lf 62126769446957)) (node (lf 48933972369429) (lf 9150404810258172526636) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347177) (lf 1135020364117164104) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162451) (lf 101164465455116) (lf 3162451) (lf 3162451)))) (node (node (node (lf 12013707411) (lf 13087506460) (lf 127554489745446) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 9297996768450533867548) (lf 1098999263142838360) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 102266258800686) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284712) (lf 14966423564) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 846763051944411276) (lf 1116999921515298860) (lf 114362497499206) (lf 846763051944411276)) (node (lf 1597507) (lf 102258474123304) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 13825065012) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 16376127604) (lf 2105567) (lf 2105567))) (node (node (lf 8633859947400709554314) (lf 1116999922454822970) (lf 990889780730806320) (lf 8633859947400709554314)) (node (lf 114912858300559) (lf 1080980466318344232) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 8855446063959214129210) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 990899676537126980) (lf 3162419) (lf 3162419))) (node (node (lf 1089973376418857106) (lf 1117010368419266646) (lf 882806687940509752) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 8043645201829859950636) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1117015860944044104) (lf 16443662547) (lf 16443662547)) (node (lf 3440993) (lf 6936804511016068513804) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p38882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6441843238a460c8a9eac58d0b26142a0e1c717038604aa19ec54306794f4e031801686330c0418c53d189f605329e7c2df0c9a02ac11b53cd89721cb426953cb8946136a7fdd035233e03747fd529b81a24a6a1f5c3eb07ba0fdc1f9904aa7930a3c9e343eba7920fac1f3904ca79341641ff924487a30c3c1e853c7891a4e429e2c2e100be4b2a9e1c12d051e02fc07353c187d6491a9dbc0d300ba04aa3f3c725097a4edc1d787f10fe6214c42487fb0fce4d3c0858428a77f146c2b053bd8e4a112c24693a5277704bc9dcc80701ce1d963d58764a72304c49c853b781861a541d78460a76b1a7414044d78972135a9d9c44b08822e0a9d8c5390ac14ebe927906307f649ea9d6c5b10b5e142a9d5c2df015608ca9d4c12f091a12e4392934f0cca4e9e3ff8839907620e29d2c4b9025e123426953a380aa041a9d0c5390ab94e7e3bf87aca73b414c92983df24954e6e834925507d249e29ccc6fb0e061b6a6b1c301003a02549ac831887a3182c1e84a8b861e0c2420d4a7d9ac62a2c53e828d1495014e063805301fd4e5e39885970db94e562629353029e194c21c5393a36240e41f491d087a3022c1e8539189721cb4269931505e1358e6b18c05051e2fc29c7c4fb029d0a0e16e8282a71b02041e9538ba70a053a9c4d38907c20f6487a5389a2360fb48795387898613141e653858a8214f438b41ed827207b26b1c299054a358a9c1c19503323f729c0c69d05054c36398930ca6ff1cd417c537d861e0f429bdc0ab047146ee8dd91c106e647220a5c13b0a72052a142c2dd05094de616e869d05094dde2bf803f03014dd638d86150d694dce02a807083970b840e542f785b60bda9b8c5130aa94dbe0e3936d8b7a16e428544558842115218ac30106291dc60c8877085fb1d0417e536b8e061be434353699c5e38f42408e34a6cf1c7435a5365815a10da958c3050ada4ac49af536380364d729b0c2dd0bfa1804140535f826e00b40b2535d8a2e0c6a3b8c5170ad60c0409b8029003605943b8831a8f6b1fe43da47598ff21d629adc5210daa18d29acc7b70eb71e743ad535789ee13e4354535589de13c435453538a864c7a9a8c09101cd4d3e22584d2871713041d2806107154d3616d874105f14d2e39a86e0a6931d0417d534780be01c29a2c2c326871cd417d53418e420bba99fc3010a2e0c5a99ec5150d5e162a99dc6970e5e1c5a99cc30b098e131419e53378e82137a99ac6750cfa1c5a3bfc8410efd4cce61185851c714cc687c851521f54cbe04583d4844b0b5c112531385a64c4a996c229263d4cae01a8368a65313142d28017018a04aa993c79f0eeb214c3ba53258ffa4c8e424876090431ca425c85a906f2175441087ce8d2f1a6434b850a829b04ec0a65321806a0daa98fc13b029d4c7616d873b04aa0bf298dc2db05f94afe2638067257d4c6601a836ca62f12e4098931309aa4c563d38803900a200a989c13105e54c4634a80c304d14c3e16e86a5261b16bc38b530b8c5a1b7a984c60b011607f2983c5fb0a16192431c5305841a0ffc03a8096a60714c40128330a60300ec27e84fb09ee060c97fc0cd002d4bf62da85ec8d131a7438b46858d121bec34252fb8e621b6a97cc18500ad4bde3a387aca5eb1b642d052f38322011a978c4f309da0ce2977c5c70b111d5e2b581910b111d2e3d9874b0eae024a976c27302554b9e3d88819906620623b8d2e70ee14bae03d8016a5d3195c05982368f8f1f1c973c8410f594b96018802f25c702d409552e18a3200741ff831aa5bf14142788322a5bb177c2ec8716a5b7182435381fea5b30fac03b8096a5af195c0598436a5ab04bc08b84d30ece214c3fd52d3903e1d5a968c7c710821d3a967c6710cee1c5a966c5b30bd94b2e2da81caa59319b4963c78910a620d226fc4c109bd4b1618692c48be314e4116814e8bd717ac37e85f0a58b15fc01f836a80f701f403d812aa587147c291912ea5831dfc420882ca57f16fc1c552bd85c20722372c4c70b7e0e3a371c6e30df21b9294fc13f253d4aee263838aa5734aac09552b78dee1754428882190a620823dcc8410f8d1d1e3a387b88f9b0c243e652b590821dc23ddc7bb0f912046056812a8fc71d2c3f147498e922042959c51f06411eee3a487baa5630d743a68772a55f162c3e3884110290c8618483208f9b14942098322838b0b840e2474d8e9a1f323b5c8410ed5169605880168b43169427785a0a55b02bc00b52ab8152005a17dc2db05f54aa634d80cb08ed4a9e2f6851b0bdd4a9615a82faa5471e4c429884485e30b4c178463d80fe07f231bc63d09e218da699cd33049a08fc1258b249a674a8c699824116914a8e121824f16294a867ee90b1032242126aed1272156065c7f54bffa26642cc0cb8ff097d72ffc14f828b17d62fb423f8be897ff4a846ae829317fe11fc6004d5d9abe11fc6ae52a197f60a4c6ad529f80fe18040fe529d818e032c1b65293827613ec0a85291827613e40f98150a46f48dc948929321d94a6e38086f902da0a1291bd2370422080c8635299a13e0844859529793860ebc4e052958e021be40648282a527081c85b5291a19248de86c820b2169468e8d185c90b8a46828d1d1a30b9648da947c399072a383a946c3db07da416a945c30107ea0c52944c18f032a4212943c13105dd) (ReplayFast.packedGroup 6 0x51ae11881fca8d303249bc5467813a02eaa32c6fb0e061b82a31c15f22c55186327871686ef16b41bb545f8d420a0c302c6050e2d517639f82faa8b716b40db54598f4e200c26b5457817e0a3c074545585521c8417854538e160732a14c48f0e3e13520b3c1670df21bf4142811b285151463828284a89f1a3c135544d8e7a1372a25c57502f95126292831c9023131440854458e425112a23c73f0bdd511617886b7288720bc3d054418f862002a1fc099002d50f63f4842aa8171ccca05543b87764d92a1cc1c5039616e40c054378932136aa1ac05b06f150ce353847aa8631654285542f80a2005aa16c0ab046d07de35080cd03ee0a1aa13c5ab03b2509aa15c05f2853059c95e5427a8224fd42e947658eca213aa12c0c30d2a09aaa11c183034d508602f9372a72b4e5426a541f821209aaa0ec3a90e7a137aa0dc5390299506625384dca76f16cc03085ef254e4edc1c65417819611e2a0ac5430675504e36a841e8dd7027408045d78e1610e22e8c5d70dd61742a08c12d281f1cac178540d80be4af2a05c4a709b5502639682f0a80f037c81b5405a64a03a2a01c05f27d9500639682f127ff4c5426a53fd815602ea9fdc8250ba94fe601a8056a7ef16a41938378a7eb1ea441553f3864e0d4a9f8c0c10d1a0ebc23053ef80be059c9f6c5b525794f862df92bca7b716b40dc53cb8a724c7a9dbc5370ac14e4e1f59392a753147c18e539d8d1a11829cac6b7271720bc3fe42fd85b60bf29bdc7690ff5157628d855ca6df045c405535d8b660e329a7c51927b54d062d985e6a62f16cc2f7530da1461464859479b84d61e6c403530b8116182c0ff53058c8a089a96ac6b50a2a1ada0e1c2e103854ac625c92d4829f04ec0a7528b82764f823f3c6410fcd4a1e16f937a90bb0b849b7485b82764e2a42cc44b2751215e09d939490ab0fac9ce48538e4a4d3a424c2d3262d20861cb8820908f13049e5484389864eda34cc6992619210601692b090770b4c9a0483386024d72413c73f0bd9201600e93048ff31cbc98542f385a60bca0dbc2d9036d058609b816082cb04dc0b24163826e058a1b0c30506c1135625c84d4865b0c0c196433186060cc2113c2d7044d051609a814483730b640dc435d860a0d72111c2d7044506ee16c81ba83df04e40f747f585a64a1a177c2d305dd0bb616982ec85d70b4c175431786020c5a3d5c01d25150c4e180831286370c0418d43b7860e0eda197c303065d0ed618383b486ef12fc1bb47a98f561ea23cdc7ab0f351e463d587908f0f1eac3c34117900a045a3b1c8050ec51f5640287d48f8b20143fa479d900a1f123aac79d0ea91d4e3fc8752904b209c41247d3904e1f4a3e1c8270f851e1641d87848fd320ec3f447c190761f02417c849108d1fce42487f28f2b21243ca478390921e0a3b4c8530ed11d1642987448fe3214c3f847e590a61f923e7c8530f9d1e4e42987928f13214c3c4481f903e20ba3fbc81f0fed1fbe40f87ee8fb720cc3ed47cb90661f2a3bec8330ef9029e42180a68fdb210c3f647d990861f623b3c8410ecd002e420800a8fbf21043ef46f790b21bda428c85d0ded203642a86f69017216c37b480990ae1bda3b4c8510ded13ae40584ea8ecf2024275475d901a13aa08bc769022d1d163b38116814f1d74053400b8e8a002a3b0c12f097213543fe88490ec202fc07388470d1e1ad43fd88530f26083413453eb881e0c72133c2d504cd09a616a826884d70b54135446189761182213c4bd084d10a625e8428885b12f4216442b897a10aa1bcc4bf06f10d6e182835a86bf0c141af4359860a0d621dcc3070771134e25c84d2899f12e426744d189721342946c3f525190c8e1848322a79b04c49e653b585ba4ed29bfc2db26fd4d962629364a7030b749c0538d861e4e329e7c54326594c4e3969312a6bf15b49af532b861a4caa997c60b265d4c661869318a5c30c0497052db827e4b6a988c2d526214c861869320a6070c0c98152cb85c24b2a954c4a12551071e17081c6839b0b840e6438f898e0e3a0bdc13d02f505fe09e817e82fb04f40be4473898611ca18fc309063d0c76184831c86df0c341b74369861a0da21b3c30d06cd18f609f863c8713131c1c44387898e0e1a1c6c4c7071908d616f823484730b7c11c423b85be08ea1e6c30f07990a1e16e828685030b74140427f85ba09fa0a8c13b02a1060609e818083f304fc0fc41fd827e07f21eac30f07a90f3e18783ce829304ec0a4433b86160cea21dc4c5087510e62628438886f131421b423385be08ca11bc2df046d4a9616e92a4840304fc10041fb827e07ea0ffc13f03fd060e09e818286730c2c19c433586160cd219bc30b066d0dae186836a86db0c341b643d3861e0f4a219c4c5086510d6262843485f30b6c17c44db8982136a23dc4c308f511de261847688eb130c23a4479898611e294ec30d2539136626084d889bb130426e433d86160cf29c7c257279d4e1e1879386a6ef04f49bb45098a124e3a96bc4c525ad4c2609f9308a5d30b7c97445f1827617c20e4c5b50bdd053e0a4814f0a7a07229f4c081013d4f9e23e8414a7cb007418c53e389f218d23b7c83b0edd4f8605693948fd720143f5478d90761e32960d2c103d94f7e2da85e8a7bb032407f53db8c3e4f6618c87b510614f5e03a8d628eb3)) (q (ReplayFast.packedGroup 6 0xb7416d883104be3b2436a81a1059120c616e82df1995187e76088311cf63a3c30f8c6f9d66087416e82df05c20b6c10182071d923bfc07b82cb058e066c75b8ebb035e31bc63a824d0c5a31e230fce8f1d66087411e87010e1e187c03c8ee119723bfcaa58ee68c3f3a3c759821d2ab6187c77f939f1af1187e759821d0c3d4e7e2058ee11dce17e41a581ed273e0c4aaadce7b00de3b726bcc2df19a1187e2fb81ed0efe20b430f86611dcd32e616f840b19a120c604795ac826b556c09a8e7a8b0f007416e82db06361edc3d8875b1032025c2c582a9053a356209ad5671dc23b3416e82df05c20b6c0fc94b303f6003474784f90be613fc278860103063bfc75b95b10b0e0b2c16480fd034204d477686ad1df1161e77f8ee11d9a3a3c1f4870905ba1c5438082e105b61aac09a82c701fa4aa4776841d0db655cc76b845b1af232e40af8c36826b0fa40c281a11df215acada83011d6604d440d88310eba161c30e852d0b86196c2ad8ef2ab6b1ed497055b185ba13fc17081831d6e3bfc7708ecd1d1e0fa47598ec9042a56c4ad9c1af1d7556c616e82e105b6319c62e8c5f083a0a441478c6d0952293aaadd55b0a323b32aadc2dd05be556c77f55af86364b9e9738588ab5b08f4a9f55ab8db2168aad4c2dd05c25612ad3c2dd05c215d4ac255a588b60d7aa04c1d128111eee3dd835cab4717fc9be55a18356068c2ba8182ab3f13dc2d1559d9de6144c7664eb3aa763acaacdc4f70b35566629086332b2f13fc2cd559587da3b9aac9c2451aa156462b99320ab1f1ecc2fb881f0c3d56361fa8ee6a7af0ffc9eb558b89fe18d2ac4c5ff0102102c9be558785be0b6caa255858066060aac1c029008d560616e82e12aff15fc01f8182aafb15ac3b3557b8ada0d72abcc45b154955d6288820d2ae955de3f187bcaaeb17dcab655738ae64c623a9c753008d51e6a3c80e6aae3118c98c556f805a15b41af556d8cba0fdc30f556b8a4a55a6206831caacf0b7416f808b0c160802ab2c5730b35558e28d8320aac30b741709550aabf0b74170944aaabb091c04a87590c3d556e30081fa99bb0a3c66e55598052012aaabc51d0c71555607c809e94d717fc369863a94b7297452d829114d5554e32e8d0aaaa300cc0bd554f8e021c3c343554d8a6e0ceaaa5c6830cc2342aaa4c5f900f20edaaa3c7010e1e1a0aaa2d53d04b5550e2ff938caa832c242248b02aa7f048c05d553d8e021c3c33f553b85be0b840a4535d874e4d72a9cc2a3107554de16a868f0ed154d6a9a8cdf05223352a9ac2970546355aa99c291014a19140f4823f044a20ec3c4879eaa631ea4428552f94be33f414e8cd4879313e419c83c8aa5b04f409d81c687930f2421d46058c121812a95c64303d2090c11154958d1e1ada9e9c01727a65252a94c5250641549e39e83a909b9549605684db0df610e2332c641088e1992a91c6fd09bd548608c847a86ef016c1bb551f8df61c2c2f454ab89021a3438f812f28520abca555371869e4dc2a8ec0d50d4e11daa8dc72f0c5a1a0aa56c71f2959546639c8682aa2f017400b5515894a544e39c84daaa2302fc3478268a6f30aec9bc550f8caa08eaa86c2bf05f5542e32280a5044d54260e594390dfa4a92a83c48f01d154163c68796aa071e5440646b9a7161ae2a80c73b263553fe2408e30a9fb42c40ac912ea9f7169421c52eb806604f49754ab187320e4c55854f9872e2a62a7bc12f0182120ca02d40509a553d67f68197215d53ce7ef8197213d4cce9998e349cdb1904a75883d10061fac26b810b085131365228c4d09062932522c481091e29126face6d1bea11146fd84811c0d37d654a848f1be939b622784431cc6120473654f18b0a1ae2a77c0b3087553b63469394a9d7190433440858112021409554e9894a1362a73c2dd019204aaa35c0c905094a46948946aa9cb16fc033838ca9430294a5054e3a96648daa04c15f051a1a54061940904d61e543d054e180664c9e2ba817e836f4c9c0db54df82fe00dc0198070a8d30af4a344cb5872632d2a6ec1312811536e71b94d99c760e646e754d781924e02a6ac6010c711596060848726a1158e2b184ed0ac9534e0528645022e1e3c11254d18136005aa67c3bb086d52f6a5e80cf03f153360cf8284a997148431a54a38b7e528aa5ed309297a07eaa64c2530c79531e3a084daa98b15f40c054c3813a040aa60c68d0d6d1e663cc80e6a97f38dc2478aaaa97b182423b54bb8e064b6c11b54b9815e08caa5bc7d3100152d60f49310a96701fc0fc54b18f264c42a57c0b3087152b626994aba7161ad2a54c79110a14e5638f9394a94f4f4c0e554a5861e0c3423a54a380ce072aa50c6450449527e95f937727c1527630d809120d150f6a1e87d0a937033c095549982364aeaa4bc76501d11e663b187988ec3123c3b0549582d24af2a49c11b08f1059e1598166a7c3019c9f05491808e523e3aa87b6a91b1d243d7548b833e4bf2a44c39109bd517e16e945ea90f48cc82383ff24315216152947aa907165c2f6540182625002a40c05d00e151fe39984dea8fb1fa43ff547b85e203a4a3cc7630f4d50663999418a8ef1cc42cb92fc82cf059c17d40c5802e031404c80fea8eb07c400b544f817e513aa39c12b28e303140638016a8df0334095546d815a10e2a27c29d289d) (q (ReplayFast.packedGroup 6 0x125677b8fcb0036144c209831b0f5e1d2438686ff0cfe0cac33180b91ec5104e1fc83ed1f950ece296852b076313142638eb5067a3b521abc4c5098e3c2c19e8f9e8657006c2898301098a130c1958fa71f960fb418d87ad0f720ec41d9830f265e56e47a681390ece38c426084c706ae393c241809d15650ece26184151f7e116c72c43b1898a130c27385f329de57047df432b8036144c38386ff0982130c1fc831b0f5a1ecc40f832b082a396472d84810906187472f8ab70be617dc2fa86df057a58047a4432b87f2144c26284c3061e4cbc04083d50be613fc278861d0d561ab4358851306023b6c77e8eeb1d863b2c1a781390aa21d9c2e1856d0b3a067475c400b9dee104c55a87cd1db614a47c0801b1dee144cadd8fb700560c1426284c3098e4e7c70b8e191c1226e418d83b107660d5c3d6800b0ece0cac24a539fab763edc1ed8fc28a533b6c3838ed10a264e7caff8528abfb130426184872bf957feadd83ed1f6514a6add80430a5257fc7de539f87c24e7ab02c5750b3957fe260811f0986386470d84810906388455086d502092ad6add8043023e130c7558ea102023a9422d95ff156a0f6475355ff9d423aacadd8ea508b61c1c9cf84c1098657f62468e2c8827104c74943b988b60ee27cac7490aa114a600d831b0f5a1ee4aff441388263bc224ac52926723e52209cef707ae104c20584951d723b6c768856d0a26006c18d87ad0f7257f2b01c6012c0301fc0ff55ff8ad257f6a778ee4892b102c20983d700863bdc08f84c31da23bc47728edb0a26006c18d845b00561eb43db87b30fbe1d543fb83b91d86180403f81ff04da041476580e3009612541568a64abf7130c263932aabf320e440455f78982130c36984b0abeb0094298832e876f17e41db55d3aba60eaa9c3d3a70cd91f8e2b487e10fc61f2c3d9835f000620ca96fd2df270d101e20395baab3f13b4acf55f39a0e29842418d04abe3116caf7c3e11c3157b636984c10986104425553eb8a464faaaf5c4092b7157a626284c3098e0da41b3800d09fe0f5204ac0950f6d579e12982f8abcb130426184aaabc7130c263803f0afe0dbaaf0c6d7095d577e30081feabbb130426186ab0961576e26184c706ce13bc18e55d9907219b2aebc4c5098656d2aeac4c5098e0cda3acc7590c41516e092840f0175391e02d945a9c8b13142618e23090238aa6eace451baa391a3f6c7ed0f5d06de02d85ad036d574eae885e8ab9f573cae8c5230641573e38886ff0bd1391e26384c51c8e130473383931be157369fd82f2aa071a54a8194b4ab97042c26b4dd5898a131c1cb83991ba9391626084c5098e391473383951bdd572639582eca7f74fec3d255c782621cb43468481054654e4ae2d4430d69570e1eb83db2b723a1aae0c08107a956fe2e1859cab7b1314261807300ee01d47438e810c160f52adcc4c5098656e2addc5ff270d56e604083ceab6f3a1c74095b5861e4cbaad9c0fb095d56c626184c72b5f15cc1b355ad9846120461055a78ad2145cad754f9944a4d245164ab184b24c6a429c4b90916184c42993a70cd12a4655894f91521569639b86868d131cc4344548da91a154aacac34f0a26563633181570aa955b60c285a2aac31444ab6555b8abe15842d99334aa9714e499654ef80565692a3dc79504d14b4e29b83388ea34b4c3a8539f875a11f49cf53e98d3611ca9cfc47308b63862957c575033a168a776c5750b3d3b862b9836a9daf13dc0a64ec18afe0db275bc02b008d39ee25580cb096935e6065847a8b1317142c44ccd805615a41ae4ccb815a10d265cc65729dd1df60158569255e0d723b6c16d01a209fa0f1c14503c61df43b64c79801a015a535c2dd05b603ec5354c7588c64e32637c12d28f50ee603c83b894d71b5c16543b98bf20ee2418c6d31037148431d47b585ba0b6c5dd8bbd051e28da0f7c00903dd187e2b985a28b0f148453541618f5220fa09ac1351d823b3473d81610c3e3a3cac68ec904123b3475982dd05c2161c75b825f0f69161e764820900ea161a30fc1351d9a187c05c8ec48f6b56cc62e4587aac20614ad395a91df2159c28b858682c304d47608ecd10363b8473d883105ba1c5416d8c6f05920b1c07b80fd25523a3c77681611df21b54ab98eff083a3b5c106845b1a2d058600e88310e121c042c185170db60c6c3da816098df3b0473d8eb305ba0b840cd8eb71d7606bc63c8c7e903739ec38482dd0e020b6c40d8e8f01ee020416382cb013e068420584050db5206e73d883118ea05846378efe82c3206c16e82db02c255841648eb70d561b5477c85170ad6162c0c58eba82c31dcc75981850342066c77c8eb71d7615ac0d7816118f33acc0cd8eb71d7606bc16f82e118c607a46394c75803a39ec16e82db0f6a31bc77f8c790592068463a4c798daa31d64198ef898df083428c801d18de1edc18d4c6f80ea02563ad8094906320c477083d705ba0b6caca8eed01fa0b2c36b8eff07fe4fa4747461f9cf6187c63a8c6f05ba0b6caca82cb01fa3bb263acc751d8131be7608c6f18eb3b241018eb3043a0b7c16d8ccd05ca3aea637cec11d66087416e82df05c20b6caca8eed0dae03f477f82c7040e066c62d95b31d6d20c61ed8ee68c3f3b04759821d1cf6187c28b85191df23bfc418820518de3a3a418d5a71d6e) (ReplayFast.packedGroup 6 0xdb2a6cc0330301526e37e87050db5515e397867ea7d7210c00b93e58986526a997c73b15614b7e1d480709f870f7c1fb83f51f0e56ec7bc4f5f825a515a7aac72529d53d4e40387a926253c6e1b98e109d333f0c20092de95473e9caf18f1a942b0834761461d86864f9222cc4c50986120c71143b7898a2a8a1d0d5290a8e0e847498a151d2a13a474c8e931d2a02e438685470dfe1a1c2748eeb0a8e187438886ff098213142a385e7076e198c6f98dff29b210847d443b78e221bfc2a385e7098a3d547af8f53084217146f843a19da23a542748eeb0742575c9798513003a0c643d987ef011e3ad474a9575024a4cba1d0ce951dd64fac76892f309d2144c00e83190f5e1f643d987ef0f5a1f7c2608edf1d8601d41db83051de2132c22c8b570a960e829f5ced125e63a542748513003a0c643d987ef0f6e1d6c3d687df011e3ad409293eb1d86575caba932f8cb64cbc05d557588aa3b929f5c07501260edc182806f27d50ede7728421076d53de5bd844516f9533626284c3292317fc1ea548f8c0218d2a3acb6f16fa0e5c5bf53eb9cfe037c778539f8e4a53da9b8cec304123b2a55ec48915794cf62108e16a58301d42fb92c12ae94cbe37f8229265a096c27c81fb05f608a499752e784524cb427c92e6a65f09b438a8129029d4bce979932f267a3e1c1fb8f7ca67b0ffc1fa8fcaa65f4cbc97983d72b763de41fa8fb2a65f4bcc1f483df1ef94bce1eb831ea5df01fc04f52e783f609b40a74fb787ae0c727cacb9307262dd27c0c62d05a13dd605c84169ec703e42564f2593723a4a791c1251e0f023c05d4ea789fe13c42d14e999d26000477b8707023e130c50a8ee51cfe55cc3e695ed1db63b44778851307c20c4c3d687df07723b0cb018601253e3a647538f0703425332783c707023e538414286d501ee4d6c98e82d09d5700cc0bf4ea7a53e08a4388812903953a66749929f0c02580c09f80011cfe3bdc38386ff023e3b1c74c8ecb05f20a140198ebf28ea056417288ac9d331bfc386868726b5396607b809e942b102cadc481d9d4a56d474d481786e6376a30ec7110dfe130426385e9075513a61a483431ef90cc63a39302826f04dc287957c860f07f41434305880656ea005c7b70eaa00a49794001800256c4005404587563a8a005c7110dfe17a4183400180160114182801b09d20002183c4c1098e0eac19e40019dee1c4437f85e913723bf47728eeb0a1e000426084c51db63afc2b485c7032e57549778ed50a560d2421083311ccd0c161828efd0016011426084c3060e3afc0c98ecb01f61b642584307801601149f583071da23bdc28889b91dca3b6c1f3802b06ad162e1b995f489d34fac7684307860a01140058efd060e57b479f4307801601141828efd09d20c1caf68fa689d3064c7818e4f1d950c1e18393eb2bda3e1a183d5ed1dee144c01593eb060e0f5c1abd49106350c1e77b85131372205c3db87551cb10c16022800b1dee1c4437f85830bd20c1418383d7081e10447d38f3f1f0e171c0cb95a6860f26e477283070b8e3afa183c583008613142618ebf1e06065c72781ab1876310c1d78c4a860b002c0228305060e3b6c77b850f0982130c2b483570eaa20742c5933d25de1aacad98f2286af00ac26084c3009603642564307860a011400584c10986065c0cc8f2301f612b2182cef7001601141eb840f060e0c140cb8ebe860f143c27184e90ad23cac7ba8fa50b8e4d8c32e834f1f2a1eba182c00b008a103c1eb8ef70a1e26e41828fa11e563dd418385c725ce4d8a182c70d0c1e1bfc00580450cfe103c38885830bd23bdc4dc83050c3a143c7bc83571efa3c942fa865d25de171c40a8a150ecd1876307850f0c3a1edc3aa8eb69d2b575476a4e5f81b21aac2574e598982130c25680d900992ad62898ab49c9f03ec26084c308225782705c6430ed12ade2ba8180956b0c5c559c34f069a3eaa4dcc4052b71205e30e8ef68d631804358461d8c3a0d3c18b46b1882220c230ecf7d1f963ecc1f3831a892b523c18b404580163a840228494867b010c0948070808b187474e801b1dee144c1a183170f6e1d5401584c109860cf402284ac867b3a9c30e8e9d1dee0d0c01584c5067a197475884031d4a10846e3433d9d3a006c77b8513062e1ebc3a487b70eaa0cf49b88551008e077474c461d8d621872198c815102e1d1c3a48331088a1542358c7110dfe130426395d28c3b3a8c1b984c1098a131c7058e0f1d4e1084752843d08023822022c0d900890cae36b863a8017010c08f800b06563aac080861c867b1314263852d0a563a5419e8e9e8c3b3ac477b86ff09821c34753867f0cba1874294caab090638da24ad5d51d3d104e54d84831bfd0cae0058ef10656104c24a95eb0dfe1c34261867f0a521ac44dc845b07b239624dccfbf07de387a358c4c10c3a38dc04e8483155518762618e308a53130c7d9845b1c6112560058ef70172125432f865d1eb512567e586631ec5104e77b8fa7092a104c32e8fa4892b1bfc386867e88273e9caf58fa107c63bdc7d28413069257547c544138982130c6fd8dff1bd2120c04e8a9a86af1314263852d0a563c1c19e8f7086573b44386800b0dfe19fc7788ef706ae0cac32f865d01723d6a195c01b0a26104c18d87af0e920ecc19543579dee1254296852b06ad)))) (q (q (ReplayFast.packedGroup 6 0x44942e39126ad5742640c48feead53062c84b56a78316426ab52c7830f1559ae031966aad47065c0c58fdaad43445cb4f8197037e3aac7f3569fa22e062c848569d85de0584336569ba96e135ab3cc11b2cf20712428c0d501960b3a3c3c78710a15a6613781fe9923076c0e78c90ad2f0eec20a526ba4d2171c93556958b7e581ab49c6fd0e161a1ab48c71b0c2a19a212ac25518495a0602f96812d195a3e892815520f559fe2f8812aacfb017c38287110dfa095cb15968ca0df5a14afa425594920954837851d0dfa1c2cb395671ace22f7c11f8c04ace71a0c2b1510da25e44141a190f8a0df59f437e931b0dfa1c2c83781e1177a093c3439656a0df599402f87110dfa1c2c5678ac9049a08fcb2b96730d0218ac05582c929ce0b42808d08320220834837477d874a4cda12ac2552c920df612c856284ab1f94524964909de1434276963504aa171c8818c0900da01bc7f682592cfe149489896812d1a17041b8837d221a1df4613861517815a363898711218a02dcb3c812aad031c1438886fd04a658aa12ac7e52c6a44bc88296810e0a1c4437e8ad10a96055460b908104aa58aab45c22d263d1f96b4585c90fc95a2e89785cb222d43fe1a090fead1302dc21c567facfe43dab43c1312cb55a1601880f100ad5a0e5fa81e115a15a061a491268fcb171c88a47bf88561f943df567f86824492961d2c30cbe44cab3ed0d70b8e4352b3dd67503c22fe45fa832717f959d656a967515a15106a2084d6ac731c8cb1c567984e600eca1c567784e60602b3ac32715b1596638286fd2cb159ce5e981e1159559c6121824d17a559be098964cacdb04bcb26566b80660712b34c3270855599e15b81feaccb59940ec81e1158d599656781d71749598e3218668acb3185c30a8c3b2cb2315ab30c131089e596ab2fc0610b8159769e693150fe9596e39694590fe9596625186daacaf30140f08adeacab1a549bd5653978a30fc30a8c3cac9702141ea4d298dfa1c2c33f4a499492592c694564d889e4e1e9c384d6ac97592c28e90e9032a3094b25851d2c9a43a2b28c6430cd957663ff86432bb101363218be0809301340018048ac9b1bf417d81952c91592e38286fd0dba592c37e82fb0dfa59346ce964f83b62da2b26c1df0b0a077417d8b4aac97309437e82fb2c932fdc0f08ad2ac8f4e9c26b4d29949234a428e912eac73190c2e6866d1072208a862c05f038934a638286fd0dba43ac8628d290dfa077c0ee82fb1679431638286fd0dba2924875963921d643140f08ae105462b22862d2c321f21bf417d90c4ac83200441285cca18b2b3c0eb8ba50b7e449c5fa834125e24412524d0c52c82171c5248195219205645b44bef80de4382524c5c70dfa591c8648add02aa41c4b198bef14922f32b23c15915b9590637e90c505f25904875963f21ae05641728b470b9601bc88b56458cbe0564b21cb9903be2d22b20c6fd218a0be42a3870b21d6435c1728687224e198c602563b837e1702b1bd63b17c72f8c151828b17e52f8e5f18297180d292638286fd28d6292417d82a118052fbe5e6963717dd58f6142946b01a2015ab1dcbcf17760a4417d8bbca18b1bf486285c72c762da2b1bc28b2c6d4316862963d0b962da2862d0eb0e0a1bf40aa90812c6642640c390c4ac7b445c569806f2c7d58ee61281db05f636729ebc20d27ad4316b1e90c50c561b72694cd29055a0a9c17d8cea9a5334a414f82fb1b815236a468316ac7358e4b1d8c56ac7f58fc0ca81931fdd58fe7f0819721d558d61c092f0ac6713b4b1a50c589de13b40a6932d037e58cc862909904be2fbc2a58bf0ac7b13bc27686fd029a4cb40df9633218a4264b1c82fb04be07845f1563b979a0a8c1578c03254a2922b1ccc5717de0a44b1bc2fb180558d60df814cac671c141408283037e58c601d817eac5f075c60a53d3aa5a4f4aa69c4bd29a539b62228e6c90a71c6c42945898a1e1622a76c48129d958b6a7a912ea9e31c74a785507825e541aa13c72b284d5276248949c8fcf11143f34761852e1d82b15d53b10b557fe04395feabdb04bcaf6461d8a261872960c20d25811a2616e8688ab2b14b4aca562980360c6a9fbc39527ed4fc624393f08053064401445878806161ab13c73f263555d615295749f870f5c7e15511853a5442a2ac12d28a950a60979428ac4b1ccc423536386024d8a3fac72d0fe953860cf94e0aa87102caa1535d80c24d72954c4c3255145c609d813d22ab45c40d79154ac47046c0385621ac42588c4c0828f1121588e14882a910e558864b68997053a21dab0fc351068e4402b0ed61d03a2075444a561d9156073c470561b827e04f4164816385a203241434029805215ac0b15619a87205eab0bc0fb013d585603d809ea95f195ca5756138a6614d438b48538896214ab08c6430449583e24d944cac1b00cc01792bcac171c2c382860d2759582627d84f30ab50f2605883c8ac0f14ec19c526fa0460824860526786860d3487f525da4ba0d0c19f926ea4bb499c1a6925c828b14b40a25541aa822c32affc11f023a18140ff55f5898e0184095557d823255f2af6c48309a53d562228f54abd70a2c1478a66abc307a410c55d385824d0aae0c5b70a1556ce38292baa90b04bc3969484aafb040402792aa90931cb4424557583be5042234c03d08d2) (q (ReplayFast.packedGroup 6 0x1bbc9ba4ba389721bf42d38bad176a2e845cf844b0c2e1c9416b86430cd220f441a88030ed24e9451a92a5268a2e8c3478bb6a773024405f8393089204bc24693b8ae3b00dc0bf571b83aa597456d4e079c0e5c6c0e881cf16955c6e64a81db15f5381e5db8ae103aa301a6f5ce071bd6185c67e57199c7e185c68657179ba20e4c70a5715ad5e3aac6ae5713a4d249041a19258ae232db40e78c28ae1f11ec08c843aae1b30640e78b5cae172eac1c98bb0996f32dc6528393198d5c2602d943d814a50f2b83c68d01821ad43b2c76501cd5c1664581db15e15c0e30d8d0aadf35c0c0e796f8ae07323c0ed8af4ae03321cb7fc1db15d95bf6290867eadf72d341c98b5eadf307445a2543d864e1914a1e56f7adee076c0e78c92adef2be40e88b48adeb52bc5a156f3ade6076c0e78c84ade72bac0e88b3aade309542ed96ef80de3572651cb5b039e328ab76c2a32cb95bae56f8c0503aa2ed2b70cbb103aa300292ed41715a1495e60496e1184548fe92e9257068e48faa0bcbf503aa2e9a88ad41722295ba630a8613178952a634794a8adcf2b4cb72c1d517515b8e09786432c995b861c98c1aadbf2b541c98ad0a82f055483b44a18942505ab41c26d02f959ee25d93baacd7190c9dd565998ee07a46405503987a2fc424680bf27734ee4268479d816608ea35cc7250c2a1ae212ac79d2a060954b22907fad062da212ac79d0dfa4c6c129932f2a06095428d84ed18aa2b745ee9659176605440a18c150a9e41fab2cd6450f3929261558a488d73123ca1482af0d71540e3ce95030f3a09542c186fd0b4e4c6c11e967b03ba074c99782532c8a59645728af515f20e64b35567b8dfa1e7498d823d04aa160c2d3932f04a65914b2c967b2dbe075c5da8bb12cd62e82b6fcadb15be2b2cb35c44f2c71593eb359438949318545245503a692593c12a53bb85ae540a992d3bb09a9426e84d81891fe133265cc81cf1991430e99284d2a04b40948619130adbb446480f820d21795b6e7ef818921115b5e0c48fe2ad07073c65656398a9258e2b3dc3991845430e10690c2acb35ae456881d7174d53061cc94c0ac9f168436c94c6a9530b5c32294a92a151e763ce96592c9e1e7461256598f3a3672a1ed43d06f1595e0c98feaa4cf499c88a53f3891e0aa4b2e479d84aa146c29086fd0e1619fc3ce81df180616fc0f08ad52d0613b419c82550b06169cb2b85cd2cb22b623cecc030b7e0954b3d81dd167e146c290858309da1bf42d3870b16760ce4b2c8b432dae17361ca87230a92111c2e6879d27e559ee28d85210b061bf4385867f17f25a0c1ca8acf0a9a13b419c85a72cae1c8c2e688230f825964b3d8bfd088e0d4a921d25d2485499e93390f0adb3046411d56d78cfe590ab6ac47908e6033c9be56d3853e5a1a9ffc72d27fe1fd2b55c72909ad599639484cea9831524b554115822a0de2601d4c11922599460181d51765095627a8254ad9b59e409556c7889e5b061c99686ad57113cb204da3872a368ab54c27902555a8e1d284deac831ca4b2084d6a2e7021c095515fa2aa17248af81af22e55a86150965cad33035406683d2a2df02cc11c479d8f3a20a28b6d17322da0d0c8b75695889a184c33752c9a592542ab46c789044d5a060439698907704b4154883aace70eac03847f38fe61e82b2cc70b28d9592604283d2a9833244b328adca92f0304a4b94c0a77b4ef4b22c6fd05f65a0498d5635802e4aaca37563390a211e2a78c06f09bd51ce1d79276a77b5924612538ba55651ca961c60f2cb14ae630a9429274e199a886d4a92a5541be04893bc97ff094c0fd4a49891e50a49c594f08ec31c7c3b0480fad2a05322a9c18b2111095683782550dfa292498d86fd0e16154c28e96728aa732440d6850d0dfa1c2cb3e962d29e658cc0ac968d0a5a4d1cb1a96c7004a05143b5880f0aa61494340964517fd154eb16910d0aa6077c59e4a49a0de095452484f30e261c4437e931b19224b0c03780692572147c64885bf09de58ccb5096c12d6e4b4cb5152c39492095483784f30e261c44648806f00d25aac96192b9a5724312b53c15902a641fa961c4ef2c665a84b5492c30a4a5b041a696b6a5875aa437e870b0d02149cb2192c30cbe5a9ab55c4f30e261c4486b818b211258cc95cc0332cf24ae2a79d4f321ad5a8e19f96ccac87590c0ed81dd1b7d59f6b5196aaa0df59f41be906eacfb09548378c91149259f42b1565fa68e597c038561fa222587c89256d1a20e407410690baad835b0487c56cda11e062c88256c9a61608ea837ca4904aa41bcb6696c8ad9f031c06882cead9b0964b1a806f2d8e58b46ae83492d025aecb65c1d303ba5ae42a48af8a21b5b1cb168343221a065c7f156c984aa41bcb1a806f2d8e58b46ae83492d6d5b1e7f2819722095a3684081971fb141be524968d09de13b4b4085c100c201c438980b720dd5a3652482551922017c2df84ef2d6e5a34b1996a12c0e5abcb62d61f068a440ab61d117032e3f9ab60c18b21195ad6b5a81df03a63212b5fc5851ba1324664881df03a6077457456bdad725aee5ac81cf19415ae60e981dd15d55adeb5b81df03ba2ceab5bcb5903b6363ab5acca103a2363ab59c0d5050d5aa6b54912e992332445a381d115ed5ac66d283931b713e567ca8b58ad5f449c0c59094ad5b) (ReplayFast.packedGroup 6 0x167a0f5d705039e07445a040a783aa2eb2051d6e115b5008601082550b6a028c0f582550b6a028c05381d100425c02051c2550b6a5b9c051469199120e4c64244eb864a51b4b3a43298992505cb85839303aa2fe20f5c1db039e321a0f2d6f307262cfa0a2c1d11679029e0108b3c81472fdc010c2550b6a2e8c01080a318da073c63140a380421bf43c382550b6a2e8c05181cf0b6a507465540a3a63613c412982fb056e07ec277817d15da028c0a28b2c8147094c59340218dfa4c6c278825305f61e1c15b81fb04aa16d4277817d17464cbc0108b391a162be45928145166d008625c86fd05f61e1c15b934517460a2498d825304aa16cc2d3872501460b640e78021160e2bf450f8aff00b604bc05f815f1606113c1c984d70ff61dd43c987450376087c13340219746028c0e787250dfa4c6c278825305f61e1c15b81fb04aa16d4277817d268a0a242d9850d0b4e07942278021028a2cbc12a86fd2636094c5d187870b260bec15b85b509de05f427881fb014607941c985a70a1a16cc14493450e4a073c22780210c8608f4511812f2c9a151cb7885ea80430b6425c8a2116262c6c45288a1025e057c05f805b0726135c3fd87750f261f3c3a281bb04d6099ca1a80210d261a440f58329064e029c27541e5839e2c5c595814582be07a484340a38e4a1bf417d8787056e4d1498d8253047a09542d985b5014605146328c5b149e190c0978c610a9e0e4cb26414584aa16d42d986fd263608f41298787268a0bec15b80a30e4a12e42c98289028a113c2a78c730c86594441e883510061e240f2964d09a60e4423e85eb0a3a526a0f2c10b025e58440f48a50828b169c6388c7d0c8607a49dd8c9d028a085c3c087830f1220dca9581550ccd051638286fd0c1e185c36d849d1931028e39282e30b862bbc5738ae315ca28740f48643025e07943bd8aeb0ed6113c1c9964d09ae1ffc3c6952b044a028c0a24787974609542da932f14b21e1c42881cf283a2e52428d41d19891e1e52c8ba304aa16d462e81cf0f0e5074634478784aa16d452c8ba318ba073c3c3941d198d1e1e12a85b50b661bf498d825314b231745d181cf05f60a2411e85a710a24a94a0e86150e3659646408cb118ee085c16a868f097e190c3c3485189de09542da85b30dfa296462e8ba3039e0bec1678c7b0a9e507430a871b0dfa0bec144931b04a608f438987050b4e32c463b84bf05ae190c3338835106e1da43c1868d042e33040f38851050e05fc05b884298f7507464f4c6da83a2c3262ec25514b250745b34c119096213441c87d50cd2199c1a49434964f50745904a5997464cbc12a85b514b22c9c59cc1cf195d2c9e9978b6b14b312e45d186fd2636094c11e82550b6616d42d38725164e073c52c8c6118ca316c636844f0a9e0e4c32196512c9a20d40979537149e4a9462e4a5997462c9c0e7872509921bf498d8253047a09542d985b514b24a9459c8ca5196e31ec641844f0a9e190cb2881e92c9a20d408587892c212ce637e8a59254a2c9c5d181cf0e4a0bec144931b04a608f412a85b50c2a325c227854f0cde20dc3c1821718e607a463f4a5997462c9c0e7872509921bf498d8253047a09542d985b51672329465b8c7b2286296259ccba3164e073c39286fd2636094c11e82550b6616d46398643192e153c6538a5507264ae2593cb051746095437e931b047a094c8a385b509e213bc2d39149254a05f40fd8c112e1a2c9c59c844f02be07a48b44c118c2a2c643218725097230445a68835089e19a28a4c2550dfa4c6c11e82fb051216cc5b686150e4a5bec5a68a29089e123c3779428a28f1c9425c85b30b6a1bf42d38aef15d62b8c5728afb089e0e4c32186150cd220f441a88032a6e50a450e92a515cd3046b88953716592e8e12a8ba3283a308a5f8c6172ca52e8e12a86fd2636094c17d8289047a4cbc2d987050b4e2e8c5f88593268a0adc31886db08fa127461384c924ae1c946088bbf15922ee451b91438a9e5b8a608c7250992495c25c8c11089e133c3ff883915a6153cb288bd698232f545f2966b18212fc69978bf1184d2fce056833908712fc65e082550b6a1bf498d823d05f60a242d984c924ae2ea45d184ed04a6054427a84f309e213bc3859149254a02740fd8bf12e1a2b845f08bf30a9e050c0f491470bba450a5f8c7250992495c25c82890b4e18549dc937517aa2fc45f253b98e261c1423e95ad2c6655f4421836aa2934ee4b868ae10a9e45229dcc7250c2a4ee4a559375147d52ae30a8725285252ac377844f088a3044a1d8c0ea773123c5205375889e5c7a8a4c7252e1a2f84b718a4ca28b07a48a24bf18c861a3ca9b884526e92e8e26486fd05f60a2498d8253047a4cbc12a85b30b6a2e8c8a49345056e495cb3696952bb2305c6858c3117e24ee452555d98e4a112c26787ff10725c84aec8617177e153c56457218cde19a43218bd50a9e2b2ab4ac48d148159b66068ad717b230f4521854f0c864576392966ca2931324276815109e218dc92b8c1d2e425a5462c8adf1a162f7c30d81432292457495284b4a2932f7c68581fb17e207a48a456958e4a112c26787ff107201345df8bcf1592153cb4a404d8ffe20e430b86690dde0132b90c48b18515c7e37784ceabb31c942258617099e57645dc46ef8ffe1ff441c882f0cd2))) (q (ReplayFast.packedGroup 6 0x88e0c5908a837706ec4ca81db119106ee0ee81df1159029e09f823a81470a842b2404da6ea16c42d985af009a296401086fd0e164cbc111925d283a028c19481bb014e19bc3138ba10cfe110c46a41bb94b2013499793750b6616c4a0e80a3065249742d3870b089206ec42984eb17e6099a275c5a70e162b3c5638ad509d604c4396861a90a716c438580ab029a08e20ddc021009a29649ba85b104ae4cbc2d7822324ba16cc2d38329089206ec45282679742214c13381d502621cb43228bab09ae51f462e48a5914a23562ee911083772964026932f26ea00842d785b10446497422485b30652132412b823d0b4e2b3c56588d502622e840dd85dd1149238e47388e50a1506ee2648acf159206ec95c965b1c0e0a2ca6f946915991e3e36a863a8447088c471478387260c9c30dc78309ad10a6299855e809b296421496eb08520134385802111fa320c62a88ff275a19bc62285b3186216c452c8bb50dfa169c98d823d04a62b7c5ef815102861914052950b0f1e1fac3ea8c170ac20cd41939669286a0d448a9442994b2186c214941d1805214e5fc8bf50726214a3c1d4b7286910a658985b10b6616bc30d804d14b2008438580a30ac21e0c92e8329174a0cd45d084290c820534b478acf2cea088c5d19258974b16c42d7804d14b20084385866f165e088c47093ac86530ca4b6f442994b22e842d885b30b5e00842d38853044610a41334ba3974609341288ac8974704c439285af0e0a1bf41c885db2d0e5934144854f210e58dc5648cb122852e865fe8ad903aa2eba589c61b14b2300a51dc05b072650f230dc04d0dfa4c6c17d823d04a60a2430d884709b6137c23e8497283a0e446418a590042169c5d98bdd179a315c6538c4b074a190c961871b0d1a30546178c110d69186e02680210e16186c2d785b114761e0e589844f0f0619bc47c4b139826239c47284450a1619bc6074a3b8c3616c42d985af0dfa008498d8253009a29642d3870b0ac21ba45658895112e2b4446a850b0cde2b6246acadb158e2b54b6f97088c37320c627861b089e305230dcc830dfa2b7498d8253004231ec374404d8c360134641941d18a9186e026941d0c35234e09682a105dd214e5d28bf917fa5c245e946ef8da6168a334d23f2485186e0268c8314b230ec6018c8300420bf41298c7b15ba305422686e884cf2e840ea8aca8447088c285961d11a5088e46a81d5112d01360268a592dce2fda0ddca1b159e2b1c24682a12e3501369ba85b10b66296437e931b04a605440268c51187a30c40dd8449182d06ee5da8adf2636094c5ef81431a1630f417d81bb14964d1462c86370c3644a20ddcd0b187a0a24097809103760adca818393182d06ee6858c3d18b218dc30d915a809b1bf498d825326ea16cc52c85a704ce01349a292a50376112c5d88c2d15b62f6c5e58c5317da0b6425f864302861c6c37741bb809a4d1431b8bf1225101369ba82670dfa4c6c52c85b104a6054417d85b30b4e0134225844d18250136129823d009a291c51a8a1b147228dc39281430c86185c33488350f1254ac1138a3b02160adc4298a4c809b094c11e804d17962e7c5e18ac9177212e439293a5025e0b6402d81430c861ffc3fd88530f1a1dd43b48cc1044606ec1328bba809b0a24129823d0c2e024402682b716262ec456d8bdb17da050caf096a52a552c4e30b8725274a41bc3ff80bf1072598c5e8404d8c2e08f431b804d17622b6c5ed814322b5013639293a5091a0132133c6fd2636094c52c85a718722eb456b8bd9178a12e439282d90286190c1339345254a30fc5f486ef8d1e4432133ca59175a1bf498d825317b22b5c0a185b31856016c01085b10b5e2c4c11e82fb1486099c2278c0c84cf04bc5ec864314b22eb416c872509722f1414487050b4e1c2c3778c3f056e2fa405f93bb03d254ac13394d3186e1e242698c35106a11f41e28669297a2e8a9bacc8318494ae624596eca2d30934b50514989f213fc2e040a7814e2b5a8a3d143146e0a3c5dd514385420a2c51d508783e60a04b188282814f029c5fd505d81a205fa828c12100e1330615b8bce996f0ef421b426783d21ffc3fd878d0f2654ac0d78266990729646414cb18e0a1bf425486290db52fc6b748bf1179d329e2b7859c846b04ec09f8234994b15e47554c9da74e19aa377c2af0ddd320e56981d717511bbe24786150dde134a63fd5370d1e0a7463ec8450d691e66a88829d017e1e6263dc5330ab531ce2b7859e98e316ecae0442982621cb4123844509ae10a43ff4c6da0ba0f6c8284c658022015a51ec2af1479318e3bd8c0f182e11046064c5d814a59a262dd62505a110a641c84290c1e53aa5d1c60f0c192ce6597850a91c72384471850a965f0c3c1858432964f02cc11d92d7164b04fc187860b0a152c6e47e88ff0a1523e647b88f90a152c4e47688ef0a1529662da93bc94a316f42df870b17e5293e0798056914b1bf438580ad0cfe17fc21b48a1848e5942214c645014a1c1438587e90f1a10a2428c24d159120f610a9128906f083486047878f0631442218c448f07113c2238c408ef71dec223843f18791dee61a844d18891dae2a4854f15b91d1609e813b21891ba638287110dfa58acb474429885252841d681e70c1919be1de93648cd719bc374866a8d271b5c31b42558042) (q (ReplayFast.packedGroup 6 0x5844152828f17c9584651f828d14e557ae14782a517cd0586393816105e5356614c8d58abb31c4c38895cb810a0f3aae0c00f00ad416e38987112c91363682d83e7209d36166d18d8d1b0a363a6d1d6b10732368aad6c72b05e555f61cb8dc28ba71cac2e9552b868e0d348d35507a8b24c4aa81d18f23aa197c8ec4d85872e3612a7dc131262b1cb426b931529b953d639585cea0bb4ed482e9380a9a735cc0af8caaa98305a402881a68ecb022c20d46b78eca1ada664d4cf096114c60678cc8804b14c401246698c2619a2a5fc521291d52f63c295e0967319bc59c48e7888a190447354b78e4a1114b238f54a95707f428292aaa953046409080412555505ea0b9610a2871c4c38885790306450c01b812a84d35844089c11304d151f624e86da8cd7184c225848b295905860b0866aa8f70584b485441827a068aa1ec68f0e36190ca14c1e9101a1e54a885417a8f61e2a9dec295052e2a329ddc56f0b354ee612688d2a74f04c426b53878b32142a91fd23f002d4dee3928641088a4e1a9bac643048e3362976c7272cdd4b0e252944ca45712f491552b1ac4a0b2a952c12d05423362942c08108294a0614b8a72987f271c61f89b6a4d71c14385970ea4cb0d0cb685205a40a483c1a191fea4bb1b4c26d41e383e20b2a012c02503c5496614a8d56a4ab1b4cacc52438a42166a91fc7130e22020c8b9522b8c821854a9b88350cc945b60b68040a2b701841d28070a2a71cac1775143807632fa886d44106a536f60f48d448b8313f428185c09abf1c9c1774a87950e357c14e8dbca187120c6cc5087a97e38fa735d22b0b8e48a2664ccc908f5381e25e94a897432e848124d818c0207f26b0c061071129a65348ceb1ac20a545444cdb8e4a1c9c6dc4cd98e4e5a72664c479078212d2662c3bf086d330693585cb0b924a0265fc579030532d6241848d1bc532c626d83aa994714ec19a4c5789da315a64dcb2f29f529fe14582a1054629fa53cd5eb1b0229e41578cd897a318045e84c7b827a069a639cc7b189731cc6258445134931ee63d8a109897113c6394c45988a312c22384411b0d320e6e681d9192d31fe22784451b8d2afe2218abe98f727fc22189b098e727e422389a8971b01fc5c64c5789de170261fc39313352e365c6951698771c1438585050c1a0f0c00b4b8d8a0a07f253dcdab1b7a33a4a4e8a8694d329ec534828f19b529ee150828b14f52bde38987050e221bf461f4ae58aee0daa4c2d255250a0d0c93247cf930a21ec150892a86f30c9c1bc87d10f9e1fa43fd95cb2cd129463898711085700c4017812a83831c4c38881bf03825b32133c7130e221594b8e92ec83cb021c13781f88377013401086fd03ca0b8c0ed81df14a216fc2da805f0e8a581cb2181bb26da099c038842b170a137c2da81db03be16fc5ba8b59064e111c7ca925888571c4c3858811079200c400b4267804201342da81df03b62d642df806f18ae2e142238266822b190419381150855294602681e503a25bfa2e6c44f2df1079602680210dfa07942e685bf0b6a2944b22960718f6590ca78804d2d6e0084639962d15ca293e2a78b468b9b1bf40f294f10b991ba60188a4e8b9b00840f2804d0e261c4437e85cd18064c6c17d80b709be01b4639812b2cfa09cc2b245cda83a079601081e50b8631ec02681dd0dd216fc02f87452c8a590c0dd96b7167e2d142a485cd0b0653d403787e48b9b1c4c2d394c10b9a04bc5a18a2528e22042572c1dd0b865adc59f8b430a920c9c88146e98042170c63d804d03ba074c37e85a72d965ae46018af915ea0e6498d8253089e08f45729639031653d465290968d2315e40bf41e5809a079434885bf2c0e5914b5b870b009a590c0108c7b168e36e42a78c3b22491a460108c7b009a1a4466486fd18064c6c05b825305f60134b5d80210e26169c392844f0dd22bdc46388c916460b643218c7f0b6e0184afa971527d651c42ce8b8d145e0adc52c8b3498ff169c385960728da2bdc5ba8b8514762c8a348cb93039e330a0f2c0210b6215842da85b3009a1bf438581e52dee4c6ca2e825302a2328c19c80b7190651b43488b77039e445465a8cc496ef2e542218b868d231ba48888b7707262e520f2c5b10b661bf438581e526361a445b8c3392d111a4637e931b04a651742d885b50b66013419a80b719062dc43488c7f088a1ba45a64b7196e2111cb0f4b71809a2dc42278b83039e32fa5b8c6e922222dc41c98b82990716bc2da804d0e261c442ed806f00da59f4095827302f931fe5ab81cf193d1a465a981cf193507962da85b3009a5bccb7c844f03ca44442d785b50d22013262ec03b02551a462ed971483cb5be40f281cf0d2131660e78c8c98af1c2cb03946c9897364421f8dae988b36d46c4844d1b5130fe9c28150987751b461bcc351cd6110c7014c35889e11146f84c318c8231fa615c19722d91a463488c8e9823111405288a497fb141c1e94bf3882e107c2ff863497e30c3c184841497a32c9420d4bbb802a004c0fb93ac976b366c6ca83931b052ebe870818721212e96b11810097470a7c68544a7894e549a5d0c60f0cd52c4e050823a94b312e4b2a95ec91cf4dec26b48d589023412452c48301824ac2429c14d0475186e24790c32a0d15962bc817c89d700846394329872a3852133cc731ab9) (ReplayFast.packedGroup 6 0x194c21c50b984ea531280dd01b041a42e20e3c5b525965dd40e3578589ee13bc2b057838c0a07eabc0d50f0ac137ae6f5970319e618546f4577faefe27cc50c861712915dfeb8189f10c2a24dab3fd67f25955df6031931f25955c0e30997028c07181c3018716aef7193c38b860708755de67108d010c2a387abbbc06325795dd60318180a89f371470483271c2d4a8e38d868f289e4a8c35a47db8fb61ec2bb9c5fd0bf61c5abb8c69d050d4f6e39b92fc9eb7016c9ed4f579eb63d5c095548ba8061cf41d4948b2e99541e39581310732541abb7c6490c8e142a9c3c591270d5db639b93d50c8e18943405211a41648441f391feaed7195cb64576984ae4a1a968c64b0cfd3ade75b92d119995d9e39e85eeaecb0e442f757638c5a515abb0c59727bd5d7e1b2838e8de71cbc36d45d58de61752baec2c328b95d561d3806100e20e9c030935d0b664aec263873100864a9c2f685ef06421634ab98537253a4aa4baa813502555d6e3129456aeb30404babc04302695d56218833aaea7192c21c57518e7e16cc1d38061254e17b430f92baae9f0f2c23d47598a3220142fb8758ae9b017c96f574b89ee0ce2ba4d09f215e055c8364b7f96fe2d42ba3c53f0e2d5d16b09855a905354d44145743888e208aba0d52d002d5a262a48b0ea8a7514c11d5491883e524420b48299b260a2c6b548238b521c8c2a485d5104620a43f487d5022959d62ff83cc97b32f64b449674ae7f13f419c573dae762efc5fa82a318315ceeb9d8cdf054e33f2b9dc29f055a364ab9cc43f13e146c627c8338a35b46c48d691df07fe40d2a55c4ed09ee1672a0bc13f015202aca554b7f970215245bf51cfa39e46bc1f49036a39b46b48e683e9206908962b8859c8213042c084941682271e8c3cf878d0f26044c11257378e0a1be42f456c9816652bc96b955b2d915cd637c87030cfd516639381312626113ca2c57338e0a1be42f657318ab2155c34b572f815608ea0dbc1b729b90e861d08ef6ae5b1ce426f502b8a6e157a512ca1d145e076451240e381be038c8155407a80e3ff2b93c30b2e4d5cae5958a27051e2cea543ca2516960a745944a7994f22a1ab8fc1bf2d213706394871f1b812b06246847f1581246e4ca891aac774aac9f555ad95f207645a4529181064a42a04c13128111f9e23f87e6a54359f4950555d8af258ea8ebc58323ad32de3278cb699b71c8c66d54358b5a50d21e4c64f0791128634d84a08cdf193c337516f8cae45baaadc5430299535e15e94d69be708fcaae4def898e556a6a3d71f1bde37fc21e8df29a5b5b8c6a38d2d1b3d351e12282511a8d34b61248d2c9a7f01bcb954b77ab5a34fc12482511a55203e29e880e96a72ddc5a94d3f9a7e09146c843818702581a6dcc5d91b715caea0c8056ae5307840ec8aecae4f14ec285515982a605648ac45298a5238c2b92d5030cc2198c8f148e3a51258e4471572380de17aab36d6f32cda499ab90d6df21d537beb8f844b1bdd5c7e6f28de9088a3782a98c6952a612f66b3a83f307ea40e25d6cbd902862eb2b8dc06f03555c463b787a2adbf5c44b6f45778aee0d9ab8ad14717ed5c460cc818f1fb55b7eb6f8fe0adff4454854528fadfe4a3c1c98e10ae1f021c06b570da4620d3490c525b86820d3c1a5925aae171cb45a4570590aa0fac1fa83db20bd5c0628d859eacc7476c8ef91d322fe4b0481a4ca1acc65c0465081d51b1d5c060eb81e119095bfe9478e34995b075465656fb867e0d3491253d9807a11bc06b433186621eb2311c519003a0ffc9ec8622ad9b5b347ca51b1a36240e41fc902ca3630ff41fd91b0997b07540f08cbcade3379c0eb8c98addb091c58e45d3825a174a598c0c1017e2cc28a6d20f02aa45324cac99503aa078466155ad96762d6c1238b169237246c5a245d38ba656b2b75d46d16ed58ee29e963aadd33054609839718155b9e59d884916ad5b8e5b58b3d048e2c62b6fc1910332422ab66cb672d970e5c5af56bb968a28b41528adaad632cec56882a5144d503e2e9940ead4b04c40978a249cbb153c2a68e5caafb55f46e645d3a7ea174aabdc02d2af549e61ef83f124f12fa65fd8a43051e2fa2b50caf1168207645bf4bd384a209245e9569d80ee0fa46b156958a2e144c89756918a7a0532b44d1d907fe40cab3ad1b123560fdc816566f8bea1882577c1d115dd59b65da81d12e0159ae6f38dd3072e3792b34c447089a278a0b0c54b02c136e6299851b0abd26566dc81d7191d246e5c981d915e9242eb34891b132a075c485491b83c2075448d56699192226c0ec88ac9bdf11046f7566395d62cec0ec8b58acb72d14516828f166522a645c88c31196112c45453c9938a0e644e448a99172230c4558861279222a25a9cb5b16ae11145a94b7796ee111c2278b82acb316dc98c8d60acab112c4cf565396a22d5c2468a26ac93230c1cc88c6ac8f2d6c5a8844b16ad59162a7854d1c7548fe09f923eac8700741ff934ea3af145c99851bda3ae46d48ea91c3237a171478d5639ac7246e6b2191b9068246bab21c349069e469ab1cd1b523560d0c8ea56378b8a3732944d289214158ceb3e804c97cb2f945408bf50532355ab18d6312a5646bc19f91b8ac6346a48d98343238d4a2694490b0a82336746cd83991b054fee39593fb282158462418e1897cb))))) (q (q (q (ReplayFast.packedGroup 6 0x12e423183b50a160d643e4c5fb024610da231c30d0bfe118c28584dd138910c600184b907221494290851d0bce10c43e48f7b1f060d442e284df1bf91f2600185250a4210c428e84b907225e7c7988dcb0b8a13747e2846307b63ee2218cf851f8e0f6c1f68fbb08c63f321e2c00309720e4421883c50a4a1f24231838309ba3e3c6e543c580060e4421885ff0e162cbc2db85bb078a142a3e4c0030a4a14743f687c91ee63dec7c183510b8a4b823e4d79f0f925e5c76c47c98f921f643fb8ef48fdb000c2908efa88631c2c219843707063c321e2c39109be16cc25c8492876b12e41c884df13890d6634f87172576193c1b1850a80070f141c884df072210c41e28fa3076a1ccc39c80031e0212fc1ac8e090fda39f49698f8e876b0ed41908e49078a10c472184972d2d390e1c883b50862392437d8b2f1d220f1439e87390ab6390a748c4f909fa0ccc9354e43876a0f1439e843107223c040018e490dfa1ce47488e431b893a461eb8e91070e0ccc18e855b1cf939261e284bd1c923dfc39c8e289eff0e4426f83c49c930f141c884df1e023e643098f7f078a10c41da84bf097a1ccc724838b1d233edc7484f99878a10c41c88f991f47125c26c4f99897a385a7bfc3c50722548a7bbc0cf002d3a4674883f307de0f747bf84631eed3a467bd83e707f23ec42318fc09cfb3a447e243c5876a12fc25c83c51bb239f41908f8e9cfb12e425f83c51bb239f41da8f989cfb0ce41e2c431076a12e41c88e7d061e1f5c1e28fa3134e31c493583332683142c1b18e4ca4d731c41c3838d06c60484a62850a9f4739f421887d707760ed47d1831d1f1f49ac7bd833f1f1d49ae1a2834b1edd3e8e73e84310fae0f1418783b509720ccc7d18363138a142a7d1c7d71cfa10c41dd83b5063a390c1c883b51c9a16cc2144e7d9cfa1f5a7ccc5370642390a786c119024256cc23d4e7d88620e442198e7d0e161c141c19521086d39f6056839108660ccc1858431076a12e421b87030c9e0e1495d83630a160c844d38e43072210cc19983b5086e192c2b0438582360e1423d4431897210c473e4433886a10cc090870b07193b8e25d84b9097a39843859364886310c4767c4bd0976388a218c43126ca0e4437d84de886310c47448ebd09760e4422886fd0e721cf426c84011b920ed425f84bb0722390c2ad8537071a3832721c0031c851146a448e8888630e447808e891d7a12dc26f86fd0e021ce439984d9010a114425983cf07a60e2c1c684ff08624a740954e439f8a0d2c7c14451897e12ec2288e429d7b12fc25d80611c193a461f98f829d1312e473ec4bb1c59393603092ba9c971a6c23d4ddf870e0e2438294929bbb11cc23a870529311fbe06a943288a312fc25d84508fdb37743098dde8d4749ac1c3469f8d3e1a8c28547df9f320cfc7c147dd80c20e323ebc4bd097238922e5c03d06d91446385838308751436030937289274f244d344578a6a193c28544519c96184c72640039e02000c2e2845106a212fc25c839b0fba1fbc22b44519e0211441ac8f7a88a314441a687de86c315cc285400380060d661da832080073a4476780031e0214442288fc680070d6478080031db215cc1b0801b0a2212fc25c8ebd1cfa172c1cd87d90f5e0c4c3f683e72ae23b8a1b0cf010a22114425f84b9062e1ebc3ec850d0735000e28884bf0972124c0cf8003062e1eb43d787b90fb20d841cd85cb1e19000e25f84bb0972000c1ad8ebd0f92172c3ec839a89271444744801b09261f1c18b4359876a3c0425f84b906b21f5c1ce4e8988a23a223ebc51108a212fc25d87d70fb21ee43d783170006006c1ad93410b3e3e8c74493f92eaa4c829a0c5731f450d66780851108a20ed425f84bb0972168c2d085670ae6170c1cd87d70f720d647d14361897e12ec016856d06c13ba627b859e9d230ed41a6835106423dea1dac3b51d22147c77a83511dd14b8625f84b92f2e0e6c79cc7d90f913a4674883b51e721714291851f07223cc279cc5231df5204e3f7881288af197425e84b908ad3cc625f84b926813bbe24d84d89d230ed428f85231f9e0e442f58f3918eb17246e643b5876a3b3a3fbc4bf097217141cd47ed86260fe4777450d8b963cc21dacf010d5a0ed428687df9dd2114625e84b907e6197418987ed08a1124e25f84bb2f290ed678086ad0769114e202938c876b14341da87ad06260fcc77443b58fbe114c1f383b488a75e843dc979709e2143474884930626114c3d9449387ae0fcc1fc8fc11f6231d47d144538fee1fbc25e84b908a6124c7e08fb11f46101463a4e91af4212fc25c8e9125c21ebc3ec839b0b923af2249c4bb0972124abd0d7a11de90ed625d84bd0bea0ed2bd0c51b1df55e7e1a6834b1f895e767c183511ef51ab63568eceaf3700d400b46ad86963ba2249c6ad09251ef63f787bcaf3300bc01a92baaf2f12fc25d856906b15e56015835aaf2714dc19d85612f23192c9b253419b9a370c6e5873d26815d362fc81eca917119c1e983cf0c9e51b29ffc13127fd50c616f864d0e2d4bf62c794309a7f1cf4a0183a92e9a522c97e92a72c1a34fc2ba85a29d8300fc760578f815a4faabc6c4312be94b2e1d3805f2f124b2abc5c5590aae142a804c021254d401e803900906864032bc4c54306715e1eb4790aaaeeb40941a496d0a98b) (ReplayFast.packedGroup 6 0x154034804f01fa03cc2d0812b0fee158c05480ab106a13ec28084f30a0a14240e58eab0cd120d600b9741027a13f428184f50a0e19a660188e2879f140c27a859a86535064a0e84d90cd2280c1e783292842129418f84df0dfa4cdc777972d00e220d402e80610fee20fca2080c494071404279859a907f158cacc80fb2c3e32845ec883e879f507426c84a528325cb4334831f09be1bf47778563106a0f3a41fcca11ba637ac8dd4835ab5e5594030838d09da0cea334c4df0dfa13642528eef2e5a19a441a941d0ac60c7c1e7c38b066e0f3a334c4d9094a137c37e941d1dde5cb4a0c883f1d820e2c19b8637063e158c8de8cc11c7a38ec70e86691b9920fe0d383299dde0ca441ad15b29020da2411c4f709de156a194d41d09b2506425284df0e021bf499b8eef2e5a13041c58563066e168418f8329106a0f3e1e78dc71b9e11046e243cf907e2aea194c3370b420c7c19483cd079e13fc2ff800d010a020402f817f1046280cb1881891855208e6c18dc519062f62194c5a1104603ec1948dc71b9e37146048dcd1b921104b5f83af24e90ca655d8a03107e5c4c194970d1c7a0a9c6ce483f887e11347144329ae265c341948395054e3652411c83f0b422aec4118a03983630943bd8a029577385c70f8e1d1c12111c501c3952e25208e3788197104638bc71d8e111c4e0ebc226832724bd208e2c28e2b1c7e3854194843f104520fe2d08dc5181237346e885850de120d6805900d200e58dc80747f7866e0cec1c584f706d91fb62da8716843309341518615043102be16f80af22e6193411b47d7a8e203fa0b0c1e102c11f269d685e88f031cdc2f646f5ac2a03bc97146f18de2419492883e924e91bc663683f507be4922376c0ab05be1c5c11d827b2bfd1ab62d697088d47113c392854f0492050cb28964d106a042cb46462f848a050c89b40e381c63f5c0708ff28bf72a84710848f1c3517262f0807088e3033c046426988e211ac20b4217848607a4347861504d21e0410b457b84b602ea288c73f0bd1042612181e9021109a63c4879304d113760f49511012252f43cb4493aab6019cbc44463891e04bca5644338c5e189c285443185c216f438b43c580aa0412179d3ad0bdd044609794048007044400185252ad20bca088c111097e12ec35683c51bad0bce1c884d905e50f161c882f3078a000c7d1972d0c6d0f1639984dc870b034c7bb42f3897212fc0888dd905e61ab21c1c2bf28b90d8e27f863a807300e41b542f385e60c821acc0cb02010bce001851d0a4a13b408884bf0972376419c84628223044428882f30972372a088c3590df60e0c597839105e604441b186fd09723a441c2849326810e161ac86fb070604441b1800328761cdc398863287071f5c179c11107223e8c1ac87330e721fb2088c36306b21bec1c88111047a0bcc1e28ece85e712e425d8359022212f4730823d0df6000c05693652a8602ea088ce891d9e0d6439e84bb022237e41ac87330e7a0e0c32d836300060e44288863305e63e3c21883330ab50bce20684d8822312ec6e4839106b21d04399873d0706196c37e80030c1e1bd425d81110dda14442a48667107e1ea475e8d990f924aec179855b2aca17247e7438386c60d641c88e89070608f41c286fb078b02b426c80bb08a64d921c2c4bb097a12e473087391cc50e0e1c183590e021bf437c8003097612dc25c8e6f259e19e46fb8f5d06a23d621c1c35909761ce4718436386b20e143a087330e720e0c00186010df6183c37884bb02221bb425e839106c639946d98e6309b211f421983c5047a091ca168d52886712ec25e828905520a4455d92951af90f1635a94431abd0e1625c838309760e441ac86fd000617fc25e8e6109fe018495d93190df60e44828843687070e141ac86f9000617fc1c1847702321bec25e84b9086e38921c2c39109b20e0e1c184970cde1f5a1c1c3630fae0d6400186c90e7218da1b1c359000617fc37d936486b3000c1c894890fee0d642ff85fb06c60e0c78684368707000c2ff84b71dc60ed21b1c00306b217fc3fb84b707220ed41c1843286b3522425c83590a22372a1acc3910fee0d641c29489078a12dc25c836313d20eec21984932f264c5a1c2c30f061a0c2c351436398e23a44935869f0a160d8c95d8127070a1c5a1acc3590fee52241e28003097612dc25c8391140a395c5018403081a10cc1998df708621444638850b0af61c0c387864b2e8a4b341b08e4c8af710dc0908123257615ec38b4511800614942884359a9123a243fb9489078a000c25c839106b237746ef85ff077627a46f28e4d000616dcb9394490a231474218435980c20d8c3fb9489000612e41c887c906b217f44e2830d000612e428585251c850d6625b80030fee14441c887c906c60c34a4483c509723924285852506b2386a724d489078a12e427a89e906420d62288c5ff08ee046408e85112ee50d663fb9489000612e41dd8477023214441ac8e438a3a10c46e5435986b21fdea4487d689bb126426e47ed8c6e000a3efc25905f10f1625c84bd2912389403083c4870b1c0c21783848f9316ec199838c88c71f7c1a683471edd11462ff9364878b0f142284431af3e5e721b0c30d0a420d821e2c391078a4aec2188358876b5dcc2ff87c886b30e441c6833325760d8c1868003096e)) (q (ReplayFast.packedGroup 6 0x21400b842b2ce53f3e097848326491d0616d87412692136c92486c50e2d10e60a292e12baa0c2c87d843900da0e9c978973f066e0ce429f92751f9e2cf293ac4f905b61cfc17d871724921b0c3e44fcf828a360c21c814525c207acaad83a91f9e366a924c0ad0e2e20449f5935724ea4bfa7e7d787089e367a21cd0fb028a4b8418585eb0bde511c380843900c23c0403880352ae6261cb1d4439a1f64b842f7873d288e0514aad8b3d176a44520a2d2e1028a10e487d87f787525d9a1c5c3a522b60e2ca17830b25560e9403096a30dfa1c047e793eb0fed0516171814508a64b840f5832521f617bc1c883a7249204c4396940503aa32bc98b8c96a80b2d7c5768b6b169a50d4227969aa72b0a44a4a538dab5a2e6298bc44f0a9e44320a2c43925c24c5c0a2973f270701841d38070828b4b8498b870105c64e0c2f5806d074e0cdc19c88112602069c95096e502894e0eaad81eb25c24c5c2f1807100c20cdc185951705c64e0c97093170bc601c403083372c46414438086fb2baa125405d5383a01e096a98bd72300d21c0437d95d506164c5c780973f066e02b42159341802e02149b2531780d21c0437d830b006a55ccb1d84fd067620442379364a5c307ac18585630a6e4b4cbc290fb067615840308f01074e13d4953870125725e3c98c52b980c201c2924ccab03aa2d9a7eccba915a6075c6124fbb891e04bc9ca435780560d5a7c1c2770d513dee29f864b067533162be8275030507ae0f59248997b5a9c7bd41eba65e07aa236cf831fb107ae23683810e6e0e9c96985e925e20c8419c83371f765cfc036955b2baa0c2c73297910cfe33148b985970d761c5c7598145197a07ac5d64cc5815a5e441eb8cc52ec60eec00b959f004e061493a8ecd026a56741abc01b06ad49d6408871701a24d5a935c3931a494946a3a96dd161111b62369249a65e114a236c73721f611b42f750fb8b66581a236c7372baa14dc9698559067601849668f010c965e440388321008655cc236813525b9406e80d90fa9f0b5e1c1a58f84a42b48545804da3923632841c98da3073232cc0ea8f94a43f231c44c81d91155485658781d915c515be2b785710e2d45d68ba8c02828b2bb40a28ad2a4070034007802ea37b4d0ca2e85a0a37713b4acd517583763c32593c657164d45ce29085ff0c7544c60de946f156d447637d931a846308c4b5450f98d761b0420f50798c9a546a83ac72f0d0d41962b78575281940e61299038a09313bcac55043a1720bd438b50399646574c12d417782ee16e4a064fcf816213140428fcf09bd403e3ce808b25ad00be18580172f3600ba806d0f522360fa4811500b887a4ae2803c72f0c7533163258cc48a1f5a5487c850f21ed1896312862b0a153fce15f82f69f9f1bec21b4fcda90e3f3482183f320913f361fa83f7243d35961578d649f8f1bf4a064e6ba34639aa5c2cb8515e607645a14b9b877e106a591cb0f17362cd45cc821716453f16225843d170d3f068fe83dd24053eee29f864b06693ee600d83169f6f44bc0aa90809b5b193411d4cbdaf0e3e141ed83ed07e632f40aa911d2256161c8984cbda10641e42c3907c991732f464581d71b593ec639b82f29f4714c42584f998312006cac14f5d8aea3d727c7c19d264d3e1683a815521ed3e0e0aa8fec8073018401c402f805e4aea7bfc5130a5a52327bdd07102aa43527bbc5eb0376168c39885ee9ee71bec38585ee84bf165c0d241ef84be07bc0b24f6f86161f5a7aecab702fa00dc0e54f598da6490a798c15922493c3602f81ca9e0301842d983a725753bee32584369deb14e476c4eef8aea067ca6c4ee38e624f7a527c549149d3b66055931e9d9f0a24b1f938321611e7632b879c9d7b0a5c0f494b52a0a5282748c0f509613a261b683691dad00a60d680289cfb1564bb743699d824f841b44e6f89f213c42ad4e658c9a5da272bc489292d1f7e39d87de86c713bc1b14e49881a1a4a52dca5b14fe4ef45384e43853a334a715c51b0bc2166a713c4f909e2158270ac2c105f538460f491e49bbf1314a304ddd89e2166a6ecc26f040119b68b0917504be460a1c5c0352a460e2a2eac7230f461e9441c88250baa19b26ebc1e12a0d36ce1f883ef207131be39080c1091231ba608c7251821367610690b29b2b52ac2ae4d7d9d26285650a8f029aa71cd415b82fa995b017c86292bd0b7a4c7a415c4ed09f218ea3c8c7911055085e14b821698bb05ec01b8c5c990f11941e64c83aef25c0cb8c4c6d9312261c00b4c2b80f25d32317c1d50c5d2ff690e9215068e484a55dc50309ea168a229c439167a321c0eb8d9c88735ca46568b6881e7136421c80f909823bbc26f86fb0e02114c079457b83323f7a21cc57b1dde136425284df0df603cc3809337283a5cb4a0c84c1015a0c7c5978437087220fc09595f500d2017c55d8bf7184a2ea460e81d90c6e2f6255dc5a125425d2ca6f48e3827a4a84474466980e2048405d457b9dde136425284df0df603cc99b972d284219a42bd805520a115ee59784370af620fe0448bfd28e115ee02a80ff05725b242bd4835879e31ea334c0551dde136426f86fb01e61c04260845381de414421b84950a0e114a24acb2f086e04ac04095168653125402440f389be1c0437e84d9094a4cdca0e8eef2e5a5064260831f0652) (q (ReplayFast.packedGroup 6 0x192c59743e7a4e249341f3927e98d30c2c1878cca973b0c3c224844d087e28445ccd79113f12e3e184830f24e249341f49060915b22b444b4b8b8b660e1a5c2c0cb29492c8e098829129d91b9603386e495bb4a5417d48ad913e0a7c45647c989da13e42ab87c894ff02fc0978725088a57b43ff87fb0ffa20e43c993232622039c102820d29d51fc634693f10e36184c3f88c7c94df095c9fe4a4facae4392428cacf10a22b7a519c2a914b528ae52d8a7f19b9265639f82532635245eb238909172a11345be4909889e11245c04899852219aa400d41529460cda104c209204e082c80a42098412085486347d1a946581c0e547c38d9a1b0438b47bf999212d2017c7bf282a4d4c059810b005e5e249f0880f09265754185843705c204ac042803b2e811efe01794a32c0e3c323bed0e902aa41ca29fc60307a510e61268ae2878f17b42f78537277d0e2e126965c86a70ae49ee41eba7e6289a0a2c3a70bd5042e29f86570675031e361959e805f07acaad95d50616051421c83c7005e0d4c06387bf0fa2042c484838b191d042e030877d2ba6245c6638c690216320410b87c318ed1f468ba877d1762077466147bf818e325c1a9802f25c2556c3df40c78872114c01781cf03ae0d4c1e380610872556caea830b0efa031c6278a0b2ba6042c7398d251afe085c6aa87c38156094c88e8238818f00bc0e781d706a610e4970955b018e30543dfc44f2f0d186e0a1914e818f00bc0eb8353078e018421c95d506162724085861b2ba61c94aea832500a2031c03883910f7e4c5c0978aa88f7f38146b48cfb0ec22a6230dd5d305b600bc0eb8353078e018421c955b2baa0c2c9c58017255604ac043861b1c0a35a467d82171a7a1d0612993aa8c370b6caea83c700c204ac05e95d306a61c9401781d70872113c3a08043155238f46ba829d0c351d06392955b2baa0c94038874107220cec98b879d025e29bc351c6430d450d4e21c81eb1c7607ac01781d7195d042e16d82b305f64a6cb1a402f887207ac0858b8f0872042c3e883c7005e0e943e1955b03d645d4037839100c257541a9880116d20b6caea8325149e074c44c87bf1439200616d8325112a2b745278a1b0f7f0ad406487be8fa31f445ac47c397262bd40e98ada86a7556c0f58439021645d41e3802f00de0e440308b690e4a113caea83250616152452783530f862004267847d132a286c0e98a1c932b0b6c9a285a1132a0464a388c5d14434a8444a4995a5c60402085c3c7005e0dec1d2806f0722018421c814503d6042c59b84532ab6575419295d3018e2d345918a21145a28c450e8a1f144628cc39489950a9216ac915825322de28aa510cb8514422e525c2c7230a92293c57a8b9716662c342d5821724562c845c1825322dd293e0978a4e9647574c81c8cc116461bec9434b3781a245b2527c7290a92113c88640c785b6003c15f80c70f7f4b8c7b7410b878e00bc1d2806f0722018421c81eb2ab60c94185810b0f7e0b6cae98811106a0e14a388017019a021c3ce8b23149e26545ae8b03144e1d845954a4f972a2bd45908b97145a2e2c5998b0d05b216ac25d943c932b26545188a21966e342c3b08b9c932b1ca42a4844f221a04bc50f87c1944628cc10b8a208f7f0f1c01783a500de0e4421c814503d60c941858ca1271a487c527891b19b6113c88683532d4a1f0ca38943f0202200423e84ce82170f1c01783a500de0e440308439028a07acaea832506160cec5a984fd25561d049c68b851236336c6508641149e44341a9810b0f7d1d0627b84ed05b6574c095859b2602069a017c3c700c210e40a292e103d60c2c0388741067613dc27e853b005e4aec90180a90f82328416d93eb26311f0627e84f700c201c41b6963b05b63accad48ae9271a293c0d78f188e830f1c03080710872051497081eb2ab60c2c05687410df61c2c38786572576480c40887c1132a45d417d80f127f12e3e57c8b9903a62b7a4cac06100e214346498995019a035400b85032631265626f957f198226544658b9516922be451893eb07320becae9915f025e2e3c1448b9d0b8e53b2660cb4720724c6a649d573034258ec17d921e932b1524660915f089e2bd23e0cca116b22d6c58b96b905f62b4415995d316062cac10b8b5c8e830f1c21c95d506161f043a047d1ad722b423e0c453169a018416d80ad00e210ac99b964926811d0605683c700c201c421c92e103d65754185874105b610ac9b28085002e231c45788cb113215248b8461b825e186a3a0c43908a50f1e21c814525c207acaad832506165cfc19b833909da14fc3a0806d2a2e0f1c4ca8ca1168e2ba49c68b3f072a293ca1a87d10f820d4c2269365077e2d024cad55b03d64b840a28439066e0ce427684f70a7e1d04036806900ba0c2cb9f9517078e049c08d84f92baa4cdc4ca8f85266e02b49b2849501160efc18e863924a25b74aa08c929f0b5b2c7ca4da3872e2d3a649d24124da0ffc82b499597262dcc5ab8b9515ea15241ca81d322aa2b6c0c195d305662e5c58680c529f20abc91443c7878e445499b93652f0e536c1df831d1f0a5bc42258dca878f324c6d1899509b203cc9b284df078e0efc39984b29b4732842a784c9089e368c9344c939b7e075c6494741867214fc19b96072e7e10e4aea830b08a61d0416d80ad26ca) (ReplayFast.packedGroup 6 0x10848904a038616441a3f6c7ed06120c2c18690ef21fa423c7f285192c521eb495a935f13cf062485247ed89e61404184830d061e108487991091fd2424c28c87712c52447c3d686d90fc74ad4ab6935e8fc31d9c4e047cb86160c3c8f6842123d51bbe497828908fa141427980fb094a127c2548a8b0c6a183c3778767140227e44fa871f14de1a344ae86b5108a1e4ca5a8977056a323c11f95c68ddf141400a86ee8ecf0c2c18790bf084242ea377ca6f03f90cae1eb801506120c3c19596172e090cae1eb850509e60caa30ec0571ab91546b5790aa89c311f4184830f096621fc4e189d3083604b40609455011e51e21dcc11f0e2d04e666683b9027243442708309061e3dd449b44e181720c2418784e1171e0f941fd9244827304e42a88a030aa20ee405c8a8b126d04e609c8551999a434209cc1390aa10bfe98f9786827304e4187911b0bf20bfa2a8d0ab21ca0d5c0c284f30a020654377912689c30c24186830f209a105c82a905920c2116c1f089e6877333340f390d10772439405c926e87730c3c88d85f9199a434409c83b905fe44a41068fc685ff392c1859101061a442c18490f506ae061428284f30a020bfc71586d7204618d433d912509c2144c295861d0f5a1ebc3b387490ad21544adf91268773392c187911b061a442c775830921ea0d5c0c2850509e600442808ee7224634fc1dc89e70fc21f8c20a87cb224e55bc9ad86d5212a19cc33c859d1f1e42e43f64e2b882238aa666cccd1f7241ee855815320f53ee6666835727a2059c0ed90aa999b42ac666835709f6086c10e8fb902ce077c464931f27893ee6949907a999b079c466938f114d1f1e19f83731f721f1c6664905848a24128a7c0c904fd3376911834324610d5e1ab914f133613cc18484fb06160c3c86884e10ac202e433d900d151626f21abc99b06120c2c1ab8cdd2c713816b89833f069a498a66ec99b06ae0c2c8da84f309f60c342b0855f18ee3c044e08327136d1386880834322490d5e1ab830d22150d5e11e8cdd229e13844cd85010616440419f91111c0a455403783571fd5455672590e4a29f0c2487a4cdd851233723a7cc6913811386891899b0a020c24185830d061e43d4885911b22024e2419f911100de3fac00d802b008e1d3c3aa87b90f6e1384b1449e7861a0c3c4f38cc7170a11cc4f986f909b6324a88ec09d082d4456a0e84b094671f7c6474a2b946628aa863d32f191d419e05c841a940702e4501505786120c3c2528414a07318d4a8a863a914b1c7c452501584ae07f2270c4e100560d74a778373224638148884fc78172408a66ec2f719b9392e00a8309061e0f5c9c4900d013e03ec8914e2b802a585a702c5192252145c2899127224a1b4c7154d7589e614040c295ab1ab934fe186830f2216116c88d4cdd85ca323a664c8bf064e22da653c41b0dae105a632c5ab0b52244463e89b6965f18fc3208b2f13812e2e97b831895bb14042cf4a0386120c3c1f5925313e3419c1f4927693db151c2f4498989ba26da4b7ccbd2e9123be00894d7282e539a45dc30d061e392a449c0fb08351186211846089bb0c2c1868b8a87470c2c18685b307460e1a0e1c5b51a7d059e0e188ef02ce26220e2c8751126085c43841678a0a00540e2816703fe017c17084f300220c2427d830d061e4cbc7ca8635263e4f1486281cb02ba1bf4388870505f64c6c144823d016e02e4095841b01ae5dfc239847d09ba27b468544ddac120c2418596d1203640941a188bb12de254443d84dd136527b64368949254624920e2c1c5281a017c0e58a0309f64c7c1298f9504da0bda46eccaf19ba224a0e2c6fd26360bec0e280b70381071663281c4917722ec4f6854b13e1071602f81c50dfa4c6c2da84f3194e13ec950931f04362372501c0110a020b3c0c08fc705f523be0e1805f002a00442808309061a0c3c4c493432ba6332415b8181281a280c56e8cc7093a11ec36b809f2d0a4a84b19939311dd2b769a182b700221404ae98181281a1c4402f94390e6a4c6c170801509f6035cb45812a94074d0c15b80110a02574c0c0940309e6167a24cc499198d08b615593508387323c02f8011045a5424284822d03862e149a2850509e600442808309061e4c7431a8a03056a0604a01940d1c0a06ec20e977f1ae9280e02f8011045a542428084fb05f60bdc37e932d281a2b740c0422d89f63fcc12990148387070c02a83831405070e81c805f0022140427d9509038650340c082b515ba4cb417b41c38e161bf4388870526360bec11680f5038540e602f801109f6405498f9508a02b017ca8686fd263e072a56ec2b515b9280e15f9345140606aa7ddc22f263d237612988dc9f2b094c055911d046d3e1612980ab29753dbe2cf92a09e331cd498d4e739972255271ec2c12691285e71e8a110e52285a71ec7230e4a2832702c4f30022140415a82bf01ee06042ce92a111d535fe161937e9aeb0c24186830f235a47048ef91d108b6279a66eccdd14253556186830f294a11cc08d8705257933762418a089993004428087050d3a060495e4cc7861a0c3c9f44cc18d1e3eea657ccaf0912123c5024caf911612044434c939926124424789ea9927220c245888a8937126c5c24c8f802a00446364c818c5a2fc263ec5bf06160c34033838e87cf0c2418783e698ef)))) (q (q (ReplayFast.packedGroup 6 0xc2418782190dde065ca89888b0ece105420b878b0c1e023c4a08a13055e0594506832b11ba28140738763109a1dcc86340e78e6e039c5588c8e86571bbc03c81972a261d9c3c58a130432222c4a082af061e0c2420b808f082a183c2828015061a1fbc4bd81ff271e25940f495110f2e1e14af08241118905963778079032e544c3b3878b1426250421f821911160cac25e8505002a0c3418781650e3a11843f7847312f607fc345938f12ca1914a1444618dde01e40cb95130ece1e2c509871d02ca08644458941055e0c3c18484150c1e10fc19584bd11ba2814060868d26ce213442287c508c21da23b3c219002a1bbc03c81972a2627ac3b3878914251d9e3778079032e544c4f58219111600546638a05090e1d9a3c4cc930ecd065e37781970f12271a3c5c07919010cae10c807906120c3418788850656278c20a84170c1e023c49c878913f204bc3c5862d1402123c38f82af2e0e27d43f789772c061e649c781e912b91e2e19589e318e61e2618780790612105428284f32a26589431a432b8432221403c850509e60c3418783d7065627e4a6384db191e544c38c86f90e6604b44ff8473140218cc4fa82a90922184c93c97068ecf027c03c8309061e1376946904f07be491a10cc76709ba01e4a8982190fd91dc60f08848843301e4a8987cb00f2544c26e82188ecf13740cbc789032d137603c8309061e447226ac3d9209501e63b389c700f21d9c6348c73138210f422189a1265e323c37b84d50722137461f46f79256092c45844d588fa323c396813109aa201c3d4892b27fe54e43e784a9136501e6634876718e6270403c878b088626b486387710dee0784458477186160c341c883971ac2267237bc47d05c6500442487cf0ee21bda3c5c76718d231cc27984fb141a26a42af88c506120c2cb1c932f03c2323a3c4c789136211044d04789888e5ce23b3c7890ece01e23c4c9cf18d22704223899a8ee303e4537476780de5cb23afcfc107e60f6c9064753823202ea37bc92b047e25422fcc061071d138663489f889470d4491e443f85a60b640b38918885b06ac0d382b3030505962d485ab13ba31f448c40798ea61d3c0b2899b087e01e425189bc80f3079c4cd843f088e12f423e878b094a125c43f89cf1386274c39c938f2e5a0304346895507220b5c0528645283a5a8c4e589b718ca1c74193876910121bdc3af879f108a1fa43e9842d27ee50d403c85f9021a24440b382a910761dcc07392d501d200646f9432b889226920b2cc6902ca27020cbc4e113fd05960cb87890fc2059443f84a913a505960cb81650f121f8c3b3888b065611144474767832e1e243f086ab07ae1dc43b389ce8fc71f8443f847d093e02744e389c3151603fc38f868d0c1e032435a8973296221123f0c9c7087a26f23b3c505002a1d9c0fe809d14dd1dc628284f30cb611144f5809d0ee11f2e5ce843d1351086610c89ea8f131e243c5c9bd087e266a3c4c4a510fd0cae3ef8c8f054621b20cbc32b0e9e110422387e11342128c0cb89b3055e24aa0cbc32b0e9e05943c487e10cb61414251849713a61e2c0478411032e24bc6478615269a53243e547e1865631a4625478b8a0a13cc3b8c63515151386b3489a4865731a44e0875301b2059400a8309061e13841958771191e0aa415082a5126e027c4a488d92e0a1b4c0d547718a0a00549a687670d6f094c0fe432b89c21d4c0b284a30ee20caa270c75318d205943c4878b0946125c4e789d3138613843078411125e1f7c6478a6f12aa08fc3f144e1892e128c184830f0836023c5198197938603044e9868d01b211f4096872109c21adc0cb8583035623aa3c5c0d90f1626f400a830f07ae1f841ed809f20891fb64f18b9d13491f86184830f07be0fd490b478b86120c2c18792170842484a3c4c30b061e400c21090048ee30aa415089488ea731a44e386ef9382110c4cd432ba692323a0b2cc69065605944de4219888626820b2c50509e61bbc32d816515161b5c31a41658dde03ec0b28885088e21ea0b2c92f08221bbc195821902ca02e4282801503fa1d4c33090b48ea7141400a81fd23ce1f2c121895c82cb0054208850504a63e54b3381651402185486c824f117d086607d808f051211f4647824d0e4e04b417787a30f4e1e143b1821901ce1e2c22287890ee22822377c6ef01721d4a3c5c30d061e4f0c07389770fde27d23c4c28908fa1b44423849d11162814073c12d0182039a3a9c6ef047a14142798a8b0dae18d43a9938f0f1609641448c8f0ee227d4504896129421e243cf87f51076281425288868f1724bc3778a8b0c1e1b5c28284f30c6a1d4c9c7823d0512096464787e10fc628043c594a08fc711f4ae387731096213c3c687a9294220ec4fc84a511091f8623e896b2b8e1dcc4b2884f094a1ea441d88708f1711f43c5882f13a61dce34687210d691dc6186830f0fde127c16547539516141427986d70c6a005480a46ef8656141400a830d061e1bbc3f081fd03fe1fbc0b289ff20f2193453784112a3212c20b2c505002a07fc136825d0fda1b5c715877106120c2c186901d21de43f48478fe5003a00ac2b687e302ca1d4c3b947e38616279a3b8c4f30a020c24186830f084243cc81091091fd2424c1a087710f56447c3f187ac8fdb141400a81ff04da097418787ed1406) (q (ReplayFast.packedGroup 6 0x266c24883271381124603c830b061e497a235c015061a0c3c4b987ef13850bc6178929687cf039c4de82f10a0a13cc0738633139e274c4e1861307ce0ebc3a743e780f20c3c93b42f1802a0c3418787ef12e5071639284ce82c31a7415d9396822b00544e7828920de249415d88d8822309440b04015939e0bc428284f301ce0444319807906160c3c00a8115093626f44e18613092232e4a3989c0822b045443f401585e20454088825d139e039c282801508d6222c44183e7191e07fc4368f95038911ae4e38499170a0bc407389cf06160c3c4de89c30fce270465c846a89330c3418780e7022212ac6bc89cf05e226f44e383e7191e00547c28491939e0bc4235c955042e24ba1f3c68f02622262178c11113a504560738111139e11ac08a82f1053a270c4de87f10e9d0bc608880d901ce0454259846b0a0a13cc073863300f20f9c4f94115822a0bc4345849888d7274c24889bc85e3045423582f10e061266186830f08e611ac26f806f09c111ae06c807900220c3418786f908e60d5c97c84e085e3044416a89cf01ce0c2c186830f05e2529423d847d0e0a17e424c89d3137a26dc38d8613097e4a8c35a815d105e503448885ad0976203465c861c85e30c2c18781190876047426182f108fa11ac38b85a7097704444e780e713a626f44e0871b0c2612f461842f189b6045608880e705e21a2c37c811509330a2414782fb191d04564e780e7138e274c4de812f0cd5044625d8115198e11f445d80bd061e4aa424c89cf00f21adc0218783191e1c9c096828f1ebe044499187a105de09344a046b78976045466384e180f20d5c6ba829921c912ee08a830f255221fa08ac2d5139e13844e184bb0d2a1e243c5839100f20ea44e5899b18ca1adc3f587d5022a1d3a3c5c78909c20e944db4789a8fe13823c1c0112ba6015a35bc72306160c3c632880b0c82190c73989c089c3270c27089cf01ce141400a84f306120c3c4e387670d6e323c4de975d095a18e404f939b0c2e24ba35bc0e70ece1a5425d873105aa273c03c830b061e26f43f389c11972255432182470d6e59742cb828d11d51d9e23f89bc8d6f1c949e687ff0ff620e43b488a10b4e27b230ec64312a9138612e84e1136e12fc50b82d5139e039c03c830b061e26f44e389cb18ca270c3f3847f072e1a544e0966519721fec705895489c301e427980110a020c2c1868c7d1ac2060c1ab806f030a3dba268c4c700c223ba178c30d061e11ec73d847281cf13840738789140e01e4b128a1113621e0c1788167191e247468595d3268a23fc35b888f12fe04bc060848305561a540af879b09a10bc603c835700f213840739625142226c43c1872d274e201c3d481310c3a0bc40ed88cc8c3b2e8c270c7970c3a1d9c2708c6901ce269427984fb117e15843e7878b00f20944a2c8dd703b607544fd88f3122a1cc4bb047cf8a0a00540b38c8f2ba63e5435b81fe8f2f18743b384e118d226943c5895d0c8622fc2a786a30492245497681668f170c341c9839913ae3c044fd47859ea64e9a3b3d62501cd1386270861d81ce5894185830d0c3a0e443c2466587260e644ef461d81ce589433289a90cca039cb1287670c3a2504126864100f2222c3c592a48c3b1d9c33280e70f1201e4282801509e6140418484fb0616059c64787352ba6187442388f90d6e25044458a0512320aac0ff897b01821a540af826b0f2e20e43e987cf017248123e9c23d26351f3e03c8ba10f17153c462476781ce0c24187809d0952105a332c0e700f21c944cd8767274e1ffc41c878b0fa621b43e7860f0cca153c44f47d38e4a04c432080e7049a1f2cb26860f0a9e218c3e7c309061e0274254841c8f1701e439293a7100e1ea43c4878b277224f23c5c079090645a449747678e4a1904073878900f2059c64795d30d6e1e2c9a287cf127a21b449289030ece29623e7c78b0e4a190425e87cf110e219c43a886901861a54149815f04d61e5440685a70b5a17e444047cf92e6270c14a848314fd1ade28280150a020adc82e86b726fd1f2e098824d296d17e6185830d0bf11f1639295ec8f33076c1ab478b85aa0b644834789893a331a38ec2b5229d0e2eb6d909e81cf0e2c28284f30c6a286438e82e300f20c24187835708360614073471d929201e4184830f191e09341ab841b0e3a061414f809d05a247ca1c5c079032e0e2a3c2cd61187d1e0e185830d07220e4c6b089e08ecf0c2c2d585ad128a4d74499438b80f20e2c3b382ad06ad1d9e00885010ece059c0bf8c8f0512141400a88d905360ac4492886d019251ac13f86f92bce07f23b3c2a3054e236238ec309061e419a30ec4f309f615821c5c38b09e6141431a8a8b01cf323c008850102ce05fc27980e70172589c2ce438b8a0a13cc31a861d06120c3c38e876727ce01e43c281d11232240c1c5891c8ecf1c7428284f30c6a18743c1878503b61d9a3c2c0790a0a13cc28084fb11f223641c58b1a8f0700442808309061a0c3c23e841d013a32bc3f781811aa91d9e44f8079118a597412688cc8e3b141427986350c3a01e45f8847d2722271a30ec4f300f20044280835720ae168c30e46ef8b5a1e0a346c1d5272111861858c7d26ba242a21fc25127e50cae24f8b8484331cf41d485ec832f06141ab416580f20d5a073c0790aa20d5a03ccc6900f2) (ReplayFast.packedGroup 6 0x25a409f813d04fe032444884fb02860a5c4cb81d5027644e4150894685f304fc09e827f01920a5c17c86a510ee0a8c43546a5852e0be4154898685f30a5c27d82f90e82050c352889485f304fc09e827f01920a0434587cf038613ec4a688db12be228c43781d5025a122417c4741827641ca352c13f027a09fc06481c3115623044308721025a1a9217ccc6f0e82511214bc13f027a14143cd8895052e0a0437c82f8852f14143cd84fb0f8a22540a1813f0276237c14b88d703d245023e2c4f50a065174282859d0c2a1f123cdc7e109ea140ca2e85050b3a1e6a3f0c4f50a065174282859d09f604f446388fb039e4a223e7c13f027604f4140827f0e065b623cdc4fb027a1e6a3e2c4fb027a259c46d879b83a64a223a0c583008606a230ac13f02761d0217cc4fb0a0e13d409d89010fbe0be447e863511ae094c30a88db0286420a3ccc2452756258a3cbd3ab11451e2e3c5879711be0aac439479785260a54432478b91ae248c14c886a852f0a5c46b89230536251a14bc78b052e0ab446f478b92020a4c4c04221815a5d4a10fc265043e08849b747898516235a3c2d771058d1e0ea7a93f52b911de614888de8ee71dcc432828f11bd1dce14682a510e51dbe09f813b027a046408d94528ecf23844cb829b12d91d3e47d8993051a25f238fc50709ea40e238dcc7b11c51bde098940e8447088c87546b7827a428435acfe10312422a352c13d034a068c2c180431cad19ae99187a105d5199610690ec8c3b12243b946138a0e13d4a8996250c7117e602a94408b4f04f412f4509827644e2282c13d2ba651741e781a48a032aec95041c381aa070a27dc745121d13ce27a85070c75138612c863689a7434426983db07be40ea269d20b207a0fd48fe44d19c120e5c70e44cf806201c225ec011002e50bca40416783c2152c0b344bb858a4e8a259c4a50201126e0f8828689331c94b28449185864d2a235ce371c260e5c71d4461850609fc2be8eaa82cf04c41cb85a902cd10ee14f82931651109e2ed85e32ee50fae9d994f687cf380454b84891bed042ea0a810b250d0ebe28990ae8657007419543a3a06636cc81a43578c921512195c74b06310c3e1f588552e0a27c2186c7212b8a0bb2185c2a315590c2600886a10d4a5e2a173c86b127e120c49d40e381c63fea0e2c29d19d9070e09f813d0d4e0a1a0dcc013125a31b44df897113a254cc4a941678e56573203cc51b0b35004603c801106ad005628c83188023061400884f3002a170c56e401180f20054008816703be42aa008c079030a0044280817f0aa104e612c8d7e81cf406c9329024802b0c3400a80790f32071200ac1c3061a04e427d931f065606e427d931f06164d749e2941d002a25940738956802b0b9c0a1801485cf246448980e787260b9a00ac0e7002a2462073c0e706120c2c17393130f461dbca95815a802b039c00a830f13ba3d6c3bc878d2a162e620dcc0e7002a0c2c4a8935d278a2674486805b0b5a050c0dc87790f1a542c63b89a48657323c1168014838713ec27989ad0abe070a186c13909f64c7c46488a7278a226c458830b26ba22dc2d6801500f20c3cbc8941d117e28ec46242f18b5a28ea173c0e700f2065a116c7371561065e396878482cb066c85c4139802a039c03c80110a02095c9c78e65015604e41ab818527a2500c02f818104f23d5a09cc9ad002a095c18580e700f213cc18484fb0abe4812073c079032e039c11681c5283a0bc2073c22d01ce0b9c0b240e7838a04c409c80e700f24c541c8839313110b9e0e282e3054a0a7c14682e7048a22b2173c92505ce0c3c18687ef05ba04e411e80152f22248449c886d127a193473280ab28d20324a8d93d1037a04ac49b82e9875e3cba173c1c502ca0b9c468824b12910b9e0e281310272039c03c830b061a0a9c98a939107220e4c245848f0902358444089d506562762116c1c5045a225c12588d8845b0b9c27985010746167c11684f309f6039c2af813906120c2c174963087470714178c8c504962502174c06f1d9d0b9e279850105ce167c17842e7ae5a0052116c1c50272039c03c830b061a04c498a83911ac219920e1c309061658e209cc015218e0ba417382e301ce005403c830f08c204e44859791283a070c45f88b7118a1bbc44d41c382724f4400a8e6503aa241209cc2e308c2005427984fb045a31dc0e1855f027108b6171822d08c2005418797910273017c17080e7047a005432d807900221404185835702723cc4b498185199250340e581811f2247a41188508845b0054187979105c6118417482e701ce01e42a3835703b622dc4628cc9072644320e2d0c70029039e37b823d01ce323a08ac71f09a5039ea808015874600544e780e700f20c2c186830f038a25cc4de89c708d6266c43f87ef01821d9c3e2812f095a1ff42489323197202b44aa843b0c861bec08a822d125d0bc603c96ef06ad07161d183e7002a273c0738079002214044b989c708d6266c16e9469019213443b389b7187e07143ff87e902ca06140bf805f102227041788b2f064e109a08ac46b01820f9c00a89730d3a0e8c4e380e7137a273c47581150dbe1b84307859710b215244e5449180f20c3c1789270874731a44e78079061e124417889b70746272cb04899b0a9249ca248c49105e3039c17889bc8923))) (q (ReplayFast.packedGroup 6 0xe440508abb0bd51a9609f813b1b5912fe27884be82cf09440b3469b8a2e1f1a171c2e314551a360d8921e876b13141da46478d3651f20e0c1c104cd0bc622182f08c33586c001449b819a126a30ac607190d18460438dd88bf3033cba745a78c8e5d6a297c72d1b811426b0e84fa82cb00cc0b2437987260de2282c12f264914062838c3a897f13e45e844b9a51e372a253c23d2e490ddeb2c87dc84cf15e4133435f849a4a9217cc13f17190b6622186ee852f1c94736426585164ef2051c12d0145098e283801326fa0c3c4cf425f826601bc854421f8a0e13d40dcc67b0c6904ce08a8185014204f42804115822a23a40508003057e015415c8c7b2706160c09941b589ea0c82099c003051213ec09989d1130e24b44b8885f136a1c84125868f097e16b417687a70f3e1e843ea87752a6e20bc1bb8f5b1c8e14bca4a86b30ada00b423e86190c22549c3ae89c50e9a2c8c1af41158142000c2838013072204540da805518f62714a2692c32c1e1c7c07d832307a64e4c4dd41b5a83a23da08ac13f027604543ce895309f606ce09d814320d904560508003001e04540d9825d036a0afc10f8131037106d627d813f0276236c0a187e7226906ce08a8003051213ec12f94dd0f461e340d988f111b6050c0528245260906ce0da8002822b028400182890366097c09894dd0f4e200c08a81b5857225c208ac4c91202237c0da81150386120447a425f827e04f410f88df0e3a23820d9c1b3043e1854470421f80060afc4c341b389920e4405080030512537439687a1105e06cc26581b500aa143463d8583272a5c5a0d9c003051213ec09f813b0d1a11f447480552c46414408080b90465028600184fb058a02840d9815f11d106d609f813b0f3a23c447b850709ea140c27e84450f3106ce09f94d712e1028600182c3027e535c2539755014206d427d813b027a41ac0a181b2836b000c14484fb12f226444ed824b1c8e1ddc3ba87950f3e1a9417586e7283d06cebaa8003058604fc09d84fd027a06cc4a6898b0f3a0cd44c7908f064e260a0d9c003051213eca6e879f0eea391c4da40a180060a2427d893f124e06dc498400389f604f405087a90366057c8b184fb0366000c14b81d1268a261a08bc4fb13ca26344f4940911d90286050813f027a0a5c9da81b511be000c9a28116836b06d42e180a109f613d4281813d03a6167c94441b5814204fc09e8297276a06cc0da93430e9d06d6001813f027a0a5c9da975d12e20a344c341b3814223a208bc78911c102862fc8003822e04fc09e8297276a21cc00181b3014221dc27d815f10ca169c44681d9214106ce09e908a800704fc09e8297276a045c43980030e661e2c435828b1c2a21da08bc11700060a5c39994f0836313ec0ea81d71325045ea2088e9052e5704050813f027a4ed43e2896d0ee61ada050d349000709942828003027e04f414b93b5014221dc3f0896c8143000c09f813d052e4ed40508873051621aa050c13f027a0a5c9da8003051e0a8449140038142254c3d48265000614144c34003827e04ec001914103d2099428484fb03b2169c4a1400385f2099400181b10ef213ec0d981b509720a5c16c813d04c607a410f825f022d06c6098812f0a0a21da08bc7291285000e050826505f204fc09e8297276a13ec16c813b12f222244b180bf0ef2069428285a70b0626445059427025a1cac2d581d9000644e40d9821e8143271405082f90f52098c3bc40a185f213ec09d80a1036206cc89c40a1916612e430a813f02761e74132829709f60b642d3898703aa04c4a6e87a30f4e20e408b80a1046608ec11e86fb0e0619343a0847d0dbe183c4df8f5513991d0627d81d528024f244cc45a78b4e0a5a132c2f9027e04f414b93b509f604ec3b387cf11be219447b80bf025e1f8c3bc913904ca06d40d987e711b61d049a188e08fcf07a446b47e3827e04f414b93b50f151d0625c84fb05b204fc09d872d29ba1e9c3cf81170e821da23e7c13f027a0a5c9da878b2b821ada3b3c4fb052e4d0cb0e42f9852e4d0c3b3813f027a0a5c9da84fb0f9e2384b0e82f88f9f261c14b813d034a165c3d487cf051e21f23f0c295124d1f3e27d813d22c607644e447a9827e04f414b93b512e11d9e09f813d052e4ed43b387cf0f5225b23b3c13d0ece0a6484547cfa6860a5a3b3c185027e04f414b93b50f1613ec3b3888d03a604f48b14767830a04fc09e8297276a13eca2e876710ed1f1614c86b68f53061409f813d052e4ed427d876783a20be63b99162852f1d9c3d482f9030a0a5c27d813d12da074455d92888ecf04f417c876709f6057c84547a98f5204fc09e827f01920be40c295c08f531d9c35b82f88ecf1ea417c8185052e04fc09e82a705621d9c8a788768f530be414b813f027a265c3d4828d054a26048a788908f530be427d8297132e074409e88cf0f52050c4b487cf28c626023d4c2f909f60a5c4cb81d10a111e6e145879a8c3b25a430e886f109e1ea4a2a461d90de252c30e81c312bd1e6e11f8e108ef313ec09f813b027a459c8bb81af22810be617c8297130d0be617c829709f622cc0ea877928820154b1090a08ef313ec45981d505f20a5c480877921411e667328b1a8ef31de447047418c7e2c4a352c13f02760bb4a6e823d0f32230a332c665216d0be617c88cf0f9e) (q (ReplayFast.packedGroup 6 0x2a3a087c4c3154a21dc4408261096e183c31688851556111432087cb15061f4c14b94b729d6117408795f88fa71bfc3e940e188fa047c0228101111221dc26188811d26098424180df01c218b471884451d15038623e811f008a040421284c31112120c71785a918423a4c06f80e11d0a036c2cf88810e0e1bfc36d8e8d0b06040c42f8d99056e221410682131d022ffc74148899d2611f408f80450202130455380df1cfd220626084c310f7161471c8e2d09122a9a2c2c88b155a120455240459d26011423e84c110f622242c293331df9161677584c308fa011443d88891102391426093690886132c2c28dd09117120c2478e3290df1304261886f1a19222638386ff098a130c36d86e12cea5334144862d18f2124415e88891dd613144458e29089e371a445c443088a373a444c4c1098a12dc26184c71c4a308c7078e2d1c6a38dc6838d9b1ae6077c39185a90c820b4c126953105d921ee26184c726563b6c022887b1dca130426184c708b638bc7168e0d18420e5c4448e330b0b16140378fac911313042618e2d098a388c23e87070dfe1b6c307862d1a0a38c43e58d9909222a9406d94b7049e2d92442c4c1098657ca441c06f1f5122066108481185121ee022887b0986221c772487b84c2130c263932b08fa1c1c2608fa107ca386460e8e1b1c3a120471084911b2e077c79540458986131c995847d0e0e1bfc26285830b42011436f828910f60b0c4408d7d2b6a220c19188851dca3b6c443c45b07ca3862442c4c31d423a94af88e9c910313042638d091a0e2f0467f888119c216a4098885e910711f40228418910334241cb8cfe90f7040c022847d098a130c63c83d5083209822cfc3971552120c7174261898621ec0afc15f091a58420afcaa508fe2a82081c4ff09e2167a022c5a10b06130c263932b08fa1c443838129098a047c29086d50b3e040c27b84ff0aea31e414283d52672011474983a1028207341308f691e2603840af426184c21c1c08f82851102116c2418f1502bf29d4520815f14a90986383811f050a130c5528c211ae232a4070815f1e21011623e811f0206130c263932b0a8e09840228e9f1ece3e340709578808b11f408f8103084a0dcc02244258982130c2638e0d1c1e120c54f40458982131c022847d023e040c440842510ed220626084c31c5a2a9c22d80e11ed510962a384c1098e10941d58fa8884b130c263845b084238bc5528e0d0b52036cb2042618e0e047c142847d0206130425b84c71cee3a847b48f131f423e2c07083b714ea2a9c5208a9f155210941308729030e0e5c2d492b690ff148c2cf487d90da349a43dc4c1154e1304afe8e1a90ef11641db487588964e92343c2570c9a3994a0d868690e71cc4a41478384a2152c3c1482d8eee1fea28ad55b295d07be2fb85150d5e15ac310882d256a1dfc0f748718a3a19eca47486f91aa341a436ca670912348a435c4fb0276427c43581af20e11e5e09f813b0f2d21ae09e90888d671acc373425d84ba23f23a9c6eb013a1d4a3f9c4890fe51c6e55d871a90d3000c162883490cf0474bac478f8a421e3a432c51d0c75218e67a8cf9087a33ca42fc1df281d21763cc810090b300fc2bf817e90ab05049c285390741213e143812b037a053241dc04f0e391fce060939d0fe620ea426d55b257e5e22425c4fd09ea1582423c64701ad211613b82ca8fdf4c843f746818e161bf4340483f887a53ea083c2c5020d20be29c855e901b14ecba3480b878618040464809849a51eca9c401180223ec2403c0112c7518960088624900700449c347c980221f223fdc011294d1fc60088e7c8fdb004441f4433802210ca3f5c0112f351a7e008869e88af004422b438580220e123ebc0110fad0bce00882f28fd30044ba047e780225cc23f1c0112ed91f86008976e8fab0044bc547cf80224bf23e3c011247d1f1600894a88f53004463847a380224faa3d0c0112c151e6600894708f2b00449e9478d8022545a3c5c011287d1e2600894d08ef30044975477780224db23bac011285d031600880c48ee700449ea476780224eb23aec01110b91d3e008933a8e9b0044994474180224c1a34bc0110d2d1c7e00892ac8e3b004495545a58022169200bc011002d142e008850a8ddf42440c48fe68aef4b141b485772eed181e303846507a9187630e86e7827625bc05c90128c3b04ecbc3835909f618740a1813f215e427496090b28d670d6409f86139b3a42721acc13b12de000c27d813d03621b5c05c86132f0e42b4842906d2026050c1f883590c5a1acc12d82b70582252c0af88da8d6704fc09d879d04bd0d6628384f50c72095c4ac425d91ee113c47241b189ea141c00186350c7608f430784fb04ae4cbc05c81b10c3a050c12e891f12d2253438f89632b8e257c0e1849f059201541ac41b1a65e13ec0ea81b11299187609d906c83634cbc27d81d5005e06c4110935d283a263c4c5899105e2260a12ec94d00060a24165825d0c39097e12f89af134e11144d1425f84be113c22189fc84bf283c22389f682af5e3496941339d663bcc0ab8ec4822b04540c2825f0722028400184fb027e13d409d86b3271e1cdc1168133008603c40348abb064217b409a89870e2204ac4a980b70c5d1ade38285ee822f045c4ba43b9823a0ee2359c4f509fa158408a818504be) (ReplayFast.packedGroup 6 0x1a5468384c51c4a011423e8125023e1c3416980bf05160b5471b86410e4e030c3cf88d305de2a9c0848d4500aa08dc05c8100818713042618e2d01861a542638e0f025212dc3c9876904d616a42d6815d1c6a4fb465542d5abae02fc26082bd1ae6341c23e87070dfe131426182d51c720cf436f87f92ce90cf626080451a0e575c15e8d73017e0b5471c828b098e383c23e87110e0e04a437f870d058a0984553862d025a1b6c2c18597033a38d495e85a90e56454c65587a52ec6076441285470b9d0b5626084c31c5a13147128ebd271e351215ec0450e0e047c14182bb0572220205fc12509821c3411e82371a8a08fc6834045898202fc68384c3098a0af4ada804509820b5215ec0450dfe1c1c23e82bd0db60a5c1ba8880857b011426184c5057a036419e95892cea533420383d700e63bf47688e93003a1d2c419433d808a130426182d5817e38b461182d51cfe0cf4af18efd03223ae216ac4c1098602fc71684c726560cf215ec4c1017e011461184c3098e0b5415e95e326564a8216ac0bf09822a9c130840b299a31e473f80df1d250af626084c3017e06e619e8e2c808b130405f8c23008a130c26395af05aa14841af83ef08ba35cc14981b909fe17fc2d186d50c520c8c15e41b9898227140dc84591a891176383811f29ae0a0c95782868373148438a8707024a1bfc38682370476050442a83a10ee606e222cc4c11ae607a476143ef86be0b5426080bf138a308c02287150e0e049437f811f0e1a09844408aa70c521b543b982ab1e820a0c42a8d73047636f21afc4c3098e56bc26080bf1c5a13141af433d867a3b6a1bac09d1af90b562618045098e56bc1ba83ef05aa130426180bf1c5a308c0228707023e3b6c73f845b00ae3b9401995d728063ae414394d287df130405f8eeb06ea3c0c74983ef013a386a1bac0bf0982130c26395af1c5a131450a835f9db656d419ec45b1dc90b5600085e106790b0e8618a8281c33e9422d8fb2817f11f408f82c306be038405f87110252130c26384250b5a29542bb81cb02823b6c1ba83b08587130c161810f098e1164768845d05aa3b94ad895e326560f8477e8eb91cfe064460e445d898a130cadc95d72cea35f222cc47d0e0e1bfc261845c81c311f438386ff0986116408780e108bb576c1918edb0db656ec3e68ee5110e3a4a070c4c308b2047c23e80e1021e0b0c22e81012b720b547688ee51cfe578c1f08eb92b6230740c88efc88bb1bfc26084c3098e4cac22e95b901ee0af400182fb17d651a4019878a88bb1174add82d488bb13142618d7d2b6a0b5222cc0e108fa047c1afc35f0dd5108ea7f8e3e876f36642408da086bf3bac265806f1dbd0ba65b6848116c90b0e682847f1a010af62618f691eca57c47b54139898a131c6818cff064e33ba070c0bf08fa10941308881076e03845558139110a093c5144139817e0edc23e8045084a098444080e11556190439284c3154a290409c8a83110a517414482b714ea59ec53682531d8d04e609c829f110904e609882d3076e11f421282611102038455586410e4a11142618aa50e221bfc25b84c719b25a1c3fa854707221e7c2f387692b5e117c7d240e18e0e1c343fc951b08ba0a2411e8a83021a2a3a05fc0450e1a130c06c888b090611642128261184202fc6cc82a501c238c4a8d823d1b92043622196c081c3130c22286411a0a130c61087110dfe09341af96d30a8e5d9205fc4c309060364130845911161c3422e8e31088a3baa022c70d09860114047810d01b210941308881110a03842cf8877090604bc7178c210b520aac09c8d9908ba02fc71880010a8e1f4c9bd41398e1a130c0ef94fb27f611142a397631c6102fe097870d0986117471884452d561ff499180e5017e35c415b8f6c81c3130471a870d011e308c15585a90272117471b8723098a389432084c31c5a03841298d452cf63b2c15b8d72827313042618e2d018238d461184c71b3655d40ef812d0f4e1d8c07280010a8e12e49fd410d808a043409c809d052f1304261810f1c5a38e42428e1a8273043409c8045098e0a5c04e82bd0b060b0c23f8c1d1c3a382468084d11b2e077c2d4829f0ded0b0e2618c211c3234146cc829f05850b562618ee51da257c476d42bd808a0274adc847d02720a5c38386ff098a12dc26184c70dc20a2415e82c3183a387470b8e191c1213446cb8d6f0e52077c2d482d329ba1a5477294fb0f3e108c3b442c3898a130c263847f1c4638bc7068c211b32077c1cb883e852f130471a8d9b0982308c0ef84c31c5a1314712809d2b720ba470d4139808a11f438386ff0982130c14b8e2d013a386c24281391c710a5e022847d0e0e1bfc261809d021e04e624882c30272040c36f85210c71043e087848b08fe38ca087ce2109023862086c47d09821c34261842504c222041db8aa714822aa42cf85a9110a0434541845d1556043c0ee8a28821f130455384451e6504362608aa70e0e1bfc09881df053e217ca7d8583088a1b6c3168aaa81c31bfc98d404588fa047c261804502021094444859f01c22904554870711021bfc23e84250b521ca408786df05121b6c2c184c3154a21dc13084b70e1a043442f8a83056e29d416a869508ba239c555410d90ee220413084250e1a043409884cd15060a5c555845d84b2546a14bc64106f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c2208d1e87bf34642228d14878b1314261881c86eb01147788f251dc90d7e7b595d71e810cf60228ef11f860cf47c38eb107b626e47df433d9f86011477883f307ba3a744dc8f7885ab14649eb4203808a579477841e789f218e20bad5d71e1d04c602295dd1de1047e1e280b91d260b540f384c7011e3b94775813125a64acc20d811f08423b5208fc2d51dca0f7c2628de1098a130472984c71c8205d414483c5023e01141c9844f27fe395412c8da88263079c37f870d0cfe04c477584c1098a2d4a098c1e7142a05d41e28715025204c49738eb483cf05d41e280451de20c1436b835f06ea08d40f388711dee0e841d98ee51dd63b441f4801d0a260c643d687af0e8e1d2419e8ed5267213b410141e783ce3b0a1bac175008a3bc436b81e706ea1034292863b0c023b0a1bac175008a3bc436b83c503ce3bac1ba8ef710e23b0a1bac34f06e90d7e0ba80451de2393c7494203a91e196c1af417582ea3bac21283a105aa3b9477b80451de211542068ed1069e144c101801d07be0c643d68747067a3a5222ac17503ce3b0c300842504060b541d080451de220c411a8ee51dd60f7c26284c7066e116a212ceeb08b205d40228ef1078a11549b888710da6109420683d7098e4b4c16a845b9dca3b5477e8ed106820cf428b801d171511661e2845526e2552c75a445582ea0114778842508223a4a212c1750a3a0f1433d81e729aa4dc405c8e9a82eb3c0c765821502e90b560228ef1075a0c144dc82d48847575c7a643c5823e3b1a101c0451de213042618e93000210447b18e7e83cf079c0ba937102ea3c8c0ba808f03ce011477882031dee35f418283a11dd63b941ef8e9507630d241e24235808a55ac7784203811e079c02282031de105d60ba8e92840735f436b867b0a3a389c31a4175823e05be05c8ec6824b3f145ca411f82de08f4092870d023e050411c8424823f05bc11e81250742147405d816f047a011477887150e0e049437f811f0e1a080c2088e4f046a08dc11c860129aa580c42a850b0d0e05d4142416f847a1bfc98d823d02de092c127870d0dfe1a0c77584c1098a36d46dd84431b21081e7728421076105be0b78423008a3bc47818207076226e4772823d0dfe13143868eeb0d0610843308b8682df08f40928f07040e0e8411e870d024a115411c8539046a147411b86010a16011477883050e0e131408f8eeb1dca3a4c1d884111c9e01fcb0186b108423b2caaa82851dfa39fc0b7819915b1115611e8125084b080c05d4207840e08f409280ba88473c0c1098e92840f3bac11e870d024a050411c8203040e011477889b908463b947818ec307ba0844330807f1d9603ec2128ed1081e027a212c4c725a63b541a0833d0f7a1152211c23d0e1a04940a082390406081c77b8663011e00040228ef1137208f43868125028208e47728f031cfe3b0c1ee80f900fe027c0fe945b09f23b4499c834f2b2a3b54409845484070114778929f1c9e3b0c1018eca880f339c674848119d90fbe436848f09022992103c2071e050f16210833d2aee55221dbd5b51f190dd627484c5098e0cdc7b8435f8226155204bc01d012e4d6418a433d88424c0a198ceb51dfa3b547688e7f1dca3bac9b1842106610bbe5e48bcb09022f3a16ac4c3098a35f4169d5b51dc90a5e2fa85f7052e3b92161c4c509863d14ada8fa0857b13142618f4b2b6a3ef214bd5d71d8509ae1a38816841b08343ac4261866e15120dcc5490a9a28c2098cef70227055475f410984a2564a070cf451e8e0dcc7a140c3888e394a05fc131088a1904404404588fa047c02280c3017e0f1413040bf88fa030c0848707023e1fe4a6180e1017e13042618877088a14a2070c4c3017e038402281090e0e030c37f847d0dc2165c212859f098e13041d58faa81c30384061847d023e530a070c4c3098e1c1c06186ff08fa042437095af0dbe56ec19180e11f6657bc7be4109818602fc23e811f09861614a618296818702fc02284c30186042415c82bf058a0edc14b8e4510de04c40898e331ae254cc6a18125013a095c05d4113808a04241628297024a044c11e9466822702fc240804502120b1414484c3057e0edc722886f02621cb415c8d770d2a044c6a480c305de1e7c3c9931103ce4e3a089c645047e07a408982ee8213030c14480bf008a11f4388870702521bfc261842504c22204160862d05861b6c09885830b2e06742cf92bd0212120c5548a550b520764a0741099c5e2a94a138ca881870a2405f80450982130c061888105820b0c29480bf0262221443b8881084a011438886ff09861114320824d19b25a1c2a383910b3e165c2f340c3851202fc022812909860afc16283b71c8a21bc2118445049a5a1c1c89372817f011423e80c3017e0b1414b811f00aa1baa05fc0c3098204246cd8d0704d635cc14580bf098638b423e811f098e04147b5932b0579030e260826b1ae604246cd8d07098611f438386ff098e09844408aa7025a030c71b862d0db656bc0dc40c385160b4c26284c11c4a190412687271abe030c3cf41b9898202fc26181b884d713040848d9b017e341c2618e2d008a047c1358881154e0aec9bc82a12bc63dac15ec45b1ed109ae022847d023e0ae41e240bf898202fc6cd8109808a1bfc17d950d0582220205fc4c1098638b4aeb82bd1ae6) (ReplayFast.packedGroup 6 0x216a098c0012c2504ae00086888253000430241258002539a08fc0010ef10216000808482270004a2f40f980021a62070c0012709028e000962a812f000499a409580021d3a03dc001259d01de00092dc80eb0004987404580024b92015c00100f500a6000871680470004095401f824a2e02005c12d054219ac05140078002180cb2540058fc21a0a000c4c7008a3bc40c8831102520014003804300360004969801f0b063a4c76a89b9067e1a6c005933f1db60cc43d695e328364ad40148eb8803f3bf409c84c7000a001c00092d3032204a400d84c32b5e002c76a8eeb06ea3b6c18a842100560dcc3d687470f720cb4271835c800f00140c88007003e39e4ae18e8a803f0f5c00280451de213042618f631d25002e002819106ea0f6c77540079cfe00140c880070a2e146474980451de203e40228ef11dfa57dc7814007abf6001409483910322011477880071dee3a4c1d98ab313723b6c18987ad0e8e002c74a8373065a081c775400b832204a41c880071dee2acc00283130f5e1d241d98e931dd656340b740078252064426392d3000e0cfc76a4007898e4b4cafd80050252064408f8711000e4f2ca0d821b1daa3b6c749837506260dcc3d6877f0f7230acabd8ec31d7201fc01987e8800f131c9698eb51daa57ec09481911db60c4c97b858a800b047c0c8801d000a01dc1f48139012a0c52002c00b098e001c9698139032200740948311023e0114778801f0a2e4cfc3d687b9004600141828f8d1f420dcc2b4835d00120cf47e18d62800b008c0c8801d0272007c99f87ad00163e9c7df80050845008e0c8801d0272007c99f87b70eaa002c1aa95fb00462a8c7468f991e7d008eafd95e30322007409c801f267e1edc3aa80451de20c1478a8e871f323cba00fc00b008a3bc401183c5003e0c14ad88fbc8047002c09c8191012e3efcaeb8f4d000a1eb43d58fca800b01d4094800b098e001c9698f9f06e604e408f87470efe1ee42c580051e16008c0f64097898e001c96981390252011477883051f1a3ef41b981130f5a1d1c3dc8005012e03847a4400589ce13940024113808a3bc436981390322007418a83d70405038603a84c7000e4b4c7c681390252047c3a3877f0b1607b4784802384364f2a00fc0451de20f141828fa08017008c00581910a3204e400e83ff06321ebc3ec87ad0f721d1c263800725a604a41c8811f0986025c08982bd1e8656bc28d82c3026203842c5801f1e0a04f42ba85390a1617ccb21865b2742170c1cf4097898a130c169400b8322146409c801d07fe0c643d687b9098e001c96984c50986002c0118097022604c4afd95b6826304a41c884c509860b0cabd80e106e60eda04bc19102720b5401181910a3204e400e83ff06321ecc40f87ad0f721d1c263800725a604a408f801f2bc60b0c2b480970c42139411a8373000b0d74002832e812f008c005819102720ffc08f80451de21abc1af813101b203f4ade80968017001c00581130046131c969812903223ae4af182c30d363b52089c19102720b52011c1910a3204e4212401f82ea3c52005c1910a3204e400e83ff00160c62003c191003a04a41c88ef7156a1ec440c80072bc656c4afd81910a2604a475c8e7f1dfa17143ab40079db63bdc18181131cea04a41c88191003a3bdc55a87af0fb21ecc40f87ad0f721d1c28983b3060604e408f8e9507424bcc1b98f03065e0a5c00280070046007cab096430c420d6c04b854b114a0e6a1e2c4c3098e3f4cad78fa6867b01147788fcb060a3eca181c139169908d60c885190c1e1ecc40f87b70eb604e411a8f8d2bae0b547a14139832204a426284c7067e0d2c19b8f908253131c262833702523e4408f8138846b06441ff801d011e0c4408f80451de2130426183ad25b259bc20d8e5e8253110438686ff008a3bc40c88e9506820c0c21084551dca0c141e2833d0d0608f44dc811f0e2204a4537845b04b22c0c11a8cdf109207540e58c60867b064418880451de20c1419e811f098a130c2b18e270bc20f540398d630a2e14647e943c583220c440228ef11dca0c1419e89b900de047c2608e791d620f1400d85f7269e111467c44559d2a0c0c2108fa91d2a06441a080451de20c144dc95d71f5e3d1c16a8ea28883115403780451de211ac4dc8e9303223bdc2898e9506821102235c4551d2a0c0c210888288ab3a541818421008a3bc422a8e93000226e4743445583223a541a08303084211ac77b811f1e06197422a446b808a3bc41828ee4860706441a0811f098a33d211ac6ff0e1a05049e583a10cfd064676895d11da24acc37f82350e1a19fc08f8ef70322124418195531f5d0c0e0c88ed125661bfc11a870d0cfe1c4424885e71dee130426383030b8a3f4c32e846a8607064476892b30dfe08d4386867f0e2212442f38ef72baa131c71d865d1f3e3c6c7d395e91baa10847df41919da24acc77b83b30e22124437f85e72baa08d402284c3098e3a647e58f911f663f247d583030bea171478d8fa52bc657ec1b38f171d16159c0c884848923130426392b32b9e0eaa242c137102a1622240c4f909e2157a22fccf9088a33d222ecd3b0286327a22dc11f098233e222cc4431ca908d611a8ed088ab0a5cb214441823e0114778969d1f520c14aeb8faf05aa3d1a212c11f2d3903060608fce881b)) (q (ReplayFast.packedGroup 6 0x65484c8ef904d51d1eb1f811300b6061476490eb0316422c135cca51d5613dc277857d012e156a089c1132c7e06143a38187032a42648978859194a3aac88784f70e9214440378e4d0fca445c19c826b22091d260c28eab09ee329442c912f00de5c8c72691172d6a0ce41a391048e8f044cb1f818521d243ac2e3818b211621646528eab09ee1d1c288806f1c9a438419c90dd0e5a0d1c6ed4747822658fc0c290eb0316422c75584f7194a2164874806f2e46393487096b506721ad61a390dc8d37061c0ca9098822706148de86b529c201bc5d795d10e2a044c0c3869b212d044e08986b48e5b437c1b990dc85630ac46c946b5830a17d4993803b006e557c38b805a8a27144ca4645f58d6a061c0c98fda88c317d42304717816e008a38ad0db030e4232388d0e903263fb2386c65d149d1c1e9a182fb295619f42ad46e1a64e00dc37046ff994a3aac27b84ef0ddb15f404b85608d370d34b794439829a1504095959e80b7061421c885900b6437c17b869b0dfe3294755806f1c9a13dc87083390dda437237fc18508720bdcb1f9327006e1b84b1f805b05ee43a4ae890db2de61bde1a78a4e8ddb0dcc23046e18b923242230caef167d084e10990ec82f73aac01984f708c205ea21dc33f21b910e602d82f71922422c0c590eb0872178487096f32ba2436c19f802f21b910e602d81891fc2062c87582f7022743a4b7995d121b60d345f7405b85ee061c089819521323244370805b05ee32440c9818702263f6c21c82e5212e056403787370006061480480110bde1a049b0843b1601016e17b8c91030e044c0ca909900b6425c370c5e1212200bcab1908f211a0cfcb79405b8872056402d46b181c20542089c003030a1ac4aaf857502fa1bdc08986e10e6e1a742c987e1005201dc2d887e28dc355b428d86ee8227061442c86f71e020bdc358857502fa4c9c01d803729c210e40c281bb25be064c17280032df25bdc370956d0e6204ac08987730a6a19542a0865308da2c545a18ae90dda2cfa37bc2f719211bd6070850a8ddf569434285210fc11b8628d85211fda197c7f846b1830a21640ca843905ca3b3c77c86e1194a3aac2be82f70d6232445748f010e6e507459f802903225be43258b1516861bb617896f288c3000c00b8151019a07c423046e182a653f4a0d90808d63016c21cd0c9030e06540c9908921ae53847ef405b85ee3244b71805b22de10e41d48b5300de293a21cc2f7250e195437d81850376324480485610bdd0de603f801680b70bdc0c28c9100b6053427684f70a723dda02dc2f72dee016c21c8ae880b70bdc64883a92df25bccaad935d2dc65bdc0e88b3f0b5a016cb7a8725089e19041bc469f95d22cfc16c8b428d3743240a9815920e6506c87446998b524fea34ac21321651a3e38e80ba848f59c45dc8bbd048e342a344d6c321511a1e1c284768cd71b0c0984667a8da138a332c12700e1190ea8096270ac518e637d870b0bd9167e2cf84308c43069c13981aa8c0b461c1a2918e8c072b5456c82f1158d117e22f8d0a800b10cc00244638c86118a2fac1db039e32222f9c15320ed179eb4f90a88b8b1bbc854459f9b0a246c0ea81e1194216261c98cb28aef2efc5e58393178515be09481fc89cf0e54557439989ce0e641ca926a8733139c68983991a21056e122814302b515a66238c1918662edc62982f117c1130e2618bbe8acf1a7c003430985ba0c240144555a8ba1f7c2b1445f88be113c2238d1e8a7f0b6c39f813084ef09dc01145298f46001a28bc0290db60b7416544e9982e30646078bf5017e304a273ccfb19e20e5c67c44e580e2588c046878c89c71e1c60b8c0f088a304a268c0d1099b033400b44c794f22f942278a7c898b2efc66f8cf718c23354a048cf889872f2c2218bc689835b441a296dc8973506c9ed93b0896f032c3f64495ac0e58c2248d5d1256617aa242c3a7259911ae3cc802300ba01a43c5810088c7050c12492c888bb0b7c055802288b7003406992db08f5058e0b1828088ab017c01144418cca40620adc15b2e224c4a218c43108822d5c3ee8da288830e641ca87dd16e510c65ac8b9307261f745ba442b88ae326a213c17301a2514495e44258bc2108e28d902a884309b498543f98e6650da1f1c0ad017500561ff880526b20052075c17501d6008a1e2c2e105be117475943b78e4609242a594a1258e199a1d9c3b3076e417c1fc904a876f0f841f190528767363483443a18d3a0adc36f423180da02ac12b938f00461e8c05782310f32035e01d80d6862716d439f82db28ba589c02f93c50626008c11a968b0a2213b427b80e10d86168a189d4032c4e51742da873f05b609cc01d8313156e06049ef86752f090ad6347829d08c5032606482b501fd0e6e60496bf1b990dd60df8cbe86bf02ac1af8f948167195c05996c9201e005c3c680d100450d7e16d805f281a008c01d8087002d0d76726833880030004427435b800220321aac001084d0cf6000978286630004898432f800215ba196c0010a7d0c6600087c2862700048214231800208c2188c00118b90c1600084948607000421842d380021bb2161c0010de902be00080ae857b0004ae5429780025dea11ac0012cfd081e000842a8407000430141ed80025dca0c8c001286105d6000961482df000497141398002) (q (ReplayFast.packedGroup 6 0x435a3a5c52120921672239c18503e6016c02b847300665b343a58cbc8d6b081c02b41d389f6074c0e788c688db07b4a6541898d6a11b40aa818920d51fb628184f50b391f8e35a909b0cba1aaa3edc35b0676193c3b9427584ea05f23ecd32f16b51f4e22796ae8f9b1c3406383388cab0b4416386550b1a194409546b78df21ada239c47303ba41fa3a5d68500ae0b3c1039291050d11ce3e987cc87d7107c239830f0e95007e1f5801e8fa72da40e98af9143a2bd45248afa8f9b2b8c0e98b0e8f970b1c63c81fd2ee11ec638e835e8e471b14391435f80d6008a0f9c35f030a1ec41af81ad09f6016c0c2940d218a1bf43828021037607cc05147bda65e06ea3d8d40d218a06ec2de931d263d1eae2da81ad09f60b842c687310b261b0c3cfc651005107ce3bb85a7059207cc0b1435f835a13ec0c287b1265e06ec1af81850f624cbc0dd879f05c2016c02f870703964c7c27b94d9030258b401d84551022357405b82fd0f551ec63d887bd27891f0e168879908b91ef60de87b10f3e4f7c398805b030a1c1c16441eb96a62cec5ae81eb16ad1ee659d968716ad1ec60d684fb00b6061402f87072d6e1ee43d8845d0f320b1a3dcc18500be0b8402d9679039645d422a87b3816e5a4a3d8c02f263e13b43d7c3210dc11eae5a9815929e51e7e02d879f0d9e1b0c0c2865f0f56164c0d684fb0aea0b842da80290ca20b8409c93c48f573bb4276802100be072c22e931e8f4b06b427d82e10052072c3288541263d1e7e0c2879f062616823cfc18500b6197c16481730b42567c0d684fb05c2017c9e280230e3e4c7a3c3c1ad09f60b842da85930f0e071a3c9ced908a91e1e01480e10ca24c7a3bfd6d721191de67f28189211d0fee1fd83b28ed30ecc1ff939a8d431a84285475b9bbe194c2854759a04a406c1a78757a04620dc89446e18dc21d3e3a790ef069243da3a7c34f0682440a3a5ca931a8e37a46f2939f1bc51d26a0686fd26351a0631286808e8f02149be47238da200a238ac27301e20b32388c20301191c361ad83388cab0b1c16886cf0ade5dc2328c6550ca2142a383c1ad09f60b840b9827303151bfe35f80288b7306b427d85bd0b7210cc69446f78e5e06b427d86730606189237ac7230e4a37f2376c6730cf200a2370d12521ea0d0c88046b5a12e06247f646ab9fd6062484a469b810a1072331c029050e04a432c466184e60b1a32fc2730c4700ec55b45f584e6008a2bfc30f19e5155636186cf005114ae170871d08a906fe0df852b24721984918452b8cbe198c91945138e021c4c2f4439d873a48741a49212873b0d041a7922486574a3491783fb208d088e5fe96fb24520d0c91041df9bca32d454941bfa3f247d432e91f2832b0cbc18c85a2832715047dd418b8e3a008a089c0cd0045016e0c5806f00b606fca51839d030a017c9e281cb0dfa00842de960705f6157cb5b81130d6a43a2089c113030a06fc02d805f039600849e285bd0316088c019855f0fca528c38281932c0e0e740ca832b220a0dcc88741bf8226088c02d81bf031600cc0c281df0bd64f6c29c825509d75e140c041df8316016c0898223006606fc3f481bd03be13ac9e5856304ae02ba275c1130446016c0de818b073a00cc1708003030a144c0ca90e9068e13ac86e451385c244bc1a3910509d72004bc4874d27f24afa0efc11309d6077c0ee87e50aaa2cea275c1132d6e4d2417d8dfd0df61cec0178e0328da30d4275439d822643840ca91168227016c0c28113278a0e72089c11303150ac628982b11501144e15382a5153913ae893819521c911be5a484451685064e2bf836f032611bc2bf937703262c9414142238d36088a1cec05f09d50cc62da960d0fd20b840018eef0662033438f808327960a0c37c85ee86572dd40ed8da52686344c1568e5085cb0fd41954193806615fc9bb87ef06dd062e02d839d03164b2c0c98fe52c7e178438895d11fc60d0c7f0945d0a263f7c0ac82e51675144eb1f839d031606142fa85750a26168c355805b2596064c7f285e10e2257447f1834300060b849e2826b1fe23f8405c8fd5042a1c34311451380b60e740c592cb03263f94b1f85e10e2257447f183431fc251742c9973a832758fcae8839d2c7e062c2f0871100b64b2c0c990dd0a5651742e190db00360d0c6c181db0a25062e0c2963f0bea15d443f86ed1fc6000c02d805f09d6062c37087108ddb0614b1f85f50006016c02f84eb03161bb438844eb89d6072a376c1932c7e574486d86e18dee58fc0c285a126865ada265d7890fa10e769a3805a8317146c2ba818a862b132c1f6839d0fb60c522adc021085109ae290826b0b4510ee2ef851b0aea14e4285812927964e3c2b0426b8b261cc41aa86bb0de9062e0c5859c8227044c02d81bf00660b8400181850fd21c74198425580be4c7c3f480cd08b9062e17081bf0a72156c0c3c7e10129044e02d940300b6061483282552819016e135945d0316065421d811300b658fc0c2818721323aac27b84ef194a3be4376418b887658fc089805b030a3b24875818b0dfe422a21dc26b0226178437094e12ba22ebc38a843b030e00bcb79833f211d10ee37094e12ba21c54089826b0bc22ebc017843b2de51b8608981850dc217d2135c11300b606141358c910a361c1a135c11300b60614b1f8747030e) (ReplayFast.packedGroup 6 0xb24163939901f612a423e8bd90f7a32ec6d5862f1a991ef622194011b511ec65858afd15c62c341788b0684eb42e4bbe82748f5f2c645b38b5f15da0bc45b145659b9650046c14313809e03c43d841c78c0e106a0c0c5350cb103e601d818102fe03342da87e8804301b403783a90e224a8401082dd04e6008c07c873f016e4c6a07cc023016e11744088d5d29e634cc22f402180de4a84388806d030a0084a8f8513038e0b2477180f8838f061418985650a210086bc2802102fa0b840e38ef500450a9e254841e85370a9c6c9829b1aad0a9e153828d1ad51d360009638866301a49ae8f0106761d349fc417b866205ea22bc06926ba3c0422b87fd2a990ab614f82ab055a2a323cfc001030a1244acf83392c611e4e00090a88eff000439d877f031a42123bfc0011fb91de600090af06a242aa1a6d1d5069a46aa22bd35d1e0255342b984568e77000485047158b1a164c34b879e8e23000476790a08d9f1b0c2b885a28d631b542c686b12c722662358c7370b262032335d51f2b4919563128d288be30b1c3e582dd02525dc22e4cdc9192e372c6c194091acd0f9e2c283e68ab7000485145538002427a0a8c0011d75031e0a08eb302a2031c35844eb800242aa230c351235d10d611b81d10df61c2c95341f79a162984677915d1a0d02fe6e38dd119de360c6e780bf1b95074e70d88491b2d03e60be80f905910746328823682cb1944a1640af8a36168a02dc1290e21008601d96768003008402d8185015e00040b281d10efe32420e8c2db2a021cec33a866a82cb146c6ca93a10d9e45d416d8164800307dc02f82e1000200840c2967d03a202bc0e9855b039614e498f823100e107de0008021030a59f40e880af00b6324413a82db2a02156c04b41d1815e158c01040af80020084057805f0b92008405793c50a72500c3a282e103a24f6c118931e83a3008405793c50a72500c02f82e100b6061476c978508aa1c1c0acc03b030102be000802100b6061405785e120a200bc95981d1265e204c0ac96f283a3000401080af0bc2061433285df0d56016a0ddc3bf086902be00080af265e5074b7c96f3005e08840e884431ab902be000802100b606140dd97851c4e02bc2f2806d2cfa09d40be827305ba00a4098881108ba1962057c001030a195403840018042000499780af0ac505962a98d9481fb142c0fb878c815f03f401080af00020614997805b05ea0b6c35540fd830a000499781bb00de209a000c0af030a008402d80fd192200042ad871480030b840dd882322ea5034a6c85390be20594139826d000103f60c280af0042016c07e84610bb2177c28d85090aae19d418495d105920b1c36c809501ee219a230c0fd0042016c11ac1850f5d03f6057802100b6061407e82e100be500c2da823500661c5413984ea81fb061428480af0042016c3bc8737283a19d4b7984852df211841c987930612554407e82c68f2700840c285dd194a5a7a3bcc185004206ecb7b82192df25e14b798eab0fa503f60c28509009e1c7402d80f101ee03f401092b32de6219c1af95f50ef11dfe83297008e2b0b84a068165012d19ae19797008aa719ac2ae41dd96a22dbc1c98b7c83b74ec4a8740af8042190c010805b030a076c17080af28064f140ee865f0a721e4a057c05f0ac6156c0e5960d0fd214e4057931e83bb017c1709403278a16d429c8ed900461c54398806f0bd9076e0108043256604d4648818500b6008428492b30efe154cb4294e10a3617640ee41d183a2076c62c47af8bbe4acc02181350d551dfe02780fd01ee219c38e846a8aa70084a0d806f0aa5074657981d11685154eb798c91030a154c39b941d0bda1214b7c8ca50ef311841c9969e8aa732440c2802103765e142f68eab0df6154c3b9d2871a591aae28d97850ac219ac2d145198a32475c89946a18a3a07b431a4655ae3a59f22c4c1ed0406106a2b3c567005114de38586fd0d0511ce09a808483e714dca62407585ba00a403a86a083bb31e432a41cfa1ea0cfc88041598ef21dfc19f85c4804300840f9806f02b25c8c6489337004201bc0178069030a07cc0ac972319220b6cb5e81d3039e02dc1038023002e0334aa8969f2d8a15420e7c02102b25c8c0e981f319220b6c0c4806f005e01a40c2932f03760e3498d8f190df211ca089c71d022506260348799009e062a0acc02100de07cc0ac8c91266e0084037802f00d206140f9815919224cbc0dd838d2ba25af40c4926682b30084037802f030a4d74a0e8159265e06eca234189886207740e7858919850566ae881f3005e59b2010c1f300b606140c4967d2c5a008464896bd05b635741a896c300da056405b85cd8bea0c420acc1891aba07cc0108c91265e5af4b16802f29e64c6c17e81590df65baa010c18903e6061401096f30f7a1442010c18903e617ac6ae83a9004217a439b85110b9a5bda010c02f030a00843d7418983e61fbcb5e818503e61fbcb79932f03760b6c017805b283a1cfcb138995016e052440981890d5622bc5a98b5b298a0a5c3f1877329951fbe01787ee90274c9c32f955f00ba008a406c7e10cfd1f6e39887db00512026907834d23fd01062d192af0ae601023a6c04f15761d32402c08507a909d62be82748ffb00d43f585a5010a10da3fcc0830add1fd635396b28fdf574437045538aa6)))) (q (q (ReplayFast.packedGroup 6 0x57442c9857528ba000c0008185278a3d7409596390fc219441668b770aa51de601080110efe15d40a88003030a1de42f0851b0f011de639d802100221dfc0a8945d00021de4ae8817f2c725cea3bcc0110f261ceca2e87792e7510ee2f0843a82ff01b41d380210aea0614965817f066d1a460108575030a072434847818bbe10ee2ec843b278a3d7405087b28e77004439d477396ba2d5c2478a26820b000c3cc810488eb0e1423a474d85322972152c28d054a29d2174c2e916cd0ac6158829b107604921e8c3d1061d0b36aaf82cc81a7034c06886a88e7b0b7c38f80170046021c11d45cb870a172a367c00d1dc11ac630e88b88c6b414427240c78c021392008c011045a031a189d13d238a45948df802d236d01066c98da71a6a36dc1788c94806b0ccc9ae40118042061431a8abb006a0044ae89757062500d60638185004218d401a801102a22aec0368267004602dc38e86850a420102008c035018e061401086351d4e2aec39b80108d57107c20d80f508ce12c2008cf732dfa004231ac0210daa031c01a86351ee6515a31ac0212ba2031c39b8035000206141d381510f9a1ac2189c31305a1057e0af8e2d1c36121c55346058906372a251c1ed0c650d1e93384a31c0a48ec1a3924e8947496c1a284a28be32d344098c968ab7164c2c687db052e06ec28543a9852e531428541bb8ca61512058c0b103750cd62588893095507762da9690836f1f1c00b80850f41031e01a802100020614063806f00d25a1422e8491036e2aecacf931f03ba1c4c2d984950e2e20440c4962712de50745bb81ea83bb031c034818500de5a1422e8021092206dcacf931f006a00042f7870100461c5c198833512de58e45a641b780d2117401a806f0d6e008400086d50e621b642f780a32a4e1c4c2d9871702de25bc8548bd9083e0772063c03500420004063870b0b6216d42d985db2d2243ec24896311b9e2d344b78b711b8e507427584451b95031e0c28021006a031c2f787312b3e1cf482896231ee6054422a9383029a1e7c6e78b4d1b9625bc5b88c7f09d5031e0108151006a00040c283a70752178cae8806d0f9a031c27684f50b261484b1c817d036e4c7c2758d4716a625bc05c80b7083e008c3d18e90836f26543e1417d9996204404296cf002d031e0c28021074e05442f187cd00da57441d480010ab6031c2d18abb255e13fc2b987c500461e8c3cc826709624c6c05c86350be1031e01081510bc657440368185074e1f3436780290ab616343d289990ca2031c010803502a20e9c1d4806d0b1a05f436c86d52ba2178c00081b7263602e42f8c41f07172f646e241b796ee096c1c5417d830a05740be82cd056e25bc0db455b806a1d32050c7e1061100d6050855b006a0084ae880430aae17642ef851b0bc200040c286cf0b4606448328573265e5cb49e58f01067204d411080970ada42a45da85c5992e2d343178d368adb15b43d7458ba36646a41a091c28adb42a42a8907b0c0902862ad8035004217642ef81850d8615b4b42819101424cbc2f840a18042163401a95d10086155c2ec851b000204d40c380a11165156e2c580210bc2199401a85d90bbe146c0c286cf255e124404b81910b8a156cb13838b279613ac1a587ca8b1700842f08665006a155c2ec851b000216340c38491027a42ac2ad85c50696266211ac2dd004500d60108235006915b601094e10f5615ae9e593c48aa30d2c1a291a6806b00842f086650bbe06143554021804200d42f5439f8006189436e4335815a0cd21b9c02b010a106a0bfc17f06df00ec408418dae423fbc0c69098859b04f405b8023062200ec26642678f3213441664255807a0e141b74035806a43ec1cf4035a6ba099c12a803515ca0e7a12ac02104aa4f6c0c282670002170c1cf8ca5214a429c84285e706e60cfc959855a873f0954010878086e70dcc1cf8f392af5095640c800104aa42c2016c56d00590956133881504aa1544bc2802100024214836856b0ee6209c2d99321214e00b496990a4805b00b41b987bb0b15206612a940328351dce3b9818504ce05444258189102f02dc35a477384aa154401085530ee62ddc2f6870b250d205612a80210bcd154612a80210bce4acc2ad834b0aa11dce2a9940328361bec3b94255af0a061413380331d5653642da93c50a720952409c1431a6d1fbe3f887d50fc707b434147d38e3a005c01580ba8f972d346c182451cca34da0e7c1cf068a0d2c87747bda1fe43c2133c021030a414495087110f7a1cdc9ed82670bd91ef60c2802125421994828962308aa1ecebc28691ae3a01c2010c06f0041131659d94fb16ad062e59d819716ad008695084c500421cdc0c2818b00664f7c34885e883171c44262802103161cdc0c293df0bd216bcb41938e898b131403792a0898b062c01087370bba06442ac855705be04f42be850b02524e3a0c5c06f03164a8213acb03167608fc58b41b780022c0c59d8b57169e2bac14f81b6831704f40108737030a1f24388931f278a062c2f487b304cd062e0108737027a1f2498f93c5030a1c4413a815100da0e9c96283a907221774959855900f6025c01487e12c4e53cc32587bd169a062c000818505920b1c9cc80fb094212a45ec84c50496361a3decd5d02a21c44767813d0f5e1ef40c5c27302f2062a3dec001030a) (q (ReplayFast.packedGroup 6 0x644ae8870f1d663b34a2b9763175a1b4c14d83f51d5107de2d785b1009a1c9a0c8c731002217bc2f483a70b261634ae8803511ca5cfc28491b8806b1f8440686bb005100860108191006a506cbc293cb2806017c07c845c828b093c1288c04806b0644008802103ba1fdca9d8145006a52bc271935d064d00d601081dd0fee54ec0a28191006a589c008931f08ae150433390d0832300840ee953b0e6e07dc2ab941b27963b64a018455032215f407c41f78e6e0084a9d813b0bde17a4acf931f029a08c4a014035804202dc0578257016e0084a9d81f728365e1401a41f7804202dc0578995283a064ca9d813b0022051433381f700da008c3cc843e83ef004401080b7015e50744ca81932a760514a3684e909220d1a0a2d7890a860512057d53b263e052427b8035a80603e422a402180224f140108035256602bc38585b1009a16cc87d85dd02fa589c94382f90ae105f60088b71283a138c85540af804200d4bc2817d015e08620cad2b3067e432a0bec0350042065413392d300221de4333870f006a00840ca826725a6589c42592b30a8e4f14008829f09c6199c0be80b1015a45bc665863f0f1a005c05d857108ae102c01180d1013a10eca7181f6832b008401a97851096389c9e280110172099c96982cd032a1cfca2e82530d4205f421c8757261207ec30896830662332c29f866288732f2c2bb8b9f177e342c3518bb8866309c40fd417d80220a7c27180b10f1a05f20cac011004200d413392d3047a4acc9e28331098e13a40ca8438898f004413380b7047a07cc5b893bf032a18e221cc2f922221e1c1c996e086630044010803504ce4b4c27194af04b5099e42580611e024d741d393832a9a4edc37d87010ff900d60108011006a1c2c2d885b312de2dc4bc3941d09c500d64b787f70042004413380350e7e5174ba894470a2201b4bc38abb0f9a05f427142678fee004438787010a263b9c2f784e3074e567c5b8419587221e0201ac7f700420044bc3829f09c600d40ca8b710cae096a0cad787016e13f432981bb086e00bc1df878d002e008c06882670f32131c8504035806a05169c18331028900869e28011283a399499780210b5e16c402690fb032a151c17fc5dd256610e417cc58b0aa246d419f91aa832b25bc110804d0e0a4cbc11e86191a525e1c21984c3032a5124b1c4021a83a004417f855705f20e9c19c82210ad200822b8cbd5174e18bc5fa456985ba4cbc1648ee70f3e130a010ce6500224f1499780210acf17245fb441d89f6236c31788e080433994008941d278a0be41d382ff0aae0ce411085690ab20c84036806f265e1cdc33a867b016e02e439d802300061f5c1c280750ace445420e823d00420c3c5228bad17d2454217cc7370bda0be4ae8804305fe1564a0e8011015e185c92b85710be604d404b45f3a19e17cc85442f98e6e17b417f8557270601c419c822120a219949978e65283a1cdc0088abb015e495c3c6832f0ce219d405d911101320be426182d1246d0bfe9978e65283a1cdc00885ef0bd20e9c036959f067225bc11082ff016e130c39d879305ba1e7e5f18ec88f271cdc2f7806f0bd225bc05c8abb00da4cbc05b873b0fae567c1d383390442004475395d10f4614a488a841710360c3c60e478797f207545d54785809e005a3c0cc271812308c5fb8ba903aa516221fcc2718462fdc614843f14810c9e6138c090a9e52bc9318c1b064e307a3bcd07b21a11c9e3938d288e770b4409282c88e4f0d6431247258d462f5a390d25722211a4695992d30c3f461419f91868c2f3c0430f92cc8b932ea43178bd68b5b1c9430b8c9d10e90a7e14f85ad1826113462845ad8892112c60b42518496094468545a385460a8452644e989d22efa176c72705d902ce16f80b28adb02141e94553984653ec5fb434586a20d14912451583fa12863c282d0892b117401e801688af2f4c602824517bd10ee1a5834523f510e65fa8ad1174e304c0ad8bd485630ac478043099d660382166c70f1dce4b4c33342b186da00f405b95f4853f303461e844f18710a6e1f68c1c851b0c7c09a419598322fd46098c0f201630320bfc675061100865d88c2d0b5a00820bdc5150f3900866298c0117622b6c6208bdb17da1c840a18e068023008414d85930b1a1cc40bf801128ba000c0c2806f02f6500c39d81510f260ac42ec843926ba0a7c1668535032a549c5da828d025635cc1c98d6c859b061c9df429f9b060a7c67742b1aba21cc400081850bde1adc2d9963d2b2212545f2941909421722089c113002d0a6e008800328ba05fc14d82cd02f60544158843926ba500ca0d80212ac617642ef851b0bc200040c2959f0b464efc2b8832f0322025c325941d0ad90ac603482b0859b05eca01941b02fe0084ab185e1002200047909197233a10e49ae91992b220cfc16644398042146c0bf80110006115c96942cda2c6467489c9199005a466a14dc17b0e7605440bf802100de1adc008945d030a567cb1e829b06621e7a0bdc17f00de0044010818529c205ec9e2417f804200443bf857502a2000c0c287790e62164c21d87790042164c398873b00221dfc2ba815128ba00040c286910bb601b40bf82cd0aa61a743d284388aa75744398857528961e1c3609639020a2f92166c0110efe00840a887790e621a440bf806d0bb6) (ReplayFast.packedGroup 6 0xb6c12d410d821e574401085950bb6178c03683a7017202dc020810d064e51b421b8b71005e13e4319836b1dce3b34ab38f3d1e6e3c7474b834f05a90dae3d18318864f132419b83131dce1e8c011852909561e642c29261289e128c18743138992351c179c4490625043608780210b2a176c2f1858f00da0e9c05b804109921c0c387875b064e1e943d180230e1a043425587990b0a0bca189c44f08b10bce0108595021e178c02085db094657446418984821f010426480211ee617acae8810f09fa04ec00181a127065cfc5b8834704be5e1c457410f804217acae8858f0d6e3dcc05c8041099208f425e829b001a0dac087804300d201540d0819f08e604d42988fa30b0a51740a79365082e0cdc1a3831303d6351cb47410f804217ac2c784bd001a0a6c1b595d10b2a02e405b80410cca588c2958149021e1cfc12d410f8d6e0bcc38685f907920d1c08683c31016106a086c4c91a8e12ac08785f122ad01062648737008204341e5c67b077319d41aac02106aa17840378c7a86ab02e405b800309fa008424883550bda121463d871316e201a401186ab04d50d5624880b90006004c27e80210bb206849c1866516e200a413581c7838e107a135c50700264df418789ba821b000c14484f509fa4cbc39b84c9047a02dc05c826b074e01b4190833904420ac41aa867f036222bc45a88ab021a22f21aac70f0ce61aac01142b18a0e04fc00984f326fa098c18780e7126909ae39b8f730bd617bc33f95d121f606c40e4c347115d01060e486750aae156433d932f0e6e08f401080b701724f2c9e282b107220e9c2ee85e100de01b495992d316e201d4b8d828905961e64080802308fa3b9c76693ff008209ac20d849f26120d5422183412da233921aacd5719be362c6c48ebd1a5509ae1358443089236a2158c1c927964f1405c80b70cea155c2ac867b0e6e132401084bd001a0ac42f684850e2643ec3b381b716e201a40d381ab197e09b415c84e50a0212d41e5858522460d544318dc5151e52746e843558982112468042b1804212f40e493cb278a02e405b85570ab219ec99787370992163c2ec95d10f9e028402d804300d201540d0813508e61c5c9f281290b125e4473d82b10b0a0d54873405b8cca588c02d43b594be337c1548cfc86ab296c17182091c860102196c2e3150d07260e4806d00de02e405b873700420cb41aa81a70bd2144c9ef971b0bea450a1aac06d074e1cdc26480210b1e176c2ca95d10fc2203421c83b910360ed477383548773132421c8433082e0ee411083572a7614a21dcc337005e533c2c290ac876b57442ed881b22e613e42fe8355076a0ce41dc8ecd08ee4a342c28fb5267a3e4a21cc4b1096a1efc3d18433066e54ec2a2432d80da01bc05c80b7074e0e449978737047a00843cc80ff0202008c144847d0e1e1c4ca9d8ee70a264ffc33f858f2ba2161cbc8833706ae10cc3a7826b9b8a10f46c441c9804212f435b829b0bd6003477085950e6e17bc3b385f90e261c342d895d10b1e02a413581c91ee6132405c83470cfe10cc2ff86010956023423580cd0b0a0cb220ec4b508ca106a196c5f11a6e359c8a28cee8633021419642ff8bf6122c2468aac84c3163c2ca87e10e6e00a433f81ed0f1e1f3c35494cf04c10b365a681d5192d0a6e2f580611e0216cc9c185730bde5e6498c8701100d09ae0e48af70bdd06be36a8002804b06bc012423180da008a10cc75b005106463f3809681c30504759814d28361adc070417d8f1a2042010c02100222b4a08ac5a3147a301a07ecee7006903e676c8455029902be07e813f050d00860108731015e045409d953b03ba506c29c93cb2806017c38a845d0bda03e41189784822b05f408a80af0022507413382cc82fb04549e280af002205f4b13826703221c2c02685dd250e42a412386910ae10646057811502fa099c96980210022064410c978510961cc43bc829f09c6199c14d80ad19961c0c28e80bb080a4bea0c8c0af022a05f41338021002217849df85f30a6a495c18c952682fb02bc08a801104ce064438585b1009a05f20c8c0af022a099c969941d047a4f140108731002206442f68391184e30243c08c231752094c3924191af0a212c39885e10a360a6c3904115a78a0044732932f022a159c759870905ba02bc99780210e62004405c867b1dce064436e92fb058e12a45d68eff07ee3a3a0c8c5e12ba25d5c3324115815e4cbc732941d278a151c0088115009a43ec17f4115815e155c2ac932f1cca50749e280210e62004408a841d0ae21f9c0c3809500f616343258f7b0ef24acc31c86dd00da1f4c0c885cd004600f42c04191816a1fe4261812bada20d0480d4115815e155c2ac932f004219d409580950006142408a82c6815f00843988011032204eca9d81dd0bde17a403785930b1a09ac0fb80af2c4e0c9c095802906321b0c0828c2717ee2904af581be864f04ec381865101450a6e271866704bb1c0c3ad40af80421cc40c8813b03ba17a42c9858d0bde54ec13581f707221fdc008823d032602dc01480af0d2e26540a3878083ef1f84a2b419180421cc400893c512de08f405b80b903225074bc3829f09c6097414d85ef03ee0e4416d878085371c2c87d866683ef1cc42f4855b2ba243e20c8d32f1cca4f140108731002202e4bc381f70bd2))) (q (ReplayFast.packedGroup 6 0x1bc0348873138a06da0bfc05300b60084ae9825b0b2e1cc463d82bb090a507402093cb016e4acc96993c5034e450c0c88ee71d9a0f14063c3411da5016e01080530b2e574c020825b036209a2029c05b00a605fc063822300de5ccc034802100a202dc0c084490cf615640db8096844706ac010405b80a605fc063945d27964f1405c80b7283a010401085950bc2574425e800d00b6010c02a8069030204d423988070cf65e4c187841b0962115c53d821f96fa32ec0ea82f880b7014c0bf80210bc212f42ef85d90b1e031ca2e80b9016e016c12e417fa83a212c10f87370771031e0638053051202e4a0e8041004209840bf804300a201bc0348775256604d423988070c725ccc38b811304d612c41e180872a9a4d7499582cb045a13841f5830f04fa1d5c68c417f84c2031c02993cb278a02dc01081a7044617742f2806d02fe0b6c11682b300465e1421f417f84b605fc165422380424e0c063805327964f14020807100ba088c116978505fd088e96992b3283a372c11182f884c3031c02993cb278a02dca0e8041004200442e1805505721e641f49383034e450c39b867b25664b4cabf85ed00da008c77381351d9a0f1400d83411f363e747c483f32b4d031e029941d0bbe031c1e5884a818f031c010858f0342014c2f0807100ba4e0c96996230cca57442ef85d90b2a02e405b941d008212f4215805b0faa1f3c0988261056610ec198935709ca10741e0845704fa1d5c683427d8982117a130c0530bbe00840d085e1017202dc2ec84bd00b6163c12ec7d504b5088e5b38d9b03aa32aa063c0210342014c2f086650bbe17642c780b9016e507415c83e9067a19d433d83550faa080c272405380a65c8c02980c700820084028800328ba0154021941d00de01a4ae8801705363dcc09a8085022609ac53c83370446372a063c02103425c8a029c041004206c406381ab008206c40638053017209f42ed80410362031ca0e95d104c2517412e825a84fb507401095d10b1e06c403886b7097a00e47d18dcb068e00bc0718aa684bb02dc01085950b1e1cdc3f085ef0052203403685fd0346008c3d1827d0d51014e01080c50172014a0d8d41d1389031e0638021036209741b5825b056616d401080b72286069a1b5c5eb0a264cbc1658021016e09de03686210045097628885e90e6e096a0d8c021270650740208595064206c4b0385db068e372a0d8c0c7036200842ca858f2706507402080b701720c8413082770e7e0acca23846d067a01b401187a30d5612c41b5845704ba0c3c19b80e71a3109de06381b104b509867738ecd078a0d3c1a08f37005e3e5a0d8c0210b2a4abc2c78737265e203416581b10bb62eec25e41b185ba1cdc2f786ed00da02dc13b40c780420e0c12d82b9283a010413087130b5e16c42da8d29036210cc05b80b90f32450c011846b034e01b42c380c710610986010838304b61cdc9c1941d008217a413084fb134e230cb9f89912ba20754b1c426180420e0c12d87370bd2165495794030b1e0ae49c1941d0082203405b80b9064205243cc810104c2161c7739791066e1d3c1e2c3c516ad115e7008a9719f252746f241b18362230a224c0430a264acc09a443b8c6e202ca6541c5838a334a0dbc713036d09961328d6484d7169421b425d84ba4d92086c385002e12c434d409584b6000c3f3867b272d010602087310042165c24295d3012a01bc034805500a25c8c439973325664b4c38985af0b62096c11080b9073e19ec2ac8717057606dc009884704d5025601080410b2e06ac02080210b2e31ec39884852ba608f4144825b0f924c7c19c93c5044204341c882690cf6156433a87e70bba1b6c04a847d1d663b9c9ff843908862d0c64681431a6110e659d8c85028634aa134c7310f9217a42d78654821b008415d859718f612f4439800d197e069a020c041021a09a20c0c02110961dd402880690086099c96993cb278a4acc7139785026a11cc08987a319965614354818100ee069217fc1a703060acc12d410d821a010442584c9004202dc05c92b305fe010c037806900aa1dd40d0813508e61e8c31c93650962161420b843a85ff0434020826725a64f2c9e280b9016e389cbc2802108720b6c15f82b303f60bfc2f0806d034e008c21fc03b03050bfe01093c51096389cbc284bd09ca00340c181a70a361f3c215853f26ae0f0423282ff08770c4c89144398082096a1f4c38304b50d0e9cd876927820eca17fc4c905fd09a6a2e825a821f24245a8844b16b5043602084c9004202dc05c810f074e01bc036810d09ea000cb9f8c7b0642178c2ed834304d251b4387802308da1aaa134c0030a0e140c27e825f0cb23b9c011802904d23e0a1a1c10d0276010445997870686112422789ee868759544d7410d821e01b403783a7017202dc02084c900420434a8f85130f46008c3cc84b10b0a0d0c1f483c310ae2dc40d393c526010fa603780210642069c31084ed09de00ec98f93c503050f0e20b808529210d0e05c80b7063e0d0c21b8b71010a13e41e94343866e0c4c15e926124f64184926927106860fa46e2410d821e01b403783a7016e010426480210b1e178c2ed95d1021a0f0c33788570f9e194c2a294cf086e00bc1b383bf002e2cdc9ab8ebb00510f0e05c80b707861e8c01185290f320f2625884168787) (q (ReplayFast.packedGroup 6 0x3c0288011000a010403788730e2607aa012c011000a155c2ac8025030f0b843a285b5039e061a012c011029600140078011008200920b0c1870c4a551a012c0212566155c2cb8731090a01bc9698191116600944cc400f80224f2c9e28021000a165c398848525a64acc020962704c2003c0368161045a51b414b87ae82c35e1471385970e1e14d432c85610a3a069c0b0836f0305003e0088021000a165c9598195001d098600893cb278a008400285970e62121496992b318f60104b1385570fce06442ee82ff00523b9c78f815304c10bfe0108041000a165c63d80110aae0644036870f0fe21f4c0b881a68323165c39888730c7216bc31286828023008400285972a3e010483a87310bd24f7c87d801128da2d4c868401195ee25ba007c59703550016010800f00a206440088713000a0bfa0c8c191001e01bc2f687010042003c008800500a20bfe02081eb909607aa15dc5cb0045088e04380228323001402096271a5a010400780210342000c02880691d8a1f4a002c0110ad6001439b800f00de17b4389863900d2088c242801100420144020962725a6052c15c87d309f6230c45788a3116a51b40c842b9a0f617cc5da824528da1f4c4ad89c50886253a11fc77316ae4ffc59d4223801e1cdc002848500de0044969814b25660104b138223116600941164223801e008439b8041000a01bc02885ed0e2607ae03487d2800b0044010858f001e068400192b30082589c0f587f10bc217642ac85570e6e1fbc002868300ea45cc13a9793018d07ae00780110042163c2ec81a100821cdc0018ec50fdd073e010816b2805054e76683411ea1003e0078223001e000c00880210b1e17642f085df02a6199402096270fde34b20a9c0110bc2199482880212566177c2ec85950b1e003c00193cb278a0104b1387ef078e4d741d4822d004a1eba063c0c7039e4442063c1cf0f79003e02096270576003c69640759d66054c75d400f818e0104b13801127964f140078737090a4b4c2ac85570576008463d81a703d6177403682ff00ea0b2a0f5c22d20a207ac11f40c78082589c00893cb278a08b40078737090a4b4c2ac92b3004231ec15c81a706d61774036830705fe1a0c06387530c75031e0f68ee7018e3b32183c04100221cdc07d82ff0d060c1c2be953f00510dae82891430bd90d565bd8b6f163a0bc457843078e6e1f54a9f81ec85ff0104010870f0fe20b360b887d28577004495982ba8187030c72d42bb8082003c144801127964f14b13822d032a0e441d392d305760b345b38b3d2cc22daa166d3cb052d0aee96993cb045a0a5c14dc2210f5d0a5e86590cd06821de20cac0412c4e4f2c9e2822d0512414414b92b925a600940ca4297a7964f140208737090a4b4c012823faea61eba012c5f321960cfc866400f8082589c0078d2d0082589c008800f27964f142f080251e0207ac33285570042177c2ec858f0082589c08787cf0fe21f8a0f5c5f3176a08b41228d4507263502012c5e10042163c050400f802217842ef85d905124f2c9e280412c4e003c1e393b7004a08b40cacb6716be2dacb638b3c814300e40384025a79617cc86681950459003e00880210bbe17842ec85950b1e4f2c0208557001e00940f588b301410096332905100424f1402096270a1a0ce411688b30f5e0a5c3e7400f802200842ef85e10bb216542c793cb0a8e0104b1385f3004a028400784fb03860db47808bb5138a254c0adc1d502b5009600893cb0bc24acc2ab8025008207aeb1382ca804b010486585f3278a589c010850d0672433419f822c8023004401280212e4601bc0d0819f0d6e000c1408285010e12f20d8c0030f1903165138b5d05522cea012c0110082589c06280252a3e569469640258082589c696804100424fbc0a4896f2c4e043c0128020821f2274451823f1155034e00680d1060d0316010801105ba010406285eb18f6069c0b6806d0fa50316010801105ba034c00181a302da031403680410fa50316008802101a6068c0b681b100824fbc0a4896f2c4e3dcc35b90512c460a0c98495d10006031408740d3804216542c781b1008200449f7814912de0b740f583a70bb6178c435806d21a22d4c05680d3075107ae0108595255e004415c81b100824fbc0a4896f2c4e3dcc35b90512c460a1c98495d1021f10dc5a981eb10124822012c58f0ddd0046010810f00aa06c402096270022170cb9181a1033e500c0a4896f065a34b48b5914b2306009401791f084bb34b404a968704b9043e0209627036234b40874269acba5a1c23e8391174909765a48b1516522d2c10b8b00821f06c402096270042043c1658003034609a40a4953b00be0972134c0212c4e0b2c0d193c512de5684196805d007647cc7a7881116a5043e01081b10082043c09d81490f32500c0b4852a821f25bc04a90d116a6043c056946684c30b346c1425d82d21f4a116c5c51b0506de8a6918e81a700bc19b83391e3e204427c870d01a61f4a0d8c0410cd600842c7873700825a4cad286ef0bde192c09d84fb074e25bc46188af114622d40c8c2f1117906066778dcf1ace374410b8d3682ff04b49ba8cd90c822c7a04acb21172e2c345ca82171665016e93790e480a75dd43ab40418042014cae9805b012a016c01080532ba65074020825b0cf615640bf802100a2) (ReplayFast.packedGroup 6 0xec39e43b7a7c24ddc37243a796ba2cac5ab82b5144d0e8627b84ef0abd0e560148f0d19890e4e927906307fe4a0a1c6cc8b2d410e0e1c8843086df379c5a881e11b0d07467fe903723c646048d780dd0d5e07421b5d0a3063642ccac7909c852f0a5c544435f8f1a01c219fc85925410cd6abe8dca86632d346c181e11b9901e620d841f07aa127403c432795222a5c2738ac28627123c5c843098e8a1a3201ac72f00690a4653b8ab905222a12183cdb307460fdc8ef42ff8a36157c27b970085af13c42ce4015802a4672169c001174e58bc56841b983722b142a78a2e836f45640db42b9894e540c8c9865d23290ac63d4838c83971ddc0e540199fea006481640159fee40c406e8014855b2d346e7854b1b990a6e2a6854916910a5e51281d514ad09f651281d714a500568d4917b23920054818427b89da3ba2016d18b230a44dc8c39161005a462213cd53b0292017c0a7427189fe3772136d623050509a61eb83d084cf19cc197843284c330a46118bc114821d845f3424d89924da211cc645076d08b60f0878283df082c0f7421f80061f5a106c001215d07d6000948483d70a948a34115855a0452016c33f0059005600e801483bb54b43fd41db872a5d0a0e8c3ff0419073e27f84be832b1d143ae407580ea3b120c8c6090661018e0318426830f0b8422a41618e6a0e820a5c19d0cbd051e0a08308821b0014b2f410985ae3042070c0892915033e14e92a2809b000402640bf8002404a045c1091a5e09246d74037806e00ec0b740258836107c24f83d48043187c8c5400f9796113c5df4005a83a0014007938f0042009405f85972e460014055800f01160094276806f004202fc2cb8005015651dc0a340bf804a01bc0028021019e1654055800f0b1e00940cf940302f657440d080030ca208eca0d955b132a02fa067c0252e4600940378005001e02ac045851d09da212c01280212566033c028805505be18e40f5814700d202e41338b7108aa4b4c086827d1a8d033e012806f000a02ac010802500a20154007814b000612f406785970b1e16540cf8651086a500c11d955b029a0384a0d935d09f21be477094cb1f46000c25e80432ba201a405c8473082e1d5c1a3857e819f00840a58003097a0014055802500aa003c16f85eb0c7208eca0d845528ee033c044807d256612e425884170a3a1d5c1878d00829700140558025001e00840d0819b0bd618e4a01941b0475051e00780050c72214a094c1d1027608ca012c021025257442ca858f0b2e4e0c00280ab004a003c16f814700da08c42f185db029604ec28380032e7e4eac3ce94cb01721aac158414baba202ac16f865102ca1e8c3cc823b017212c4236978928da107c2948327061e115c0738d00828f008409495d10b2e00144ca80ab004a003c7b980710476124ca3680bf868e02fa094c005132a02ac012800f05be008463d85eb2a3e5cdc118823b0f320774014873103561884165408b83b61582012c005004200942f0806d2f0a117404581a70c4210fa045c02510960014036845d0f3202ac16f87a3132a17742f0839125660084a0193c502d21fa49d88089005614740d5828901760c3c20d823d1c36365c0af93fe80d701ac045824d04a22daa045cb3d049e367a035cb0504a23382012c00f000a0b7c010962320a200942ca845528365e02012c00520a2003c31c823b05be14e4b1180f8801f051c012800505be00840358051027e1c7c0074025828e022c39b8025027e1f24002864d05be04a49ef814d1cc904a639b813f0f9200842ee8559005204a4285857d034d051e010813f000a022c39b80250bda17ac2ac876703ea12f2087c0d1002d022e04580050156009416f8021028e022c03780250116001405582df021e00820a3c07706be09bc13c81a4821f069c09f806d04621e8c01d87992e1d022e0028025027e008425e800d010e07c4295845d00d2022a050c3e507f6492a045c5eb00425e14a114077834e09b40d54025800a00840128051027e1c7c16f813f00d2003e0078022804b4e0c0108595000a04fc2c786510b2e0b7c0558995004a178403b814b25a6588c25e95d102c209c411e825710e2115403f808b05120b2c65c830f083602846a38c450626087a050d111176a09a410f8de4804b0014010813f0b1e009412b86ee804b001405580210b2a04fc2c786510b2e0b7c05081610bc6176c09480290f9e00940c39287028e043c13d8230830f00840028595014205842f1813f0b1e194416f85db015608a4169823082c302ac09f82df2c4612f422a800d03e25682050c00501560b7c05085e30bb604a4b408230814300842cb94bf000a2654055858f027e0b7cb1184bd0d6e0284ae8808b03e211ec165833508d5052e0108595027e163c32882df0bb2177c2f0812920a21f3c29c8238821f4c2c354845b2b41010630596992615009677095af001a4b6a007c0870ee900160209627001e0014696401197025bb45a04005801e001400885570ab2061c002800f0022052c2ab80210b2e1cc424280412c4e4b4c012805100de01a4439863903221c4c15c810e804b001400780110042165c398848525a615642ab80412c4e31ec0c885dd00da05840d381710fa601d414d8274802300842cb87310082589c9ef85e90b5e16c457b868112de043a007c0250042))))) (q (q (q (ReplayFast.packedGroup 6 0x160c1c883ab00da0e3c1bf823105764a7427d80031356260c43c8289284d0dfe17082df2a76168a1b6d5d303b202dc65082e100be50340c387a3033e164c1d5962283b313ec4d581d9130503f61b68f7b01fa1c4c01ac5910b32515c0d7803481fb0db47bd872f0b22166401794572ec61b5436986bb00061bb407e8dc507da3b321b6c02f06da1ccc05c962509b61b4c1c5436daba600bc2c88599047a15dc1bf80430342014403481350006005c403847306da10dc215437f816e1994b1180710b6e061c24980b306fd15de2c183911b9637346c182ad0aee4c4a10cc6d9000608622b5c6c70ad5086636086cd04320d6e1ad833a8b6f57d419b45b585ea1d0a0f6c1ed26b516ce01188450051105620a85b107a906569f092f1032915762028f2083e707ccba9855c83a70e340e945b1a50a107a2d7cb5d16562c5c10b87d88b571f0451845a9943e2c345888cc115fd16965ae8b5b16062d5c35c8a26890f2a3c6e284871b91168e2f882ad227d109e1388267084e4d6c16e95150595167639c880c8b2f0f3c13345959f9a08246794593a7c23b04372458f9b0e379c5498c990542509a1f0c3f1239a472c1f091aa8b1b09c48dd852106c24eec1c7426784e246ec1338426851f335466f828f14bd0ffe0a08eb30b2216641ff82968b171944199458999c65a1c68c4195a7c25e248d881948b0b200c34b860c8aff52fc984841a88d32cdc16543ed87da3cd2133c26729950abea9782af25022a72157c2af052a35aa202c2db05ba0712171c40526c9099623090e8838b071452d82e304c9071617181c514b510d6152846108be49a2083c09d020d0a2e1458a72854b0a94b00843486675cbc12d41bb866606ea1e6c3cd26fa1b3cb6a4147828e200a1dac469076910d621a90e081df03bc011457d9932379c6c38a930b56174a23fcd0508fe341a2bdd79125ae096a21bc0ad086e1bec381870b0431030e0618d468af302249ec44a38a42128c26d88310da6565a2bbd3f50ba115c60fd9149067915ae31486bb06b6200a2b4ccef0acf106c9848208886b10d488c420ba1ca44a410590c085e71c0c385870f043108d611a81fc81870bcc061437f855a360c64b8dcb169a056c69b42bb8ae60dfc15d451184d20822152d0e12232085480f4145828a2142045c4ed09ee13e4b0081648023022c008423f854a356454140c5818a08fa124c4471a050196011833900ca005a121c2430a22342c1248bb8849f5c742e64241849e09046a843b586fe008a151c2a30769158656794fb15b5156e36c94128a7f589429f45598ebe48422abcb05165a28a45b6876116cd15463fa84b0881b0ef420d43df9a1610341ef45438a9a315229fc49726ad114604181fc875302b410c83a90e161144b93453596a6463a298cacf15962b243cd8acc89bb1374868452bad621312294c0ad295e531498f40f781ee000c41d443d96ce2d8c21e8b6084872b7c5658243159109465ad8b1704862c0a0a2c251028a2ef2289d29921411446127824117bd0f7e1ef8d0a80cf16fc03381cc885f106c20f842f0f7d13fe86b857b2191089e2d581430b9e1e441134087810e0a1226ed0e5042244a226ac08303fd0a06140828302e61332151c2a31b260abc54043f1a51a13741f884d485af0cac90c42a989fe0b5a14ecd910a96363a148c2a9052236c414e8d5a845b374c6f48b511bce361c2d4822c85470a8c1508a9c89d337946f38d8709d2374a284d535105233f20ccd12703323faa280c23b0e790aa614882a9051e35ea274c3971091139e59b801683330664872444197f6212461c418dadbe0632185c30b19c229841548d0c8477003411d8022806b0a5c29d803484130824220430b861636841578a8286170a8418540f581ea008a272c3890fba16dc23444c9870a11ea0ebc00103ad131e0028c03009a3c32261c13f0f31130609a84bf81e2008a25cc43b05730ae468544ab85be020ca5c44a789da4f8a0ebc4fb112a075c47d43b38c3a2272111c0030ee9020e0418222868716e478640a186860ecc1fe80a089471ce43998636893f1aecb8d449189da13e4803448da04a0554808448b99c62c240f08d1a890b032c24243c784de03d4165412b82561d5a0eac1d524290a6e14d83c6890b127c08044779b9a2d340eb8c9688db2b4460b854b18290cbe290832f0d76167211dc23b01a2577a102d02f040a45e2232cd810c0208d60438083046a07ea21dc43b213d118668584611606152c67d44618a9e5a22156c2ad2c8a2da42a48b6a88b712c4a4843ff8a7a00d20eac1d503c2075c62f434d87fe0d3222cc62d248507b68a481ec88af09a43ab433f830a0cfa22ac04d281a300a00cc019003a006c7eb4449a092490a046c615011910ee34a9012866b4a3c19a4435841642f20eacceb03aa31aa218cd0f1a320e5c68d442b866e0cec2dd8e4c884f0d8c921441d80023f621ffc3ff08c246a21ffc34b07f70d3c8e3407f80fe1d921fbc2b9119502ce059813f0f390e1e1c4838729ca04848a143eb80ee07fa1f4c57d0af21bb21f2c6d30e95099e33c826686d74c341b583d18c26404a1d4c5d707510d26902834924020d0490343cb96520764573434986920d3c8fd429b8a9e0a6c6df43c785362d1a17fc2ff0d090f1639786de852f169c401427d852e09f40f08a248773) (ReplayFast.packedGroup 6 0x84686990e7042244b21bcd0e5216e41cc86e90e90762438a0a3c6290d761b1c0a3431586960c521b6c77d21410a061408b3883df538c10741cb8e8a072a0c7c18f03dd06ee2dd81ba86a701541a94359827e0de21a8c3910b3d044e16e8112815f046c057415782ae5532199c44b0b590c5e397839e860f0b6c0ba42f398a631242448a4685cb083c31e923685ab0a5456641eb855607ac1498a7083fb2f3c51b848f1795021e0fe808703f508fe11f97148533287c564829915fd0a960f58cd30e9a2ef210ac47f1a01084e73881971b7d083e10a820f04264062107c211041e409a10ad0c921b2085480b42818df60bca083c4a9020d09a6b008268837f48dc3b681be84d348dc0dfc1c5037e342a133c08303f10956872883d204508b609387132575089e1f78d2083e707141528d0b244e48a432e922c837b0c1c1d191d907fa474a0d7c11b0b960e22073d3530dca0522052c351204901fe8d0865d234900d611e80350a3640ac05c80b70ac612046dc882f0abe0df40f9867b0cea095c786804b00fe0be403780a504624c040d18555237502967668ee706823c9a03fc4811b72146c4178f0d00962f641d085470b0601fc20f85690db2166a03fcb511b0e379c6f08d3919321cac32280a5044d012e65081d5025609a40fe807f071900d601a804b05b6165c0d786e10096094c12c80b9035e00d4073819f85660602073c00326920bec37d86f928da039c13c81bd0292067c1048281043e0abc13241a18eae12345a940e781ce2c0c22f978681cf14442b380c32f0e2d42025c1af006a039c02581a104cd050e1ac88ae8097039c05b80b9035e00d4199804b0b2e0b742848f20809700d40d780b9016e0ccc07381431941002600c978721463f741d783170f6e1d54aac804b2052002417241d98b16096a0a1c2e10b2d039e05b80b9035e00d416a819d04aa43141ae8143068e58e4118830903aa1e64073826f0595050e1ae82d5033a095486280b7017200d4650814303b20a242c182712d0208b21aec2df2a8908b65ec82312bea12f4854807f066a5cb4116414399420d741e8825720da31845818143199d095616a819d016e02e40d78035027609e412b822904aa0d74b1c875903a90d76650829684ab06740d0805f20ca061c9f08799108a0954165849b09cd0b5605b80b9035e00d416a833380060d1c03781a3043e0ccc1a6c39d19ba4862199c405038a08c40b684cc85ab000c199804300aa01a43ba82d5026a0a8c1b985948667087c1518331214106f6a9d81492e3e06f404181690fd1099e1e7842704ce049c332858d0755076609f81d912510b5602180690eea04d404142bd96da2d945b18b19165a3af458242bb84ae18da111d53b029206f4042879483670b740fc41af835e1c2c38983812c0e06cc030936500e202140d08222852f0a5c85541af806a06bc8dd83cf05760ce427780611c9a01c42e58043026a1c5a0d7c0b7006a01bc03682d50666148413883cf248655940d7857503461e3c15e826704b25e4408e82cb0b0e1baa199c02f01722f6401a82d500da01bc05b91bb04e20f3c19c83a506f606bc19983d1039e54f468088110f3210ba199d3cf03f63c3405942d5a3760cea15ed4cb094e18dc65b833a857746ecab2835c82bf0d340af429787a208ec685865d216508ee8d7903723c60b548c0421985960b742d941d3a14642ac1a790ae839f118485741af85ba2cdc266881081fb379c2a58de8806b074c07e8599006a0d1cb1c8219039e169c69483ab035e1ea210cc06d00de166437e870b2ba6164410c8cb10db2000c0d1955d04b60ee422e42198e261c2c2df85bb029a096c1998309017202dc39e8b2504760c3c20d838c806b1c4c38595d30b22166429d9607036600d42df814d164e096a0e9c21901fa574c2c8859903a658e418487e1052e0ffc2a241d3805e3dec0e980348433574c07e85910b320aec399947f09b601b436087a50432114cb1c4219805e074c10c42bbaba603f411e80b9016e0af41a3963900da0eac184838f05763b34773834f06823e5a15ed5d30b22166401781d3043212ec15e815f27924a3c72685cb2be90af6017839100de0ab48ed9407154e2aaca2c8a8283a73b34773834f1e6d06ce29d833a82bf470c1fd91a881fb16442cc80fd02be1cbcae980b90442095c2d381b30daa1b4c35d862d0dee000c0518ca1052e0d5c2dd83cd09b637141d5833507e2470a0d9c80d09f61d1434688af0366253a0e7c72f24ba34a20afc36d0e2603f40af81a10006574c028806f00d251fc40383770715057e1b687130dfa03f42c1815f1c7a502c0e7947f2d46136c1fc962519de0e4403691490da6416c161830f0b1d073e71e86fd0e8a16f426d805f07f2589436c825b034652bc0b481ce82bf0db438980b72ba6057cb1195f50715057e1b6870b01fa074cae996910b3202e4a368ca1066604fc05b871307220eac03682310b761ea43d1879902bd074e2c885bf0b7a0eac08641cf8e16166436995d90f8e16120afc14d06da1c4c385823d02be073c199415f895a0af40af91cd03a507660ec83d086db0db471e87330b2216642c1823d281651fc26d9625072201b436986c106fe02e45ec87a50af90dfe3d28ca086db03f42c895d306da02dc1bf87dd0717372c6e68dcf1b062d340b38dc286ff)) (q (ReplayFast.packedGroup 6 0x694b8d835126320e1c19a843481bf5cd418b407f849a54a400292b306ba003c200857b0072000c05b83212ba213b4278833b03e61ad403f806d046213440e284d50412099203fc71104b6000c002863500e208a43c684c703e2037c0e2807f184d07ce001800503565c6c25e806906a2020c0e281f3041243941a291a319f50936a9492b306ba00e405b82570642574427684ef09e24c7cb9a8343039e1ad4388808704122f02043c4512e3a021a0e7c003035606941a89584836b2b7c56d844f0ac1037e156912480730014959800f080202dca94803926ca4b5c77d8ccb0df61c0c387802f0e1a57d40f283d1039d00e60078401016e54a4002803901be095c12981b5049a0b2cb12826d08be0ab4812424d85be07520b0c4d108b9037e01c800f016e08f4a94800501be09640b0962505820926087826c82c30b6c2009529000a058416781d5044f04ec0eb82ef076507561a8863502fb13441184161856606d416d84012a520ec419084ed263e058415e97871a1609240c0416187a2014c24685ae81bf003c05b952904b60d746949735036a037c368962528ae04e47bd832109de0444afa806109ca0ed41c74111800a0eac19a96dd000a3c340ea90a881bf0b44165840106a2093431a4039801e02dc002803905be094c11580df0e460c842789681030e57d462b40df827e0b2c1e381f10f1a117201cc13f001e02dc00281e50322061c06f82db05ea008cafa823109be1e342b8832109de00e415b8fa281bf02dc0f281870292003ca94800504b60d7469480232bea08c4034972d01be1b64368833d066a01dc26390a881bf0b4416595d100ed0346184861d10c222ac46087f3119d00c6018806582924c7c13c818709ee0562018d0ad2256055483e400faa52106405b800500ca4acc007800300620b6c12994c707f24c2410484611a1609b489580d12ba21b8a068c3e7089e21f2018c00f000601949599529083202dc11e825b06ba029406f8030814b0efca57878d002e2044068803b032a5daa018d5290832000c1fc80c5041200c426c832100da13c44024031800a089c088400f80ca4acca948419000a0294b12817d05b6058412982c1261609b408783bb077e4a2c13b82ef08c2342c173878d002e204401895d12c5a003a177c3d100a600042468ad084db1d5c11cc461224905f60528065256654a420c80b704b60d7406f83bd077e52bc32b817d02f61e740c3813b101e005c2aa94c101a20b1a0bec13f03fe09bc0be40dfac4a4acca948419000a03140888223018a00143ab902504be037c1fc823882234acc002912308be2d4c895912d01be197461b854d1b2207841e840a580ca4acca948419016e00140528253298e4c2408883bb251609dc84383e704da014e1e8802f00a509de891827708c244aa13bd12b225a0f4432e802f091a014c5ad426d90fa0fbc22797871621044620c9309298e001408882cf03860684111c46108be44920d0c1a107a1070e98f853d044609e2088d4c705b61064002818f0566043c891875705de118400091d4821f117c1c484e2814b01949599529083202dc11e825b06ba0b44165821b064213b427a8351049a136405283bf021e52ba052c419031e0014062811100e2017c052418f83860fe2088c1110eae089a052d1232cc6117c0528ca0818b04fc1fc95b480cb54a420c80b7047a0f5c12c82572a264c240628003064213b427885230a3e1b8ca9e973507f221ec13683bf2ea6005c032802f0076063a136c26d07aa01a4042426da612082413b826d038a439a1fcc3c11086005a062d5132a52106419084ed09ea148c28f953d1a525cd437982d105960d4406283bf2ea6043e087806486a301a41038112818b093406240a58eae0294b6e40c5a8560524984835100e25bfcb6e80610f6203121a8d42b000a01c4b1180610b6e0e641a883d087db118422f920e850f046416882cb050e04f40b6871c85e731341794277800a0e44ae8971b0e222b240fe8bcb177a1dc45e6424d85ba574413b4115838a1db408a422790fa0f9c1f78227080e093458884431bad0f36ae8971b0e22138a1d8c84308e2005a1d1c4e321c904461f390871bea111c7348abd1cc1037e5a983cd0a960ee206dc25b0c1e001406d8111027e08a411583b100be01b40308069123640cc8e18ff901be0c9a088c0050ac6449493790e50daa0e8c6fe8b930a9e39c206dc56308c2342c6928b0d14ce33a483180db02210f366fe8e67088e39c21dcc54d1bfd0ebe6a981fa847308e41d743b185be140211cc44f088a08e21d7c3af0826120c55f43af9bf6110c7314239952a120c6f641e99a0e38d45b38e371a8a38946b981e904710e8eb5690aa86cf135c9bd87ff163e20e424c418fa33e477c8ee917f031e45920e8d1e103a24682084c10914810aa6154881a862746a418991c284d700341df826a842b085467188491a3106ce0d9856e861b2f3c177830d177904265eb8c21184e042460f4217959a2b84565821715bd0aae2b992c506ce3b8435380d285270aac1498a22871300041e8431387ea40c2060c5510595025604a85ab16620304189850485d30534045814884bb0ba48c8401f9a5a097404a801f071211f43a9439fa3124584336884087134ffc2374381806e068a1bfc2df080a34b47a742918522467201bc0370f11) (q (ReplayFast.packedGroup 6 0x1184416835f2c5a2e7c1c88bcb17722efc3518ac8802b02e40078005002a58942d08c5b018a158c12b867b0ace1c445e040c5802a316c00296250b42003c0ab8257018a129c8ad871106720c2c1568c09073a48c2062c15704ae0b7c00a8c5b00060014b1285a1016e02e4007841b014a031410484610e2207445de8ac903c22f320abc01518b6000cb1280b704b65cb40e082dd02f9028e20d835d1a524b4400340158172003c00280a30316158c12b867b2796159c263801502a21ed47904015800a062c2b182570172003c33d841b26124f2c26380a30ace02dc0c78157046257d417c83990029063e00184d1054a42820c5c0b7001e00140c782df04ae0b040518003031e02e405b8257044608f4002811b09a20e14b1182bd0722100c1f2857b0e22138c0c584c704520e8c02d82a48317062c8ea42bd85be003c20b80a50785088e16f8003001e001420d80a5018a0824111426f946a286c51f8a4714961a8c51c418f800a063c170824998063aea0c7c0a3031e02dc00780050492061c1188c0302be5cf485042498146000c0c780b709a207060e2819380ca131c850418f84b602e400797630c5a3dec0c984c72c7215a2051c0b70172003c00280a30ac60b1c16882570cf619d416e8ca7083e1c8c98481c10852128427a84d0814702dc05c800f000a028c16f8257058e0b440c786d705820014268826f0ede05ec124418f816e028c163800f01720b44653818f04ae0b7c002841f0c520af4160c187046257d4601815f07150af616f800f02361344b4083c30ede05ea0c7c2dd031d028e14480b70172003c00282c705a2096c16e869d194e5d8c3978f811a52028c0c78f7b0c96131c003806d00c20d1c19a8565151e18146e4429b858e0b742e642398df61c0ca3284110db907ce30e88ae80cf50540e680671945065e2718552831707cc11c818b2cb6065c14d426987560d9422d421188f20f0a0f5c4d1058d058608e811b02c104be5868a1f161604bc9bd416181063602022c1eb0549003e022809d001e54a40b0805504d10586022809d001e54a4002821f2566058415f83530d0a1d4c05d84a50242048c05680ab0642099c69684ed07da3b640d04161800a003c02292b3013a54a43a984a90b420c8427684f10176048400282ec808b0584007804500a20c8427a81fd8e3a07f2022c0052a52003c9598161057a4fe4ae8806f04d202d420784090f12136423a804514a20b6c38787010e1208b428b821084d30014959868500d202ec1348123015600cc13c832112de13c403f845105dd0af6342813b03ae25bc1fb426981761c7412ec13b03ae25bc21d889c82c30c8427a800f02c2414403881ff80ba07f63c480ba833307fc0b1c2c1166d058619084f509e213b4ae880052566003ca948161034e06ac1738685017602a4056871d1db20fac0b6896f057a0bf4958416180da0c8427a84f109da574400292b3001e54a4176809b02c607fc0b0863c82c70014a94800f2566574419084ed09e201b4176840f016a1a1427a819905fa589426d873b0df21c04134803702c506660029529001e4accae8832109da13c403682ed0812103c05a868503fa4ba47ca823703324e6416841fd800a54a400792b32ba20c8427684f100da0bb405a840f081213d43c481fd0d0a4c7c4b782f316a64d9466586fb273200bc98d8d2d04b90bce6ae824321a10bb634280bb024602ac76c845112de0bbc230962d15910b9e20795292ba25c6c0d38c7b006e0b6c38787010e261c2428b42c186b204fc24a803d29660b740b74129a7563b5c094417f9a5a05fa12fc1d704be13ac13b42bd96a609b20ccc3cd033108ae19b83390ca64d92108c6e310f608441cc911283f704f409f84a1000502c61cd85a4801f54a400792b3016201bc02a832129d213d40c487850e1e54f4773815104d6138a058c005256602dc007809d2a52121410f82bd29d20b0409f84c310ba061c19095d1095213b427784f1265a02c415f835306ba4d540fd95f504ae08ac62b85b5005102c609f968300e24a84030878d0672495c05891112dfe2b64568844315b50b0615e800f013a0c8427a885d080218d215ec00f256602dca94832109ea1e64ac38230853b075c95082778c3a2252007c0b9001d082e12c97350de60b2a0fec8430e121a1a0ccd5d10dc606640fe820b22460bcca8e960109e20c820fec6e3179e07f493e927f0d5e48ba109cb9f17722f2c3518bbe83e707cc0cb821284cb0acc2ab425585360a840dc42398f7208e45ca8b4517260bb42a485d482ff05fc3dc424d95ea2e0c59086ad16e505fe0bf8239ad4a5a1c11c41f183e214acb5d96a5032e08e65a18b4905364dea0bfc17f16ad084e14d829c83e707cc1dc821283e7153c2a58dfc83e314ac0f8817f19b65c2a0f8c52b02fe5a94b43829b06ce2d220bfcb95145a2d145c9854902fd037e10482830549021e56f876b15a101fe230820d159100e660f8c27181230940ed8c1a801f00e400292b3001e100405b952900fe094c12c83212ba213b427784f1263e021cb128735075e09b436e82090e064d9422f408785b6000c17d93490df21bf42588f0d0762073c043407f80724acc0078401016e54a42bd835d00fe1274b1283212ba213b427784f10676037c00281f10d6a1c442718255047107c600180050356) (ReplayFast.packedGroup 6 0x4194094410f8ac61184152810f234200040a240458ac634b486a90c9008a021a087c56308c20a948fa4095a2ea158c388896f048e07c2035c563073211841529228800f0054002806b000e589417e80950b4209c41e7915b021e04fe09081fe821f589422e82cb05ba0aac59b87d2812b005400382fd027e01b404a810e827f005400382fd2c4a04fc63d82cb05ba069c0b687d2827f005400382fd18b5040e22e87071959001e00a800f000a001c090805d00da018405d878909fa04ec27a973f0abe039e4b781c8818b08cc11b8541029902be09f81e30f19001e0578007033a160c0358289002a003c002845d00e209e41c880c505b6574c15995010c8605bc408857f089225bc0d085a8818b11740ce80c50e1e1c0438981231dce01d410c85910b32546c1d5856316a634b40dd886b05010316011816f102202a42ad83cf0756116c3e983650f89001e057806b002a025422e8015015e0254035800f000a001c16d95d305664c6c011816f1022099c997864300e231ec37c86fd01521c743ca814908b609a42648211080606844b78b04812b048402e80bb18f61e22003c015001e001400382e10e1e1c0438981231dce0864a8d80951a5a00bc0a98ca0800f001403880af18f601ac00a800f046205bc40887d30152001c1348468800f001403883ab194e001c0e1856329460312003d51b0c5a1cbc653870b0c8e001a057c0e7002a040c78c931b00e2414437c805d01761e24167813d09fa140c27a80ae820701ac07382db0462001499780150c8601b4408825f0e3a4c6c37e86f9015205bc78c800f0756116c134838f08f6084401784030971039e03580e705be02ac118810e81cf01ac0078005021e01b407392f50b4209ec08183ab0daa156c98f94a30b6202d414d8514821f01ac00a807120a2017405d878906b204f425040e780d60054007800500da039c7c085370d0a551c1b981fb090208c40b788110e3a106caa683d52ebe0eaa073c06b0512005400283ab02121d140c38cad29461c7401f80e6821300142b1806d0722300c04a8811032e0ab4b1640959a5a3c7a044cb5302fd01ae00a800500d6589417e82cb01120b42043c095010d03166968453055a464a051c1d704ed0256236876b0a8501ae03581190512005400280a30b06052c3a486432c464cbc78c931b0722031438c86fb05660f3c05d811d023604643d1809481af2de457d82d91711025604782e912de4a1c04a85a8818b00143f6810e814701ac08e8119002a190c78c80a318f6069c01b80ba8147001416784d104e60a72035c11d02320054002806b0ac602ec051855f09ea146c2688037034e0b1a051c4fd0c921344a8d82ca80d70054002806b0d0a3e0431682cb011320d4268406b802a001403582ad21a901de09e83090c3a31ec45792a10369016e02d825a802b003c0028015006a06ac002800f002a00d405b807705b6094c12c837d2ba60acc0519337298e456c118808904561b840c040a3802a0014007803500ee069c63d82b305ea574c12c825305b602dc05c80a3030e008c11895f50ae2450c02e878d0c6a080c21683bf078212c4824841481470054002800f006a01dc0d38c7b2ba60b6c05c811b00760e1400b8085079101de002800f002a00d405b80b90146035cb1282cb05ba31ec062807703aa08c420184d881af028c002800f002a00d405b80b918f603140c380d705960b7403b81d5046257d41fc8403066a114c43d91c481af0014316856304b60b7c22982ad046257d419a91c6818b0054002800f006a069c63d80b902360474310803b0596005c0428ca6814700140078015006a02dc05c841f0836028cb1281a70112061c002842105960b74118972d0ac6114c0af82968147003c05c841f08360a240028015006a02dc0448187014631ec007841f08fa001403884bd00c22e6c19b833508a60be42b240a38172003c20d8015000a00d40d38421083e022405b83d700da08c422e87131d9a04d4ac0825b0036196c1d5838f005e0daa044c1a70c42119c04480d680b702e4007841b075a107c05b823d000a0d74011846701461b4416580d109a1005600a8109269204240628005002a0df412c8253001e4d0c17d84a720921be437e931f1e1a016cb11807125720ce4b8e8347050a0b4c15790a080b7005408482fb0dfa094c06282592686129c98f8f0d000a1d2c38886fb06fa0b6c05b80b9072208c4137816102ae5e1c02d807e82af138c3339365005e100c0714109818a001400a837d04b20b6c05b817d02ae04220bec13d0a0e075c30e935b1441042600a82f5018a00141be825904a60b6c05b800f02fa4d1c95c81ed0212129c8248339049e0d1c9508c088213005416d825905ea0314002825302fa4d1c95c81ed00e201641af860f016e02e40078ca7056e0fe41df8311066a07a42f3810882fb02dc05c800f000a01b411887a309a20b3c0328ca70ab618a431886bf039602142bc83d50b9a0eac1d487a90b01031600a80c52692005405c800f018a02dc16d841b00060fe420f93430961031600a82530172003c20d9309000a0df416d80b7044e03140abd3372c4a08c4087c4d1059d031605c800f083e001497a80b7002a0b6c05c800f08360fe4129841f000a0df412c84b1001e149c20d9309000a0adc1368065021e0bbc5cd840d1a16)))) (q (q (ReplayFast.packedGroup 6 0x50442b812f1ace2a3c14a8cee825f42847358d3d1be237e46b4950b2a0a5092094c05b025204bc09b96ff18ea3eda09bc7e516b104be2878d67151e0a548518d63202504a6850802f06f1047e0329618822b003c01c8005022a00d40d24115800e003c037805b000a001c65682d30072045440b82db05ba2f9208accad04f217c489c410fa4b22a02052cd0b08c2333c67a8b0318c2117c05240df842e2b22052c6f508c500e6003800f000a00e4052809b00de037c0cd877504f213f427a855f01a3016c06840df814a001c05a806f00d200e400780df05b63c64321816f023e053c167805b12de22bc26840df80de01a400282c705ba047c0a78351098e13f427a855f00b607ca052c039000e003c1f180a505b601a4037864305fa3c6498d86fd01be01440cd827912de043c011871d00b622ba087c00501820e0c13240df80720f8c052800726361bf478c82fd0c86003c05d80a900f2037a06ec00501b9037e05d811900de016c0348005059e040c0a482d301bb42a44b78382814b029401c80070086003c0028051033604d4034806f04f202ec3e980a9015a13f427a830901a701e42af963101a325bc45740c1867610ac27b84fd0b95029601c8095800e003c05d8119015202b403c81fb005b01bc00b87eb006609e4263802d05f21f2c696407980de0cec21584fd0fd500e605c803d000e003c037800500720964ae982b306fa060402dc15f005e0d1a01cc00700d2003c0218135016e008c0cd8cad00de0144002825b2e5a00e433a867b06e6107c35580170d8a1c8c27e84f51bde170201cc00700de096cb968069001e010c09a80b7004607940cd8051047a001402d862d0596030408980d50072105a031c39716ad00f60038043001e02dc09a86b480730eb4068403799f2337c67b8bbf14be120c0fa40158c062b2a003c015000e000c09f80070006005401c803705be11743e9803b034500de00a800705ee00e400a80070006003c002803d0cde02b405d809b0f12066401b806308164d946658efb0e1e15aca654063800a003c00a8007007200f405680bb0136000c3c4866f033200dc03c80632ea6108c34240639a5a052a01bc0030f121db404a80632a8e00dc0d44063815a215c2b18d2d00c50256001840b03524d94387803680c7000c1eb806306fe07148fb914b23de3ffc8f291f523f24d8c01b916b0a5a0c042fb81370f59018e11c82e30dc500f60038003000a00f40318095014a10443169513025e01c2052c095000e000c00a80630072551c1c04095800e000c00a80630f12026c05a803d007234b404a8d8108221db40d181150aea10fc01b8f570e0201d426d8b52812b34b400280030f12026c0a5807983de058c91b4063807a001c0018015001e001405d80a900c602542ba8078812b02ec054800f000a1f142b9807988b21a14240807880c7001c001801501761c74054803d0072001403881a3072215d40b680dd03f258949218146807b00e400381aa8073001c001803d00720b7c04a4039802a001c17b8015007a02b405d8857098e00e42058efb1a5a427a01cc03d015a215c26380150cde00e4003800505ca01c40229753084a1a12022c563057100f601c8153002a001c00180450156117405d84d1007a1484b018128807b000c22e84d105ee0b7c3e9803b000a018c3bf803c808b005400382f70072054c00a80070006003c002804501361e2405285211b0204540a48c0301be18b431394ab2c0a08942af80d30efe25bc29840df8ac634b44b78534814b00140078015000e00e4022815300060454601851305fe158c69683ec808b02ec08c80a9014a106c0e39309050601143428481074201e2052c0a90232000c2908d81014a18b431394ab2c0a0d843e240a58e96022e9c080448073001c001801500720b7c17b808b012b029496b408b800e000c01c8015015602ec22e84d101160cec16f87d3007606340078005012a580c9c78c09047e158c1a64095800e000c01c8015015602ec22e84d101160cec16f87d300760634007800500c6158c08781450a260d24198406385be4e3c342848109a900f608784e309b900e600a800705ee0054003800301be00e405688570176131c3c4840b253e4d946658efb0e1e08ac6968811006e0dc427f803d073d00e6003871100e2037c001800500c6104408a8c03012a0e94a898038822b0b8401b8cac812b037c0318007002a02d403883910e2200146018149012a18b408a855d00450456003800309a20982031c0070e2201c406f8003002a001405d80a90e3a36040ab9625022a018c0bb80450866544c39c86490a7e0c0a08acc03029204545648bb9177a18bc5cf4157872200140ab880100c60edc1d541578e22300c0a480950c5a04545e38ac9177e2f2c2218778822b045485040958e22138c04a40df802a001c06f866f015a0b943888157159201d401140df802a001c00780050e22037c05a809b02ae008c380871305ba01d40d9853082af001c00a800309a207bc152819281bf02ec2b3841f083604640548ac917722ef45e693090c0e037c12281e12305054e00296250b41051e2b181be825f0eac8dd833b0b19037669680dd041e158c00190c921aa071412a972b028e25ba06ec5631a1611848c99041200247d409780dd14d2078452e414b8ac6118486a412982ca) (q (ReplayFast.packedGroup 6 0x134425783e7006202c208fc25904a602e4003800503ca04a44728087177e047c2689025298e1b5c167412984a6079412c80b70172000406d84e1003e1b5415b931f254259e4188411f810e0a7c8924115800a075c26384d100c9036e11d8bd901a5002e05b80b9047a001c00280db00061e8c2688be50016019453780e1010e43a2070c7110c461dfa005c4c706da002a06dc0070cc20b1c05384d101aa002c359892881af54940708cca819f2b7c2268ad68033594cb734017800e001401a806f00da02e405b8c7b0046134400b856306fa12041d0867b0cb629bc0d380c909aa10fc18793cb0fa2030c00c836a81870dbc095848a802f001401a806f18f601b405b802309a21e8c05c8007034e057401d80170106021406182592ba6042418780d3204a347468b8a6319ae342c2448c83019d030e0368005006a01bc63d80b70046069c01d8017010a020cb8d84d10172001c2bd82cb01860e94399833719621b1436b8527061e04541c6816b0f4a16741ba81d88187001401a806f18f601b405b802309a25c6c16581a70076005c042857b01061e8c05c823d0722001c06180db0dae1b2c35f83e106b6035a06dc391061e0f4410a40c389a20b2c2bd82890172001401a823d000e047c36b86bf01860fa437b843e818715ec05b80b9000e001406d80d30186449206dc0050de20fc49d791230b8e2b0406d411f8a4e0c3c1c6836f02d6014c0fb83df0b110456b1c8dc481af58e46f281df01ad043e147810f05420a2a06bc8491b0d010696b804102f500866c2966b071a00841228d4d1a9e0e5c6a54055871a0a42012c025074e246c13e80552d4a14bc15a80d6822700f41ca405587962cd2019c563055a114c8e780328023158c0698011071a464a012c025065a131402a824c804b00945a84055ad4a0154a7d87290d3d042600395d309c1041e0dc8a271536152c54c410389fa13d42af4015802a15346278c2f17ba2ecc1788c42802b005456d40fd827603f2069c0d316fd03f64b7889481bf0c8c18e92a109de5c72069ce5d01f9032600387a30ad9029e0028454813b001c3d180d51151026e56f8ac915ae286c1998ada812700046f48de70a9642ba005cb031676289c5a8800b16a901de28c933080e7361c6f28de91bce059c6e9405985320a4c16a8a1a80ab2e4c5a393c7145d0126250827e807b315c21440339b8a382470e8e1703b6387a012c35516f9007e27681e6801f342c1098ac8800f00140078007013a00cc1f1804900aa041c1a98485043e0a2415f80bb0ea6048409180a901561294828886907220eac00f80250ac5007e02b814910d225bc00f9693007a1a14017858d071e3b040d3402589020e8401286a9086619dc0984049800e027401983e3001e0014024804f00de02ec34780a909fa04ec27a81d701a501260198007013a19a400380330ea612a438d8007013a00cc05d80ab07c612143a984a5000a0eac02b8149043e4bd4254804901924cbc321896f16a6357406f40579002164a024c00700661d4c25280050756027410f92f5095202ec05580a9024604640368289090a0f8c00782c9020604246018149007a12041d0954d08a20094219860f0cee14cc098838f0d160cfc02b909f009209d41258bf480af2ef45648bb9048a0c32024d09f2156428c1a08204807b25bc84f90ab214642bc1a782748067001c04e80d9001e0f5c00280b70066061402a8035090a087c15f8c7b0f3212cc0c380390a1a12f419a807308a600647fb903100921d440494039800a00d4036823107560dc47668713030a069c09a8ec100360e3c0178f3b1d6e3ca2019c0b7000e003c019804300d200e40018135031100e602184c0806702dc003800f000a00cca7496230cca01c437581872bea016425485a1066a1a245698c251836308c604841d0a9a208419282f88067001c04e821f016e003c002806d007200cc2b1867b054e1cea01cc0b7000e027400782db04b24d1407a846b09ea2fca019c007016e01b41c8809d043e003c002873b013a087c14496250952156c20f885d0c5a01da003c005000e00cc16f80ab040e01a401e8563007100f605582df04ae1a943e94039800e01bc034803301560b7c103800f000a016c01c8253007a589426f84d90546015c37d86fd092e00d404d813b1d12044c95d884d059642848708e6b0e5a376a04dc0a70e7900e616f87d3027600e201ec00f000e01bc02d803300d202ac16f8207000a02e412b8253007a04ec11787a3002e044c15e826b06e60214a0a8095006a12c41bb8ca70d921af40d2955d005102561638be521d242840008086807b094c034845d00de02ac16f8005169a5bfc19a94a3194202cc30e80c10f460dda01cc21b095625bc3cb80168067001c021800f000a00e400180690066158c01e80510eea1e2438e80bb0cf611cc20d403d800e01bc00280330ac65cb401c87df2796000c263803d01361e2405a87eb040e08b419a8f2c807b00f401c80948067001c01c8003022a00cc02881fc8067001c0348039000604a401981130e3a047a094c039000e045417b806f0006003c13c84c700b604a43c480b5040e25bc16e972b1e4104a601c8115012b0bdc04a4115800e01bc03480390006010c00783d7000a08f405c80b700b604540ae80330226005c7778073026a11cc3d180830252) (ReplayFast.packedGroup 6 0x2dc0138187035a13ec268805f003a001402b964f00ca094c04a4057804e010602f803b801601c2013c027003a205a019c6e90379009e002801d05a602dc05c800b000e009cb96825704b20524b1195f5001e5bfc1cc966b064e024480940278016588c002801d05a602dc05c800b000e57d40118027005218dca3f944906265ba41cc8327012202fa014c02705a62f6406f8087215d009e606809316a10076003831f0016009c02d80690e2e02e40038005003a000c3ba838509a2021424380292e5a0964256810f24360cac1b7919e8053001c005802700b601a438b801d00060e1424384d10052574c99b81091bd60abc25a92348053009c034801d00061dd4042871709a20e14005805b000a02e4003825b021e15ec019802900ae51fc01d84ad1a8e0b5a00ec02700d21c5c05e800b00b6010c11e80050512066c020972d04ae09645a68cad02925e1cb7f8ca1066a504454790a306e204b417587a70ec60394074801d06290106005805b0082094cae9819e8083009c0cd800b00b601a438b80b9000e096c0198745032a50341c294af0dfa121c26f84ad1a8e448a019c00b00b6001c0028ca100820304031838506ee00ca031c14304c500ce0348007000a1dd4042803280b30ce4276833706725cfc27b84f9019210da023cb511b0e32640698de502b634e201dc07316a100a605c82bb1bd60c3c0699238804f001401380350355009e0059347000a02e4003802704a6096495c810905ea0acc02d857108ee036a013c00b00b6002c013972d04ae588c0144039823603040d784ef056100a600593470292001465080b7000e57d400783352dfd009e005962304b6002c9a38005194202dc05c800708ba57d41c5947f057602bc14b400f96b22d3c031800e803f00141c196e68017007c005800505c20b6c124401f80163b9c09187010e1e001c002801f0ac60e8400c867b0a3a02ec815946d00ea10f426d8f5914d65c6a00cc00727523b3400283a10ac601bc0c282dd0e021c3c17082db0d0602e401a8135034e01dc00d8183004e011c3aa87b7063600645ec401f80163b9c09182df05c20b6c003800500de007c05d954f002200e4014831f1d9900a61f980288073553c77387010266245c26d925514d606aa014c2df05b63d847e8834f16ed007e003831f00de002c09187090e26049c380811d05be1c3c16d8005006a06ac0d395812b0e096c10c86d72a2611e401c4019800a114a005c007000a002c037806d003e4ea42b184810206190c3e980892a9a1d1c03e803b00b219c433b851d085200a4197848102ea005c00c871107c2038c5214059803e01b400285630016016201dc4c7014e14e401d80f880b314dc002848102060224aa68643000e4ea40ba8a6f27963c3402c4089815a032477d407d803e001c03e80050ac619c428e84290cee00a4240863b002e127a03ec005003e158c110806d0016040c3e9800d0c86120400393a90a6e1e54a0d8e6500b31d1c0ba804b861e012c21d802598ce338c584862f19a1007e036800b000e007c0568058803f007c037800b000e001419b941506760e94012827b12de2b4c21e8d5c804b01b4005801f067613f43e9800d000e0cdc27c837b074a5054085802f00de2cdc100896f087a44ec8c7917d043a2c6200fc06d0016001c012801f015a5d4c40894af01ae51b466580bb0df6193c047931b2d32032408a86e71151007e036800b000e007c055805982ea02ea00fc06d000e05d4005806d004a0e4405d80a90232001c002804d08ca007cb49936b265e01f4141805903ba03e4248813880b30524601896f00b2428203ed36b02320a1c16384a10c5641d409e87e102f21f4a00fc005009a046431b8f19003e022a026c685008a00040438c630486483a022c43b00890096036800b000e001401280ad2ea6204406b852928da332c05d807d12de193c1e9830701920c2404e403f8e8a0132012c007063e002c036800702ea02ec05580a900de0e44002808900065c6c17b81a30fa603340b4816d02e200fc30795a3094614840a48741016225bc83a9693087a0e3c0124089800e05d406a80892ba64cbc31b4089800e05d405d80ab08ca02a400f969326d61e5414381490c561b542d3835718f6069c166850a803f0a24002801f0c6e1a4c98f86cb09b625bc04440d5817602ac0548007000a1a1406682fd26360acc37e81f90f2a05244b781a1122e2c242308392819b1a1405d80ab000e00146968349213e098c650804d809a1f4a058c005002234b4269404d82d232b2018cc0b147e305434c8bf48033219435e807a802f158c24086710a3a19dc43284290dfd003e13a80188017001c18f8007000a005c037806d017202dc118800b0ac60df42408a6f0cf608d408a83d117b224d45e284d1058e0382005c0b7046202e4036806f002e0e44003800b0062094c12c804d00064d2417d934309a21bf4270826700ca03843ac8f0d001d013612c80b705ea013400081d2809b074c0028087000e00bc02681d70f460c64665877b224900c61c8801700de01b405b8231001602e4018800309a203840588a6f022a074a058c06d000e001412d8087224a0a7c3bd83a52ed6132ca574031800e198416380a709a20354066963909fa141c1e9857b0675002e05b8007000a002c1298259023e000c9a493430f46))) (q (ReplayFast.packedGroup 6 0x88400640118002002c0038005020612042b193a900da1e64997823102de204422e80b701fe1d1c9e58011098e00142b180170a6e0c3c21d8f0d004900460058001000a040c3cc845d2796001c24088110e8e55340b78563265e4ea401f82c510ca012a004ce6f2aad00060058007000200240378189063e04ec06840098002002c0038009002202d404c8015020a11ac07684fd027613d4afa8339063a039a008c009000219a2004c00b000e01b4004816f058603b408240098012001c18f40098016087c0368001000e001400480110f32217422e8811009a1a4c36b882b2d264cbc98f833b1e1a131c4b796390b8a2cea008c13d0a0e03f412e878f25410026005821f00da000400380051fe60b1405d80a9015a02ac01f8149001220acad1896f06760044b1c827509a62d42008c6e1194100263428d2d00222f6401783491941000600580b7000201a40c484bf00050006003831f001602e40009623020211f4038806100be017410f80f3047a0364003800500b6007416980210d261b5c15d882b06c609641548149021a5c7495080090672007a010c2d3047a00a45ec825909d1007600580b9043e08f4003800506a60afc1628035194213a45ec83632845000605b80b90016001c002806f00da08c410f812501ea032c3cc84b709ea0c7400e84f301421ac401080010145008601a8c7a803b002c0038005058a4d14a0581d707c2045a009c0990025005607d81b101dd004e07b80eb1cb206c2006c1910119002e006800b000e1994007c04305190036006805f001606b427d800f017200743e9400f80160034009805f035a13ec0028563001e29bc00a80330fa5005600980050ac629bc00681ad09f60e8400780b7030e13440ac8cac801f00340d684fb00be004c0058007000a4d1c25e80510152020c015808527ca4ea41b487d30ac64afc1be867b2e5a4b4c19a830f018642a2006c013000a158c997800d000a300c007800b0026158cb9683a1000e4ea42a3817525de046c03080692e3a012425092d30efe0be4b748be50061003e0078013283600142b18e650206001c9d4800d017602a4056954d002a190c0164015801e02ec090803a801f004ca0d80050ac63994005972d020612040068007275202e405b837d0cf6300c5ec800f00c257d404480710f4608d405e954d00860f4417c8036801f4ea42a392d305f2009c007400d800e004c9d48013000a158c9978013002a506c00285631cca002cb9681030902001c25e800d01521f4c05d806100d2020401e92d3004201ec00b88650d7606aa010c03905f2003c2f980210732361412585588073031c6504015800a00d400a40279bca326469c815b1b0d005600980050ac619ec33e867506fa02dc05c941b1cca002cb9681030742120400384bd039e003400a80690e2e0d443d1823501120b2c25680392936044200ac00500e2069c03081128027002c009805f002a06b427d87d3001a009c0038175017602ac019c05f195a01c40bb817329b1009e0d684fb0eea4d1a00ec4cf02dd004e00980150016001c00e8027016a05d49778069018a016c0a483232892037c4b78685019e0bca013c013002a001c00280bb015a02ac0198041003b004c00a8007000a007405d8027015a02ac019d44900990076002801305a600540058007016a05d4977809f00c20314040814912de0074b96932f001d007600e825105fa245c8c74027800a004c1698015001602ec09080a9015a02ac0a480272e5a5a4c038807901b9009e05d80ab029202b4054800505a6002c0038027266e02946a3803308ae568c806403396a2090401940418016016a019cb511932034c30d8d388027004c003800b063e016a009c033265e00cc00980051942002c00a800702ea02ec0548685028612f2019c015000e004c0ba80bb0156052405680332ba60bf417b8deb1a8e0acc3bc83a680670054003801302ea00146508027808a02ec0558b77015a002c00380050c6e51fc02380a51a8e435481f8091020d004e00a800b000e0014090805d00c202ec1ac80c50292004cb96932f194225bc0074013802a048405d805d06b203140a48007013e0204009811b000a0074ae982fd05ee4c6c31b8deb05661bec1828d47074e06dc8ec401d99422ddc008918f226e464c8c6843908c2041c1ec83dd07b60a848c89195230a39248c14015804e007405b800b000e00540d6805f030e13ec268804104ae09640198347063a13b42778525263e34a40ac81cc808300540d684fb016e061c268805f003a009c05c800b000e0014020964f00b6527c0328229063a1ba412981eb0a4a1364029806a8083010400a4033835a13ec05b818709a2017c0058059257e4ddc2bc857b00cd005600e8027016e02e40058007000a015cb96825704b2300c02d831d064613b427884f50a4a5cd4694801500d21c5c9fc86e906a208d401992bb04160f14029843100a90056003800500e2018406f8339044200548574057803a009c05c800b000e001402b80690e2e016c18e86e909da13c427a852509b2053426884d500a6118403f820d053e5e1a02bc01d004e002c038823d0016001c002805b063a037c2768087029a015c99b829f2f0e026a02bc007000a096c60180b30ef64752013c01d016e009c0d6805f030e13ec268805704ae0104032964e80af) (q (ReplayFast.packedGroup 3 0x474080847d047a049c16f870f000e096c39d940b0dae515c22093a917b1000e00081231dce02ec16f82db000e001412d8003289219ec09a8ecd006a006c7668eb3001a0fd47568eaf1d2e0d3c2e381551efd003617082db071a3aea001c001024602ec16d81851dce002c06c8007000a0d749d480191d9a04d401a8edd003601dc1a583288003002c003800d0026000c005800d009e000400281030d1d000e005800d0022000c0c44011801a002c07880690e2d003600080050022040c00680710016048402e878b0175003600580050002040c3cc8563000e02e405b825701fe040401181872bea1e3401e92d3012e) (ReplayFast.packedGroup 2 0x5000e002c0008003001a02e4773800f0a3a0024240902b10ca0884a0580750879003e773954f026618dca058916801b000416f800305b602e4aa38d2d1d89000e000811d0016001c001800f01fd000e0008007001e000409182db000619941c880bb02a23acc0a084c70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38882 : (runProg 6 (evenMask 217) (s38882,get4 s38882 0) p38882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h38 h68 h72 h76 h82 h88 h90 h102 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z6979,(R u1 Z3 1)⟩,⟨Z1287,Z4692,Z7649,Z1287⟩,⟨Z2167,Z5369,Z2167,Z2167⟩,⟨(R u113 Z2947 113),(R Z5785 u100 100),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R (R Z7186 u18 18) u82 82),(R u65 Z441 65)⟩,⟨Z1495,(R Z5138 u100 100),(R Z7846 u108 108),Z1495⟩,⟨Z2351,Z5450,Z2351,Z2351⟩,⟨Z3119,Z6052,Z3119,Z3119⟩⟩,⟨⟨(R Z719 u80 80),Z4310,(R (R (R Z7260 u18 18) u82 82) u108 108),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5224 u84 84) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R (R Z6231 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1074,Z4510,(R Z7498 u88 88),Z1074⟩,⟨Z2009,(R Z5296 u84 84),Z2009,Z2009⟩,⟨Z2750,Z5704,Z2750,Z2750⟩,⟨Z3563,Z6556,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R (R Z7047 u18 18) u82 82),(R u1 Z102 1)⟩,⟨Z1356,(R Z5060 u84 84),Z7698,Z1356⟩,⟨Z2191,(R (R Z5385 u38 38) u102 102),Z2191,Z2191⟩,⟨Z2990,(R (R Z5801 u38 38) u102 102),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4201 u84 84),(R (R (R Z7204 u18 18) u82 82) u88 88),Z512⟩,⟨Z1512,(R (R Z5158 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2384,(R Z5470 u100 100),Z2384,Z2384⟩,⟨(R u127 Z3163 127),Z6140,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4372 u90 90),(R (R Z7282 u18 18) u82 82),(R u79 Z751 79)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R Z5243 u84 84),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2572 113),(R Z5576 u90 90),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z6358 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z1122,(R Z4564 u100 100),(R Z7519 u88 88),Z1122⟩,⟨(R (R Z2056 u8 8) u38 38),Z5314,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R Z2803 u102 102),(R (R Z5724 u38 38) u102 102),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3615,Z6608,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z244,Z3866,Z7115,Z244⟩,⟨Z1396,(R (R Z5079 u38 38) u102 102),(R Z7749 u108 108),Z1396⟩,⟨Z2245,Z5404,Z2245,Z2245⟩,⟨(R u63 Z3024 63),Z5817,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4234 u84 84),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u15 Z622 15)⟩,⟨Z1541,Z5184,Z1541,Z1541⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5499,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3211,(R (R Z6182 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z917,(R Z4408 u90 90),Z7321,Z917⟩,⟨Z1820,(R Z5261 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2635 113),(R (R Z5617 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),Z6408,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1171,(R (R Z4600 u38 38) u102 102),(R Z7545 u88 88),Z1171⟩,⟨Z2116,(R (R (R Z5331 u38 38) u90 90) u102 102),Z2116,Z2116⟩,⟨Z2855,Z5751,Z2855,Z2855⟩,⟨Z3654,(R Z6675 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4122 u84 84),(R Z7163 u108 108),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1456,(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z7787 u108 108),Z1456⟩,⟨Z2318,(R (R Z5421 u90 90) u100 100),Z2318,Z2318⟩,⟨Z3087,Z5853,Z3087,Z3087⟩⟩,⟨⟨Z690,Z4270,(R (R Z7241 u18 18) u82 82),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5207 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,(R (R Z6210 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨Z1045,Z4452,(R Z7399 u88 88),Z1045⟩,⟨Z1897,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1897,Z1897⟩,⟨(R (R Z2697 u84 84) u100 100),Z5660,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3452,Z6490,Z3452,Z3452⟩⟩,⟨⟨Z1200,Z4644,(R Z7564 u88 88),Z1200⟩,⟨Z2141,Z5351,Z2141,Z2141⟩,⟨Z2897,(R Z5768 u100 100),Z2897,Z2897⟩,⟨Z3701,(R (R Z6906 u18 18) u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7004 u108 108),(R u1 Z12 1)⟩,⟨Z1294,Z4708,(R Z7668 u108 108),Z1294⟩,⟨Z2171,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2171,Z2171⟩,⟨(R u113 Z2956 113),(R (R Z5789 u38 38) u102 102),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R (R Z7190 u18 18) u82 82),(R u65 Z450 65)⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨Z2358,Z5456,Z2358,Z2358⟩,⟨(R Z3123 u108 108),(R Z6083 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4326,(R (R Z7266 u18 18) u82 82),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5228 u84 84) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3256 127),Z6272,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1079,(R (R Z4520 u38 38) u102 102),(R Z7504 u88 88),Z1079⟩,⟨Z2025,(R Z5302 u84 84),Z2025,Z2025⟩,⟨(R Z2776 u38 38),(R Z5711 u100 100),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3572,Z6570,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,(R Z7068 u88 88),(R u1 Z200 1)⟩,⟨Z1369,(R (R (R Z5064 u38 38) u84 84) u102 102),Z7715,Z1369⟩,⟨Z2212,(R (R Z5389 u38 38) u102 102),Z2212,Z2212⟩,⟨Z2997,(R (R Z5805 u38 38) u102 102),Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4206 u84 84),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,(R (R Z5162 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2393,(R (R Z5476 u38 38) u102 102),Z2393,Z2393⟩,⟨Z3175,Z6154,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4382 u90 90) u100 100),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u79 Z755 79)⟩,⟨Z1771,(R Z5247 u84 84),Z1771,Z1771⟩,⟨Z2594,(R Z5585 u90 90),Z2594,Z2594⟩,⟨(R u63 Z3272 63),(R Z6370 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z1127 u82 82),(R Z4576 u100 100),(R Z7524 u88 88),(R Z1127 u82 82)⟩,⟨(R u72 Z2076 72),(R (R Z5318 u38 38) u102 102),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u63 Z2814 63),Z5732,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,Z6632,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3875,Z7127,(R (R Z271 u8 8) u38 38)⟩,⟨Z1403,Z5085,Z7757,Z1403⟩,⟨Z2253,Z5408,Z2253,Z2253⟩,⟨(R u127 Z3049 127),Z5827,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4244 u84 84),(R (R Z7227 u18 18) u82 82),(R u79 Z647 79)⟩,⟨(R Z1548 u90 90),(R (R Z5194 u84 84) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2454,Z5506,Z2454,Z2454⟩,⟨Z3215,(R (R Z6190 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4420 u90 90),Z7331,(R (R Z964 u67 67) u84 84)⟩,⟨Z1826,(R Z5266 u84 84),Z1826,Z1826⟩,⟨Z2664,(R (R Z5624 u38 38) u102 102),Z2664,Z2664⟩,⟨Z3320,Z6428,Z3320,Z3320⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z4610 u38 38) u102 102),(R Z7551 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R Z5335 u90 90),Z2125,Z2125⟩,⟨Z2875,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2875,Z2875⟩,⟨Z3663,(R Z6684 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4132,Z7169,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1470,(R Z5112 u90 90),(R Z7824 u108 108),Z1470⟩,⟨Z2330,(R Z5427 u90 90),Z2330,Z2330⟩,⟨Z3094,Z5859,Z3094,Z3094⟩⟩,⟨⟨Z695,(R (R Z4278 u38 38) u102 102),(R (R Z7245 u18 18) u82 82),Z695⟩,⟨Z1624,(R Z5211 u84 84),Z1624,Z1624⟩,⟨(R u49 Z2519 49),(R Z5538 u90 90),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3233 63),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z1052,Z4466,(R Z7418 u108 108),Z1052⟩,⟨(R Z1919 u102 102),(R (R (R Z5282 u38 38) u84 84) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),(R Z5669 u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6504,Z3465,Z3465⟩⟩,⟨⟨Z1236,Z4658,(R Z7600 u108 108),Z1236⟩,⟨Z2145,Z5356,Z2145,Z2145⟩,⟨(R Z2907 u88 88),(R Z5772 u100 100),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3719,(R (R Z6911 u18 18) u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R (R Z7037 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1301,Z4716,(R Z7681 u108 108),Z1301⟩,⟨Z2181,(R Z5377 u100 100),Z2181,Z2181⟩,⟨Z2972,(R (R Z5793 u38 38) u102 102),Z2972,Z2972⟩⟩,⟨⟨Z478,Z4186,(R (R Z7195 u18 18) u82 82),Z478⟩,⟨Z1504,(R Z5149 u100 100),Z1504,Z1504⟩,⟨Z2367,Z5461,Z2367,Z2367⟩,⟨(R u63 Z3137 63),(R (R Z6103 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4336 u38 38) u102 102),(R (R (R Z7273 u18 18) u82 82) u108 108),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z5234 u84 84) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z5562 u90 90),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6308,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1086,Z4538,(R Z7508 u88 88),Z1086⟩,⟨Z2030,(R Z5306 u84 84),Z2030,Z2030⟩,⟨Z2788,(R Z5715 u100 100),Z2788,Z2788⟩,⟨Z3579,(R Z6584 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,(R Z7088 u88 88),(R u65 Z225 65)⟩,⟨Z1381,(R Z5071 u84 84),(R Z7724 u108 108),Z1381⟩,⟨Z2230,Z5395,Z2230,Z2230⟩,⟨Z3008,(R (R Z5809 u38 38) u102 102),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4216 u84 84) u100 100),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u79 Z551 79)⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,⟨(R Z2398 u102 102),Z5484,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3196,Z6168,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z768 15),(R Z4390 u90 90),(R (R Z7291 u18 18) u82 82),(R u15 Z768 15)⟩,⟨Z1789,(R Z5253 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z5602,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R (R Z6383 u88 88) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1132,(R Z4584 u100 100),(R Z7530 u88 88),Z1132⟩,⟨Z2095,Z5323,Z2095,Z2095⟩,⟨(R u127 Z2837 127),Z5737,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,(R Z6655 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3880,Z7135,(R u72 Z276 72)⟩,⟨Z1412,Z5090,(R Z7761 u108 108),Z1412⟩,⟨Z2263,Z5413,Z2263,Z2263⟩,⟨(R u127 Z3057 127),Z5836,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4252 u84 84),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u79 Z658 79)⟩,⟨(R Z1552 u90 90),(R (R Z5198 u84 84) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2476,(R Z5514 u90 90),Z2476,Z2476⟩,⟨Z3219,(R (R Z6196 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z969 u67 67),(R Z4432 u100 100),Z7349,(R Z969 u67 67)⟩,⟨Z1835,(R (R Z5270 u84 84) u100 100),Z1835,Z1835⟩,⟨Z2668,Z5636,Z2668,Z2668⟩,⟨Z3376,Z6458,Z3376,Z3376⟩⟩,⟨⟨Z1184,(R (R Z4618 u38 38) u102 102),(R Z7556 u88 88),Z1184⟩,⟨Z2133,Z5340,Z2133,Z2133⟩,⟨Z2882,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2882,Z2882⟩,⟨Z3683,Z6706,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4140,(R (R Z7176 u18 18) u82 82),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1480,Z5127,(R Z7833 u108 108),Z1480⟩,⟨Z2340,(R Z5433 u100 100),Z2340,Z2340⟩,⟨Z3099,Z5869,Z3099,Z3099⟩⟩,⟨⟨Z705,Z4290,(R (R Z7250 u18 18) u82 82),Z705⟩,⟨Z1630,(R Z5215 u84 84),Z1630,Z1630⟩,⟨(R u113 Z2527 113),(R (R Z5543 u90 90) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R (R Z6220 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z1059,(R (R Z4478 u38 38) u102 102),Z7471,Z1059⟩,⟨Z1977,(R Z5286 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R (R Z5675 u38 38) u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z6536,Z3517,Z3517⟩⟩,⟨⟨Z1273,Z4668,Z7634,Z1273⟩,⟨Z2149,Z5361,Z2149,Z2149⟩,⟨(R Z2911 u88 88),(R Z5776 u100 100),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3733,(R (R Z6916 u18 18) u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7042 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z1311,Z4732,(R Z7692 u108 108),Z1311⟩,⟨(R Z2185 u108 108),(R Z5381 u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2983,(R (R Z5797 u38 38) u102 102),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z486 76),(R Z4194 u84 84),(R (R Z7200 u18 18) u82 82),(R u76 Z486 76)⟩,⟨Z1508,(R Z5154 u100 100),Z1508,Z1508⟩,⟨Z2377,(R Z5466 u100 100),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R Z6116 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4356,(R (R Z7277 u18 18) u82 82),(R u79 Z747 79)⟩,⟨Z1736,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2549 49),(R Z5568 u90 90),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,Z6338,Z3264,Z3264⟩⟩,⟨⟨Z1096,(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z7513 u88 88),Z1096⟩,⟨Z2047,(R Z5310 u84 84),Z2047,Z2047⟩,⟨Z2797,(R (R Z5720 u38 38) u102 102),Z2797,Z2797⟩,⟨Z3595,Z6591,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7094 u88 88),(R u65 Z233 65)⟩,⟨Z1392,Z5075,Z7731,Z1392⟩,⟨(R Z2240 u108 108),Z5399,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3015 u90 90),(R (R Z5813 u38 38) u102 102),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4226 u84 84),(R (R Z7217 u18 18) u82 82),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1534,Z5177,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5489,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R (R Z6176 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4400 u90 90),(R Z7309 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5257 u84 84),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2624 113),(R Z5610 u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R Z6391 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1154,(R (R Z4593 u38 38) u102 102),(R Z7536 u88 88),Z1154⟩,⟨Z2108,(R Z5327 u90 90),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z5747,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z6663,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z300,Z3884,(R Z7158 u108 108),Z300⟩,⟨(R u76 Z1439 76),Z5101,(R Z7777 u108 108),(R u76 Z1439 76)⟩,⟨(R Z2268 u12 12),Z5417,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3068,Z5845,Z3068,Z3068⟩⟩,⟨⟨Z671,(R Z4260 u90 90),(R (R Z7237 u18 18) u82 82),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5202 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5528 u90 90),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3223,(R (R Z6203 u18 18) u82 82),Z3223,Z3223⟩⟩,⟨⟨Z988,Z4442,(R Z7389 u108 108),Z988⟩,⟨(R Z1892 u38 38),(R (R Z5274 u84 84) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2684,(R (R Z5654 u38 38) u102 102),Z2684,Z2684⟩,⟨Z3418,(R Z6475 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z1191,Z4632,(R (R Z7560 u88 88) u108 108),Z1191⟩,⟨Z2137,Z5345,Z2137,Z2137⟩,⟨Z2886,(R Z5764 u100 100),Z2886,Z2886⟩,⟨Z3690,(R (R Z6901 u18 18) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z4150 u100 100),(R (R Z7182 u18 18) u82 82),(R u1 Z426 1)⟩,⟨Z1490,Z5134,Z7839,Z1490⟩,⟨Z2345,Z5441,Z2345,Z2345⟩,⟨Z3110,Z6032,Z3110,Z3110⟩⟩,⟨⟨Z715,Z4300,(R (R Z7255 u18 18) u82 82),Z715⟩,⟨(R Z1655 u80 80),(R Z5220 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2531 113),(R (R Z5547 u90 90) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R (R Z6226 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z1069,Z4498,(R Z7492 u88 88),Z1069⟩,⟨Z2002,(R Z5291 u84 84),Z2002,Z2002⟩,⟨(R u113 Z2739 113),Z5688,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z6548,Z3539,Z3539⟩⟩,⟨⟨(R Z1282 u90 90),Z4680,Z7642,(R Z1282 u90 90)⟩,⟨Z2153,Z5365,Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z5780 u100 100),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3756,(R (R Z6954 u88 88) u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z6983,(R u1 Z4 1)⟩,⟨Z1289,Z4694,Z7651,Z1289⟩,⟨Z2168,Z5370,Z2168,Z2168⟩,⟨(R u113 Z2952 113),(R Z5786 u100 100),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R (R Z7187 u18 18) u82 82),(R u65 Z446 65)⟩,⟨Z1496,(R (R Z5139 u38 38) u102 102),(R Z7847 u108 108),Z1496⟩,⟨Z2352,Z5453,Z2352,Z2352⟩,⟨(R Z3120 u108 108),Z6056,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4316 u90 90),(R (R Z7262 u18 18) u82 82),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R (R Z6232 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1075,(R Z4514 u100 100),(R Z7501 u88 88),Z1075⟩,⟨Z2015,(R Z5299 u84 84),Z2015,Z2015⟩,⟨Z2753,(R (R (R Z5708 u38 38) u100 100) u102 102),Z2753,Z2753⟩,⟨Z3564,Z6559,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R (R (R Z7048 u18 18) u82 82) u108 108),(R u1 Z103 1)⟩,⟨Z1363,(R Z5061 u84 84),(R Z7700 u108 108),Z1363⟩,⟨Z2192,(R (R Z5386 u38 38) u102 102),Z2192,Z2192⟩,⟨Z2991,(R (R Z5802 u38 38) u102 102),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z529 15),(R Z4202 u84 84),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u15 Z529 15)⟩,⟨Z1513,(R (R Z5159 u38 38) u102 102),Z1513,Z1513⟩,⟨Z2386,(R Z5471 u100 100),Z2386,Z2386⟩,⟨(R u127 Z3164 127),Z6144,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4374 u90 90),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5244 u84 84),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u113 Z2573 113),(R Z5577 u90 90),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R Z6360 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z4566 u100 100),(R Z7520 u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2064,Z5315,Z2064,Z2064⟩,⟨(R Z2804 u102 102),Z5728,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3616,(R Z6611 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7118,Z247⟩,⟨Z1398,Z5081,Z7753,Z1398⟩,⟨Z2247,Z5405,Z2247,Z2247⟩,⟨(R u63 Z3025 63),Z5818,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4238 u84 84),(R (R Z7224 u18 18) u82 82),(R u15 Z634 15)⟩,⟨Z1542,Z5187,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5503,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3212,(R (R Z6184 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨Z922,(R Z4410 u90 90),Z7325,Z922⟩,⟨Z1821,(R Z5262 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R (R Z5620 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3316,Z6416,Z3316,Z3316⟩⟩,⟨⟨Z1174,(R (R Z4604 u38 38) u102 102),(R (R Z7547 u88 88) u108 108),Z1174⟩,⟨Z2119,(R Z5332 u90 90),Z2119,Z2119⟩,⟨Z2859,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2859,Z2859⟩,⟨Z3656,(R Z6676 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4124 u84 84),(R Z7164 u108 108),(R u79 Z340 79)⟩,⟨Z1464,(R Z5108 u90 90),(R Z7788 u108 108),Z1464⟩,⟨Z2326,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2326,Z2326⟩,⟨Z3091,Z5855,Z3091,Z3091⟩⟩,⟨⟨Z691,Z4272,(R (R Z7242 u18 18) u82 82),Z691⟩,⟨Z1606,(R (R Z5208 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z5535 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3228,(R (R Z6211 u18 18) u82 82),Z3228,Z3228⟩⟩,⟨⟨Z1046,Z4454,(R Z7400 u88 88),Z1046⟩,⟨Z1911,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1911,Z1911⟩,⟨(R (R Z2698 u84 84) u100 100),Z5661,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3456,Z6492,Z3456,Z3456⟩⟩,⟨⟨(R Z1205 u8 8),Z4652,(R Z7565 u88 88),(R Z1205 u8 8)⟩,⟨Z2142,Z5352,Z2142,Z2142⟩,⟨Z2899,(R Z5769 u100 100),Z2899,Z2899⟩,⟨Z3703,(R (R Z6907 u18 18) u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R Z7017 u108 108),(R u1 Z18 1)⟩,⟨Z1295,Z4710,(R Z7673 u108 108),Z1295⟩,⟨Z2172,(R Z5374 u100 100),Z2172,Z2172⟩,⟨(R u113 Z2958 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R (R Z7191 u18 18) u82 82),(R u65 Z452 65)⟩,⟨Z1501,Z5146,Z1501,Z1501⟩,⟨Z2360,Z5457,Z2360,Z2360⟩,⟨Z3124,(R Z6084 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4328,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5229 u84 84) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z6292,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1080,Z4522,(R Z7505 u88 88),Z1080⟩,⟨Z2027,(R Z5303 u84 84),Z2027,Z2027⟩,⟨(R Z2778 u38 38),(R Z5712 u100 100),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3574,Z6572,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3832,(R Z7084 u88 88),(R u1 Z201 1)⟩,⟨Z1371,(R Z5067 u84 84),Z7716,Z1371⟩,⟨Z2214,Z5390,Z2214,Z2214⟩,⟨Z3002,(R (R Z5806 u38 38) u102 102),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4210 u84 84),(R (R (R (R Z7210 u18 18) u82 82) u88 88) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1517,(R (R Z5163 u38 38) u102 102),Z1517,Z1517⟩,⟨(R Z2395 u102 102),(R (R Z5477 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3177,Z6156,Z3177,Z3177⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z4384 u90 90) u100 100),(R (R Z7287 u18 18) u82 82),(R (R u79 Z757 79) u80 80)⟩,⟨Z1783,(R (R Z5248 u84 84) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z5598 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3273 63),(R Z6372 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z4578 u100 100),(R (R Z7526 u88 88) u108 108),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5319,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),Z5734,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R Z6636 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3876,Z7131,(R Z272 u38 38)⟩,⟨Z1405,Z5086,Z7758,Z1405⟩,⟨Z2254,Z5409,Z2254,Z2254⟩,⟨(R u127 Z3050 127),Z5830,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4246 u84 84),(R (R Z7228 u18 18) u82 82),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),(R Z5195 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2465,(R Z5509 u90 90),Z2465,Z2465⟩,⟨Z3216,(R (R Z6192 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z965 u84 84),Z4422,Z7332,(R Z965 u84 84)⟩,⟨Z1829,(R Z5267 u84 84),Z1829,Z1829⟩,⟨Z2665,Z5625,Z2665,Z2665⟩,⟨Z3324,Z6444,Z3324,Z3324⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z4612 u38 38) u102 102),(R (R Z7552 u88 88) u108 108),(R Z1180 u88 88)⟩,⟨Z2128,(R Z5336 u90 90),Z2128,Z2128⟩,⟨Z2878,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2878,Z2878⟩,⟨Z3665,(R Z6688 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),(R Z4134 u90 90),(R (R Z7173 u18 18) u82 82),(R u72 Z383 72)⟩,⟨Z1471,(R Z5114 u90 90),(R Z7825 u108 108),Z1471⟩,⟨Z2331,(R Z5428 u90 90),Z2331,Z2331⟩,⟨Z3095,Z5860,Z3095,Z3095⟩⟩,⟨⟨Z702,(R (R Z4280 u38 38) u102 102),(R (R Z7246 u18 18) u82 82),Z702⟩,⟨Z1627,(R (R Z5212 u84 84) u100 100),Z1627,Z1627⟩,⟨(R u49 Z2524 49),(R Z5539 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z1053,Z4468,Z7423,Z1053⟩,⟨(R Z1920 u102 102),(R (R (R Z5283 u38 38) u84 84) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),(R Z5671 u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,Z6512,Z3498,Z3498⟩⟩,⟨⟨Z1241,Z4660,Z7604,Z1241⟩,⟨Z2146,Z5358,Z2146,Z2146⟩,⟨(R Z2908 u88 88),(R Z5773 u100 100),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3722,(R (R (R Z6912 u18 18) u82 82) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3797,(R (R (R Z7039 u18 18) u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z1304,Z4720,Z7688,Z1304⟩,⟨Z2182,(R Z5378 u100 100),Z2182,Z2182⟩,⟨Z2977,(R (R Z5794 u38 38) u102 102),Z2977,Z2977⟩⟩,⟨⟨(R Z481 u12 12),Z4188,(R (R Z7196 u18 18) u82 82),(R Z481 u12 12)⟩,⟨Z1505,(R Z5150 u100 100),Z1505,Z1505⟩,⟨(R Z2369 u38 38),Z5462,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3139 63),(R (R Z6104 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R (R Z7274 u18 18) u82 82),(R u15 Z731 15)⟩,⟨(R Z1733 u38 38),(R Z5235 u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2544 49),(R Z5563 u90 90),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6320,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1090,Z4542,(R Z7509 u88 88),Z1090⟩,⟨Z2035,(R Z5307 u84 84),Z2035,Z2035⟩,⟨Z2790,(R Z5716 u100 100),Z2790,Z2790⟩,⟨Z3589,Z6586,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3854,(R (R Z7090 u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z1388,(R Z5072 u84 84),(R Z7726 u108 108),Z1388⟩,⟨(R Z2236 u108 108),Z5396,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,(R (R Z5810 u38 38) u102 102),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4218 u38 38) u84 84) u102 102),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u79 Z557 79)⟩,⟨Z1528,Z5170,Z1528,Z1528⟩,⟨(R Z2399 u102 102),Z5485,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3199,(R (R Z6170 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z811,(R Z4392 u90 90),(R (R Z7292 u18 18) u82 82),Z811⟩,⟨Z1808,(R Z5254 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z5606,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),(R (R Z6384 u88 88) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z1141,(R Z4588 u100 100),(R Z7532 u88 88),Z1141⟩,⟨Z2096,Z5324,Z2096,Z2096⟩,⟨(R u127 Z2840 127),Z5738,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R Z6656 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z281,Z3881,Z7136,Z281⟩,⟨(R u76 Z1426 76),Z5091,(R Z7762 u108 108),(R u76 Z1426 76)⟩,⟨(R Z2264 u12 12),Z5414,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3061 127),Z5839,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4254,(R (R Z7234 u18 18) u82 82),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R Z5521 u90 90),Z2477,Z2477⟩,⟨Z3220,(R (R Z6198 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z975,(R (R Z4434 u38 38) u102 102),Z7367,Z975⟩,⟨(R Z1843 u4 4),(R (R Z5271 u84 84) u100 100),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2670,Z5638,Z2670,Z2670⟩,⟨Z3378,Z6468,Z3378,Z3378⟩⟩,⟨⟨Z1186,(R (R Z4620 u38 38) u102 102),(R (R Z7557 u88 88) u108 108),Z1186⟩,⟨Z2134,Z5341,Z2134,Z2134⟩,⟨Z2883,(R Z5761 u100 100),Z2883,Z2883⟩,⟨Z3684,Z6712,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z406,Z4142,(R (R Z7177 u18 18) u82 82),Z406⟩,⟨Z1481,(R Z5128 u100 100),(R Z7834 u108 108),Z1481⟩,⟨Z2342,(R (R Z5434 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3101,Z5870,Z3101,Z3101⟩⟩,⟨⟨Z706,Z4292,(R (R Z7251 u18 18) u82 82),Z706⟩,⟨Z1631,(R Z5216 u84 84),Z1631,Z1631⟩,⟨(R u113 Z2528 113),(R (R Z5544 u90 90) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),(R (R Z6222 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z1063,(R (R Z4480 u38 38) u102 102),Z7486,Z1063⟩,⟨Z1978,(R Z5288 u84 84),Z1978,Z1978⟩,⟨(R u113 Z2732 113),(R (R Z5676 u38 38) u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,Z6539,Z3524,Z3524⟩⟩,⟨⟨Z1274,Z4672,(R Z7638 u108 108),Z1274⟩,⟨Z2150,Z5362,Z2150,Z2150⟩,⟨Z2912,(R Z5777 u100 100),Z2912,Z2912⟩,⟨Z3735,(R Z6948 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3816,(R (R Z7043 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1341,(R Z5057 u84 84),Z7693,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z5382 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2984,(R (R Z5798 u38 38) u102 102),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z489 76),(R Z4196 u84 84),(R (R Z7201 u18 18) u82 82),(R u76 Z489 76)⟩,⟨Z1509,(R Z5155 u100 100),Z1509,Z1509⟩,⟨Z2378,(R Z5467 u100 100),Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z6120,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R (R (R Z7278 u18 18) u82 82) u108 108),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R Z5239 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2568 113),(R Z5569 u90 90),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z6348,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1110,(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z7514 u88 88),Z1110⟩,⟨(R Z2051 u38 38),(R Z5311 u84 84),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z5721 u38 38) u102 102),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3596,Z6594,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,Z7108,(R u65 Z237 65)⟩,⟨Z1393,Z5076,(R Z7736 u108 108),Z1393⟩,⟨Z2241,Z5400,Z2241,Z2241⟩,⟨(R Z3016 u90 90),(R (R Z5814 u38 38) u102 102),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4228 u84 84),(R (R Z7218 u18 18) u82 82),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1535,Z5178,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5490,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R (R (R Z6178 u18 18) u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4402 u90 90),(R (R Z7315 u88 88) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5258 u84 84) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2632 113),(R Z5613 u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R Z6394 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1155,(R (R Z4594 u38 38) u102 102),(R Z7538 u88 88),Z1155⟩,⟨Z2110,(R Z5328 u90 90),Z2110,Z2110⟩,⟨(R u127 Z2849 127),Z5748,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z6667,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3885,Z7159,(R u15 Z320 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5103 u90 90),Z7779,(R (R Z1442 u84 84) u90 90)⟩,⟨Z2300,(R Z5418 u90 90),Z2300,Z2300⟩,⟨Z3071,Z5848,Z3071,Z3071⟩⟩,⟨⟨Z684,Z4262,(R (R Z7238 u18 18) u82 82),Z684⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5204 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5529 u90 90),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3224,(R (R Z6204 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z995 u4 4),Z4446,(R Z7391 u108 108),(R Z995 u4 4)⟩,⟨(R Z1893 u38 38),(R (R Z5275 u84 84) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2694 u100 100),Z5656,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,(R Z6476 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z1193,Z4634,(R Z7561 u88 88),Z1193⟩,⟨Z2138,Z5348,Z2138,Z2138⟩,⟨Z2888,(R Z5765 u100 100),Z2888,Z2888⟩,⟨Z3691,(R (R Z6902 u18 18) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4152 u100 100),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u65 Z434 65)⟩,⟨Z1492,Z5135,(R Z7843 u108 108),Z1492⟩,⟨Z2347,Z5442,Z2347,Z2347⟩,⟨Z3112,(R (R Z6034 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨Z716,Z4302,(R (R Z7256 u18 18) u82 82),Z716⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5221 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2532 113),(R (R Z5548 u90 90) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R (R Z6227 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z1070,Z4500,(R Z7494 u88 88),Z1070⟩,⟨Z2004,(R Z5292 u84 84),Z2004,Z2004⟩,⟨(R u113 Z2743 113),Z5692,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3545,(R Z6551 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z1283 u90 90),Z4684,Z7643,(R Z1283 u90 90)⟩,⟨Z2154,Z5366,Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z5781 u100 100),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3758,(R Z6955 u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z6986,(R u1 Z8 1)⟩,⟨Z1291,Z4696,(R Z7655 u108 108),Z1291⟩,⟨Z2169,Z5371,Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z5787 u100 100),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R (R (R Z7188 u18 18) u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1497,Z5141,Z7850,Z1497⟩,⟨Z2354,(R Z5454 u100 100),Z2354,Z2354⟩,⟨(R Z3121 u108 108),Z6060,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z721 u80 80),Z4320,(R (R Z7263 u18 18) u82 82),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5226 u38 38) u84 84) u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z6244,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1076,(R Z4516 u100 100),(R Z7502 u88 88),Z1076⟩,⟨Z2016,(R Z5300 u84 84),Z2016,Z2016⟩,⟨Z2768,(R Z5709 u100 100),Z2768,Z2768⟩,⟨Z3566,Z6563,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R (R Z7050 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1364,(R Z5062 u84 84),Z7702,Z1364⟩,⟨Z2203,(R (R Z5387 u38 38) u102 102),Z2203,Z2203⟩,⟨Z2992,(R (R Z5803 u38 38) u102 102),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),(R Z4203 u84 84),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u15 Z531 15)⟩,⟨Z1514,(R (R Z5160 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2387,(R Z5472 u100 100),Z2387,Z2387⟩,⟨(R u127 Z3165 127),Z6148,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4376 u90 90),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u79 Z753 79)⟩,⟨Z1765,(R Z5245 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z5581 u90 90),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R Z6364 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z4568 u100 100),(R Z7521 u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u72 Z2065 72),Z5316,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R Z2805 u102 102),Z5729,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3617,(R Z6612 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3873,Z7122,(R (R Z269 u8 8) u38 38)⟩,⟨Z1399,Z5083,(R Z7754 u108 108),Z1399⟩,⟨Z2248,Z5406,Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z5824,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4240 u84 84),(R (R Z7225 u18 18) u82 82),(R u79 Z645 79)⟩,⟨Z1546,Z5190,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5504,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,(R (R Z6186 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z940,(R Z4412 u90 90),Z7328,Z940⟩,⟨Z1823,(R Z5264 u84 84),Z1823,Z1823⟩,⟨Z2645,(R (R Z5621 u38 38) u102 102),Z2645,Z2645⟩,⟨Z3317,Z6420,Z3317,Z3317⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z4606 u38 38) u102 102),(R Z7548 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z5333 u90 90),Z2121,Z2121⟩,⟨Z2871,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2871,Z2871⟩,⟨Z3658,(R Z6679 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4126,(R Z7165 u108 108),(R u79 Z341 79)⟩,⟨Z1465,(R Z5110 u90 90),Z7793,Z1465⟩,⟨Z2327,(R Z5423 u90 90),Z2327,Z2327⟩,⟨Z3092,Z5856,Z3092,Z3092⟩⟩,⟨⟨Z692,(R Z4274 u100 100),(R (R (R Z7243 u18 18) u82 82) u108 108),Z692⟩,⟨Z1617,(R Z5209 u84 84),Z1617,Z1617⟩,⟨(R u49 Z2515 49),(R Z5536 u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3229,(R (R Z6212 u18 18) u82 82),Z3229,Z3229⟩⟩,⟨⟨Z1048,Z4456,(R Z7407 u88 88),Z1048⟩,⟨Z1912,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1912,Z1912⟩,⟨(R (R Z2699 u84 84) u100 100),Z5662,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3458,Z6496,Z3458,Z3458⟩⟩,⟨⟨(R Z1207 u8 8),Z4654,Z7567,(R Z1207 u8 8)⟩,⟨Z2143,(R Z5353 u100 100),Z2143,Z2143⟩,⟨Z2902,(R Z5770 u100 100),Z2902,Z2902⟩,⟨Z3716,(R (R Z6908 u18 18) u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7028 u108 108),(R u65 Z28 65)⟩,⟨Z1298,Z4712,Z7677,Z1298⟩,⟨Z2179,(R Z5375 u100 100),Z2179,Z2179⟩,⟨Z2961,(R (R Z5791 u38 38) u102 102),Z2961,Z2961⟩⟩,⟨⟨Z455,Z4178,(R (R Z7192 u18 18) u82 82),Z455⟩,⟨Z1502,Z5147,Z1502,Z1502⟩,⟨Z2361,Z5458,Z2361,Z2361⟩,⟨(R u63 Z3127 63),Z6100,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4332 u100 100),(R (R Z7269 u18 18) u82 82),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5231 u84 84) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2541,Z2541⟩,⟨(R u127 Z3258 127),(R Z6295 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1084,Z4526,(R Z7506 u88 88),Z1084⟩,⟨Z2028,(R Z5304 u84 84),Z2028,Z2028⟩,⟨Z2781,(R Z5713 u100 100),Z2781,Z2781⟩,⟨Z3575,Z6580,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3842,(R Z7085 u88 88),(R u1 Z213 1)⟩,⟨Z1375,(R Z5069 u84 84),Z7717,Z1375⟩,⟨Z2215,Z5393,Z2215,Z2215⟩,⟨Z3003,(R (R Z5807 u38 38) u102 102),Z3003,Z3003⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4212 u84 84),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1518,(R (R Z5164 u38 38) u102 102),Z1518,Z1518⟩,⟨(R Z2396 u102 102),(R (R Z5478 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3194,Z6158,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z7289 u18 18) u82 82),(R u15 Z761 15)⟩,⟨Z1786,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2598 49),(R (R Z5599 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3274 63),(R Z6374 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1129,(R Z4580 u100 100),(R Z7527 u88 88),Z1129⟩,⟨Z2083,Z5320,Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z5735,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,Z6648,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z3878,(R Z7132 u108 108),(R (R Z273 u8 8) u38 38)⟩,⟨Z1407,Z5087,(R Z7759 u108 108),Z1407⟩,⟨Z2256,Z5411,Z2256,Z2256⟩,⟨(R u127 Z3051 127),Z5831,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4248 u84 84),(R (R Z7229 u18 18) u82 82),(R u79 Z656 79)⟩,⟨Z1550,(R Z5196 u84 84),Z1550,Z1550⟩,⟨Z2467,(R Z5510 u90 90),Z2467,Z2467⟩,⟨Z3217,(R (R Z6194 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4426,(R Z7338 u108 108),(R (R Z966 u67 67) u84 84)⟩,⟨Z1830,(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),Z1830,Z1830⟩,⟨Z2666,Z5634,Z2666,Z2666⟩,⟨Z3326,Z6448,Z3326,Z3326⟩⟩,⟨⟨Z1181,(R (R Z4614 u38 38) u102 102),(R Z7553 u88 88),Z1181⟩,⟨Z2130,(R Z5337 u90 90),Z2130,Z2130⟩,⟨Z2880,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2880,Z2880⟩,⟨Z3668,Z6695,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z4136 u90 90),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1478,(R (R Z5118 u38 38) u102 102),(R Z7826 u108 108),Z1478⟩,⟨Z2338,(R Z5430 u90 90),Z2338,Z2338⟩,⟨Z3096,Z5862,Z3096,Z3096⟩⟩,⟨⟨Z703,Z4286,(R (R Z7247 u18 18) u82 82),Z703⟩,⟨Z1628,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2525 113),(R Z5541 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),(R (R Z6218 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z1057,Z4470,Z7451,Z1057⟩,⟨(R Z1922 u102 102),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z5672 u38 38) u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,(R Z6516 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z1259,Z4664,Z7622,Z1259⟩,⟨Z2147,Z5359,Z2147,Z2147⟩,⟨(R Z2909 u88 88),(R Z5774 u100 100),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3726,(R (R Z6914 u18 18) u82 82),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R (R Z7040 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1307,Z4721,Z7690,Z1307⟩,⟨(R Z2183 u108 108),(R Z5379 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2978,(R (R Z5795 u38 38) u102 102),Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R Z4190 u84 84),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z483 u12 12)⟩,⟨Z1506,(R Z5151 u100 100),Z1506,Z1506⟩,⟨(R Z2373 u38 38),Z5463,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3140 63),Z6108,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4348,(R (R Z7275 u18 18) u82 82),(R u15 Z735 15)⟩,⟨(R Z1734 u38 38),(R Z5236 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2546 49),(R Z5566 u90 90),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3262 127),Z6328,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z1091,Z4544,(R Z7511 u88 88),Z1091⟩,⟨Z2036,(R Z5308 u84 84),Z2036,Z2036⟩,⟨Z2792,(R (R Z5717 u38 38) u102 102),Z2792,Z2792⟩,⟨Z3591,Z6588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R Z7091 u88 88),(R u65 Z227 65)⟩,⟨Z1389,Z5073,Z7729,Z1389⟩,⟨(R Z2237 u108 108),Z5397,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3013 u90 90),(R (R Z5811 u38 38) u102 102),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4222 u84 84),(R (R Z7215 u18 18) u82 82),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1529,Z5173,Z1529,Z1529⟩,⟨(R Z2400 u102 102),Z5486,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3200,(R (R Z6172 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4394 u90 90),(R Z7307 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5255 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z5607,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R Z6386 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1142,(R (R Z4590 u38 38) u102 102),(R (R Z7534 u88 88) u108 108),Z1142⟩,⟨Z2104,Z5325,Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z5741,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,Z6658,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3882,(R Z7147 u108 108),(R u72 Z287 72)⟩,⟨Z1427,(R (R Z5093 u38 38) u102 102),Z7765,Z1427⟩,⟨(R Z2266 u12 12),Z5415,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3062 127),Z5841,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4256,(R (R Z7235 u18 18) u82 82),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5200 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,(R (R Z5522 u90 90) u100 100),Z2478,Z2478⟩,⟨Z3221,(R (R Z6200 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨Z977,(R (R Z4436 u38 38) u102 102),Z7380,Z977⟩,⟨Z1871,(R (R Z5272 u84 84) u100 100),Z1871,Z1871⟩,⟨Z2671,Z5647,Z2671,Z2671⟩,⟨Z3380,Z6472,Z3380,Z3380⟩⟩,⟨⟨Z1187,Z4624,(R (R Z7558 u88 88) u108 108),Z1187⟩,⟨Z2135,(R Z5342 u100 100),Z2135,Z2135⟩,⟨Z2884,(R Z5762 u100 100),Z2884,Z2884⟩,⟨Z3686,(R (R Z6884 u18 18) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4144,(R (R Z7178 u18 18) u82 82),(R u1 Z414 1)⟩,⟨Z1482,(R (R Z5129 u38 38) u102 102),(R Z7835 u108 108),Z1482⟩,⟨Z2343,Z5436,Z2343,Z2343⟩,⟨Z3106,(R (R Z5886 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨Z707,Z4294,(R (R (R Z7252 u18 18) u82 82) u108 108),Z707⟩,⟨Z1645,(R Z5218 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2529 113),(R (R Z5545 u90 90) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),(R (R Z6223 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z1064,Z4486,(R Z7489 u88 88),Z1064⟩,⟨Z1989,(R Z5289 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2733 113),(R (R Z5677 u38 38) u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z6540,Z3536,Z3536⟩⟩,⟨⟨Z1277,Z4676,Z7640,Z1277⟩,⟨Z2151,(R Z5363 u100 100),Z2151,Z2151⟩,⟨(R u49 Z2920 49),(R Z5778 u100 100),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R Z6949 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3817,(R (R Z7044 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1343,(R Z5058 u84 84),Z7694,Z1343⟩,⟨Z2187,(R (R Z5383 u38 38) u102 102),Z2187,Z2187⟩,⟨Z2986,(R (R Z5799 u38 38) u102 102),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4198 u84 84) u90 90),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u76 Z498 76)⟩,⟨Z1510,(R Z5156 u100 100),Z1510,Z1510⟩,⟨Z2380,(R Z5468 u100 100),Z2380,Z2380⟩,⟨(R u127 Z3154 127),Z6132,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4364,(R (R Z7280 u18 18) u82 82),(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5240 u84 84),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R Z5571 u90 90),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R Z6350 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1111,(R Z4560 u100 100),(R Z7515 u88 88),Z1111⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z5312 u84 84),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨Z2801,(R (R Z5722 u38 38) u102 102),Z2801,Z2801⟩,⟨Z3613,Z6598,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3863,Z7112,(R u65 Z238 65)⟩,⟨Z1394,Z5077,Z7738,Z1394⟩,⟨Z2243,Z5401,Z2243,Z2243⟩,⟨(R Z3017 u90 90),(R (R Z5815 u38 38) u102 102),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z618,(R Z4230 u84 84),(R (R Z7220 u18 18) u82 82),Z618⟩,⟨Z1536,Z5179,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5491,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R (R Z6179 u18 18) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4404 u90 90),(R Z7316 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u67 67),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2633 113),(R Z5614 u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R Z6398 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1167,(R (R Z4596 u38 38) u102 102),(R (R Z7541 u88 88) u108 108),Z1167⟩,⟨Z2112,(R Z5329 u90 90),Z2112,Z2112⟩,⟨(R u127 Z2850 127),Z5749,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,Z6668,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z3886,Z7161,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1447,(R Z5104 u90 90),Z7781,Z1447⟩,⟨Z2301,(R Z5419 u90 90),Z2301,Z2301⟩,⟨Z3085,Z5850,Z3085,Z3085⟩⟩,⟨⟨Z688,Z4264,(R (R Z7239 u18 18) u82 82),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5205 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u80 80),(R Z5531 u90 90),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3225,(R (R Z6206 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z1023,Z4448,Z7394,Z1023⟩,⟨(R Z1894 u38 38),(R (R Z5276 u84 84) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2695 u84 84),Z5658,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3424,Z6483,Z3424,Z3424⟩⟩,⟨⟨Z1195,Z4636,(R Z7562 u88 88),Z1195⟩,⟨Z2139,Z5349,Z2139,Z2139⟩,⟨Z2891,(R Z5766 u100 100),Z2891,Z2891⟩,⟨Z3692,(R (R (R Z6903 u18 18) u82 82) u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4154 u38 38) u102 102),(R (R Z7184 u18 18) u82 82),(R u65 Z437 65)⟩,⟨Z1493,Z5136,(R Z7844 u108 108),Z1493⟩,⟨Z2348,(R Z5444 u100 100),Z2348,Z2348⟩,⟨Z3115,(R (R Z6035 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z717,Z4306,(R (R Z7257 u18 18) u82 82),Z717⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5222 u84 84) u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z5550 u90 90) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R (R Z6228 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1071,Z4502,(R (R Z7496 u88 88) u108 108),Z1071⟩,⟨Z2006,(R Z5294 u84 84),Z2006,Z2006⟩,⟨(R u113 Z2744 113),Z5693,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3547,(R Z6552 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z1285 u90 90),Z4686,Z7646,(R Z1285 u90 90)⟩,⟨Z2155,Z5367,Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z5783 u100 100),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3759,(R Z6956 u88 88),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R Z6996 u108 108),(R u1 Z9 1)⟩,⟨Z1292,Z4704,Z7657,Z1292⟩,⟨Z2170,Z5372,Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R Z5788 u100 100),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R (R Z7189 u18 18) u82 82),(R u65 Z449 65)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨Z2355,(R (R Z5455 u38 38) u102 102),Z2355,Z2355⟩,⟨(R Z3122 u108 108),Z6080,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4324,(R (R Z7264 u18 18) u82 82),(R Z723 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5227 u84 84) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),Z6256,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1078,(R (R Z4518 u38 38) u102 102),(R Z7503 u88 88),Z1078⟩,⟨Z2024,(R Z5301 u84 84),Z2024,Z2024⟩,⟨Z2775,(R Z5710 u100 100),Z2775,Z2775⟩,⟨Z3570,Z6568,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3830,(R (R Z7052 u18 18) u82 82),Z194⟩,⟨Z1366,(R (R Z5063 u84 84) u100 100),(R Z7713 u108 108),Z1366⟩,⟨Z2210,(R (R Z5388 u38 38) u102 102),Z2210,Z2210⟩,⟨Z2994,(R (R Z5804 u38 38) u102 102),Z2994,Z2994⟩⟩,⟨⟨(R Z536 u12 12),(R Z4204 u84 84),(R (R (R Z7207 u18 18) u82 82) u88 88),(R Z536 u12 12)⟩,⟨Z1515,(R (R Z5161 u38 38) u102 102),Z1515,Z1515⟩,⟨Z2390,(R (R Z5473 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R Z6152 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4378 u90 90),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u79 Z754 79)⟩,⟨Z1770,(R Z5246 u84 84),Z1770,Z1770⟩,⟨(R Z2593 u82 82),(R Z5583 u90 90),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),(R Z6366 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z4574 u100 100),(R Z7522 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u72 Z2066 72),(R Z5317 u100 100),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2806,Z5731,Z2806,Z2806⟩,⟨Z3618,Z6628,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3874,(R Z7123 u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1401,Z5084,Z7755,Z1401⟩,⟨Z2250,Z5407,Z2250,Z2250⟩,⟨(R u127 Z3045 127),Z5825,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4242 u84 84),(R (R Z7226 u18 18) u82 82),(R u79 Z646 79)⟩,⟨(R Z1547 u90 90),(R Z5193 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5505,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R (R Z6188 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z961,(R Z4418 u90 90),Z7329,Z961⟩,⟨Z1824,(R Z5265 u84 84),Z1824,Z1824⟩,⟨Z2647,(R (R Z5623 u38 38) u102 102),Z2647,Z2647⟩,⟨Z3318,Z6424,Z3318,Z3318⟩⟩,⟨⟨(R Z1177 u88 88),(R (R Z4608 u38 38) u102 102),(R Z7549 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R Z5334 u90 90),Z2122,Z2122⟩,⟨Z2872,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2872,Z2872⟩,⟨Z3661,(R Z6683 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4128,(R Z7166 u108 108),(R u79 Z346 79)⟩,⟨Z1468,(R Z5111 u90 90),Z7795,Z1468⟩,⟨Z2328,(R Z5424 u90 90),Z2328,Z2328⟩,⟨Z3093,Z5857,Z3093,Z3093⟩⟩,⟨⟨Z694,(R Z4276 u100 100),(R (R Z7244 u18 18) u82 82),Z694⟩,⟨Z1623,(R Z5210 u84 84),Z1623,Z1623⟩,⟨(R u49 Z2518 49),(R Z5537 u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1051,Z4458,Z7412,Z1051⟩,⟨(R Z1918 u102 102),(R (R (R Z5281 u38 38) u84 84) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2700,Z2700⟩,⟨Z3460,Z6500,Z3460,Z3460⟩⟩,⟨⟨Z1235,Z4656,Z7577,Z1235⟩,⟨Z2144,(R (R Z5354 u38 38) u102 102),Z2144,Z2144⟩,⟨Z2906,(R Z5771 u100 100),Z2906,Z2906⟩,⟨Z3718,(R (R Z6910 u18 18) u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7029 u108 108),(R u65 Z29 65)⟩,⟨Z1300,Z4714,(R Z7679 u108 108),Z1300⟩,⟨Z2180,(R Z5376 u100 100),Z2180,Z2180⟩,⟨Z2965,(R (R Z5792 u38 38) u102 102),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4184,(R (R Z7193 u18 18) u82 82),Z459⟩,⟨Z1503,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1503,Z1503⟩,⟨Z2364,Z5460,Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R (R Z6102 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4334 u38 38) u102 102),(R (R Z7270 u18 18) u82 82),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5232 u84 84) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5559 u90 90),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6300,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z1085,Z4530,(R (R Z7507 u88 88) u108 108),Z1085⟩,⟨Z2029,(R Z5305 u84 84),Z2029,Z2029⟩,⟨Z2783,(R Z5714 u100 100),Z2783,Z2783⟩,⟨Z3578,(R Z6583 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R Z7086 u88 88),(R u65 Z221 65)⟩,⟨Z1376,(R Z5070 u84 84),(R Z7723 u108 108),Z1376⟩,⟨Z2229,Z5394,Z2229,Z2229⟩,⟨Z3005,(R (R Z5808 u38 38) u102 102),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4214 u84 84) u100 100),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u79 Z550 79)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨Z2397,(R (R Z5479 u38 38) u102 102),Z2397,Z2397⟩,⟨Z3195,Z6162,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z7290 u18 18) u82 82),(R u15 Z762 15)⟩,⟨Z1788,(R Z5250 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2609 49),Z5601,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3291 127),(R Z6380 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1130,(R Z4582 u100 100),(R Z7528 u88 88),Z1130⟩,⟨Z2084,Z5321,Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z5736,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,Z6652,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3879,Z7133,(R u72 Z275 72)⟩,⟨Z1409,(R Z5088 u90 90),(R Z7760 u108 108),Z1409⟩,⟨Z2259,Z5412,Z2259,Z2259⟩,⟨(R u127 Z3056 127),Z5833,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4250 u84 84),(R (R Z7231 u18 18) u82 82),(R u79 Z657 79)⟩,⟨(R Z1551 u90 90),(R Z5197 u84 84),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2475,(R (R Z5511 u90 90) u100 100),Z2475,Z2475⟩,⟨Z3218,(R (R Z6195 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4430 u100 100),Z7340,(R (R Z967 u67 67) u84 84)⟩,⟨Z1832,(R (R Z5269 u84 84) u100 100),Z1832,Z1832⟩,⟨Z2667,Z5635,Z2667,Z2667⟩,⟨Z3372,Z6450,Z3372,Z3372⟩⟩,⟨⟨Z1183,(R (R Z4616 u38 38) u102 102),(R Z7554 u88 88),Z1183⟩,⟨Z2131,(R Z5339 u90 90),Z2131,Z2131⟩,⟨Z2881,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2881,Z2881⟩,⟨Z3680,Z6703,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4138,(R (R Z7175 u18 18) u82 82),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1479,Z5124,Z7831,Z1479⟩,⟨Z2339,Z5432,Z2339,Z2339⟩,⟨Z3097,Z5864,Z3097,Z3097⟩⟩,⟨⟨Z704,Z4288,(R (R Z7248 u18 18) u82 82),Z704⟩,⟨Z1629,(R Z5214 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R (R Z6219 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1058,(R Z4476 u100 100),Z7459,Z1058⟩,⟨Z1923,(R Z5285 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R (R Z5673 u38 38) u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,Z6535,Z3510,Z3510⟩⟩,⟨⟨Z1260,Z4666,Z7633,Z1260⟩,⟨Z2148,Z5360,Z2148,Z2148⟩,⟨(R Z2910 u88 88),(R Z5775 u100 100),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3729,(R (R Z6915 u18 18) u82 82),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3811,(R (R Z7041 u18 18) u82 82),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1310 u18 18),Z4724,Z7691,(R Z1310 u18 18)⟩,⟨(R Z2184 u108 108),(R Z5380 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2981,(R (R Z5796 u38 38) u102 102),Z2981,Z2981⟩⟩,⟨⟨Z484,(R Z4192 u84 84),(R (R Z7199 u18 18) u82 82),Z484⟩,⟨Z1507,(R Z5153 u100 100),Z1507,Z1507⟩,⟨Z2375,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2375,Z2375⟩,⟨(R u127 Z3151 127),(R Z6114 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4354,(R (R Z7276 u18 18) u82 82),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R (R Z5237 u84 84) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2547 49),(R Z5567 u90 90),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),(R Z6332 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1092,Z4550,(R Z7512 u88 88),Z1092⟩,⟨Z2038,(R Z5309 u84 84),Z2038,Z2038⟩,⟨Z2794,(R (R Z5718 u38 38) u102 102),Z2794,Z2794⟩,⟨Z3593,Z6590,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R Z7092 u88 88),(R u65 Z232 65)⟩,⟨Z1390,(R Z5074 u90 90),Z7730,Z1390⟩,⟨(R Z2238 u108 108),Z5398,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z5812 u38 38) u102 102),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4224 u84 84),(R (R Z7216 u18 18) u82 82),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1530,Z5176,Z1530,Z1530⟩,⟨Z2401,Z5487,Z2401,Z2401⟩,⟨Z3201,(R (R Z6174 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4396 u90 90),(R Z7308 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5256 u84 84),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2623 113),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z6390 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1153,(R (R Z4592 u38 38) u102 102),(R Z7535 u88 88),Z1153⟩,⟨Z2107,Z5326,Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z5742,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z6660,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z3883,(R Z7153 u108 108),(R (R Z298 u66 66) u102 102)⟩,⟨(R u76 Z1430 76),Z5099,Z7767,(R u76 Z1430 76)⟩,⟨(R Z2267 u12 12),Z5416,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3063 127),Z5843,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4258 u90 90),(R (R Z7236 u18 18) u82 82),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5201 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z5525 u90 90),Z2479,Z2479⟩,⟨Z3222,(R (R Z6202 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z979,Z4440,(R Z7388 u108 108),Z979⟩,⟨Z1885,(R (R Z5273 u84 84) u100 100),Z1885,Z1885⟩,⟨Z2678,(R Z5653 u100 100),Z2678,Z2678⟩,⟨Z3417,(R Z6474 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z1189,Z4628,(R (R Z7559 u88 88) u108 108),Z1189⟩,⟨Z2136,(R (R Z5343 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2885,(R Z5763 u100 100),Z2885,Z2885⟩,⟨Z3689,(R Z6887 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4146,(R (R Z7181 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1483,Z5131,(R Z7836 u108 108),Z1483⟩,⟨Z2344,Z5439,Z2344,Z2344⟩,⟨Z3108,Z5922,Z3108,Z3108⟩⟩,⟨⟨Z714,Z4298,(R (R Z7254 u18 18) u82 82),Z714⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5219 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z5546 u90 90) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R (R Z6224 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z1065,Z4492,(R Z7490 u88 88),Z1065⟩,⟨Z2001,(R Z5290 u84 84),Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R (R Z5679 u38 38) u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,Z6547,Z3538,Z3538⟩⟩,⟨⟨Z1280,Z4678,Z7641,Z1280⟩,⟨Z2152,(R (R Z5364 u38 38) u102 102),Z2152,Z2152⟩,⟨(R u49 Z2921 49),(R Z5779 u100 100),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3746,(R Z6952 u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7046 u18 18) u82 82),(R u1 Z101 1)⟩,⟨Z1355,(R (R Z5059 u84 84) u90 90),Z7696,Z1355⟩,⟨(R Z2188 u108 108),(R (R Z5384 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R (R Z5800 u38 38) u102 102),Z2989,Z2989⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z4200 u84 84) u90 90),(R (R (R Z7203 u18 18) u82 82) u88 88),(R (R Z510 u66 66) u90 90)⟩,⟨Z1511,(R (R Z5157 u38 38) u102 102),Z1511,Z1511⟩,⟨Z2381,(R Z5469 u100 100),Z2381,Z2381⟩,⟨(R u127 Z3162 127),Z6136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4370 u90 90),(R (R Z7281 u18 18) u82 82),(R u79 Z750 79)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R Z5241 u84 84),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z5573 u90 90),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),(R Z6354 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1112,(R Z4562 u100 100),(R Z7518 u88 88),Z1112⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z5313 u90 90),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R Z2802 u102 102),(R (R Z5723 u38 38) u102 102),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3614,Z6600,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3864,(R Z7113 u108 108),(R u65 Z239 65)⟩,⟨Z1395,(R Z5078 u100 100),Z7740,Z1395⟩,⟨Z2244,Z5402,Z2244,Z2244⟩,⟨Z3018,(R (R Z5816 u38 38) u102 102),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4232 u84 84),(R (R Z7221 u18 18) u82 82),(R u15 Z621 15)⟩,⟨Z1540,Z5181,Z1540,Z1540⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5495,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R (R (R Z6180 u18 18) u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4406 u90 90),(R Z7317 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,(R Z5260 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2634 113),(R Z5615 u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),(R Z6400 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1168,(R (R Z4598 u38 38) u102 102),(R Z7542 u88 88),Z1168⟩,⟨Z2113,(R (R Z5330 u90 90) u100 100),Z2113,Z2113⟩,⟨(R u127 Z2852 127),Z5750,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3652,Z6672,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z3939 u38 38) u102 102),Z7162,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1452,(R (R Z5105 u90 90) u100 100),(R Z7782 u108 108),Z1452⟩,⟨Z2303,(R Z5420 u90 90),Z2303,Z2303⟩,⟨Z3086,Z5852,Z3086,Z3086⟩⟩,⟨⟨Z689,Z4266,(R (R Z7240 u18 18) u82 82),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5206 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5532 u90 90) u100 100),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3226,(R (R Z6208 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z1025,Z4450,Z7395,Z1025⟩,⟨(R Z1896 u38 38),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5659,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3451,Z6488,Z3451,Z3451⟩⟩,⟨⟨Z1197,Z4640,(R Z7563 u88 88),Z1197⟩,⟨Z2140,Z5350,Z2140,Z2140⟩,⟨Z2896,(R Z5767 u100 100),Z2896,Z2896⟩,⟨Z3697,(R (R Z6905 u18 18) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z4156 u38 38) u102 102),(R (R Z7185 u18 18) u82 82),(R u65 Z440 65)⟩,⟨Z1494,Z5137,(R Z7845 u108 108),Z1494⟩,⟨Z2349,(R (R Z5445 u38 38) u102 102),Z2349,Z2349⟩,⟨(R Z3118 u108 108),(R (R Z6036 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z718 u80 80),Z4308,(R (R Z7258 u18 18) u82 82),(R Z718 u80 80)⟩,⟨Z1659,(R (R Z5223 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R (R Z6230 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1072,Z4508,(R Z7497 u88 88),Z1072⟩,⟨Z2007,(R Z5295 u84 84),Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z5702,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,Z6555,Z3553,Z3553⟩⟩,⟨⟨(R Z1286 u90 90),Z4688,(R Z7647 u108 108),(R Z1286 u90 90)⟩,⟨Z2156,Z5368,Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z5784 u100 100),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3760,Z6971,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38882 ok38882)
