import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s24779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 57349) (lf 57349)) (node (lf 303113) (lf 9298122869240100470812) (lf 303113) (lf 303113)) (node (lf 114912455598217) (lf 140754334613612) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 1153049061244076102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490004101) (lf 1008913530592428078) (lf 13490004101) (lf 13490004101)) (node (lf 4362444817) (lf 8265105211006091182126) (lf 4362444817) (lf 4362444817)) (node (lf 15101206733) (lf 7674593209172499939340) (lf 15101206733) (lf 15101206733)) (lf 16577880243)) (node (node (lf 1140957193) (lf 7526974222785304559632) (lf 1140957193) (lf 1140957193)) (node (lf 466999) (lf 9371864833728054919240) (lf 466999) (lf 466999)) (node (lf 14564384969) (lf 8781388851895389683734) (lf 14564384969) (lf 14564384969)) (lf 141304358887615)) (node (node (lf 14563860617) (lf 9298122862643030704144) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231151800) (lf 140754333909014) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 8707691956389057855526) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 7084369473998944649260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 8707601867903835865096) (lf 1925323) (lf 1925323)) (node (lf 9298240007367613317292) (lf 9076843038133824847960) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017453136398098436) (lf 864791194952532022) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 8855301945472603127860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353681) (lf 8781713105571002810380) (lf 132506252353681) (lf 132506252353681)) (lf 140204310323383)) (node (node (lf 114358941237384) (lf 9371720687753653223440) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564843) (lf 9371954913417183887446) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 8781397866791225835556) (lf 2056403) (lf 2056403)) (lf 1157564759124345024)) (node (node (lf 120956816359564) (lf 8855211860285916020764) (lf 120956816359564) (lf 120956816359564)) (node (lf 13490495621) (lf 1130537658029604902) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 1153055656166457382) (lf 15638241477) (lf 15638241477)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 864780749122306076) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 7896125292435443646508) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 9076626821371245559816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1153056760912593012) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 1135012670153392192) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 8265042165009354391606) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482309) (lf 9076545759876487626766) (lf 16443482309) (lf 16443482309)) (lf 7047159865)) (node (node (lf 10537312403) (lf 8264952072126085890064) (lf 10537312403) (lf 10537312403)) (node (lf 12953559221) (lf 1130522262853320712) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 7969876235535350530084) (lf 1810589) (lf 1810589)) (lf 3178765)) (node (node (lf 319523) (lf 7527082315773431414812) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1130533261996294212) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9002983986652628320312) (lf 16577798375) (lf 16577798375)) (lf 3342691))) (node (node (node (lf 4764917767) (lf 900827139401121836) (lf 4764917767) (lf 4764917767)) (node (lf 1071952929991475342) (lf 8264961095818015064110) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855843971214) (lf 8560262102494514708488) (lf 130855843971214) (lf 130855843971214)) (lf 141303419363561)) (node (node (lf 9731956871) (lf 1144031966183538774) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 8855337980866691924032) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 7231952420594004721684) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050138345532)) (node (node (lf 1237139) (lf 8855301925681393827856) (lf 1237139) (lf 1237139)) (node (lf 8523341879) (lf 1130537656284774412) (lf 8523341879) (lf 8523341879)) (node (lf 123709823844560) (lf 8707836070477622345764) (lf 123709823844560) (lf 123709823844560)) (lf 3277089)) (node (node (lf 819750800901554310) (lf 8855301932278463594524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1130534362313244752) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 8707836088069808390212) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 783715955024183312) (lf 155659) (lf 155659)) (node (lf 7046733833) (lf 9298239962830412316700) (lf 7046733833) (lf 7046733833)) (node (lf 128107668971721) (lf 140754334679156) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057823949) (lf 8707836094666878156880) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 1144021519413788718) (lf 1006739467) (lf 1006739467)) (node (lf 925761) (lf 9298167915131978907694) (lf 925761) (lf 925761)) (node (lf 16174948553) (lf 9076626823570268815372) (lf 16174948553) (lf 16174948553)) (lf 16443662517)) (node (node (lf 5435957261) (lf 9297861653864642740240) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 8855446071655795523656) (lf 12416639157) (lf 12416639157)) (node (lf 1843417) (lf 8560172038198548529174) (lf 1843417) (lf 1843417)) (lf 1148555360443678910)) (node (node (lf 14564139157) (lf 9371954874934276915216) (lf 14564139157) (lf 14564139157)) (node (lf 140750441906360) (lf 1130531060825522212) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 8560172046994641551398) (lf 1990819) (lf 1990819)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 1080971122617221136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 9371765739143089799212) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 6789149491433807593480) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 9076897081329353392216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049483) (lf 1008913531129298998) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 8855337974269622157364) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 6051207674188580175886) (lf 1990867) (lf 1990867)) (lf 1112522164304265398)) (node (node (lf 10134659219) (lf 7379481334988652527632) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 9298240000213807661152) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 7231952429390097743908) (lf 6510321741) (lf 6510321741)) (lf 1157563658807279808)) (node (node (lf 12751913102) (lf 6715398554930970476572) (lf 12751913102) (lf 12751913102)) (node (lf 1630279) (lf 1130517868027969592) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9002893914660080746552) (lf 15906676901) (lf 15906676901)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 8560172030501967134728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946257)) (node (node (lf 7527046286980976582794) (lf 918844288233209928) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857884217955877012) (lf 8265105215404137693238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990910679371776148) (lf 9076626824669780443150) (lf 990910679371776148) (lf 990910679371776148)) (lf 1693418338057388088)) (node (node (lf 1286293) (lf 7084369458605781860368) (lf 1286293) (lf 1286293)) (node (lf 12685058221) (lf 1130537656016338952) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 8560181053094384680996) (lf 6510338135) (lf 6510338135)) (lf 3244303)) (node (node (lf 1466531) (lf 7084369465202851627036) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 140754334285892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9076861034940148318264) (lf 16040911047) (lf 16040911047)) (lf 3211631))) (node (node (node (lf 11208302727) (lf 1080958479508570156) (lf 11208302727) (lf 11208302727)) (node (lf 4362461229) (lf 7527136368864564609070) (lf 4362461229) (lf 4362461229)) (node (lf 62127843418185) (lf 8707908112678497615880) (lf 62127843418185) (lf 62127843418185)) (lf 132507057856721)) (node (node (lf 11745222795) (lf 1135030264486920288) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 8855355995265201438784) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 8560181044298291658772) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228)) (node (node (lf 1499287) (lf 7896107262643771342864) (lf 1499287) (lf 1499287)) (node (lf 1581247) (lf 1130512367651176462) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1153040262869221412) (lf 843877) (lf 843877)) (lf 3309873)) (node (node (lf 8486322024707295297670) (lf 7896107269240841109532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1130531064315183192) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 9076843027138708570180) (lf 1925227) (lf 1925227)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 1106053) (lf 1106053)) (node (lf 7046897673) (lf 7895990184446622285868) (lf 7046897673) (lf 7046897673)) (node (lf 7969930299079227113608) (lf 8559919828922833928200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 9076843033735778336848) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 878307492533633076) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7084369478396991160372) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1153030365653811212) (lf 16174948497) (lf 16174948497)) (lf 1135041812513980596)) (node (node (lf 5435957257) (lf 6715389541134645952528) (lf 5435957257) (lf 5435957257)) (node (lf 516147) (lf 9372026963314640552008) (lf 516147) (lf 516147)) (node (lf 761883) (lf 9076843001849941131286) (lf 761883) (lf 761883)) (lf 141304358904033)) (node (node (lf 118759605059732) (lf 6420241642551826022428) (lf 118759605059732) (lf 118759605059732)) (node (lf 1614019) (lf 1130504672680280102) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 8560262118987189125158) (lf 7315726437) (lf 7315726437)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1144021517400522768) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 8707610875103090622472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 1153051262549065832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95117487743109) (lf 1144021519950659638) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 9372026952319524274228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449555) (lf 7674584203072756809742) (lf 16443449555) (lf 16443449555)) (lf 7986913369)) (node (node (lf 1220629) (lf 8855220860888101011472) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 1130481580922486792) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 8560118002699601379364) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 12751913102) (lf 7895990175650529263644) (lf 12751913102) (lf 12751913102)) (node (lf 12027736550504384708614) (lf 1130534360702631992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 8560181064089500958776) (lf 1892455) (lf 1892455)) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 1080971123422527516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468943) (lf 8855446056262632734764) (lf 7449468943) (lf 7449468943)) (node (lf 14027382927) (lf 7969885227341442498568) (lf 14027382927) (lf 14027382927)) (lf 62129722695761)) (node (node (lf 9961448974183116652550) (lf 1080973874818842696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508519) (lf 8855446061760190873654) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854576788) (lf 9076770939857856561166) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2072827)) (node (node (lf 99516339626117) (lf 8264961079325340647440) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 7969930278730879074340) (lf 6510338129) (lf 6510338129)) (lf 3195157)) (node (node (lf 125906229502117) (lf 8264961085922410414108) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1130533262130511942) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 1144008874291871788) (lf 13355835527) (lf 13355835527)) (node (lf 385041) (lf 9298023799943902789678) (lf 385041) (lf 385041)) (node (lf 53331750363153) (lf 9076861008551869251592) (lf 53331750363153) (lf 53331750363153)) (lf 1153054011731837136)) (node (node (lf 1171591) (lf 1144052854756982908) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925158) (lf 9298122889031309770816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 9076861015148939018260) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 9371846788543219826704) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 1130511268542185492) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 9076843009546522525732) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 7046750245) (lf 9371846795140289593372) (lf 7046750245) (lf 7046750245)) (node (lf 110514274869385) (lf 140754334449752) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 8560226107782356140102) (lf 15906726059) (lf 15906726059)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 900827137522073616) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 6789140484234552836104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007368016167084) (lf 1153051260938453072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143965709) (lf 1008913530995081268) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 7379562419573154644020) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 9076770938758344933388) (lf 132505178579089) (lf 132505178579089)) (lf 7986798679)) (node (node (lf 114908697043081) (lf 7895981161854204739600) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548467) (lf 9298167931624653324364) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 7674593222366639472676) (lf 1810643) (lf 1810643)) (lf 141304224686273)) (node (node (lf 1286173) (lf 7379472334386467536924) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1130522264866586662) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9076843010646034153510) (lf 7852564549) (lf 7852564549)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 878297595318222876) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 7527172396562072010796) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 7231952413996934955016) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 9076870070726705397868) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 963877535526600768) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025331) (lf 8265006136212335362102) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482329) (lf 8781388847497343172622) (lf 16443482329) (lf 16443482329)) (lf 7986683961)) (node (node (lf 1243022086335799300) (lf 7084360451406527102992) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 8389107765) (lf 1130504670667014152) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 9076626836764408348708) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 6510092305) (lf 9371729701549977747484) (lf 6510092305) (lf 6510092305)) (node (lf 14430036103) (lf 1130512371275055172) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 7969930289725995352120) (lf 7449927751) (lf 7449927751)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 8264952088618760306734) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 1153030365385375752) (lf 16040648847) (lf 16040648847)) (lf 13577312605488510992464)) (node (node (lf 9731956875) (lf 1080976073842098252) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 9372080996614564446262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 7674584206371291693076) (lf 65426915254295) (lf 65426915254295)) (lf 2072701)) (node (node (lf 1252030384766599174) (lf 7379562399781945344016) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4362592311) (lf 1130512367516958732) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 9002947946860493013028) (lf 141302345474265) (lf 141302345474265)) (lf 3277079)) (node (node (lf 1026919682161262724) (lf 7379562406379015110684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 140754334302278) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 7969930296323065118788) (lf 860233) (lf 860233)) (lf 3375481))) (node (node (node (lf 1122313) (lf 864786796906020910) (lf 1122313) (lf 1122313)) (node (lf 7583686673) (lf 8855337970971087274030) (lf 7583686673) (lf 7583686673)) (node (lf 12396716473473078755344) (lf 6051171644292049518604) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16577896691)) (node (node (lf 1140973577) (lf 6641530507245635469328) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 9371954901322555981888) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 7231862349700968775702) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902398014)) (node (node (lf 10134659209) (lf 9298077826646756917264) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 140754333892628) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9076897052742051069988) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 3825524745) (lf 9298077833243826683932) (lf 3825524745) (lf 3825524745)) (node (lf 119310502125705) (lf 1130538761970434152) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 9076770970644182138950) (lf 68727060930637) (lf 68727060930637)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 878287698908119056) (lf 90117) (lf 90117)) (node (lf 860197) (lf 9371909845535072895004) (lf 860197) (lf 860197)) (node (lf 128107668906181) (lf 1130537662861443182) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 9076861042636729712710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490069641) (lf 1080959579020197934) (lf 13490069641) (lf 13490069641)) (node (lf 7583834157) (lf 8855401021365870575662) (lf 7583834157) (lf 7583834157)) (node (lf 16174948557) (lf 8560036924712169029644) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 1140957193) (lf 7895909104260166680592) (lf 1140957193) (lf 1140957193)) (node (lf 4362543157) (lf 8265105225299742343240) (lf 4362543157) (lf 4362543157)) (node (lf 1777879) (lf 9002749780780306956310) (lf 1777879) (lf 1777879)) (lf 1153061709118619886)) (node (node (lf 14564139159) (lf 9371909838938003128336) (lf 14564139159) (lf 14564139159)) (node (lf 1153027620231151800) (lf 1130494776941264932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 9076626837863919976486) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 1335435) (lf 1008895936393117712) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7896026213243641315372) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 9002749773083725561864) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1153049062452035672) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 878307492667850806) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 9371810779537410097204) (lf 1482805) (lf 1482805)) (node (lf 8855446076609772716176) (lf 9003074034455920082956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1144050111280365782)) (node (node (lf 114358941221000) (lf 6641611572038928285712) (lf 114358941221000) (lf 114358941221000)) (node (lf 2056383) (lf 9298239994716249522262) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 9002758795676143108132) (lf 2056395) (lf 2056395)) (lf 1157564759124213952)) (node (node (lf 120958896808084) (lf 9297933718055750565916) (lf 120958896808084) (lf 120958896808084)) (node (lf 15369609413) (lf 140754334040102) (lf 15369609413) (lf 15369609413)) (node (lf 15638241445) (lf 1153056755678101542) (lf 15638241445) (lf 15638241445)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 7305793433487435923464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372026984762366017710)) (node (node (lf 6346382602072256233604) (lf 1135014321366990912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936804533563976614036) (lf 8855337975369133785142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832672917) (lf 7969822180245194080270) (lf 14832672917) (lf 14832672917)) (lf 1693418338862825560)) (node (node (lf 12147925139) (lf 8855247882485865283600) (lf 12147925139) (lf 12147925139)) (node (lf 12953559213) (lf 1130531058946473992) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 8560172045895129923620) (lf 16980353229) (lf 16980353229)) (lf 3260685)) (node (node (lf 1351843) (lf 8855247889082935050268) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 1130534361507938372) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 9076770962947600744504) (lf 15638257863) (lf 15638257863)) (lf 3195245))) (node (node (node (lf 4765048839) (lf 918841537910636588) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 8855256906177794457646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 8707836055084459556872) (lf 130855441318030) (lf 130855441318030)) (lf 132507192074449)) (node (node (lf 11745239183) (lf 1080987066810892384) (lf 11745239183) (lf 11745239183)) (node (lf 105015777091751) (lf 9371846814931498893376) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 7305739396888977145876) (lf 135804250415303) (lf 135804250415303)) (lf 114852565098911132447113276)) (node (node (lf 12282159251) (lf 9298023783451228373008) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 1107962482066153484) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 8781623046772594769956) (lf 140752589652184) (lf 140752589652184)) (lf 3309863)) (node (node (lf 1035927981531652258) (lf 9298023790048298139676) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333810761) (lf 1130537660848177232) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 9076770969544670511172) (lf 128108541542600) (lf 128108541542600)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 878297594512916496) (lf 286731) (lf 286731)) (node (lf 466953) (lf 9372026939125384740892) (lf 466953) (lf 466953)) (node (lf 128107132035209) (lf 140754334695542) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 9076770976141740277840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 925713) (lf 9371954891426951331886) (lf 925713) (lf 925713)) (node (lf 14027399313) (lf 8560172032700990390284) (lf 14027399313) (lf 14027399313)) (lf 16980549861)) (node (node (lf 5435957261) (lf 9371648630159615164432) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 9298167929425630068808) (lf 12953526455) (lf 12953526455)) (node (lf 1777865) (lf 8560181045397803286550) (lf 1777865) (lf 1777865)) (lf 141304359002353)) (node (node (lf 14564139145) (lf 9298239956233342550032) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 1130533259848810532) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 7969885243834116915238) (lf 1597603) (lf 1597603)) (lf 3260741))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 7379562415175108132908) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 7674593206973476683784) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 1153056759033544792) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 1080963977066709046) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 6125057700878335901710) (lf 1728659) (lf 1728659)) (lf 1144050110474928310)) (node (node (lf 14161191059) (lf 7527055287578597376016) (lf 14161191059) (lf 14161191059)) (node (lf 1126004373065187498) (lf 9372026976508780085344) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389402717) (lf 7305739405685070168100) (lf 8389402717) (lf 8389402717)) (lf 3162371)) (node (node (lf 1228942) (lf 7084333436405832597532) (lf 1228942) (lf 1228942)) (node (lf 12027664485213765386246) (lf 1130522266074546232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 9076680890955053170744) (lf 16443547845) (lf 16443547845)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 1008895937198424092) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 8855401020266358947884) (lf 4228243495) (lf 4228243495)) (node (lf 14027415751) (lf 8707745983091911983112) (lf 14027415751) (lf 14027415751)) (lf 7584211053)) (node (node (lf 7527046286980775231620) (lf 963880282359513160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 8855401025763917086774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854691476) (lf 8560181040999756775438) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1693417238545760312)) (node (node (lf 12147925125) (lf 7379517363785671557136) (lf 12147925125) (lf 12147925125)) (node (lf 12685058205) (lf 1130538755527983112) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 9002902910864219226148) (lf 8523620447) (lf 8523620447)) (lf 3260687)) (node (node (lf 1351717) (lf 7379517370382741323804) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1130517868967493702) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 9076897063737167347768) (lf 16040911015) (lf 16040911015)) (lf 3244399))) (node (node (node (lf 13355786375) (lf 1080971124496269356) (lf 13355786375) (lf 13355786375)) (node (lf 3154485265) (lf 7896071250339426730030) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192781) (lf 9076842994153359736840) (lf 62128917192781) (lf 62128917192781)) (lf 141303419347153)) (node (node (lf 1171595) (lf 1144037463741677664) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 9298077853035035983936) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 8707800032884510294036) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131196)) (node (node (lf 1761431) (lf 8265042144118633463824) (lf 1761431) (lf 1761431)) (node (lf 17114341567) (lf 1130531059349127182) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 8707908128071660404772) (lf 876647) (lf 876647)) (lf 3375413)) (node (node (lf 319525) (lf 8265042150715703230492) (lf 319525) (lf 319525)) (node (lf 114912455614661) (lf 1130533263338471512) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1153049061109858372) (lf 7449976939) (lf 7449976939)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8264925065921484406828) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 9076428662987640897544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 1153049061915164752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 909820592747806859) (lf 900827139937992756) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 8707800028486463782924) (lf 132505178579145) (lf 132505178579145)) (lf 2023543)) (node (node (lf 663569) (lf 7084324422609508073488) (lf 663569) (lf 663569)) (node (lf 417835) (lf 8855401037858544992332) (lf 417835) (lf 417835)) (node (lf 778315) (lf 9076861016248450646038) (lf 778315) (lf 778315)) (lf 141304358904001)) (node (node (lf 118759605059720) (lf 6641602571436743295004) (lf 118759605059720) (lf 118759605059720)) (node (lf 1630403) (lf 1130511269750145062) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 8707836071577133973542) (lf 7852597349) (lf 7852597349)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 774708756574732316) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 8855301941074556616748) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 9002758780282980319240) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114734831) (lf 9076897090125446414440) (lf 17114734831) (lf 17114734831))) (node (node (lf 112709673787525) (lf 900827140743299136) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 7379562420672666271798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352149) (lf 7969732108252646506510) (lf 14564352149) (lf 14564352149)) (lf 7986913337)) (node (node (lf 1243008891726479364) (lf 9297942718657935556624) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8389140541) (lf 1130485978969063432) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 8707691955289546227748) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 4362313745) (lf 8264925057125391384604) (lf 4362313745) (lf 4362313745)) (node (lf 14430052551) (lf 1130537659237564472) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 9002902921859335503928) (lf 7047274567) (lf 7047274567)) (lf 3408225))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 9298167914032467279916) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730767) (lf 8560181037701221892104) (lf 16040730767) (lf 16040730767)) (lf 7584194665)) (node (node (lf 1215980696489771014) (lf 1135017070347386952) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65424767508503) (lf 9298167919530025418806) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 8707908115977032499214) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 10537312389) (lf 8855256889685120040976) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 1130493675819008012) (lf 16980091037) (lf 16980091037)) (node (lf 6510321745) (lf 8560226089090658467876) (lf 6510321745) (lf 6510321745)) (lf 3277077)) (node (node (lf 810742502000967812) (lf 8855256896282189807644) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 1130534361642156102) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7969885260326791331908) (lf 1908841) (lf 1908841)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 1144021519279570988) (lf 11208417415) (lf 11208417415)) (node (lf 925743) (lf 9371810776238875213870) (lf 925743) (lf 925743)) (node (lf 62128917192721) (lf 1153051256106614792) (lf 62128917192721) (lf 62128917192721)) (lf 1153054011731804368)) (node (node (lf 1433743) (lf 1144052856904466556) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925142) (lf 9371909865326282195008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 1153056754470141972) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2089087)) (node (node (lf 12282159239) (lf 7896125277042280857616) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1130512368053829652) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1153049058962374692) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 466983) (lf 7896125283639350624284) (lf 466983) (lf 466983)) (node (lf 128107132035271) (lf 1130533264412213352) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8707800060372300988486) (lf 16040943787) (lf 16040943787)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 918823943845543952) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 7527082324569524437036) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 7674584199774221926408) (lf 1679563) (lf 1679563)) (node (lf 8855504637150434525356) (lf 1153056758496673872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 1080962877555081268) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 7527136372163099492404) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 8707908114877520871436) (lf 132506252353737) (lf 132506252353737)) (lf 7986667575)) (node (node (lf 79724123619464) (lf 8264916043329066860560) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548459) (lf 9372026965513663807564) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7969741127546529169444) (lf 1810635) (lf 1810635)) (lf 141304224555201)) (node (node (lf 1946329101) (lf 7527046286976412385308) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 1130531060959739942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1153049059096592422) (lf 6778560549) (lf 6778560549)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 810737553593761820) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 7896107278036934131756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 7305739390291907379208) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1153052362329145452) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049477) (lf 1008911880586788928) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 8855301946572114755638) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836757) (lf 9002749776382260445198) (lf 14832836757) (lf 14832836757)) (lf 7852597337)) (node (node (lf 10537312403) (lf 7379508356586416799760) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 1130511267736879112) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1153022670682914852) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 158333969596432) (lf 6715425576528734748700) (lf 158333969596432) (lf 158333969596432)) (node (lf 15503777927) (lf 1130517868833275972) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 8560226100085774745656) (lf 7986798663) (lf 7986798663)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 819749701120606252) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 7084369475098456277038) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855844004038) (lf 7969930263337716285448) (lf 130855844004038) (lf 130855844004038)) (lf 132507192107241)) (node (node (lf 96216999387275) (lf 1135019267223158860) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 7527172407557188288576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9002749779680795328532) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050675347548)) (node (node (lf 1252047976952643590) (lf 7527136352371890192400) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362592303) (lf 1130522263121756172) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 9076734923155465437220) (lf 141302345474257) (lf 141302345474257)) (lf 3391773)) (node (node (lf 1368103) (lf 7527136358968959959068) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1130522267685158992) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 8560226106682844512324) (lf 132506789404873) (lf 132506789404873)) (lf 3424633))) (node (node (node (lf 9740205138888510980100) (lf 878307492130979886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 532525) (lf 9298059828740921819182) (lf 532525) (lf 532525)) (node (lf 12396716473473078722576) (lf 8707502790911056789516) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16443662547)) (node (node (lf 139279) (lf 6715317483540607893520) (lf 139279) (lf 139279)) (node (lf 3825655861) (lf 9372026958916594040896) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7674584207470803320854) (lf 5973401673) (lf 5973401673)) (lf 14093884496544365527102)) (node (node (lf 12416376981) (lf 9371864802941729341456) (lf 12416376981) (lf 12416376981)) (node (lf 532537) (lf 1130504671606538262) (lf 532537) (lf 532537)) (node (lf 1990887) (lf 1153055656032239652) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 7046897703) (lf 9371864809538799108124) (lf 7046897703) (lf 7046897703)) (node (lf 128106595147913) (lf 140754334580840) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1153040265150922822) (lf 68727060930605) (lf 68727060930605)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 774708755769425936) (lf 155653) (lf 155653)) (node (lf 3825508361) (lf 8855446047466539712540) (lf 3825508361) (lf 3825508361)) (node (lf 119310502109321) (lf 1130538762373087342) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 1153051260267364422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900799099506311300) (lf 1080971124630487086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583670289) (lf 9371909855430677545006) (lf 7583670289) (lf 7583670289)) (node (lf 14027432081) (lf 8707610877302113878028) (lf 14027432081) (lf 14027432081)) (lf 8389566517)) (node (node (lf 44531361882121) (lf 8264843985735028801552) (lf 44531361882121) (lf 44531361882121)) (node (lf 466997) (lf 8855401035659521736776) (lf 466997) (lf 466997)) (node (lf 15101272279) (lf 9076536757075279380502) (lf 15101272279) (lf 15101272279)) (lf 1153061709118619838)) (node (node (lf 12416360585) (lf 8855446040869469945872) (lf 12416360585) (lf 12416360585)) (node (lf 140750441922748) (lf 1130504672546062372) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 7305793449980110340134) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 3020251173) (lf 8264961094718503436332) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 9076536749378697986056) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 9076861052532334362712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95117487743115) (lf 900827140072210486) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 7527172400960118521908) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 9076861010750892507148) (lf 1728595) (lf 1728595)) (lf 1144050111280365750)) (node (node (lf 1204243) (lf 6715398548333900709904) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 9372026971011221946454) (lf 1466539) (lf 1466539)) (node (lf 137453719142602) (lf 9076545771971115532324) (lf 137453719142602) (lf 137453719142602)) (lf 9482770506746634698944)) (node (node (lf 120958896808076) (lf 9371720694350722990108) (lf 120958896808076) (lf 120958896808076)) (node (lf 13758931077) (lf 1130511270958104632) (lf 13758931077) (lf 13758931077)) (node (lf 16443613413) (lf 7305793459875714990136) (lf 16443613413) (lf 16443613413)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 8855355984270085161004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7674728314962298044424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385)) (node (node (lf 7526974222789667537028) (lf 1144019869408149568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 7896125297933001785398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 8560117990604973473806) (lf 16443285653) (lf 16443285653)) (lf 1693418338862825528)) (node (node (lf 10537312389) (lf 9297969740255699828752) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 1130533257969762312) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 7674737337554715590692) (lf 14832738461) (lf 14832738461)) (lf 3162383)) (node (node (lf 1368227) (lf 9297969746852769595420) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1130537660042870852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 9003056044246666379320) (lf 15638257831) (lf 15638257831)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 1008900885470511148) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 9371765740242601426990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 9076770936559321677832) (lf 1712209) (lf 1712209)) (lf 141303419363537)) (node (node (lf 1187983) (lf 1080987068958376032) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 7896125303430559924288) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 8560117993903508357140) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719085)) (node (node (lf 14429642899) (lf 9371810759746200797200) (lf 14429642899) (lf 14429642899)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 9002983975657512042532) (lf 140752589652176) (lf 140752589652176)) (lf 3326247)) (node (node (lf 1035923583015338118) (lf 9371810766343270563868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 1130538760359821392) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033582792) (lf 1153040265016705092) (lf 131957033582792) (lf 131957033582792)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 810737552788455440) (lf 286739) (lf 286739)) (node (lf 860217) (lf 9372080982320913285148) (lf 860217) (lf 860217)) (node (lf 128107668906121) (lf 6124949611188743929864) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091597) (lf 8707908152260916215888) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 878301994975412276) (lf 11476770955) (lf 11476770955)) (node (lf 7583834129) (lf 9298239972726016966702) (lf 7583834129) (lf 7583834129)) (node (lf 16175079633) (lf 1153029266142167052) (lf 16175079633) (lf 16175079633)) (lf 16980549813)) (node (node (lf 139273) (lf 6420241635954756255760) (lf 139273) (lf 139273)) (node (lf 12953526453) (lf 9371954905720602493000) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 8560262110191096102934) (lf 15101272265) (lf 15101272265)) (lf 141304359002337)) (node (node (lf 101165137297544) (lf 9372026932528314974224) (lf 101165137297544) (lf 101165137297544)) (node (lf 565315) (lf 1130537657895387172) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8560181054193896308774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 7527136367765052981292) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 7969741112153366380552) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 8781713156148537688168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835723) (lf 1135007172595253302) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 8855446060660679245876) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 6789140487533087719438) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326)) (node (node (lf 14161207443) (lf 7895990169053459496976) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 9372081019704308629600) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 7674674287159932289060) (lf 6510321693) (lf 6510321693)) (lf 3187075)) (node (node (lf 1556630) (lf 7379481341585722294300) (lf 1556630) (lf 1556630)) (node (lf 12027736542807803314182) (lf 1130531062167699512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 1153029269094957112) (lf 16443547813) (lf 16443547813)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 9298122878036193493036) (lf 3154436111) (lf 3154436111)) (node (lf 14027415695) (lf 1153029265873731592) (lf 14027415695) (lf 14027415695)) (lf 7584211049)) (node (node (lf 7527046286980976582788) (lf 963880284506996808) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 1098997070428668052) (lf 8560262105793049591822) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1024123)) (node (node (lf 1220741) (lf 7527091316375616405520) (lf 1220741) (lf 1220741)) (node (lf 16980091061) (lf 140754333794312) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9076689887159191650340) (lf 8523604055) (lf 8523604055)) (lf 3326223)) (node (node (lf 3557138469) (lf 7527091322972686172188) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874311) (lf 1130522267014070342) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1153055657374416952) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1135001675037114412) (lf 10134610055) (lf 10134610055)) (node (lf 7583686701) (lf 8265006131814288850990) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395921) (lf 1153049057083326472) (lf 53331750395921) (lf 53331750395921)) (lf 141303419314385)) (node (node (lf 11745222795) (lf 1135039058432458864) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9371864829330008408128) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 8560262109091584475156) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872513900345000124)) (node (node (lf 12282159239) (lf 8855337954478412857360) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 140754333843470) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8781695104366632828964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 3825524773) (lf 8855337961075482624028) (lf 3825524773) (lf 3825524773)) (node (lf 119310502125765) (lf 1130537661385048152) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 9076861041537218084932) (lf 16040960235) (lf 16040960235)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 878307490117713936) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 8559955857719852957704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127393965) (lf 8781713142954398154832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 918833290969448500) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 8264961099116549947444) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 8781587004781436207116) (lf 132506252353741) (lf 132506252353741)) (lf 8523800663)) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558540946620442) (lf 9371909871923351961676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 6789149506826970382372) (lf 778267) (lf 778267)) (lf 141304358772929)) (node (node (lf 118759605043336) (lf 6715389547731715719196) (lf 118759605043336) (lf 118759605043336)) (node (lf 1663171) (lf 1130512369261789222) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9076770953051996094502) (lf 7047258181) (lf 7047258181)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 9298023798844391161900) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 9076545756577952743432) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 1153055660595642472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293082253) (lf 918839888039215168) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 7527136373262611120182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443400389) (lf 8560027918612425900046) (lf 16443400389) (lf 16443400389)) (lf 7986815065)) (node (node (lf 1243022086335799314) (lf 9371729694952907980816) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 4094074925) (lf 1130493675550572552) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 8781478931584518651940) (lf 1843421) (lf 1843421)) (lf 3482023)) (node (node (lf 6509797393) (lf 8855220867485170778140) (lf 6509797393) (lf 6509797393)) (node (lf 15503794375) (lf 1130538758749208632) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 9076689898154307928120) (lf 7047274535) (lf 7047274535)) (lf 3440993))) (node (node (node (lf 1543577607) (lf 1144021518205829148) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 9371954890327439704108) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 8707754990291166740488) (lf 13624729743) (lf 13624729743)) (lf 7584194641)) (node (node (lf 9961448974183116652550) (lf 1008918479804039244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 9371954895824997842998) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 9076861011850404134926) (lf 65426915254343) (lf 65426915254343)) (lf 2056435)) (node (node (lf 12147925125) (lf 9297978747454954586128) (lf 12147925125) (lf 12147925125)) (node (lf 9298023808193998979228) (lf 1130494775330652172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510288977) (lf 8707800041680603316260) (lf 6510288977) (lf 6510288977)) (lf 3162391)) (node (node (lf 1026919682631049378) (lf 9297978754052024352796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 1130537660177088582) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 8560181070686570725444) (lf 7584161865) (lf 7584161865)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 810743601377476654) (lf 13355901063) (lf 13355901063)) (node (lf 4362461201) (lf 7527172397661583638574) (lf 4362461201) (lf 4362461201)) (node (lf 12396644407632368042000) (lf 9076897037348888281096) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153054011597586640)) (node (node (lf 1187857) (lf 6346382602065745772560) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 6125057705276382412822) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544902529118)) (node (node (lf 14429642887) (lf 8265060158517142978576) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 1130522263658627092) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9076861023945032040484) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 319497) (lf 8265060165114212745244) (lf 319497) (lf 319497)) (node (lf 114912455614601) (lf 1130534363923857512) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 8560262136579375169606) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 918841536031588368) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 8264952087519248678956) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7969732104954111623176) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 8707908156658962727000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217805837) (lf 1144013272338382900) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 7896071253637961613364) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 9076842996352382992396) (lf 123709085524113) (lf 123709085524113)) (lf 69826975031351)) (node (node (lf 936828446616682632) (lf 8855211853688846254096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056381) (lf 8855446079352376918102) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 141303419248833)) (node (node (lf 85837127663780156267462668) (lf 7895981168451274506268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940559313576148996) (lf 1130533259983028262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 9076861025044543668262) (lf 15906709733) (lf 15906709733)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 878300893853155356) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 8265042159511796252716) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 8560117987306438590472) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 9076897092324469669996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 1008913531800387648) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 9298023804341949300790) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449541) (lf 9076536752677232869390) (lf 16443449541) (lf 16443449541)) (lf 7852597305)) (node (node (lf 12147925139) (lf 7527082309176361648144) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 1130512367248523272) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 7305793448880598712356) (lf 1810637) (lf 1810637)) (lf 3227913)) (node (node (lf 158336117374992) (lf 7084360458003596869660) (lf 158336117374992) (lf 158336117374992)) (node (lf 127008023044231) (lf 1130522266879852612) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 9076734934150581715000) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 864785697394393132) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 7527091332868290822190) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114362766901390) (lf 8560226073697495678984) (lf 114362766901390) (lf 114362766901390)) (lf 141303419363565)) (node (node (lf 9731956875) (lf 1135019269370642508) (lf 9731956875) (lf 9731956875)) (node (lf 93696104703966975552176150) (lf 7896107289032050409536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 8560036929110215540756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347516)) (node (node (lf 10256777044238822162438) (lf 7896071233846752313360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 1130531059214909452) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441489) (lf 1153035864822644772) (lf 141302345441489) (lf 141302345441489)) (lf 3490077)) (node (node (lf 3691372583) (lf 7896071240443822080028) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745221) (lf 1130531063778312272) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 8707800059272789360708) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3449251))) (node (node (node (lf 9731907719) (lf 900827139535339566) (lf 9731907719) (lf 9731907719)) (node (lf 368657) (lf 8265060175009817395246) (lf 368657) (lf 368657)) (node (lf 101553901350691461164236816) (lf 7674584201973245181964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16443662515)) (node (node (lf 5435957263) (lf 7084252365015470014480) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 9372081002112122585152) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 7969732112650693017622) (lf 6510288969) (lf 6510288969)) (lf 115457101795695841518534718)) (node (node (lf 14563860629) (lf 8265105194513416765456) (lf 14563860629) (lf 14563860629)) (node (lf 141300197728441) (lf 1130511268676403222) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1153056755543883812) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 7046750217) (lf 8265105201110486532124) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 1130537662727225452) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722466349) (lf 8707908146763358076998) (lf 62129722466349) (lf 62129722466349)) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 878296495001272336) (lf 286727) (lf 286727)) (node (lf 7046897701) (lf 9298167905236374257692) (lf 7046897701) (lf 7046897701)) (node (lf 128106595131529) (lf 1130538762775740532) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 8560262142076933308496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 1135002774548742190) (lf 1138699) (lf 1138699)) (node (lf 532497) (lf 8855446057362144362542) (lf 532497) (lf 532497)) (node (lf 15101206729) (lf 8560117989505461846028) (lf 15101206729) (lf 15101206729)) (lf 16980549875)) (node (node (lf 139277) (lf 8855139796094808195088) (lf 139277) (lf 139277)) (node (lf 532537) (lf 9371909869724328706120) (lf 532537) (lf 532537)) (node (lf 15101272265) (lf 1153011674626949142) (lf 15101272265) (lf 15101272265)) (lf 1153061709118554302)) (node (node (lf 14563844233) (lf 9298167898639304491024) (lf 14563844233) (lf 14563844233)) (node (lf 140750441922744) (lf 1130522264732368932) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 7969876236634862157862) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 1597587) (lf 1080953530431176720) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 8855256905078282829868) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 1153011673687425032) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 1153051261475323992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112709673787531) (lf 963877534855512118) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761491) (lf 1153056753933271052) (lf 1761491) (lf 1761491)) (lf 1144050111280234678)) (node (node (lf 1543675923) (lf 7084333429808762830864) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 9372081014206750490710) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1153012775078117412) (lf 1810525) (lf 1810525)) (lf 1157564758318907584)) (node (node (lf 990895282651824268) (lf 6641611578635998052380) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412634141899923931268) (lf 1130512370469748792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 8560172056890246201400) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 918841536836894748) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7969876220142187741192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856946281)) (node (node (lf 7527046280383705464964) (lf 1144021520621748288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 8855355989767643299894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691524) (lf 9002839848374808018958) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1693418338862694456)) (node (node (lf 12147990677) (lf 9371756716550672252944) (lf 12147990677) (lf 12147990677)) (node (lf 16980123837) (lf 1130534357481406472) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 7969885242734605287460) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 1400995) (lf 9371756723147742019612) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1130538759554515012) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 9076843020541638803512) (lf 16577847527) (lf 16577847527)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 1008913530458210348) (lf 10134560903) (lf 10134560903)) (node (lf 385069) (lf 7379562416274619760686) (lf 385069) (lf 385069)) (node (lf 53331750395977) (lf 1153040260990173192) (lf 53331750395977) (lf 53331750395977)) (lf 141303419347177)) (node (node (lf 11745239183) (lf 1135030262339436640) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 8265060184905422045248) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 8560172037099036901396) (lf 135804250415255) (lf 135804250415255)) (lf 141304224653533)) (node (node (lf 1237127) (lf 7527172381168909221904) (lf 1237127) (lf 1237127)) (node (lf 12953575599) (lf 1130494775464869902) (lf 12953575599) (lf 12953575599)) (node (lf 140752589619408) (lf 9076770951952484466724) (lf 140752589619408) (lf 140752589619408)) (lf 3457325)) (node (node (lf 1035927981061849222) (lf 7527172387765978988572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 140754334384208) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033566408) (lf 8707908145663846449220) (lf 131957033566408) (lf 131957033566408)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752043212816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 860169) (lf 7084333445201925619756) (lf 860169) (lf 860169)) (node (lf 8560262142083443769540) (lf 7674476113383164837896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091565) (lf 8781695128555888640080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161132335120) (lf 9372026949020989390894) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 15101206673) (lf 8560181039900245147660) (lf 15101206673) (lf 15101206673)) (lf 16443547829)) (node (node (lf 5435957257) (lf 6641602564839673528336) (lf 5435957257) (lf 5435957257)) (node (lf 105565532897460) (lf 9298239987019668127816) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 8707908120375079010326) (lf 778333) (lf 778333)) (lf 141304359002305)) (node (node (lf 118757323341960) (lf 9372080975723843518480) (lf 118757323341960) (lf 118757323341960)) (node (lf 581699) (lf 140754334023716) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8560226090190170095654) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 1144003925214478352) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7896071249239915102252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 8560036922513145774088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 9076861061328427384936) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 1135014320695902262) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 9371954894725486215220) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352197) (lf 7305649321597894688782) (lf 14564352197) (lf 14564352197)) (lf 7986913385)) (node (node (lf 945853788350218387) (lf 8264925050528321617936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575925) (lf 1130480481410842632) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 7969822192339821985828) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 1556622) (lf 7527055294175667142684) (lf 1556622) (lf 1556622)) (node (lf 98531217821732469624815622) (lf 1130533261190987832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 7969885253729721565240) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1080953531236483100) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 9371909854331165917228) (lf 7449468967) (lf 7449468967)) (node (lf 16040730823) (lf 7674737322161552801800) (lf 16040730823) (lf 16040730823)) (lf 7584211025)) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 9371909859828724056118) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269451923604) (lf 9002983963562884136974) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1040507)) (node (node (lf 1482901) (lf 7896026197850478526480) (lf 1482901) (lf 1482901)) (node (lf 12684992669) (lf 1130481581190922252) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1153030367264423972) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 99517413499013) (lf 7896026204447548293148) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1130531063107223622) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1153056756886061112) (lf 16577781927) (lf 16577781927)) (lf 3309935))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 532527) (lf 8855301942174068244526) (lf 532527) (lf 532527)) (node (lf 62128917192777) (lf 9003074032256896827400) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587536)) (node (node (lf 11745222791) (lf 1135039060579942512) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 8265105220901695832128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 8707908119275567382548) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872513899808129212)) (node (node (lf 12282159251) (lf 9298059812248247402512) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1130504671472320532) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9003056033251550101540) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 2617548809) (lf 9298059818845317169180) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147973) (lf 1130538760896692312) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 7969930297422576746566) (lf 15906726091) (lf 15906726091)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 900799095143424016) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 9297942734051098345516) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769480) (lf 6125057697579801018376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9298240007368016167116) (lf 9076861048134287851600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740957921293) (lf 1008905283517022260) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 8855256909476329340980) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 8560262104693537964044) (lf 123709085556881) (lf 123709085556881)) (lf 8523800631)) (node (node (lf 114908697059465) (lf 7527046280379342618640) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564861) (lf 8855446073854818779212) (lf 1564861) (lf 1564861)) (node (lf 1007699) (lf 7305658340891777351716) (lf 1007699) (lf 1007699)) (lf 141304224686305)) (node (node (lf 237595) (lf 7084324429206577840156) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 1130517866820010022) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 8707908129171172032550) (lf 7315693637) (lf 7315693637)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9371810775139363586092) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1153012773199069192) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 1153056760107286632) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479126669) (lf 918841539252813888) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740197) (lf 7896071254737473241142) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 8707601871202370748430) (lf 14161584277) (lf 14161584277)) (lf 7986815033)) (node (node (lf 1243022085866012676) (lf 6715425569931664982032) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 9002839860469435924516) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 6510092317) (lf 9297942725255005323292) (lf 6510092317) (lf 6510092317)) (node (lf 15503909063) (lf 140754334187576) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 1153030368606601272) (lf 7986864231) (lf 7986864231)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 7084360467899201519662) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 9076689871766028861448) (lf 16040681615) (lf 16040681615)) (lf 7584161873)) (node (node (lf 1215997189231337478) (lf 1080976071694614604) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93694038668630720082395158) (lf 9372026953419035902006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1153056754067488782) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 1237015) (lf 9371765723749927010320) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130511268005314572) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8781587017975575740452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227927)) (node (node (lf 1026915284114751620) (lf 9371765730346996776988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1130538759688732742) (lf 48933703852101) (lf 48933703852101)) (node (lf 925801) (lf 1153030369411907652) (lf 925801) (lf 925801)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 878301994572759086) (lf 13356032135) (lf 13356032135)) (node (lf 7583834159) (lf 8265042160611307880494) (lf 7583834159) (lf 7583834159)) (node (lf 12396716465226405969936) (lf 1153056753664835592) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7986913395)) (node (node (lf 44531361898509) (lf 6420169578360718196752) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 6789140491931134230550) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 14429905047) (lf 8855355968876922372112) (lf 14429905047) (lf 14429905047)) (node (lf 2089151) (lf 1130531059751780372) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 1153051257985663012) (lf 1876131) (lf 1876131)) (lf 3506487)) (node (node (lf 860199) (lf 8855355975473992138780) (lf 860199) (lf 860199)) (node (lf 128107668906183) (lf 1130537662458789992) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 8707836089169320017990) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 963859940119330832) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 8855247897879028072492) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 9003056061838852423768) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 80999653353768227677749252) (lf 1144021519816441908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308920467) (lf 8265006135112823734324) (lf 16308920467) (lf 16308920467)) (node (lf 132505178546321) (lf 1153049057351761932) (lf 132505178546321) (lf 132505178546321)) (lf 140204310421687)) (node (node (lf 114358941237388) (lf 9297933711458680799248) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564851) (lf 9298167937122211463254) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 8707610890496253411364) (lf 1728715) (lf 1728715)) (lf 1157564759124345056)) (node (node (lf 103364630315148) (lf 8264916049926136627228) (lf 103364630315148) (lf 103364630315148)) (node (lf 13758963909) (lf 1130534359494672422) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 1153051258119880742) (lf 16443580645) (lf 16443580645)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 8855337969871575646252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 8707691939896383438856) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 1153056760375722092) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 1080969474624847936) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 9371810780636921724982) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564237461) (lf 1153011674090078222) (lf 14564237461) (lf 14564237461)) (lf 7852466233)) (node (node (lf 1220755) (lf 7896017190651223769104) (lf 1220755) (lf 1220755)) (node (lf 8389107741) (lf 1130517864806744072) (lf 8389107741) (lf 8389107741)) (node (lf 2072797) (lf 7674728330355460833316) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 303139) (lf 7379508363183486566428) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1130531062973005892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8560262128882793775160) (lf 16040927463) (lf 16040927463)) (lf 3195235))) (node (node (node (lf 4764852231) (lf 878307491996762156) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 7896026214343152943150) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855844003982) (lf 8707800026287440527368) (lf 130855844003982) (lf 130855844003982)) (lf 132507192107217)) (node (node (lf 9731956871) (lf 1008923977362178134) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 8265042170506912530496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 9002758786880050085908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020088513050675216444)) (node (node (lf 1252047979033059334) (lf 8265006115321614434320) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4228309039) (lf 1130533258238197772) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 8560262117887677497380) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211553)) (node (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1130533262801600592) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 8560262135479863541828) (lf 131957033582820) (lf 131957033582820)) (lf 3539321))) (node (node (node (lf 9731907717) (lf 1008901984982138926) (lf 9731907717) (lf 9731907717)) (node (lf 925741) (lf 8855355985369596788782) (lf 925741) (lf 925741)) (node (lf 14027432137) (lf 9002749775282748817420) (lf 14027432137) (lf 14027432137)) (lf 16577880275)) (node (node (lf 5435957263) (lf 7379400270195359711248) (lf 5435957263) (lf 5435957263)) (node (lf 4362543159) (lf 8855355999663247949896) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 8560027923010472411158) (lf 15101272279) (lf 15101272279)) (lf 141304358953199)) (node (node (lf 12416376969) (lf 8855401004873196158992) (lf 12416376969) (lf 12416376969)) (node (lf 106115624304824) (lf 1130531059885998102) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 8560118003799113007142) (lf 1892515) (lf 1892515)) (lf 3522875)) (node (node (lf 466981) (lf 8855401011470265925660) (lf 466981) (lf 466981)) (node (lf 128107132035269) (lf 1130538762238869612) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 9076843028238220197958) (lf 68726792233005) (lf 68726792233005)) (lf 107212852977692))))))
set_option maxRecDepth 524288 in
private def p24779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1541c6803100f61cec40bc7e31d651f3e17387ce8fa33b4403d47cf841634b2005cf430b860e4c6aa83f7077e178c2f28f1509ca138c2bb85a11ab233ec6ad8d3f0cee01541c6800b03ca3d1a005c645048e18dc6ab85eb0b6e189c3e487d10fc61e043df874d0ada002c40b80d51e451e5e3cb86270f5e1f3a7a1cd45041634b47a18f4783ea34623c7c059071e135c3c783ae9e8b1e4476e4f4380b20e3c0e285c51d72079c67d82cd05ce356c78d84db0f1f1e3c3ca87e10f9a1ce43ac807b000a057279ec59d1e793d0635c8d5a9e7f0b9c0f34f3d8bbe3cee3338d5c9e730e3479c4ed19da21e1a79cc03107393cc62b686611e613cde2e28eb89e6b00c40178cd9097e34fa799c6611ab93cc62f58d569e5f0e3c2dd84d5075d3cb61bb81ac9e57062c0c28d5119b2135c093815a9e5316043214f27871a16641ce4f258d7e3562791c0e719613c8633c85ab0b19034e00480d29e3b3c6c78e815c9e3f037408f415b871e0ebc0ad8f1d9e1e1e5278dc5bb09b60eba78cc5cd00d60efa78bc03d022a3be278ac59f0bc53c4e3eb87489e2313941df4f0f8f9a1d62165c48f0ac10b1e1658319058d39f603b8e7c9e1b12342b247038c661c0a744c3751d11188620d845c8c3b14d428385608ae318842b8861c9e171c5c2b247678fda1f543b34f098a82068225bc4b70a493c1e04580c29e0b19e43484f038cf216ac3484f01862e06ba77fc0eb00513bf62b785710c853bee1b481ae9df3022c0634ef78da61b4439146ab811606ba353c6a70af61aaa096c12d0a493a3e1b38e8e9deb146c22d4ef38a6a1582778c3430ffb0da41c2477f8ffa0c543c1877e9ddf0b6c776c7f90eeb1f743ba4eeb8b8e1bfc3524ee986d20dfa773c23d048a08640624e8b86e63a2a772c6a50d460bb427742e985d213ba771c08b01893b860e3821900513b7e1b3837e9dbb16f41d64e29830606b21d6c38f0759370e71486bd0d76370a714cdcb0d8238a276dc38f00c60eba76cc6b30d6236fa3b1c1c50b961632398c7630e621e5c1d84ed78da6149276ac5cb00d20792768c7e30e753b3621a879e9d971e3c3f087389d4307dc1078c348fb72f8c399c6af17c910ee1a18eaa8867163436a867f0a4908ce2d2865d0dca185c119843b086612f42b044338dca197438f86d308651c062df85de8467169432e86e50c2e08cc76846dd8fd61b1c36dc7330fb519ee295867a887f0e341cd44358fc21e3a15cc6cd0db908ce15c86d30466169432e86e50c2e10d421f84b18962149233dc6cd0db50ae6119865d0b4a1b9430b86e50cba1c7c2ac87211d42169421a82390d2212c429283231cd108e636a8eca846719742d286e50c2e08cc38f85371d9908ce38086d30cba169437286190c2e3b5421a843f046608e42b0852506561ca433d837f05721a4276ac5a50cba1b9430b8ed18a7a3b42769c38d0b2a0f641cd4ed18836110a219c43308763b3e25a85249d9b158438f4ecb8cf61492764c68d0dd903361bb87068193032400980cc8f7b0dbc3de4ec78a7a0e7c2214ec58d161a1c2c64ec3867a17fc37046ef8da60dac38a87050b8e0d1c29c86ef0bda3322760c6d30e2a3afe1b58706999f150c3774cc98da21bb437786790b4a16321c4c1c3008216b415e81d8870f0e2418b8386998f11442774cc58fe61ec2661c5d30ba233146638cd1198613ac17686a90d7a19e46674cc78ba21b0435d8cc9198e13ac75a4ebd86ea1c2275dc5a30bc13ae60e282e503cd3ade27183be898312d426085249d6b0bb47524dbd8cf20ba435443f387260fcc2e183be9b733ad46dc8dbb0d6a36f275aceb51c0e1ae47084eb58d821adc7054eb38f0e0e72662ccc5199a1adc6614cc58d721ad466247098da61c22758c3910386013c0144eaf894e1492756c53d0a493aae10b823a8ea31f8c3a844e9889613a42924ea98b5e013c1d34ea78f5e1e32752c6790d513a8e04c809b13413a8629b841b0902110a74fc451089e098a0f4c6d303d2172c2e787089d3b173c0f34e9b838a07a23aec53b0eb93a661a78e449d2f054c74ac14100513a4e09f814d00513a462c086909d1f085c1314e458a823912746c53d09913a2e07981ae9d131b4c32087069d0f07142e881e89d0b0d1c1c2478b8f161d4e3e687528f8b1f5c3e24e839d062ca43088a529d07183430a8a509d031b443774e7f8fc61e1a73ec5d103cd1e9e3fa87a68f571ccc3d547ad8f5a1eec3bb4e7b8a86111a73cc3431cc503062a280c09ceb151c73a4e77851a09dc4944e7586a60692739c68506721b7a738c21704bd39be2e085dc8fa7167c348857b0bb9179e2b786a48bcb17942b785e68e6b1cd43e94e5986763962728c2fd1ca139b63f987e49cd70d0c1bf4e5f866e397a734c30d1c91399e05e81a49ccb071c0e4832a9cc7085c1204e618da20d4430a86f09c9f1b347274e5f8d9a14cc34286de9cbb0d64728475b8fd21d6a096c12d03591db63f4876c9cb70e541cb85249cb314cc2fd86e09caf0a5c72ac21706920caa729c34b028e068a728c29305b5393e29986de9c9b053c0ca47bd82d206b2396c72d0f7a15b2725c12900511f9e3f487e68fe71fd43f94e4986820dfa060c0c10ebb0d3c0d247378e6e1d72723c3530a8e39160a481a29c8716042bc81ad02d605a4354441d883a1102210c42108b5) (q (ReplayFast.packedGroup 6 0x35640e281e705ce356c33b82cd03ca091c1c983bf09a63b442f285e31e7a34fc32286370b3a0e346ab8d550b6e17ac31387c90f961f8c3eb87bf0eae0ec239dc53d09950a3e1478d511a5a1cec792428f9aa60074147806b0f9e356c69687af0e77354c00e85c300160f0478a428f851e007400583c11aa6170c03b8d2d0bc6167c6ac8f1d1aa6002c1e0801d0b86205a1d8c56d001b00340ae401d803a014c6a2838f1aa61cec60d806700d2019467d8d19196207042de87690b7e17046ab8d5b04aa136c16a83b08ed31cec60d87691aa6002c6a28f4f1a7e0f140c58d508e931f5c3a480d68ed3007439d876918351cee6a9873b001635141e48d3f1aa60f0475947318fc61f0a1d8c73103bd0bae20d8524803b35141c7800b1aa600743c78d5107a60f141758c1b1a7e34647a780630b7a17040bf81851ab633ec66c84d5024e0b540ae87590f9a1e541d847458fc21d1250dc7d70f951e3e0c5878e8f3308b42cb842d1e911e3e6a98c1b0e76306c6a9800b07820f247598d3e803b00746a240098012056200ecd2d1e8a0bac00e8d5085d7002c6a983d3078a306c7a88d3e803b34b46a982eb003a354c2e281c503ca079c1b681a8803b354c696801d05d70bac6ad878f0b3e1eba3c7cd530b8a002c1e085e28ef71fd43bd831485d7354c2e281c505da079a00ecd530b8a34b400583c1003a356c78a87ae803b354c2e281c51a5a002c1e0801d1ea2178c0f281e71e2a34fc2ce825705d635646aa878f007e00f466c82c718fa08fc156842d045a286c224c53d08911e3e2ba800b0782021406d81870052034e255812e803b34b41058c1a8017002c00e806b183601dc7a3401d8016354c6a280d3003a01a468c806700a633ec2de8f2a8eab0dac38983848e7f049c01c8136803b354c005801d1a3207d460d40f98cf21a8a00ec0d300a60074039806f196233ec2e28c1b1a8a1cfc79d80f919f6306c658873f1aa217143aa82cd03c6091c7998f308eab33ec3c78d5b05ce078c1b981a88e7f171479a80f900f61cfc3aa878109a6136c3cc8d5b07de0b9c6ab86a90d4e078c2b986350bbd034e069876980d21da23cbc56907591d5639f87810f320eae1c783aa81a7034c039828f9a3234b40fc8c1a81a7306c147819300a634b460d8cfb03f234640378cb10b8a007479a807b0e721f843a287550f2e01bc6588053059a034c0ac479783c61e2e12380d689a30da40d4428f9a5a0a3c0fc8d18851f01bc75b400b9aa6002c60d828f01ea1e5c2e183fb1eaa3c540428d5902fe0614021803d19f6336469f8c7d09a21e2c09948179e2a35723cbc00b1836354c147879702fe062c78d47979eae10343cb8d2d1aa2205c7a247979a5a3d5c2068f451a5a33ec6a28d510b8a07140f282470f2d3d5e07a8085007a041c63e428f8016306c6a98f57051d3d660e28e7c9eaf170c1fd8f551e2a3b440c5818509993d5669685c307f6178c2cf8d591aba3c7635f8d509abb356469687cf1ead134601580431e4e34fa266c4cd0a321342147cd530016306c1478d451aba10340bf8f1b8016306c6a28cfb1e3635146a88cfb09ae01846a9800b18360e3c68c81c50b8a079c0c282cd05ce33646ad81271e393d4e2cf86610e0104ce01b8127033604ca798c05f071e135c1d7815b0f2600243eb874901a135766ae817f19f535766ae8d191e3716f40318f2a9abb17941c781c50b8a3ae40f385e31e2a33ec16682e70b1e16746ac80611ab6355433b85bb09b63c6c3c887950fc61f343df875902ba00347988d5c9e830dbc0d7428f9a5a0a3c2c78f41081a101c6a88d3f0b2e355435c8d5d1ab6199c7aa4f418bc617143b4428f9a5a0a3c67d8f531e823d127aac5c10bbd3d062068d51102f07142e28f4103cd1ebe3598d588f1b0d140cf428f851e1da668c81f31a590a3e6a28f5518fa34b40e285c503ce07941478d451ea234fc2068d5118fa00dc1b6815703520e3c03084d704b6355c2dc83af102e1e421cdc5df0b1a087c3168262851f3d4469f80370b8a07140f28247071e17942f186450b3a3554216839b0f1a1ebc3b4822d06f60a3a7aacd2d1eaa3d160f98d188f0f1e1c3f180631e893d5669681c50b8a079c7aa840d1aa23d6467d8f4185da3d027accd451eaa10346a885c5038a07941238d2d0f2f135c030838f0d7e35646ae859f0bbe191433386611aaa355c2dc85eb0f2e0eba7aac5c5038a07940f3836d007a34b404285e3022a167c6ac8f5519f60bb47abc6b31ab53d560ab81a89ea706047a98d511ab61afc2e08f151ab13d4e0c086b91aa13cce2dc8f331aad3d462e28f4f880e3aca7a6c7e10ea9002e086800a9e7b170c7688d3f0b2e3cf46aa47d1872201243e84f4b8836117a7a4c5eb0c013d0e340832a9e77177c2f285a108213c8e093815c9e23170c1c983f71e213ade07c8cb08fa310f41d347cf872617041fb8eb687df16e41d6400b9aa6002c7a3858f038a17140f385df0bc60b343e78d5b041634b475c8cfb07de34fc2cb8f3b1aa90fbe20183ef1aa21e3c6a247cf8b8a1f3a005c00b1aa51e3e2dd878e8017002c79e873b8b8a3d1a02bc1c503cd002e7a38f430016015c7688d3f1aa2170c7a08d2d1d721cec67d40579da234fc0188f231a32015c3e88f389e47170c3e7c1c50f9e079a768c5c307de3ace2d085e28e77) (ReplayFast.packedGroup 6 0x1c08984751956021c65b8cb3081a32fa65bc007010e0f0423a8cab19ea32bc65b85551da932de32b86550c9e32d465b847b197133d61fd8cbf83ee32d223ac0870106001c07e8475197e10341fd8d1b1a2e15543ee84d709aa33d4692817f1a2a1afc7938d22997f11d400380fd010e0f0468e8cbf00be16cc1d687930e5e3b346ad81aa997f11d40438d1707f23414683447b8b7e167432d85de88eb341400380fd010e0f0472b840d07f6101c7338d45197e1e4c39784750aaa07cc6974475800e11d423d84270c8a07cc3278d331a6a16743804cbf83e634a265dc6b70d7a32f465d8f1d197d1f763ee897c9a0b05fc0d54d019a023412683cd1d1a0e346a795cd490d8234aa769c4271da53aee75d84769e373c6c1fc8f2a9e37351c1f88d409d9b001c7668f1a82b7049c0ad4ecd8aaa001a683c6c11a2911d66a28ecd08e9340e1b8832a88fb1cbc23e4d019a02341c78e8d029e4f3c9c6934f338a6a1322795c4051a793c9e78e84609e4b3b3423b4f21828604ba75ec0371d793c7633c87569e37175c23d4f1980861e962d083a68e9b17042f144798caa035c23c874d0f493c461a281a29dcb00e47934edd99fa13546824ec98cc2177207cc5c101f1395e72b8d3103ee345275fcf15099d3aee39787889d670e9c2d584ca9d3b3acc75f4e7380d61f823fac41f0125021e04381aa8f2f1e5c21f408780ce1fd43f080869ccf345c0f98d2a98f3399c69547f58fea021e0438043007e06043e58e9d09911fd60338ec30fd2001c0438043007a1fd40c0807f1ab6396463c8ec88feb019c3fa8e730fd2356e0bf81811a5e356c6af4e739d7635241ec8d3c8feb0f8c1eb8d42810f021c03380070fea1f84042818101ea05fc3ee8d2f1a5615541e58b0309aa34e41768e731a291fd60c087f49dab3b546a24ec38b920efa3fac08700ce001c76187f5010a03d40bf8cad1a5e34c4695805f0aaa3b662d98657075a3b56766847a9d9315544b54ec3810e00340bf8d2f1d7f34e435a8d309d7b10a47694ebb879a0f0c6a14eb78b4e0e9a759c6b90d8235c2754c6570caa35aa74ec51f08b93a1e21180289ccf08346a44e61814600a272ec71d070d357629d81a098f303f40848c788feb1fd46a383cd1abd021e0338007010a060407a811f1cba071417687e908c21f742e581e500ae091c31b81631cc235747338cb31a8e359c02f85bb075a1e4c78980d5010e00a42ba85e1041a357a733c555119e2c2401480a504fe28f2730c3910052108c22e4e5d800e397423087dd1cc2399c17b85551cae0dec56f83871cfb19842f24e739a8a1e4c397847b0c8a1792730ce611ccf07cc68d4e61879607cc68b4e5d8fc2395e1068e569cb3205c2b04e5783e63472727c5cb03c935766ae8d47078635026aec3d7079634f26adc1fb1a35356629a85649aaf0ddc0d7400f8ea6003a3fac3e3079635223f4c5d1077d1f862e183be8fbb1f2c2b047d78b9e3b920adc06102b508ce2f6823283d307140f44439872210e23ccc64b0f311f561c88f208f9b1abc76c47c18d9a3b0a3ddc6d11d911bbe3778ec08f73151473346e38d9a1b8a0cec19703391e8e17c8e5c83bf07040ef43af871e0eba37bc6cf0ded1bf636786fc8df31b3c37c46f58d9e1bd23cec6cd1cb11e0e3668e728dbf1b3436f46e18d9a1b8237dc6cf0df51de63c187788f371eec3dc47818f761e723a6c7810e991df63ea879a8edf1f743b743158fd20c523b8c7f50ee11d863e687608e5f1f5c3d1472b8fc21caa2b6c7c10ad90c563be8314801f1cbc007472b8e56003a1f7c05f07dd355627f8ef29aa70e4c78c4d51838a3b52381c6d30e0535160318edc999f1b446674d3f86ce39aa696c6d31d7d34662e28eba8443071c11047058da61c12383c6d30e0d07960e281e483c707140f141d9838607620eac1c303a9075e0e181d683c307140f045f58dae17d2376c6d10dd91bae36886ea8dd31b4437443bf87260efa150c1c90541074e0e181d28de31b443784cfb867e393a1d3c391074d0bb603982ec801b17340064cd980e63cda066c6d3019932c603b8e8698fb0e447544c1b8a86398221cc439074d09160b08028847f08fc18d8244902f146c22f47598eb21f343a547e387f20e4c2718f188fa3066c4da47cf8bda185a3e5c51b08b91f262d387d08f7f0db472b476580d20a3a170c7810ec9002e170832a800f002c68c81f7000d1e3e20d84448eaf171c3ab400b8f7e001c0058069051e356c3c7800b03161efa3e1c5c70bda1632176c1c505da3a723dfcd2d041a001a3d7c51f09e91e3e35a8d508ed3106c22d428f838a0a3a1cec38d07391d5e37f86a28987071426140ed81da00a22dbc1c505ce39f2275c38d0b2a0e72261c2e51cf9023e0478524896f01b40d7428f8b9e3cfa005c00b183500763208ebc8017083c003c28f000e306c0c58d5300160f0400e85c3051e001c60d81851e2a3b44266400783ea001a259c0751e210ec6259852483cf130c25b400d872601d427583be800f34641d88c1b051e354c00e85c300160f0478a8d5900ee07140f382e71ab619dc16681e5048e0e4c1df84d31d7233ec7a885e50bc63cf469f86450c6e16741c68d571aaa16dc2f586270f921f2c3f187d70f7e1d5c2b6800700190ec600e80771aa6170c1478eb919f6015400583c11e2a))) (q (ReplayFast.packedGroup 6 0x168c0ec815b049a335408a81bb03e637220ddcca503760d240688e03001235d471282bb02fe33c40cf8d1309e6066c26b89e8849b380c5ff80091aea0abc6ce85bd02b603d4712824d1e6207cc23c8d12855f0104034873e837f168c0eb41bb801235d40208e2503ae168c2d6840d1c5d0346041815a813f166401c847c807738bc0048d751c4a1aec71e86c107123722004c0090076101c23a403b9c4a056c0dd81171c2e002408a81cb047e3294114803b013e034201dc3f108b200ec70b8e390c9e38bc33783e3147d06ee25d80d18e92344a04fc1571c4a380c27984d7079628ea01dcf190a7a1e3a01ac089045200d402d819b013e1d043a187450ec2034413781ba801306fc0ad8ded0e92344c10181eb03fe38bc6ce8dc90b8a002408b81190816335465281851e2a016c0448cf11c7a0abc27540098e92344c7128ded03d6367403482031c5e171402b82cd03ca091c01d859b0396056c70b83d70012335408a8ca5047e11241148429010628e2004ce2507ae056c07a80090f0a0e72004c05b0e8a3d3400480d08e8f3c54266415b82b6019c5ff87491aea01040bf8dc9041a07cc3a34749840607ac0ff8e2f1b3a33646e4447982fe372223ac2031c5d0db61068e2e84af019c042415b82b612ec689415b88f2329401e8d131c4a019404283c104ae36741b68e0309ae16f40f98dc9030a056c678436d87f607dc717425780ca11e4652803d0116071412b8e03072617447ac802903ca0db414e82f3030a034a12bc065073638e423c8ca5007a02141e0808b1a2638945ff806109ae16e41d787911cfe11d471784070e7e17146f68d7503ca166c01d843f04ae10940638ee3069e08f233cc5bf1d9111e6712867919aa1d240328095010a010c0208ded1aea08fc1148479020e24523a4c67919aa019404a81070e92380c1f883fb07ea37b47178e170892195c21489770cde07dc1cd8d9c8e93389468981070752135c279874908ea38ba3a4c095080e102c6f68e17089210a44b94475841a080c23a47479c5e367439fc5c50b461ace02b81e503b21efc0eb46998b5e076233cc0cf0355189e19082408bd316bc0eb45698082074a275c039071a049c007873e8977055c0d5447d8f0e0e7223cc3d7078a385c2288e0288eb35d46e48389081b1aec71e43b18ee60b6a12dc25b0b963a6a1cdc25b1c9d05be0b7802885cb12ec1d84087810e044c00340d78b9e3ad2043c08701ae0b941cd8cb3081a062c65a8cad197611821cdc0d7073632a4043808305ca32bc00384f70aaa135c3ee43ab86160dfa1cdc0d7010e020c1728caf08ea001c0c082ed19660e6c65e42e588ea01a42e8808703ca020c06b83fb196a0fe4659800705ca32a423c86370cae0eac4bf4479800e32cc2aa8e5912fa0eae26c8cbd0d820a3c65642e582fe330a119c0370852087e23b87a10f3e39fc21a879682bf0a5c16141598b9e079206bc47502b21d9410f805f000e021c1e080d7081a33640af8793075a0eac34c8edd09ae359a0afc0690b8a079412380fd0e91035e003847502b21d9410f805f00d2021c1e080d7080a19e42e58d5100ae091c172815f075a0eac2d986991ae1057e07e805f0f221e4c73f8f131972035467f8cf9000613aa06bc00701fa087c02f8475010e0f040af8d5f0b660eb43c98f1301ae091c1288d511ac5057e00380fd08ea05643b2821f00be0ea404383c10aaa3b646b884d501061f720acc007043e11d40348087078203f40ac840d0b8a101c0f28057048e0b34119869305da19e4311847b02be350467e8d611972109c32a87450f3e11da0afc0fd00be15540af8d291a66109c23c415f80be1afc68084d719721d640af4233810e0f0423a821f02b2103420385c5000e03f402f878b08f608cc6a08d671ac216ec21386551e4a0eb2119c47b0aaa08cc69c8d291a663cbc213865508fa1e4a119c6bf0d7235e46be859f0cc2177a0acc00701fa087c02f847500d2021c1e085e9080a189c6988d43046635c42e782ed03ca015c67f8247059a035c3a3874b1e2639fc787879302b20eb40028569073908ce04384051a86001c07e821f00be0f042dd86b3075a35bc6b987930e5e1e2c1198ea91ad6109c23b478b8cf2087a313c08708ea01a410f85e9080a001c07e805f07520f042d983ad0f261cbc3138657041a11dc69c8d291a76109c3578d331a6e08cc230462780be16cc1d687931e2603f42e7878b03c917a600380fd078217a474e85550b9e0bb40f282470c4e34c41bd8c788c4f16cc3608f3119ed17a602f8007075207141e0840f1a5e357c35b86bd0b66195c6b38d651ad20eb42e787d51e3a1e4c2f48d63143609443134c7999fe32e40de87610e9519e61d48460898715e430b439b89aa15543ee421f810e0e6c78d8cb70732174c10f840f0316174c63c421f800e195c07f847500d2021c1e083f90ba2083469784c30eca33f47ac81e51ace0b8c12386af197235946b487450f3e11dc21284271ac208cc2d286e504c6087c10b861e873711d465f80070aaa32ac6a485c500d2015c0f2836d038a341467a86bf0d72352c6a78d4d0b3e03e433c85df0e260e6c38888bc9a0b0dec67acd2b19b206aa65fc4750ba632ac79586b50eca353265cc05b01ad32de65b8d49081a351a65bc3f907f6357a655c47500d2174474581e488eb) (q (ReplayFast.packedGroup 6 0xd1c71240d789ce035a6e0cdc30d5e1adc35a8dc08bd3013c2f44d9d868e367278cc4071e311fa603b87e88f870dac69687c30e093e2e0668f750f7a171c3544f8986d23caa7c3cc7d0f9208ea7c2c1a502ea031a7c1c1a3034a022c74b41a782a6069a3d6c54d0f593e0620d848108bd3dfe1b980f3036134061a78d009efb02d47014f7b8e2634b27bcc5370902157a019c34b1c89003e0448033001d3a1638c8e849eef03940d74f7586ee1c127b9c16906de0bba7b8c63301993dbe30882409edb1c44246855e9ed718546674f6989061e3a16fc37703610b7616f831105b93d9e1fa8f569ecb14f420d8eae9ec71b947b0c55d0e3d3d7e23f86209ebb02e430b43eb87d610de21b8c7c846f011c11b4f478b3a3d1a11bc5a9046e075a7adc6e5099d3d5e08c803d0109033e067845c9eab14cc19f86e0820b01dc082400f801e04da79dc5a70086100479d4f519d763af27a6c39308b53d1e33385de9e7f3cfc7a2891304da25827a2c26904ee247279fc90d1e7e24c2748ce910c313cfe14189269e7b012c26743fd8b4e0ff479dc437074d00d608380349e6f010c01f84c88f771f1c753843e8c1314fc1a687ba83ab0af40ea46058c0a18242c64f35838e071412e41759cea011474e417182e205d40144f31843a098a0bbc36f02ee06b2797c16b03553cae0b581ac9e530dbc0b981a89e4f0d4c2a386d10c1a120c20d86f11d9f3b3c22047af8f5e118a792c4831e953c7642081b510251d0630f866e8dc714bc3a086e29aa3151c6a84e9d8a8e3a7275acc211ad607f468f40b7816e3c6a132c5471d690986132832104c13c6e0a48f089c070d2c70147c18a522ffc3e04f138c1a110276ec48d0e413b663888ecb8c6a3b2a76ac69305e13b360a484c89d970dd43834ec989421c8275cc53b1ca53ad60a38e9c9d5314e438685649d3b0d4c0d14d4b8a72352a652c53b19493a5605b81a09b3b14e46ce4e738b9e078a733c52b0f05398e256812e9cb312042b04e4f8a12158a725c3471d01390628c84f09c7f0d147224e3d86820c341c14e3980de0782717cf5908c138961b5870f0705385e19a81cd060a0ad2701c147033d37b62d481d69b930d9c7344d9d8e363a026bcc57b1e5135d629786e08eff1b3c34b82930efe1be26b7c6851c8135a603981e09acf0a9c0ce4d658a763c326b1c5351e1910c621885130aad358614982fd0561356e38c83868dc717fc29786e29aa30d4c7404d4f8a5e1f026a6c41b0881352e38b8f0c9a27108c6894d3b8c16181c2c64d3986ba32f62a68cbc9a6b0d7437c4d2f891a159a1d5c365075534ae073825c9a53152c3cb4cc386a2330a052c0b10149345e31286fa814b02940144d1381ba024a3acc69b0f4510be3ac842e9a0f175c3644d018a763402682c535059534063ae81a3008a02a474a4cb7867232da661c539198533fe0f18cb10c76118267ec5cb03c533e634b86f90fba1b1267bc48d0ac133d629c8ca499e31fcc37d4cd58c6e097a661c71718e132fe3f386de997b1a5437c4cbb8fca1e0a65cc23b0b52076265bc2b30ede1fac36f4cb586861efa659c4a709dd32be0ee82d8995b0a4c34b81dd05b21dd43fc87969957053c1624ca98a6a329628482ca98f3123c6ac4c718c1e3a025ffc7ef147f1e6c2ab4a3b8c2202e412047d58d9e1a7414987d48f230dcc3c84a398fee1f9c3c14a1b85920c9411e497386d61c541c246c78d8e1f7636d87f88fab1dfc37e47bf86ce0e123d6c69d0df11e5e1b086970df11e4e149877a8f23038c0d7478b8a6a158a3c3c0e304c51df62e281e28ec3326c08c8c688eb31e043f7474b8b5a07523a4c7eb0db61b2a3a0c7ed0efa10c239fc23b0436185a39ec04d1d6d1ce62d286910b02185a2f0c5a303a916e629d81a48b370d94185838289d7168c02081d687f70fec73944e180da392a12dc06f04b511d633185e087df16bc1fe83f2873701bc1cd424d808e075a0b2c7ad09b9015602583ee801305947178475001231c402a824d0b461c0225dc01103b111f60398eb88583012c2d682c103b111e61b28e6888eb01540b28e2f0cc238fa21cc4e10a4910362d083ff07e7012421c43ef8b460abe15d81d88377167c2ee415d852e0bca081c5a10806178a02ace39001231c40dd81651c5e0abc02a8ca5008e093203dc5a30bc501560b28e2f005600440048c7103ea082c10081031b3a37246ba85c519b2013c02585a300ae344c6f68cf1059a0154093807b0e721cf47a6872f02ba134c1f78e1707e6380c26b8e250812178a1f7c00918e2040c327842908ed0db620485e4855f0abc6ba85a30782002463881f51b3a17142f142af8012080463841658012083c63841058ba2079202cc5b900b200b40828165075906ee0048c71037609361008d7483770024638824d1b9206ec0fa8d9c849b00241058c70837738e40048c71041e06ec7178e170b4617142ef84890bc506ee0048c7117fe04441078e2f0b461cfc0ec805300ee01bc15d8e0319aa33c41e7802f07de0596765807a801300240b2818b1b9105960b281ff1ae905961b68bff055e07cc6ce403b8b5a0762004c009007503461a48e62801303440048d750b460fec2e185e282b7059409740d18076034470180091aea056c71281bb078a0f2c6f68e17090a31f20ddcbff001235d41578d9d0082) (ReplayFast.packedGroup 6 0x1aa2842c27104ce244a841c0e51e5d42061b78f76a0ff03946ab507d990e066c6725079a0ee41e283dc30b070d41e674581a7130a09cc4974cb78d0a32da83bc3691eed41d614990649a6f073469b50738b5a1a42838ce650625303e0868107181d212e42581b3117541be42681b3117941b60bf81aca0d70dac827467f9cb619fc2925069940e06cc57b4eed95ea06cc50246818d020a820b9c3610d3a05cc7768caea08f07847cc8073031932ee1a387fc84a7094c65d4fbf9e560c5c72241a79d16411c14681a71f7d06862a281450341411e0d38af503662814746ce991d1940be10a9046995b0bec1b18cac834f3bc481740bb8a820d3c05d81a6a0cf0da40d64797839a294228ac1570f45068605e81a084a70ce43f982530a2a1e5a16bc24905ad40561899015005110ce2e68432a0cb085419a83149f770d143fe46418c822c6452985fd1651190632085f91f7519063208a509ed70d447b5506386a20caa7dfcfbf14d941860c081aca0bf16a430b479386be1e4a33ec67d0d2141761a886152076306a375c60f20761baa54ad05d152a2a7a82ec30305fa2ae282dcf2b0d4d3cd61b980f31e69416601080150189415e29f8e80a0ab1c7c65a50518c1e1c6482441738a9a05ca129c29304a535d619c8d749f7f3efc13c8af49cf71b442a1841b0a4a396c60d8615095612d48288e7aa0a700f40625051817e02b40b79002a09f0d0c1c242538d9e1a5c129504d8b861632820c68320811e3e2a1860d08361e3a825c70b1ee12a5617f8a94a09314fc72545f3895612a4150425984b217ca823c35f0c4a15343ea504586c21a7477787ac9d23169474850438b5201040ec504183960ac281fce5f1f8739b465e4f9589263f0a176cf7f05da3e5281ec56f0d211a6602786988b3f167c348438186ce0e0265bc533196d40ee120823d0077011c01d5039872e0e442635037808e011416150099642402456a4b218d2e1a6c590503586ce3a122f7c5ef08c5403e012801901851d9e3b38041058519062ff8b16803b03cc7bf841b0c8200747ffc45f1ffe11fc0064f9581e6403a746cf9514620a1457a4e2f9c5e09822c0c5810af21aa23efc39f1d191de63bc87dea067071c0e2825e8ecf0b0c80c81d6845f1d9c11741738d3a1bf20b7c17302dd40c67bf825d8c7e01cc12e4f9f8daa3e7a817c27d0516294231fc63f04c540b62e58056a05714f47574f698a8618347b44fe39cb63f8a814ce6d1ee5093680c824d0585406616185ad058918ae20d848308be18ac80c4f91852e3e427d5cfab14da09d41358a30a04f14fc30686f0a04b1b447b2502382860c4a129c35f0fe61dc4129877a9fbb0dac7ee478f8f1e11040248f06a0430dac3898e3ca03f106c7d94e4986d2392280ec3691cd1406e048832a982f30a460b8207185d4066241845f0c5e163430285ab0881405e290851d09913f763898fdc9ffb16fc7fe501582ce06aa31fc63f00ae0972809c28704e229b27f6c349039e3fb21c1c3690705404638c8608a01f18dc130500d8416083c0fa8d7ea0170c4c0d54c6d98da080c61350098d2a2b22803c29705dd12de25b81ac82a30d240a880bb033d40163f287f30f59400e18981a8a0032ce41068b429fff106c2314ffd8b821c227fdc3b308b53fe6192823a9fef1fdc3d64ff5881617927f9c50303213dce1b18cbc80df05a40378f729d0f0c4c0d8845f02ce3a1a7efc1ad1fbe06ba037c2f30b9e079403781a89fe3171c6bc86a49fdf1dd416e4fed807a08ea034c06900ad3fae2a68d168c63182c318437586e618d41ba8fb09fd3055c0d6446199fa11823d7c0730f5d11866588e3908c107a61bb81e89fcf0ccc36f4fe58c661c227f1c313035d3f8629f86f084a7094c37b42438692090c1614fdf82c20c4a31ec611047d17ce2f9809086eb0dd431e825f0b9e3e4a09cc53f069a04e27eec6330e0d3a263858e889fb718346674fd98c2208f27ebc34d0c1a150c09cc68d0de104d628184cc800b04e400281349fa318dc7e84fd58a32147c2234fd3829e0a6477f4fd181e63c927e7c16b1efd086e36b821b065509160b382449f9b01940424eff82c2034a189c0f11dfd095e0ca82570321094e189825305b139563f386e081df0a6472a40ed81de03b267fce3919fd1fc63bc87f09f97073c7714fc982ae0b727e3c1691efd3f1629e8f969f870e7c22441e983d201bc0d74fc186e21c227dfc275051a2a1a7dec13d0051239647188e50b193eee2fd8a429f7314bc29989f49f6f08dc164469f8d421a7a7dac4a509b93ece29e84409f63097c7d282629f5f17343544fad809210627d1c1a31f4606927d5c2751f530a045094fa7808e3c1a7d0c35b1f413e9603780569f4701140634ef9834a068c0228ef89f430d645304f9f85360caa7cec5730ade1aa27cdc24305913d361ca8f4c856f0d2415b467f8cfe16327ccc06903c13e5e1cf8440812302441104f95851a0a0452842b7847a0adc1954f9386ee1c2234fc69f0b193e0e2a08f829d9b142c7664f9186de0caa6bac5f91ae93e3e0a784cc9f1b17a40eb80410831090e19282429f1718ac317858c8c630d240e88217047918b631686310b1933e61b08cf884670f0c1194f679f123e2a68bc3631a2d3d1613a8f4480b30f3c02c47ad86c21eb2712c06b1ecd07562d681d49b87)))) (q (q (ReplayFast.packedGroup 6 0x1eee093800e8b7b16f476d4799885a00dc3dd87989b5b36dc1e28dac987f14f422347978f2e2ab2610cc2112da119c4bb4c2188e211b457f4205840a308461f81ed18610816767820503f2347a767cd3303de360273dcfcd08c5259e237847312cd333e1a3871b070932ae2438560983b0c34734838706d61c7a3e1c297061232aa345c6dd1fcd143e1a183aa873f14b428788fd214a429c1cf860d0c2a241c14188f4873f14b428788fd214a04e447c83030d160e7c85385270a9e120c23f89070e4e23fc37484fd0baa1a0c3de8c1c8d1714b428788fd073e429c241801d120e09dc47b450f8a5a200440190a5214e149c1a384bb0a1e242c3878e4b0dda1a1c3e1450f8a1e429481290a68aa70d1c38c8fda8a1f14b4481839f214e143c24189070aa6345c69488f71f8e23ea2a9c52d214a154c47a90a7073e120c483847f11fe175434a84f9068e1fe436d86c905ee09b476f88f68aa714b4853839f0906241c23f88ff0baa1a5427c8801214a306c34186c30fb21fcc65e8d2906ae39ec47d439f8aa614b485286d1214e149c34588fd199e23d47b58c1b0c2a1c3c38c8d4d1216241c1cf84bd11fe13f42ea8e071eca03e448186951c15333e29690a7214a333c306827f120d333e852852d0d1623f41a385530da2429c2938d4d199e1bc41cf84bd0e1e1c647b288ff1216241c48184fd0d2a175470580f91c0d1a2e296868b04f623d2345d0a70836429436885271836185476746138f7a23ea25dc6130d161bc20f1c1e303c215bc25d4ecd8a823b327b1c66b1ec53bfe09f8efe9f7314ac7dc50c78a6a393a3eac3610fa91dfe1b0877e843f0f0c10f50c58aea178a861c36114b5363e10181eb1b1d0ede1db90aaa183311c1ec8c60a17f052c0e782c282b704f40ad4c3b987612440728120a17b12f416250bb9a9e244a85ac075077d42c600d8011018539262e8858c8d1f132c264868f00920e9a61dd0b51c92050c2a790b0987330e41e38c3aa173369c1e48db0a163428485850b7a11e4256623909518c142d67248efb21691d063a084cea16b3a2c48650b38ade0efa858cefb0e4542be28f851b099542b61a686f0985707ac1008c2aa133070c84c4fcb869208f47e58240a157148c22d50a986823b7a852c52b0a5a2422724d0a51c9242a24f3c46d08e2279a854c0f3214a050c2a787231dee0d3409c90a10c06199c0488f911c7230a2790c4ab1e41429e2968529120142960a1854f01e60c3439190a11219428e1f08dd8a143183c09c509f903a119c40c5001a002082c1078baca13b0e5c2c3857d0d4a13b284dc3970b0e15f435284f4a11f423c6ef83c91be942660e3823ca12f423c6239095878e3142847c3d507c2374a843c5a90c3d42164bd846712e141c6838899704ea2642838c28104d626aa0aece3902b2057281bc1b712b540360da89489f37013c7cd4e878d2e273a6dec6db0d9130764858c1d11f5303e0898c0e985340346de81f7041a30a26ded00d185e07cc61e4cff8a86110260ecd290fba1b2a56ecadd185a07ac60e4add840207d468d45db86ee176c0d6415b8956056a4fcc37720c11d0663e82c68bb70ddc7c98f2b0f7a176c84344e7a06e032a25cc4fd15b9050e83f8142816702cc01444b188363ecc768845a853315dc2c2861e82b70a640ad442180860e9a176c2bb21090556295852d0a5227e20a1c377035e18cc7c9814305da0ddc38986d3089a055417283f7035a060c3de82c70386421c0e7890c87ef12e425841558c663e4c0a182ed01e219b4335848900661c4c0aa8d031eae08fc48641558912120c3198f9305da03c40ac814f1c9a4214210414386ee06bc3198f4d06ee1b4c1fb81551f9a010c273845b20c2050a273c3f71d0d0556319871300660fdc6de80f101e633fc7c983770e161b4c743845b0836055463e8421097e12f471482c68843423c27e82bf857e25640da89d8857f06e40db88fe82ab06b422d841b0a36147c2108f4d0286139c0a787bd0306133c7ce86890e821aa42bf8fdf039e305a0a1c51b0a3e1324263815502860afc8384faf9f5e0a1c1388a669f5f256413789289d0f18cc006cf9306ee00326decf4d1f260ddc7fe85e30aee1a3c2d0800d08b6147c28d9023099d003600681ac87ef18cc7a68f9306ee0fdc7e98f2b0f7a020474385db8b1215fc35443f787ee176c28584168bb70fdc3198f4d1f260ddc22a850b0f7a10647d783a10b123f7a1fbc377035a18cc7c985db07ee116c77a851f1e56053c28581951b7a132a1fbc6331f26115476883f70f7a3ebc3448f8e9f7b01147de4fc19bde381c1ea8c5a99ff33fc0ac8fc094370d2450d5093863e0c5c1645091807e3ef268ac06b00820212681c0411f99307e36982971a0530664a481b51391305e60f8d15183207c41048c169a2b307c10881fb182d306660c81fd1a29307e60f909103da081460b50919afe07bc61e4c1f9a6234740fc8c1ea047052c811508fa11e42440f882091859424660e81fd1a35423e6af8c6103de36427cdc349009201347cd4f2185323c82846c099132d3fee1358a6a921b24347fd508598fa0af42664aeb8a5614a45754ffba10a283c13e8926921b0a1c4864faf89123fec7d7845a995f0d7c657508b8a3204ba844c51f08c52436137827b12191b8e19e86e2a10f05ac7ef85870afa) (q (ReplayFast.packedGroup 6 0x110203bc66d0e3d00b6291851d005a17a42218669088d00b6194831d1edd001603b800f00a60f046488b43179e17a434c8c7d07a60f3c11182a3084a43645ee83ef097e2d745bb802d0202066c05080050ea61d0a03bc00f00a60c7436980770d3204941ea83e9179a12f42818bd50f861a9c872412580ee0c743698b3d07a22d0425e850316921f0c3538b7e80ef436c59e83c71675019e08c8240801f0c8c007806500ce06c202ec3fd0bd1003e0208053001e15d40ec83c1010a0e442be90cd07820c7419381df219e01dc78a8bcf177e0f0c5ee400f8782010404283290a460c74193800f00ba049416886470d310496291832907820104042800f00ba0084029831d064e070c0ef818703160494052824d03a5049602083c100a6148c1948085001e01740ef818b030e0604191809301b61f440ae9007024a058c1e18b9503e62e9a0b1c31d06460dfc28e81a316ae2e4c5b88ba516fa066c1bd82cf139104965d481f3172d01767ab81170125003e02083c1010a014c194831d06460c9c29081c30052049435b82d11eae045c3e882a3212204bc0bf81630ece18fc12090471e76003c5d581f31731003e1698b9516b22da45dc8b73038201741c6800e85a70f145c981f317490b461e08041010a014c1948523063a14740ef85e918fa02e451d84450bca17dc16882d317960f445ee42d387c60f2c5e742d1979a2fa41e68de483bf077c1688bcd07862f6a168c3d7078a2f2a0efcbb917760f2c5de40538782014c1f982d30b6a01040358d1507260ca42918323064e14840e181df1c4a113c08b82630126041401487d12122056c0978d5302fe12142488c7d05a11f46194831d03a607642d482408d6f06040c3812e83bf0f0402983f305a616d40ef90d303161f8c5e141df8782014c1f982d30b6a43ec1c986d70a460c7428e83270a42070c2d786991c9210cc0a7864709960e246dc83e303bd191e25e80768b6b345487d8329063a0c8c0e18bbf0bd216bc34c8edb18fa3df472485c9029e02e451d8b9b17ea2ddc5ae825f0482093c79d8bdd0c9e1f421f9c05321f60fcc5df856da1f6070c2d78e4909c707d45cd43f380a60f9c1f483f30bd2138c35b86af21c241cc5f183fd17d9138e1c981c30a3a1b5c29185af086617a45f783fd17c90fce36a86d3177a0fac8758bc687d71adc3578ba520e62f121ecc5eb0c8e1802169c1c300a62cec2d783930a3a1b5c291843316960f0487d8b4307b20b4c59f43d987c62d0425e83bb8d5e2d22169c5e90b5e0ca418e83eb04ab0fcc120405387261b5c36a81c300a616341dd81c300a6392416983dd07c20f0412a82e183ee2cda12ac1c30726392419483270a42010468a81d703be06040c3812f0052029468941df83ee2e6203bc18703160b12029c2d307b20f741f08399078216b40298b3f21a62f8c0c586bd1751014e2d685a90b2a0e3422884e300a601d403b806b16662cdc5a08b4516922cc42da844f168e17ac12a81df21da2d2a0efc1c10cee0b542b682e103bd138e2d683990a3a148479e856f077e11442d685a915262d045a484e316ff1abc5a54a9387260ca4291831d0386389404982410052056c0e942d3a1f60f04194831d064643e45a18d15219216a42d68bf317ee0b4c2278117023212445fa8b6b16ba3a7c120822d0c96094450a42d397e60e64291831d064614741938bdd08820f5c2138be90302061c0c587e316fe0bcc5bb9019175a2fe416982ad1525432687d90f916860f0403580411a2a0e4c36b85230daa0c8c28e832703863924219858d03b22e6c5fc85c921fa2f741eb8be90302062c5bf82f3175a0b4c86450fd83820a8c1c683290a46045c08c8b6b16ba024c02e8029212204940078b76a1f7070c2d1904ca1f30f6c5ee84511e1943de3328bd8a1eb22cc24f8814a1e72ecc35d8baa9c931b5c36a83931c9142f625f90bca1e30c74191855d06fe3bda877c6d50da6173c35150ed8daa1b4c875c5cd09c61a8a874c6bb1799439e5ea90e58d5e2f5a602c6af18090ff60278329063a0ff2839c6d50da20af483943fd87de0ff412050e38cda2d32826c6d70daa0e4c826402f8dae148c28e8bc717720e4c219402d805a00bc5a850e18d5e3b7c25e8bb2a1bf1b443698f611dbd10b6216843ea1bb113c5a350db87aa0f845dc50d997d20f545a050d794be1a5453248b197920f245a648a791621a5445350d5a1aa2d045e683c91779435686a8b3b07a62ee286ac3c507be2cf2869d0d3177a0f645ed50d387ba0f8c5dd50d197ca1adc5d44bc3978e1adc5d242f1976e1adc60542d186520c8c12f832705e22f1c5c98ba517860b44326824f14c5433e86783cd07b22ee2867cbcb078e2eea866c3232197045c0d74dfb9bf62eaa864cb9b06520c8c12f8bf5049e2eb418e832306fe0dec52d50a78a3a148476750a5864606b2812c6c117993f1e5d3806317213c3619181ae9dbf1adc35a8baa9db71b5c36a81c3072216bc2c64ecf8b5a131a756c6c10d6a2ed26fdc6b717dd37965f58f3b17b532465e78bbf07922d0a2c9c5950b262f12646cc91078e32321d6c3ad131617fc4bb43ad8bfa17ec4bc40018786109c2cb83ad000210fa6dbc44b1d5d319e29b8f0c98b3106c756403b857a00ea626cc4d18b2375c1ef8dfa989b313463383c91bc931361e283d31899) (ReplayFast.packedGroup 6 0x2e7a0b1cf5905ce30120aec0d50006113c1088bb08217010431185231cf5033e19180ce81ab000c02985f701aa042c020806b07ea345408b802d152642cc0eb410b8216083c59d410b800603540298591000a1e64084820f165e00ec5a486af169607dc2db8b368213174c80040ff848e093c0828b3681ab000410681f7041e2e9c5ca81091679014e000805317a203545e780ff167a08340fb8ba7172a04263b2838921cd03fe06a80f7841e2f3a06ac5a902c619a47fa8b3d03ea2e5423f8d1880a7070c1c990fb00a62efc5f985a91c922e6c0fa8b43008201ac1fa8d1521fa0762029c3290646014c19181f7041e2cdc067c3f521963452017c3eb005d017e194832300a73a7c082400380022f2c87d8bdd000600045e590fb17ba0e4c36b85230a3a070c2d6843320e64342007c6d70da2421a001cbe30d5e1aec5f290ed17b50006000800f00062f740298be3041e08340fb8b3f17522e5c3b2873280a7083c1068b3f07122ea2001c00f075242ac000800f0b461c043308be6800306c400780a1000a1b5c36a81c307de000c2d185bf0b1a00640df81d900be1c0400c8329063a1474322866104820354213800116da0e6c02980cf1699035600c851d071e0e6c5ce81f5168a033e08a8e531dc5017e36b86d10cb6185a001c1b10006109c214805f17e608dc5ae405f87de06c4001842902b9000e1f7800f01420ea40028003059e017c5f9836d073619545cd8aff03e6103c209818b1759017e00780a100060b3c1f781b1075200141b6839b02163af43c28789086a1cbc0848d4508ee19445ce400387de003c07b8003046e2d74067810b169d000e07b864507de06c400783a9000a074c5f98b5d00022dac1cd8b9b03ea07cc5a18bad022a0bbc68140018b2e017c07f8477043e1e843cf80030e6239fc21a8745000203542b582670c01074e1f780f702bb003c1d4852308ba042e00783a90736042c02381f7041e083459b8b9100ca0454178410b83ee2d52067c3a90a46033a07bc15d0362191407b83ef001e0284002810b0cea3d4404a8329063a090436a86d317e62dac2cb81df045a0e6c3c28a47173610d42de84d30d2a1d5c5fc415d87de197400785a907de0e745d181f5174607dc5a1800503ee07cc5d6838900962fdc0ae8b7703a62fe207bc05f01ee08ca1f9cb6b03ee2d9a1cec3a905d3148c17442cf8dae1b4482f41b1801e02841d486d70da20b3c5df85a3073a06c45e0439d873a0fbe1d4800f21550e761ce85f7059e2efc2d186d706521b5418e81c30b7e163400c81d704820b3c5df85a303861b5436b85bf0b1a00640ec81d707362e4c00780a1065214740fa8b3b022a394c7e5439d801e0e3e1d4836d8a461172167cf0d041a083c0fb8ba516762e4c032828f059d0bc604282ef8316103a174c39b08b90b3e1f58bc6858316fc85541fb8ec642aa07cc6d317e603e400441df806e10b20d8c6170cb642aa04fc6bb013d003e00784f700f6003c27b80d78a3a1484263409f8d822eca007c09f01ae003c0d886bd175506c600780d7013e06c404f90f083631af45db400f801e027c0ef8be881af027c0d8800f000a0c8c369832701ae2efc5f48bad17ee2fe41608b77007207ec5f98597073a1e1421a82f1173607e42de8b4309a60bba0fdc6d31ec62fea06bc6d301ae16542c88593177a2f047b18bc881af0b3c04f82e9058216cc04f81b1000a07ec5da8ba516de00e41ce8785086a0db406b90ef16f6134c03083ae86db16cc1d4800506461b4c1938fc717220ebc0fe84d316720bbe353818105dd07ee191821103f60db48308b3686db0abc5a582f18a0643ba174c20d17650abe1919060813f0abc04f41d383a62efa169c6d50da6173c17386a4855f41cc28e85210312133a0e9cee50f0a10d40e985cf1a8a2e6a0e9c6d50da61a8c35284d305ce16f45cd409f83620ea400286d50da614845de8bef20e62fb404f8b75009615bc35182e90d49027e1d486d50a421b4c3eb809f173106c615781b1001e0b4c0e99073214a060417886af041e2d22178c00f214a060483985bb071e14742908bf71686166433b82f10f0a133c025856f0b5211f45f98b9b03821cb42f58bf50cca0572178c599000a3ce2169c00f05a22fa2157c00f055e3b7c5f442af801e077e19190612001074e1f58bbe8363077c16881d30361012e02582ae85a31abc167c07b17d9077e0078be9024a2fea0e9d0730d26437c17841b1801e04940aecbfb0d5e3022092c6d10da63d82007c00f0812148428e84c700f70b0480b4067905a17e440e400f801e1794336807b0b8a014e0fa8ba2801f168c00781630cd211fc2f2400f801e168c1d48523081613ac080802d1a06118a016c329063a019a007c5a321c6003c5a485e50bbe10242e08b410d622d2a007c2c106da405a002c3c100a6003c002802d18fa4354092815d00ee22c20b1c6d70da219a430b415d82ba0f3c1e48bba82bb2cfc1e18b3a824b003c1e0802d18fa014c00290d5167a2ee41ed8bcb00ee2f62016c005078204942f48edb0b7e17940168611081a12c2092c005001e014c18e832321aa0284092815d070a01de2ae807682bb1b443698bd90cda1c82092c0050142003c02990d5024a12541b64125801e00140508077116104062df847480ef1b4436980768143148c28e8443046e))) (q (ReplayFast.packedGroup 6 0xb45fb403180020c742d785e9065200be21b8254805b1afc5f44005800a000434c831d064e42f2002c00300023b6c34c82bd000a173c01687db00ba0002016c0011db600142e280030bd20ff45ee40058006000476d85e907fa00140168bdc800b001400180010bd20ff45f28699057a1abc5f1400580023b6c2e080030bd20ff45cb81f717b9000e0008699063a0c9c017864700023b6c00185cd08ca0012007c6c1175d000e001800f1d5a000c6fd800f805e00042d7851d0a42003a001c02f000216bc28e852100061014018800f8712003a018c02f0002000c203803108ca16bc1c886d70daa2eb40f981fb1735000e01780310006000476d86990bd231f401c814f063a0c9c29082c5097a00ec2e085e509da184407c8baf0d722faa01dcbad17d207cc5cd85cf0d722fe201cc00118fa00bc2d785210712012c0c5873a806300041cc83f10b6900be0008031005e00e42b680011db62f3c2e281f5172900e6107802f80021a6401c82bd00622cf45a490fb005e2d0a01cc031000216bc0e18039167a43ec01d403980620004084856d01ad00c61d484650dae00041c886d50b5e07ec0008edb006200e402785bf09c5013e00181f5173a2e7c11b805916a900e61d4846505822d0a018c20f05c1000e23280011db616bc29181c3000600c401c8b430076116c2e582e0807701545a14039800217a42fb8329063a0904232803900021a6402783910a460c9c29081c308ba01940458eb1204609140974039800217a41f88d15017231f2018c00108ca3b6c016d0fb058100162e390aa8007000c03c85f708ca000476d802d0ada001420b8030800b16fc002402d800601e42fb84650ba600b4018c0010b5e148c28e852118fa1114800803b00961cea016c5d3000601e423280011db60ed420b400f8096132a001c20f00023b6c00785cb0006100c271400f8002000c1f6800588ca42aa001c5f708ca000476d85e9000a148c28e8c7d088a02e400190fb0b9219bc007400388ca000c855400f822219544b640038002148c2fb846518fa17a428e84450172000c76d80050da616fc2e3810f12d225c434a820f17f1000e2fb846500023b6c2f4804f0722148c28e85210386000c22280ad005a003c2328001076e3b6a016c0011db61a641de84e51e423ac2007c5c702e213d2001c50118f900060e18001007239242c7800f21f600b4001800500a62efc0188427087e044432a8eba80a7083c0164039805a000487d820f09c5003e00090fb072600b4001846501421b540e1820f03ea2fcc5cd82cf001e174469d4001805a000407b802d00022ee4018800308ca028400281c30b46014c5e88597084e10fc3c487c50072088c03d8bd300be1914380407b8c923d2201cc0011772000c0298bd1084e00b401880050b2e10fc3c285a3071a1b5c36a81c30bc206fc00c858d0b8a05745ca8bd503f20af45d3402d800611940508001038600b42d190fb177200e40298bd1084e42ac02fc6d70daa16fc2c688d90cc22f62029c00121f6000c23280a1059e199c5ec4039800200b487d800308ca02843228655059e2f42016c02d00022f3c01c800308ca42ac001846505d100e60fb8b94805b070c016803900a62d142d480559c920b82029c2af0726000c23280a10daa070c03d80530d761ad45fe8c07059e003c2e68d3a80a70e4c36b85230a3a070c5f58bed0b521abc2198bee807300b41c9800308ca028400286d706521b54191851d0a42070c5f98bbf168608dc2d48b5d1c9216342148b9b0b922fd412f824f14ea0fe40f98bad20e6131a016c02d007201540298bf480ab0c8c19380551eb2017c3f1818103160bca02fc1c300aa429c724405587261b5c36a81c300aa17242c685ad03ee2e8402f86bb1731017e28e8521030e133a02ac1f7173d014e1918459035d00e601683930dae1b540e18b43168e17242c685ad169200be35786bb169643b45a0402d800600b459d84271686192431185f708ca0284194832301fe19bc53f805504be4004038828f20e60eec5a5402d8006192431185f7072611940508005063a14740e1804100d600b42c8866f0072109c3cc8aff07f20154029802f16b616b435d8b6080ab188c194832304c6041453f825107e500e603586490c460e4c194831d0646147401c805304c604140fb8b9280a704540458ee3005204ec0d140398bee0ca418e824116ae10ac1168a44805f00040e1802f0082075c11183930386147436b852308661644001842707b21f1c7538ebd1da62d9401c86b505a2061c5a8402d800619242fb8bbf084e188c00184650142001428e85210cde2bfc1fc8ecf000a000c23280a115fe188c19181c31c923e345cd8e71049e29fa001c0010006014c2fb80d500aa00b45e780cf168500b62d190fb167a102c2758101005a042c5e9405581aa000c0298001000a017c5dc8bcf071a165c2d1812500aa41cc5b98bd51dca1e140ae8bd902c719b42ef415d8b6216fc2e085c517a62f5c5ca85eb0cee070439641258002035e1058ba680bf035400190fb03ea017c5cd40d581aa000c06b8001024a057459e8ba7055e4092092c12502bb033c86e4125a0e6000459e8bd5055e43a206bc0d5000600040ae8bd302c641cc09280d682c700041088ba6824b43dc0928bd882bb0354001815d20e6113c601816303fa) (q (ReplayFast.packedGroup 6 0x233c2ee88df0d4611a42ea86951bd237fc708819b0792327408c8c6a837f04244748131072a0e441cb8543099e41e4372848519fd042609886d9021215d42c38391072e14f42678c1d0d21042636c8e3f109a161c2ba857d0b06239409983930722235430b81090a16177446785d51bfa11a47068de703360f243b041b1861a0e1a099c133072e00dc46783911d9a06fa099c037119e15f42ba839307220e5c76681b1104a04c42ba8587072241bc1868132837f04c40df81c0826713340998690838300dc467906f032a020c41241bf909a00dc46781310afa007c00c8587004a3e240df819111be05a445486a900ae1a6c1808d830336077464488811a7e030a0dfc083032906c604f80830bbe1052099c391072e14fc264412788e62072092ccc50aad027e1c98391093e027a088c39507223c4a007c5350ac21234007857d0aea1774085c4871de5016e0008b8b04062fca007c00f0a721b4472d400f806e042c0888819001e22cc0d988450a76014c02d411187260e44243840e8217042c00783930722044424e840e822300dc45988d10f2209dc43e410b801e34bc38b87110216016c250805882170e4c1c8849b081d016e01b857507260e542c38397103222cc46981b3108a1ef484e8eb90a76229435388cd11261a44292869b0d0a301a007c05b1cba1e2c00780d78a6e3962007cef301ae1c6c02d8487001d035606a88d90bfe21aa06ac5f90bf6218a007c5830aea185c01b88d111a623242fc8beb001e2fca044c20303d6364202dd06702f6077a01bc10b00b60f042be8575006e08340444037822200dc1e2839107a203540858bbf01ae07ea085c11109fa044408584fb11bd042e7c4805b80b6044409280d5091a14d42b18395072e014c29286d10e4100de085803707220e4c6ea8bb90afa15d400f8019040634f435981f71b0900de1c9811107ba2f3c2be8575003e006401b8db103fe07cc6a486b31b19013e2878e9a806f04441ee80d5009e0f0400f8019006e0212092c4fd117900de1c98117023200da06ac1110726042c0d883c507ba0f5c6f840899cba177202dc11100b6022408581b08113044406a83d100b607e41c88125177e035c044837b037d04961e0812503f103561c8805b072607e45dc80d501ae0dec6d280898222013c0bf808881ab016c1e0811101fe06c202dc04f0782007c00c805b010902260e984fd0381016e1bd811107ae0f741e283c10afa15d41c9805b0bc637c202dc04f0232045c08883dd078a07e41c980d5041a00de6658393191e022401b8575071600640bf81851a1633a4099805b024e066c01a874f1a921cac0ec8e030ffd03561ee83c5078215f42ba839301aa36c20fcc11103f607e4106c3c1009e06142be83910e8d07ee1c881fa83f30dec0fc41fb83f60f141e88dea83f70e4c1c88dd707ba38020fcc393072236b20efc391072e3cca0e9c4fb022107061c98cb311bd06fe1c881bf078a0f446d341bf87260e446d883dd1b4906c61c98391036237541f18dd083630f441e58dda824b15f42ba80d482230f042be85750bc604940008019003e15f42ba83910d6604446ef81f71b0d04460278019003e0f0404283910362044408b8f57024a00042ba857d0d660764151838b078e364464b8ccd0382018c0f98dbf02fe0aec68687bb19d906c600c81250002007c2ba857d07261acc6fa81f71b1504961e0857d0aea0e4c09281b10bc637d20d8c393024a080c6a34125878215f42ba85e3024905761a18754824b006400f804f078202141c88111022e04941e382031a8104962be801f1abe07ac6c88f4100ad04460888dd9078e381a088c3cd0786377a085c3c101ff15f4862404f87220e4c07f8105078215f42ba85dd07220e4c07f804f020a19b46264105a11e0f4c1f483df1ba903fe02780ff022219b4082810a82230e441c98c4c820b0e4c1c8810501f30f141e88c48809f013c07c410b87260e4484a41098b0615f42ba858711ca23542fc88e881ff15d42be83c101fe0e441c990970bba318207fc5750afa0f041c98109078a03fa084c39107260f042be85751886311c1e885dd18910416621810187ba314a07fc3dd0bba314a07cc393072203e46238c510786316a07cc393072203e41e783db1ba503e61c983911bb20f246f740f78da6396c426885110a6212427c85490a4e3e4c311853d108e03dc2fc846b0aae1ecc3db87e70e6a19ec357865881ef214442985830aea211c30b85f90011035e1ca83970ab6149206ac66d0bb9033e2be85750bb9013e02783930722033c62183cb1889033e1eb83c5189d013e1ef804e814314cc2178f54813f020c208407b87260e54244805480f3122c02c405f8a7a40e202ec5591cb501661c9839501ca117202ac63308b5014e3698e5a809f0e4c1c883e507a63742025c03d1f59002e171800a807715bc2bc861a80730d143df4031867a17ec29586e0805f1ef482d402d9d661322002c38706fe0d1c38f40038bae17645844001800a000c0168bdb00023b6c34c803117520af45f186bb0d6200ba018c6b90d8200be5f285c117b900b600085af0bd20ca418e802f00020ffc2008699005a0af4800402d8002001401685af0096147429084ca805b0014000803107fe00b48798bac805b000401883ff000a00e4002802c80731af404f8bec805b) (ReplayFast.packedGroup 6 0x161c7b340f783be0aba02ec2af03be0b04157820d00ba0abc02f80f7043e0b8e0da81b71029087e10682af06860dac714837e81ef0b8c1738f890f7a087c07b42e78b0e1c3c7b342e380be200c0dc884285c30d0c4b942d190a2017c0da8828858341fc157405d8da6017403d42bd914e1a5c34d88e083a70e541c8839705ca0fdc0e942af8b0615f415742bb80020ca418e823c841b15f42c1820d055f3a2c3214127824e20a423688d8841b355c157845304190ad61a2837e855f003c02f803700a6150442281b520fe2062106c57d0aea0e4c1c885df081d07e60718d56824f11ac09341e5984211ac4b3405580aa077e2a0805280ab01540dc81b720fe200a0d8c1b5105903fe1a8860f20ad01ee7ba87bd043d01563198f7b00f622cc01b84f700aa120c45b852901fe0ddc7b8870b0286230c44887830fde1e6c2ab85491e5622e20c3c60d1aa10426295852911b903fe232805587260e5402a40798a5a14a4423405f80f222f402f8e3f109901e603c837903f241bc83f882480f3077c44c80ff11d206c4475835d00f233ec3f2809f0fe6079207fc1df041a226204fc39302d605dc84d407983be22641bc809f01fe142c084814720de01e441241098d060e44266409f86f604241c98391055e233c01b8187056a062404f42b58212061c1c983910bb233a460a83c919cd061e01b83930722062c0c38ce119ca0f1c67142af87260e44285841501060a1c41241f983be07e2147c46500b1077e11988e90d0a0a3c426823311d204241818cfb196e1fac149876f0db622a4157816903bd0a3e11982a30aea161c1c8839702920a3a157c303065e042415a82030d8908461a88c708223150c088420d829e08320f2ccbd11bd07063078f84813f084485c8c3c80bf017c15785870aea15f42c181c111c9017e15e8343057640740cc8575072600641c881e5030a062401b82cf03b2233c02f809f082a10443348ee683cb0af4157901d113204242be8575003e00640ec81e505820b3c66f81eb19b50b3e2ba858720a21a4215ec2af05790b061c883970d061a140e988e8857b219c133888085770aec47482338da20e541cb82328577407444c8533066e04243c187ef0e6e06741b4837f0686219c04b907710490abe80e8899066e042415788eb05761c3c47485331cbe1fbc39b819d1aae038c083882485770abc4758ecb1aae038c0d38824855f0abc80e889902120aec47486851cbe1fac3b78cb51c2e219a15dc2af06ce3a1483c42af855e15d400c901d03b2226419b8109057623a429986851cbe1fac3f7876f0e6e385c0ce8867012a10ea15dc899060a15d400c81d90b0615f42c3871911ca177c2eb830b1a7e34c40e68866855f15d400c901d03b21bcc44c81090b0615f400f85871152015c14982fb0d4a1a5c65b88e90e3223942ef85d71b3207ac6b8428f8d2204ca11bc5750b0e00cc74e869083f300cc44c41b180662132099c541099d042609981b103f22264084818303160c240ef821f046e09562be857507260e441e085d90bc631ac6f483c91bfd087e2be85870d521a940c0c3771e55042608488bd060e04c409981090362087c426819b0afa15d41c983910302063404188cf0bc617646d88da7190e0f0c08c8dba830304cc0d8857d0726161c1c8818102d205ac45486a911be1a6c6da8c411b560f2411bc079119d07e60848131026622f427b857d0726161c1c883030a16140c46788df03f2060c0c0816911521aa434d8db518820f246d541f986060e541cb81f90da208ce29f8524843f3a74474821f11aa14bc01988bd11d213dc2c1857d0aea0e4c2c3839111321a4418186850f061fac36d86cb0ba608cc0c585d90bae233c472849f082508ce2e98393072236cc6d48dcd078e1ca4467849f0106104a10fc5451d29084661c83d507c23692106c391072e1a340e9c53f099d06c60848133026220940d881d303060bdc45e84f720de3a740fcc8e9054615d42c38391072e1a4434281df0d16149c26741df8d260e4c1cb81ad0f7a13d41bb8b211151074e0e988248363209408481b103a72264019906e836320940848131117a0c0c151857d0aea161c8378e9d11d21a443428dcd0e460ddc79587bd11be22a4354869b03a504260d8813303be04220f9c30103ba360a0efc1df070e1c4c47485750032161c0f983ab08f20d0c44c869103b2219c34283051a6d07ce475857d003e161c45486a500ae1a5c18081d31b0637240ee888083bf23a42be8575003e00642c3818b061a0c2c44c86911152015c0ec8685037e073443383430eaa23ac3528697040231d20dfcd2303ea308a0d8c109026615f42ba801f0032161c1a38719206a166c44088a91d3606c43aa838703b223ac352818b03ba1a5c6928201186904260848825034e161c2be8133037e1c7c1b58f8911be1ef471488a90d521a6c73481d391d215d42c388990d221a1417e8dca837f1b442c58027003206fc1b2853f1fc506fe0df8109104a069c38788eb0b0e15d42be858311ca04cc09888a907220e5c2858503027214fc26788cf11be226434185d50a9a0bf467c41bf821220940d3813107220e5c3738f5a8213161c2ba857d0b06239408488e9068e06fc3df81c184e622020dfc1bf11aa04244748e3f109a1c3c47585870aea15f42c188e502660e4c1c8850b0a06))))) (q (q (q (ReplayFast.packedGroup 6 0xb5479140b397e2075c5ec8001171e02cc095c1eb174501862de83af1746018466c8b80824f04ac5f8812702120b4c0fb8ba283af00045c781d704062fea0ebc0790a3a14842e18f15099e14742908103099504ae0eb8108824f1ad460541119da23c542634109976e00040ff8b8e8167003c0e286d70daa0f441e28bfb179217142d0858c80f300045c7807903fe2eda03cc001171e08040c28b4c80cf04ac09683170345017e192831b058500c636886d30e41007e00780a70165006600780af1cc1003e03c80310032007c007805f05c606e44014031803e00c2027c0e31e8100c603c801910860b8c01840278e4e3daa012c3730f0d007e0128393072a03942314019a0ee08cc02780250032007c2ed8830803f013c00f81110b0615d430b8027101620a4033800f004a1bcc12a4027804e0d0c084401f824e04440278829004e003c02f802501820e7c10f801f1f1220c411b820d1042202c68b82618ff61e6c27c8556824f0444007805f004a0e4c2328769024d095638f86251c7504260848d3e8267152c68b404f8266007e01380250afa007c1b3821700f63ec200fc0270afa007c027423786ce39c2099c3690222009c0128e7104e20a2c4424111804e0d0c1b4837f1cd20b3c1c881ad1c5205ec26640b5816a08ea06ac1251a5102163878d2c806f395c0ff820303d635fa013c7bd043e15f42c38f890d5a0af401b858b0032009c1b48fe320ee0444007805f0b0615d400f83971c7e316429f861f001204cc06a81b5091221140428254843f009400c85da841b152c2a488e083f714ac0efc78309f22ffa067c0e704c1016e1a283aa806f00941c990ab00b6077c01b80cf08fe2184468826d1d1621f2067c6d10da6003c02d85830aea186406a81fa80b7122424181df006e1b444698861019e160c2ba861f119217fc02d4133903a20b42ff8806819f033c368800f0b0615d40998619041a11fc06a420d8da21b4c0fdc71f1801033e0ef803700022184067866d0cd22e3c1158c0083bf0c74191837f03af0c8c7144133863a0c8c3368384822300947a6409f9856001a02cce6d1a9d015610081eb040630ba029c71d1ac50096012803180be003e284800e804b188c029805500b2027c01280310372027c012807905c6210a03cc133029208da018c54b07220e5c40e88150a520d7437d81b70ff6200c3cd855709ee00dc7668818804b00c431b809f00b201542a580530c4638fc03c87bd02221bec3fd879b0aae13dc01b8025108a06d440c402586d2009401883930722103c208866103a741b41c3411186c60d8443b410986d215d400c82bb042e08f415b81d881ef0da4742407b861634fa02cc02500b2188c02a854b01ee00c4029881d0c6e202c1b186fb0fee1f9c03d802507260e44088881506d206b4742882d1a9e201c1a1904f02120dfa088c391072e06dc766880281ef014c23680f7037222da07bc053006201ec0128393072203dc1a28369035a0ad41c281098cc205fc20940f788da014c0da884680f7427c2368471119101560188055013e18dc03d409f80b200960188055013e00944638491037220c2012c54b013e014c01886650cbe042423280550c460e4c012817701ee1bec3fd879b0aae13dc84e40f786ba0d8445140258a96027c01280530062199432f81090cc6119407b855703f6074c0dc81b7006604420e9c4f9117103de01886230f621fcc07b409f804a0d0404f41098212354403c409f806219943fe40258062197c331866500aa0094824809e836335cc0fb8d26813f15d42c3869100320e1c0ec857d06161a9404f81d311e606c445741d38d0a227c44681b18d2e38dc1018d7c813f15f400f80571c6a36840f88d7a804b00c432f86630cca119402980550c4615d42c3802502121a4404f88c71122230c2a587830d0a1f943f78e350fe61e6c37a86b50aad027e2ba85870d22042404f813387220e5c0a48132813f06dc0dc805510aa214c41e8111013e0c0c34281fb10921a5434540259aa203fc01281b9036e12444014025803200940658393072222dc421885f036a027487a8c8d193d0446401849f108901ee4188271111101763f386e10bee3eca029c05300620e541c8805d09063eca02ec0310aea0064308865d0cbe196c70981d70406001a029c395072211947d9846500b2119401881110bee1844029805d0cba3eec0d8807b105a06e4461407b8a5601ec37041b188ca00c408885f70c22014c02e865d1f7601543f287f3036221cc46382691fa222220d8c0310c46152c07bc6fb06ba0d8c31b887a80f70ccc19e885e80bb00c402a862310aa214c41a854b0a560cf431b86e110721f941b18cf080a700c432e85f708ca044402a862300a63d542a881b50fca1fcc147883105c61bec1c3836106162042029c465036a01644164031855e0b04157820d00621b4c0e9403180a60abc0188465072a0e447d9805f20fe049a029c2af0b0615d430b853d00a500c6157807b00620abc10680530ab214fc394403181ee0abc0ef86ff0e2a1c3c83b805d0b0615d430c805f041a13dc311900f043e035400482d10062201c0da8834806301e40d880310fda1fbc39a879b050a19642ab8803103a1abc289809d0dc506c60d8885281ab0354477886f0bfa23720efc1df055d0b0629a8052843f0e541c88c3e83bf) (q (ReplayFast.packedGroup 6 0x148c11581d3070a1c7c018810900f208b483b80c68213042404f86d10da615dc2c48691063a0e140e9871f00620dfc291851d0a420a643358ec7087a133c0c484c6845b124c7cb41d3813e0c741c2822b021215dc04f86d10a4614742c2871d0062186411681d309023e5a116c5770b121b44348851d17fa0fd428382850ac212741f7422b838604242bb8589013e1b4434883b3171a07140f58ba08213027c18e830d06fd040e0e281c3020604245c4412b893a187204fc3d9025641b404f4163822e1342095c57f0aee0dfc095822b0bbe0d0442c886d068a20cc0b1822b838a070c01b4163838a071c0e483871cba1c4c33088651cbe21c412f87e50a96215c3f983631a521be476a885a8257027c1bf8345068204ac0e281c70b12070c01b83870b3e0814336866104be058c133888682c7070c0e280370afe3d3c2bb85e30bee005c01185ff02c6225422480830185058e0e181c5006e15fc2bb85e3002e008c04180c30d0a058a102c1c3038a00dc2bf85770bbd074e0e988ed0bfa236a0e9c5ff0bf6235a0b1c22d045631fa04fc12b013e058c1a083c9038a070c1d9822b184e07d46934163870a027e0e381c906560d141be809f002e008c07a80c3181e15fc2bb81c50386058c01b409f86fa0d040e28589038600dc2cf81c3038a06fc01b857f0aee178c2ef83ef093e397404f83f30aaa142c0e281c315b904ae73281d3075e0df42c28577038a070c01b812b04090ebe1a083870616101442c83ff038a071c0f5827f00aa0804133889b18620ebc43a43ff911615fc0e281c70b12070c13f8267113621d412f863507fe22743528402880b0e1c18583c9076607342bf81c5038e16240e18685115a09fc13383f5110e097c31a83ff0d4a23c4201c69718490ffe0e281c303ea083c68e865b1a3d0f262bb85890d2207140e181bf879206fa1fdcd1b03ee357a0d8c1c5038606c20e9ce650682074c1fd837d20ee201440685770b12070c34881cd07de35ea1fdc3fb101a0c141c385850aee07140e18037025634cc0f58d8087f707140e180370afe15dc04185e283a739941a0834507f6005c01180f5018616142bb84030c320a642418c0f07fe19740e943ff822607140838c81038e097c1ff8c94880703ec0898107192631ec22981c5020e32140e3825f19420ffe127887f036a20da1fdc017004603d406185770b121a441fd83ff020e044c6518c93091a0fd21ffc5850aee186414c83fd8e3a319a1fdc017004603d406185850aee191430c85890d22041c14283b319450fe60e381c906860caa1fac89b0d0a23b21f9c8970d0a239a1f7c82b0d0a20321f6c61506a242621f5c36907b30d1c73243c9840207ac61943c3911e22fc6ba88b4878316142bb80c1069e185c84c43bd85020a3443443bb8da20d4c73243b78e4e3a021d9c8590d0a21b21d7c65b04bd0eb63018707062e0c84740851b0be90e764c4869712a101b603680750f950e5e1d68917123a17e448f43958f361dda131c0f9188503b6131903301d90e4e00d801101890e461d98f5e871b0da466742ef9e360bbc568838d157622ac0dc8953015e028c122838f81ca06aa192c37301c606a2096c3771aae0abc20d812c85df0e3455d83250a1232944a9853b1156158c39082ef06e609d45314325994a254c4558377096e08cc513826b064902ce059870487130d1429d85b90712068a1c6c369068a22ac1c5c1af096e09521c4d067001e3bea1bdc3b309dd0db620d8ffe86cb114c06643298e2a0dac38243259d16298a189c70d069a1bb2179c5390e0a02cc38342f18c7618e403b4235846208d4195400f8116011400741a5835e0c5c0d242ef8a720d4c0d185b902ea06bc0d6808b001d02ce2e38e810bda02ca174c537092e1592173c66d0bc90b8e3548c1f0d45003e00784e085ab003c7de416f801e05ba169c00f20290916007824485a3003c80542cf801e18aa160c00f1f150af60079002856f003c7ef42af801e0c4a076c00f01d90a3e007869e84ab003c7c14233801e3402114c00f0c5905c60078170843f003c749420d801e1812105c00f1d2d029600780a4840f003c77041ff801e3b120ebc00f0ddd02ce0078cc880ef003c2c64029801e00a2035c71f034d018e08b8fcc80c3010c03583f1077e3d941d3403180c2018c018831d06460dfc2848ef6806300c4031800100ee2e1c1038baa80ef00c4031800100ee1b045c24077840600c60318031000201dc59c81ff166901de000820104162e12018c0b300c2018c191831d06fe075c030806306460c741bf80310da21b4c3918077041a35541fd420d8cc201dc85541d78a3a1b4436987211dee19b42b0412b8cce1862059c06300022e240ff8bac80c702cc031410984060422093c51d0a423aca031c0630002049c088c2030221049e5c4820f166901e6000812700f22e2a093c22b04522d7a088c201168504260f58b9a820700040fb8203170502ce191906c80f308b45a9406380c6170c28e8521022212cc852406380c21794330866d215501860938bfb00c201e40008b8f0a3a14840f58ba30b8a3afa030c12717f600045c78061020617140954061801e075c5ec812717f604242d0874d181616ec03c8b7900022e3c36b86d50a422fc427684d50166018446587950b1a3c3c2e28ba303de018c5a6817f1702) (ReplayFast.packedGroup 6 0xd9475443c38a721c821e0c53b069e1d7400781a2877b1c74827411d810604721ddc41f043d0ebe2fc8f54875b1c542b140618b9a0182044c08907f50e2e09c868d1f6d082e2a0820b099d0e2603887e0870305bc0d6437b8a5628e4694435782d23d040c680d901be087a033c0670a49027e2f685ee80cb046401e806504663b8a00bc017013d003e00b800e85e3005c178412d802e04b202dc01700b50bce00b838a85df005c1c44019802e006200fc017003d0ba600b904c85ab005c33f42d3802e0b520b7c01702dd0b4600b82d2848b005c12242cf802e0b42165c017059d0b0600b82c0857b005c15e42b7802e0ada159c0171fc50abe00b82ae851f005c1474255802e0952114c017045105c600b8170843f005c10f420d802e0832105c0170415029600b80a48467005c11941ff802e07fa0ebc01703ad01de00b80768053005c01442a78386147c3ef425f833e042618b81ac80f3080461b401780f2005c13d827d04ce0424409425186863ba2127c48d1de5042608488788287050c7b842098a721284785407980f2088c00b41ef9d6a08246cb81ef18d1082610481f11861092e3de830e848f01841f88030847718cc792423585260c52116c50d195508ae2a186f083cf108c0f34203895231620e9c52b0d0a1b743c141c98a6a178c2ef850709361c442af41c786161a9a0e2c6990891070e29e822c8003000411a40f987a603e20e0c70b075906c61a183808207150c25d40c785de274a062c335205d03062a687d4816b106c242845e813f0d1c1b5809e8167129c280837a813f1c3c059808480b71c3417940178382005c123809e802f016c0e081c5038e030400b831706860d3c66a80b480470bf40d840179d32426430881c7038608ec00b8023018a0ebc08480b481871c7477840c180b607041e080c70186030412f888305162022063c3c10686030679a80b5906e21e40db81d310fd016e0e081c5038e070c02d80c1039202d40638103117e21040cb809f0186230419683490d9a14cc1158203047e025405c88b5078617e43f287ef1b3e35dc39b824904960674153877a8407027c46081c3038e02d442088bf0b0a15dc2fb86171eaa1f943f982e9117641fc09988c4820709dc1de809f03a5031e13781c1048e072402d82031176230408181c3038e02d44209099018e17dc4628f550fca1fcc69490811141091e1a88406840b02e431e4203838203040e484a11ab10726060805b0392204c74c90c70805072613a805b039203041018823036e3a644004203998635940e940c184de016c0608271102507261238205117e0fbc40940c18182027c08180c2813f071c0e4809f040503060608103862e3dda060c1c3038e02d402d857f038a162484c80c7080e17dc33380c106ae0dbc39181d31082231446088a10d4a3d5434b87e50fe61bdc127825101ca3302060c1031cc9016e0e381c30686426411d82cb0c1e184483b82b3002e008c062805b018220ac417881b101e14bc7dd871d104634a43fb87e700661e0c40640c182260da40e280c1070a19743358be1049e2e5a165c34307d6030c1388273104d0ace0e381c90da60dac195420584ea09dc41342038da2418a05ac34f0169070603c885d07da09bc402810910ad06c61499044818716142bb81c7038608ec7ae9098813f15fc2bb809f0bbe07140d881eb0406366a04fc377040a0fac04f857f0aee177c39381090382030c29c81c500aa062c16541c18b0a15fc32181c303d607dc6b683f3049e0a2444140c38b0a15fc32181c50386348468e83f30c9a09bc44140c187f201e204fc0c107d6027a060c3eb0182204c1dd882706e609dc40440c1880a0eec1b780c307d6102445d84050776070444780c10fee0dcc1bb8879118a04cc45f8f2708150706019840481831db40e0868308120ffc1f588a10526101474e81310816030442e833505fa0aca205c40506a6151c07a8023080e3e8a0e0c40506a6151c07a80230de20ffc81381c087ff10141f5840907760dcc1ff4409880a0eec06181b906e609d443f44078c1e4262202c3eb0186100e42580f503723c721ffc87904f222fa1f7c28d04f221e21f6c28704fa2172061ce470185027e00b802307de027c1f680c487e722fc43c86251189030e07a80c31a960fbe0e381c307de027c1a8823a87df071c0e18347047601e21f5c6d107d5030e07a80170046030c06286151836106c06b8481097a33fa1ecc17f031613c21dec84f036e238a115c22b111d0ebe2bf81c703920d0c1b48ef1065642647a3810284bf0d0c0e2823706ce42641fc847b020508ae11581d384be074c28283790afe16243de816b0d4a13c428c83ae84bf06040e9c3bd03a61c441f941d387de097c0d983d9077a16142bb86190afe16243de86a920fe074c4028827103e1a6c2fd800887eb142477943ef84be0ef40d983d9018e0ddc3de81ad0692055c83f81d3103e0fbc406869b19f61fc43d143f38afe16243de86a91ee90f661de825f036641fc41543c98a12035a1dec3790a6a0ece28483af8ac60d0676e856085331c447b8425f84de0a1c41b8109100108ae41d81b7112d074e40781b3107d06263f38e66821307140e383731a55031e36983771cc9027e04f83bd100a0a0c413409f902622fc142885c80f30da400b8023013e1b4c368851d063a))) (q (ReplayFast.packedGroup 6 0x1b3c83a434f869e421221ac011086908de1b082368017199c005400f8a02003a032c0651e2d0e2e1a6838a888b112407a84448853195421442038daa080a23ac3510c1e1bc2234c52d0a5226ba231cabd1a9e288222ec09d12251166052811e81ab152c06a444f92ee25ec312892a889311245378285141d112613c826b146511161468f450502285221fc361087d11066e08e1e800f363c003443f86c6249221ec93504e6263221dcc7d1f0e08f2100c20f040235ca21ac0150701104620b84110b421c02219c5730bcd10be10b8343197239e2216c56f098510ae2148e0d0c9a3852214c64b0ca6383a213c73f047d0ff66588e3919fa078473987ae877b30440fb8c0c87770fa41ee8c448773252c233894c876b11cc23689f6840f010c75b40ad855e081c0568028873711ac4ad429f853e398a17ac39b05e90e06150857b00ad0bd614b82f4840f081c014437b86ba0d8c861434f88e211b45804207840e1fd2172c321096e081a165c301195d0a9e1bd88fa84ab34a434b82fd0d8d023e18285d70e9101e603c808f069e03c412a408f8176023a03cce8b00f108de34b8eef1a5101e67c48079037206d413889aa80f305dc7c48f2f1c7201e40e1c1b704de23da03cc1811e560c840b581771292249c4b281dd0a9632b449c815b04e625841678fed039e30ec03c8d2683833a2c01c82290e321c6c06180a903822c7413c8a8083831c640da89ff04f226c20bec17d0355054637284cc81df106c11c82ca81d33e540e182a721620eea061ce47007102fe05f83b8807302a407780c301d205441b381c11cba3b6401c830b038e08dc083810d07fa41b40648c12846f09f417241c18152030c11b40e99d1603a209dcaf30d2e2ada074c1c10701030e07780a904520d0c17083ab01860d9c1de83b5020e04341b383bd068634fc6e4821705c20eac3538efb20ce38a483680e902f6304c12280bf009204ec26643b5851608ca061c0ef045202a406183b484672c9434b8aca84533a2c054828704e229aa077c0a901de08a4745823285cb0b945274237851609f45254233846629241358a80846738fc0da899d04d626c2114c0a9045209c47458a8084533a2c11980ef01520d0c1b483ab06fe06bc8368e39076a05743538229036a043411b8c34845309c411443b584e20a2c54142339c7e03be05480ef046606e40d989fc8703284413a8a2e84672bbc0da89dc81df3a2c05481c101de09d474c8a1081df02a40e080ee83473fbc3fc413b8e7240ea00dc53b01760d3c11981a3003604ea168c35b05a105c63698c590956080c1bb8170825b1514369812c86eb297c1bd8a8485cb1a5c51142bb9d0e280a11bc9b103ba273a114ca850d2e435a0d8c1b1013602644ce41b19482025c4f940ef9d3228ba076c49b0c3902ae097802880cf106c29b803105ca019c0d18d5d015603c47804045869e011203bc4af18b1002e2ce83430362085c74782370c0e17147d280770daa002a068c3730c220d2410b863101a23e7c15d80bf045203bc07642e588360b9406b42d186b2297a13fc293195d096e7cf82e283830a047fd415184e209f4508408586ee1b441a380850e1e3d9c12c8f431ee9051e0ee8da280e738e40f0807309a102a605485091de6051c246897e828f051c0a8895c837f142467b415184ee0dd2022c53b0b72068c022836f0d560e020a3c0a9028e0b8448c827f12fe3b64133892c828f02a417780a9071a240c4c18981028e407449f41479cbe1f943b890670f7a055c4a78361038102a64be80a912ba3a2c49681b712063a640a340a98152005c4c083b501520dac734893f0f7a253c17e83370526054448c8e5f0d0a1fac3b781cd05610546054836b1cd224fc19b87bd129e0a4c7968d5702ba41ac1a1897f06fe0bdc0bf8e5f0d0a175c3f5876f0db60ac436281cb0d263e4c12d81bf1ea60152054c37512fa260c214895d08562604054814784d22462054c1b7120602a4213893e815305447298e03028e14640548245035a0c7c09782d0885706dc7238902885325f44c1854b06d239a449f842912fe09b448c8343075632b44a7442986d239a449f8e851302109e1bd87bd129d016e1a8805a8773150c60d841b0c2a14942608fd4876b38fc48143918c1e1b4460d841b0906130467f43759d1624b20e4c5c1039100e638e803886db085c1ba425f899a12a42cf42118e1608420ffc53f03fe1ba20e0c6971ca1069631481c082e30e8c1d282f108120af41b68f92817b11fc7e2400f894e0e4420d87df001e3b1a055c0ab017a00a20a9c3b909dd05061da820c811f129c2a081ab035e06940b88323011d00660a0816b1e563cbc12f831f062e037c0d1908b003105062a0814102a6103c0d581a5014605c2212c7050e1218cc39444139c8a3c6c18c8317015e028c77f840f048a06a2207c0df01b200a20d0ce4503420c5c15b440d86d20ada205c0df1e5110262048c5885e70d4c179440989560aba00bc53f002d0bce1b482f2880f077416e44059e5a39d474e800f1aad100e29a87150aca3b042298efa87ff14dc24a856087f714e438d8562801b355c22c800c87f31c5c30443f3806214921f8c377056d0fbe797816b094e331a127c509049d0fb629c87170ac50fae0ab838e86cb0d946ab41759cea05d474e80a9027704ec16843658e1a) (q (ReplayFast.packedGroup 6 0x11f20e2c3491c8a06d416f415f86920c240af416f845215242ab846b056e02fc4ad4167860207743d887b50ee21b6c16586c905220b141078e2920da30b2037c05d06ee39a40374143833633aa037c05d06ee037c09e806f0a9e06040a1822909f205bc11481b502cd05be13888fc82cf25244b08f2d02ae03920a1c37704ca0d2c3de81c4827b050c02e40e58bae1a6c18084070ef21b22057c3011a0d017606f805d20ee052c2a780e5157e420c1c786a715e613e434d813b0e4e2bec7158183015e09b451b413b957e420c579869b092204f2072c14b0056153c2a5836301ca1c9c7bb9083071e028c18f831706461a9c09d816102ce1be43fd879b029e1824575816f08ca155417a8e2b014a060c16284e708460fda0b7ce1b0aae122c0a3c4f9097103960a580e51eee420c248838f063e0c5c17a816102ce116409d86a70a9e053c1c5824d0e46060c70d85551c5504ee34a813a80bb037c80e805c821f1a6c4ab405d80ba14b42a781470e4e043c4b289610c4a086403c82290d2a13e423b846f0f7a2564353850b1c55051e02e852d021e25942a5890d00f208a434a84f91ee61fec3cd855708ca1ef4353894908c20c040ee8d831b4636540c58c3a821f06d402ed01d006623f44f2854b00ba276c294846d20e201e40fe89dc80bb00cc2a7805d00f20b4c4f289dd1ee61fec3cd869509f2152c2a789e30e4614ac2ab84650f7a11844e486a7028d01764f288fd132e01744f1820505bd017620d83630a5609e419e89e109063f4c007829713ba05bc65e83a500ba1fda07ec10f01fa31dc78b8cd685bf09e44f042af88c62ad20fec4f9024a3dca0b7c2af1e4902ce83b8a36801f3d94018847f001e02ca06fc0df04de0b7c0db8413134d04de27c869508ed037e16f816f014606dc015814b08d226bc4d482ff20fe00ac0a589a9137234a434b87f90db6037c4d886a709f20354364846508d6119c4da89ad010630ec09b81fd18ed037e28180de85830d341d842978c5e106c10182c1041a0e8c7d9416f85be41fc14b415f82de057a14bc14b005606dc14b82690162269214bc1b70056420c13480b1133a26547b9869505fe1fe43ba838f02ae101a0a5c36f00df0a5c184806e823b04cc06387ad13fd03be2a180ef204d02be1a48f77099e0c7c85f40a3a10603941c7816102ce0472015ce531c0602bc051802a81bf037c0a580df02d601fc0c7411d890a188400f8f4b023a3b0a16fc26f05be06e449143b18d1a1824813872685bf06e413781b7006623da169c5430c2a0e441db40bf8da202fa12dc4f9045108162a1834d1fb63da48138c3b01de00f478341c5884a1ca42c0825a8173126405c8611038a0812117c5330d9a0cd404e822f1a9e1f943f7877b0e6e359a14ec29306be41941d841f5877a07d41078c82845f17fc04e822f1a9d02ae03f8185015507460e88295852a0eec147429587ae0f8c1f28c48842731747e083d1189d07468608c5a837b01341d341a598c638740fe8d92831b13ac14484e0804b02c4012415b8a7e0b7a08dc53f03a1037e797815b081d00ae1228519035a06ac18f80df081e0b4c0974025888600947eb802b004a110c808811a805700940159011088504f60ee8301026f0e3c2308d8303063652015c457004a0d3409e8ab90886063457c869706c213943678ae704ca277c298833b032e12c407a86f90fee1d6c0ce81bd0ebe04dc0158314826f084c10a84c714d900ae3a88131069a0a8c1488295026e1a3409c802b1bda0b220c6c70b069a0694765818104b504f614b8f4102d2102c18480d9027a1d9c0c64025888603dc012811a83ff18340ff411b88ae28c2012c44301ee009422b8a9e804b110c07b8e470886420454a845713be2ae40cb802502362be2012c293066a1b3c1b084e50d2e0a74536832502ae009416d429d89ca32b208dc70b023504fe06d8f3081a70a7409f80d283ff1c2c0d28f75019a171c0ff44e382ae0c92221d07709c502160428d56876f0d341db40e181ba0384014801f074a110a0e8c76d062a084c0e844ed8d2a1b1c7b944579d16115a012c7730eea0c543fc82130dfa188c012445784de09ec509425b9aae0ddc7ba80cd0122096a08dc1a50da206046ab8f75019a171c22b8f9d0a7e0b52058c4cf01ca02c403f811a89c7138c74584eb94da09cc57a44e58a9a420c57744e385123a2c270c26f150d133e7bb838f064205840b38245014a344a264c217009e131e1b980e2898701f401441d186a2074225dd07f165504f609e814b00510476245811c896328c404e89de84a70bf412940c1842a0302254c5e51c61016602c8cbc80db0e3c072806d102e3b0c3e5449fa00a353a24ec4571f25117e3908c78888b0e2422f41c98e22128431987030ce219cc30581c888770c8421d4371866e1dfa17ac0e5023d0b7e1a886f1027240ea147cddb1c0e0f7c62e42639bbe37a426c8d08846342dc082826280bf08c402f4235867208d210dc69b03a508662228f3e83a308f482086f082df1b4c1a48f9104320dc414b821b03a2073c147816f1f260bd416f425b8b8e096a24bc7b10f661fcc3f387ad1222353c4aa425d9d1626aa071c0e304ba0c9224ad07715e5124e7b989aa88fb17e4713447ba176258a073c0e7092238ba218c5290f361e0421844778a96049437a444986c6) (ReplayFast.packedGroup 6 0x9b44d487ad0ff613e421840c5850a266a060ce8b134a282c13689b8802b004c02e8e8b0f7a00ac00a8197066e0314060813d123a24c41188952827b3a2c02e87bd073e11ac0dd826d027a24420ddc13d1249030648b844f125603044a640c5931a24841368934802b241c47a826d11ed004e0d0801300ba005474587bd036a24444a9826d124902f60db900c802b004c02e87bd11f6265414280c68027004c0cb805d1d1600ac00a8369035a055c0da813b016500560db8014816724d40598920802b065c10e81b512c2244c062892680270b3429e805d040a3a2c20d8203005608641b4840d035e06b40098015074a055c150822f0da20d1c19582210af217c420e80bd0456111c22881bb07ee00f407c813b13e108be10d813b14190626148813b04390596255873a80bb41fc02e40d38a92077c4ea40b386be0a4c2a482fd09f21a6c14e82db0a2e059202ed0830826028c02e80b301a63a2c0159081158a2b3c51189cf06ea065c1b1822e81a702cc02e8e8b01a6093415282c1210200ac83b818914410b06051805d01663a2c015824d054a420452e82a9a052399a152d08120ee2afa126c1b701a506260cb837b045e296a069c05d1d1600ac059824d01a60a940c487f6854b104c83b8492849b3a2c209834b137209a44d240b380ba028c841841301663a2c01582a50552152c0db824c8553065c5278b1505822a12152c99d136241dc13489dc846f28b48328a68845f0854117405da10608dc02e82df1d1642045668ab71446297c07b826d1595017611b80a300ba0b7c1758e8b210200ac29682f509f241dc19b81970d9e0dec5108a5b197a027410a87f7062a1d6c0ce82a9054a13b217ad07715690bae16f823708263a2c84089a913aa26544e4826d01ee031a16fc237036e034e2098e8b01a6420416f40d3a10226a202ec2371d160bac02e8ad91452299407b826d15ad01767a0840b02d20c2c06c80d300ba0d5a175c23705d6420455f42eb836e08dc209908113ad08de8418413016608dc2a582eb036e3a2c015824da0ee065c517824d14d50bae3c8899d140226c4175826d13ba03dc4ff42378166420c11b849485d70bac4d84237816606dc18440b381663a2c0158293071e055c17e904482770bf4149823681670cf4059833d059a134c3538e8b20ee29cc27c813b05e90d2e209907713c90cf619e869d0f5a1fe43ba8e8b00560fac3d1433d836e104c4d28e8b04d226e2191ca3f0eed0c26209908314050bd61368afa82e70bec0b942eb836e09a44ce42df84d22652169c229010a00e2165c3470b350b164f287ad139104c63de8130858308541af822e855f155c1ca82da843713e410d42a78d2a1a6c4eb429b854e242212ad0270d060952148c8f9037226f212cc9e30372242210dc2fd0435093610a8370846311247fb40db8aae1ecc3f387b10fe60abc11887c101b508c606a8afc826315240988c19036e06e447d421d843a242c0db8964843b06d40dc89e48347068c3d64205854607f2100ca0b036a26320fece8b0055071e488895500b22532082c4ab029504062398a0a81b7036c57240e78a5614b44d140579eb2040402b40db95da1eb455a40a78c6e039a049c21d01b6107c05380928203173c27940f9a16e08c408280f9020107161e78df483070dcc8184167840231b20afc54908e604947f540e18a7a106c070414b8da60baa090c121023e01f400f40df80fe130a02ec07f005100ae06f805d02ce00ac0af4131824a1eb2015d0770162052c52d8a0f20fe29cc69487f70fce00ac5388d4f038900ae0a58a5b005626ac296907f14e6420c53584f901aa119435381c71a521fdc3ad8697141e0cec2a7834d058229a404e8467033a299c7bb838f05ea04c4041831f187609340c18e2a838f052c52d907f14e634a43fb87e7141e00ac4d5854f14de1c9c3ce860914e107160518a6882cf017406f8167124607140da89a6838b037c02e81671c7e295a0b3d01d02cd05be27c846b01a9059e49381b5006626aa0afd07714ad04f627c80d4825b3cb46ab80d9048a01fc0b08377096e126400f812280df15ec81e405d80ba41fc037405d80de02c4037907700de017406f8aa31432104c4de852d0676028c54d809d21062a7434a8f730fee1d6c0ce813121022a44353830f208e07ca037c05d01be01bc03c8271127202a409687bd1e5a057449b81571286039627c80e4825b017413880df1272251c037834306d201e4054837f07560bdc0e3893700e61a5427c8f7303ba1fe46ca86db03163a84364406f80ba04b409e806f128504f6096805d01be24e47ee812d00ba037c49c8f8901521524487894706c638fc1cf88f909f21a547b987f70ff61f9c3cd8557027a25142a98719068e24f40648383013a071c653413d88ca243c47c8f89015201647aa893d0bee14f420683a51a9904b6096805d036a04f2096ce3f025904f61358992825b017406f826b143102f620d80bc819b0d143dc812c80df01bc136890e80df09e41358a1e806f00dc2b48c2880bb01741bb8f7700dd02466ab8377012209647218f9280df01741bb8e6900de0d2406f805d03020ddc2a78229027a053c722815f03d207144a4839f12c213e434d80cd0d1a059c0b740cd92c2053c1bb8963084a1ca42c08f9d019a0bc414d82030d120b144ad86171c52)))) (q (q (ReplayFast.packedGroup 6 0x15240ef405d8f0623e2028c0e10241012e19a81cd1ac100de7238962803b0c14158401589061e3a009c1cd1a91003e102805d0026003c00a8e3f1fba10340648081006e079400e4037829a012a00ec05d001e004c00a8fdd1d1638fc206814d1f120b4c2a782050192355c0408051010a00dc01587bd013a3e7400e8c0e813b055427c8e0b036a1a6c0694081802a004c02e8fdd081a05347c482d3001e38fc06480850a9e27e428584a303ca303c01b4015801e004c1bb86d3040a02048258fe5002a3efc2a081490f7a3a2c6ab84b71e360adc0ac8e431f3a03ac78b804700923c1410584cd0a3e38a416a8ffd182d0056009837701023f94825820506aa355c07983771e560ddc3698f2d0f7a058400a408180ba0302028c0f101d6087c251804b81020e84266874b00a100de2b880c9040a08ac1cb81431925007678284210999003e00983770da6081429e800f010a1ef400e81710296080c7ee840d012217cc0a68f6706560df401b84cd032a3a4401e8fd4806f003c00982031fba00747b383770da608143de853d029617cc048832b06fa07a46ab81711f1227e428580371f263e747378c28806f14f4102845305e235342ce8036801f0684007853d00260ddc02e82050a9e00740b8814b040612ac0258355084a0864369823b090600546a686a10419012e009801d00ba07fc10c40158b021a0480d401380ba004c00a804b1c7e3e2406480a9007207040d883470b361a9c0da82bb194d012e009805d0452140c253816b02a6081479780eb043e05dc1878190802b004c02e800f007208a40e08cba8027153c269809d1c8e38fc7228f1b0a82052418c8317063a3bfc00a804b00263a2c3de82b30056011c39186a709f21a5467980bd055635f2009c04b002a031404e8f1b1c7e391c00984d30a9e1c8c3de86a701aa1a5407e40d589a61a9c2a787230a9206e4575869501b6386c244814680970054062809d00ba391418b8e3f1c8e3a2c3de81fd035a0dec0258157038e02ce14982f92089012e4ad847b200a252200ac09d1c8e031400a805d1e36391418c8eff063a0c5c0a485411c7e081474582b3005601240598465069e142c766825f009502ce0dc80b2802b027471f805d124225941348014818b068404e40bd8d2a074c0dc8a34816715240fd8afc813b017405e80c5013a02cc06a846d036a266a06ac05d0192081448788f501d206ea059c92108da291a04ec0d5036a02cc062805d017a032404e81fd01d31ef41b4840d035a05340ab80e90a1602041d08195099a075402840e982760ee204ec0b301aa031402e80bd019203a404e846709a6155415f850b0d2a1ef43538c9881d3017481b40b381aa06d402e80d5032e08144a3821d06d21ef474581ad12ae055c05940d5818a119402e80bd0192081406a80e90212279c2068081181d04261b4890111f2119c47f87bd081a142c0d688fb029a02040ab8293032a0bdc82240e9817a0314074846d0372276a074c05d02be23f206ac90b08da27ea062c01300ba081406281090a5a03a409e8131036a152402e84f903be035448f89110e320b2a09ec1b5124103a60748108826306d44874109818a02f4009854900ba08144cd88f5132614a408483691d0a077c4d141098372265a062c05d017a004c2a480c50a5a06d40848369026207f4742813d09f2155c3de8496827b15240ef897882631524102894703be3a144c74109818a03a602e821d0a5a017409e40c5817a004c10280c506d203a40848e8502aa04c43d687bd01a504c60aa854904c104262a4802b138240d427c87c1138903a60628369002608147428220818b017405e80c5043a06e44ed84f90a5204c2062c90b018a23f2073c7bd129102f605e81b501d202f4009805d01ce119423881411331039e10289930a9206e44cb85531346039c0ef40e9817a06d411780130212154c05e805d046211c40c4833501d214ac23283690a7a152434a855508360a5c22d840d035a0ea41d281571a9a137c2fb8e550f5103a6232829701d108c6117810900261524102823103f6154c1b487bd13aa3fa409d42318aa6271429584f901aa1ef44dd422f802604242a980bd040a06d4110c9c7141a086c3de89d6821302f40098109036a11c4232805d037205044ec40e988ca27bc20d820301d1050620d8203052e03a622d814101d106267e8802a821302f42a4805d040a08840fd805d002602f41028221043a06d40dc82590f7a13e410289c9031209540ab8108844306d414840bd8026017410280bd121e23d449081bb0aa6247c27c8695060a074a0ddc05d036e244a05ec05d073e004c10280bd0aa606ec1178197044207f410d87830fca1fcc7b987bd1d162492110c9450f7a3a2c110422f91f21ef414d422b873e152447c81df121108864aa8231126506ee2a98947131e086c3de8956817b081402e8013043a06ec47e8939032e3f443de8927046202f2074c50b01d106ee02e81b702bf09a474588f6827b13e409840c5873e15241ae82611979004e0628012823b3a2c49840c580ba38fc060ce8b043100567458934802700540da8e8b00561ef400a801300ba032426980c10d9e03144fb89a1136a031c751833506be047410a869d05261fdc18a86a716c503160608013002a0ed474587bd018a14a409e899109f2057a09ec5fd0136) (q (ReplayFast.packedGroup 6 0x2b625083f4814b02940914091801e33d4012408f810211046e08dc50d7238ca040c6830f9a370471086bf1b8d01ee00b8fbf018501760e880d500ba0a3c1ed8dde80bb0f9c85140598056003c7d54037801e28c413e895e8057003c4af891b04d224ba013c00f0672289452187a30a5e32fc3b940179d1638fc00b80271c8e14ec1d9402785323a6410c401ba00a1b7a00bc017003600cc062401b8066003c00b89411d3209ac50e4017802e006c013853b05de1b641d9402785de1ef41518d5706ee3a640d082b7028a357478b8509061e065200dc00f003638fc536892f1d323ea200dc01b04ea003c040401b802e006c71f800f15f23a641b18a3100b200aa00dc00f0036005c15187bd1e5a3f7455c8157152a0d7c149869b05b61dcc3f386cd0f0614442978e99034208da00dc01700f6003c00b86d9003601ac38f907912bd006e00780170db20a8c36987bd1e5a0ddc0b0805d004e03341a2801b1d320244320857106561a0434d80088037003c1358e991449005e01b82ef0036005c7238a7105023a6450b4037801e006c7238a888037006c29d81bf00360bbc01b8e47010b1c848634037802e006c13a8f2d1aae0f0420282ef04d628d2015c1a115cd006e00b82750035009e0078e8c8037003c7238e3f15ed005e01580850a7600dc00d802706a63a7400b8cc307da3be40be401b810a006c1778218806f02141778036810b003c7238986810309a474c891a80f7003c1bc86d90e52069c4978277130901e634a810e80eb003c804405d801e38fc4af402b9c8e24ca013c2691d32247a00bc717030d005683c800f9d1601d4042800f0372070a007ce8b002a06d4042800f00f202a4013805d06860eac0158017087e40fa00bc02b00ba003c1a183ab002a06d404280790152009c00b821b12ad017600a81b5010a003c03c80a9004e00ac0cc8017043a0aa4493402783fa3a2c00a81b5010a003c03c80a90a92005c013834300ba3bc438c83ab131e24cc656895480bb06d402e800f010a01e405485490f7a01ec4a98cad126101ee007808500f202a43de843f09f20214007807901521a5465e80fd0ff1017604281b5002e10f2013c015036a02144b1800f010a00540da8927004e066400b821d00f202a427c853f08ea1a0c18284ec804f005c00a8199010a08740da89610c4a00540da808512c2005c0cc821d001e01e4054852d0a9e1c9c09b8f6b07350056745800f002a021436c8079007200ac01381130101009e00a807500560a8c042852b004e1fdc3f3805c804f021400b890b0db2003c03c80390f5a184a00ac08f0a9601d400a89e3001e0d0c1b483ab1cd227544e2813b195a055c7bf89b6802b009c0079051001e02b403d802700ea03d4057801513b502be03d80f5001e01e4114808f00ea152c00b852908da155c3d887f30f7a0b12056c07b01ea01e412d402780f6023c00b854f004e01d44f1800f20aa03d47c48039141226dc015862501d21ef44ea402780f6023c01380af1d16003c05d80f5001e01e42a583b5015a26d44ff89f71ee613e42948124815b003c07a807900560da43de81ad02ae04ec4d489cf015a2732057c2f3004d02b63128529026d009e03a89e1001e009c056825c804f14a401389da815b01ec047862501ea003c03c822908e604da03dc075017e01ec05680ae817b404405e407b80ea01ec05fc90920ee278a03dc08f00ea02bc83b8907073e003c03c80a9017e01ec10b8dc911f641740b78900817f003c03c80a9120e23dc09987f90eea02fc47d869d020a00aa05fc50f001d02be03a808511f9023e00b80c701ea023c03a821d141a02b638c8130811f005c04780751419023e06380f5002e023c10e8201017e003c05d801701ea08747c48a0309f2152405685570f6a1b6c3de89d7054e02ba063c085002e242c71f8964817f005c080890a802b0e4400a8f0101dd009e00b854f004d02ee05f840c815b005c296852913f5023e04783691df606b407582450176003a047c01715fa05d40074017802e07f203ace99001d005e83f80ad011e005c00787bd03023cb411481570a9213e403a81b9036e0c0c1cf88fb05260d6434d80e105b61dc429f87d904221b2432b890680eb005c0568181045213e42a48f2d02ae023c00787bd18320a4c34d82fd0a7e084403a8c191d16032429681b512b62584493846b018d032647e89db135611b429480c786be0aba056c405011d01d660d868706a2040c1bb86d30192316405f840905e202b415e80752111023e00b8085001e01e404782291d32005c04287bd018e06e40db821b11f5031e10d8c18811f003c0638017010a06dc04740c7802e02144b181b5011f3a6412c40818a56020200bce8b002e003c74c8fdd005602143de8f890072152406380f1011e11cc0fd81b5136d023e0478932818f3f7401580850f7a3cb40ab8f890072031c138808501ca023e27c808e818f05040da8a090436031a0a0c98b0436254a072c0e512a9023e7338685011d04f672f87930fc904c6778800e817b413c19080bc824342345164109842a1e4a082c2fb04fd03f62eb83051b7903c6546821b14c503a6149817281c31a6c27c83230f45036e34e81a281ab13dc14a40d3839e10d2005c65b0015032629e8104818b00ac52c40bd86a21baa04ec50307dd0216058800e8103) (ReplayFast.packedGroup 6 0x26404d814084573a2c0e740bf817e420c7e78f890443077c0db826f039d087610983cd18c1084e0fb81c507c60f2c62941c587ce0f940e241f784263f041f483d31be1039610680e4838714642b0419b99ba066c641418189aa135c68841698a0e31f20b0c4111de9043e0878161018e3ae40b48161203a031a0b0c18102c2028403d81c282c3420c0c0837905462c4c0fb8027033205820fbc1810142005c0e1c1b313ed06065748f8915d206043de8ac683032c4c14982fd021e142429a90670ac6055c38a9045163505a6574810f0a1214d44fb81b30ac2123c05041619952104c082411d804a06fa050c1c30142262c0b083fb12c209bc08e41618a12070a050c0a1218e070a050c21d12c21b640e187211aae3cb40b48953044225dc297822b018e00cc4838161029e142405087e51fce3d54341822f0999028610e896102d2254c17f83330db21c847968157044225dc0c080a90d3614bc3b887a705ba028434186df0fd61b6c0fb86c4814308740b489530db21c847968157044225dc6ab822b018e0604054869b038600cc4838161029e14241fa84650a6a13342658399094a08bc050851309ba13ec116896c845f17dc1cb8fcb1f360b92115c9770a5e055c10e896103861e0c3f285350ee21d643d180a90d26129c24e8ed684430f240e14169843a1b6439081691e5908761b4821d1cd2031a10ec1c30f7a254c7c480a91c7e241c19f85330d0a431c38a801b1319086e29c8312842b1914654802520ee41fc05880a30e4a07942b8800309510836654820c8423159c1e18560841b083474580cc841b41dc13b815e8283086c1068211134a05043de8995042a3f3c4c8821d134608844d083ff133614bc1294221842a3e244cb8fcf0441087610a8f89132e3f3c4c8814104360fb41154215933a08343de899505260a8c10889a5042a41140ab9067035a265c1b9802720e223d210dc141043615741fa421ba18e0502106ce8b041a08744d1420d9322083410d899702821c5c115c2771341087610d820d0422050436c824f0e41083610d821d134208344cb422184ee264210ecd630281086e80e8992817714d425380bb1aa9085617e87bd132908460a08403132e050486387111342083613b8991051a1e4447a420b9f9e1a9a102c7bd036106d61cb8d9d036a052c2fe81c2840709e4135814284030d0c7ec4189860e0c043de818883ff322c6738263033605ca0c6c4290856193c32b8e2c829b0c647fc40ab82fe02aa063c0c70299003e007818c804b003c012406b801e01aa0fec00f0739000e007800283f7003c3cb41a7801e069a0f2c00f0c81077e007901283ab003c74141d3801e2b220e8c00f12a1073e007892e8393003c50941c7801e2a220e1c00f130906fe0078b288377003c58c41b9801e281a0dbc00f12bd06d600789748363003c53041a3801e27420d0c00f158106260078ab8830f003c569417d801e2b520bbc00f149105d60078b0282e7003c4fe4171801e2c720b7c00f163d057e0078ade82b3003c57a4155801e25020a9c00f155505360078aac8297003c48d4149801e294a0a3c00f148505160078a308287003c5284141801e267a09ec00f13d504ee00789f4826f003c4824133801e261a098c00f14f904b600789b2824b003c5404123801e2a1a089c00f14d9043e0078b16820b003c5024103801e2b42080c00f161503f60078af881e3003c59540ef801e2cb2075c00f131103a60078a8a81cb003c58440e1801e2c3206cc00f12d503560078aa6819b003c53b40c9801e28f2063c5351c9e031c0078aad0a1214d42b0809d001e2ab43de8a970a6a14242b081c1002e270c0648aa10e2a419c77d8ab10d2a055c2a687ad0ff21eac116844d00622aa429284fb1f6903260d98942818f003c6548aac817711341f940ad81160454829406d801e2bdc064806d09fe2bc2036c00f01762bdc26980ad091e01b406340c9801e341457b40c78aca41fc39040c3801e0fd457b40bf813a355205dc00f02562bda056c00f015a2bda05cc3170c4d02be0078a6d036626ca052c00f20d102160078eec80eb115421c404f842a04f2013c00f004e02146548025155627f458f8e5f0fca1dc41348a81009e07e41928ac900ea1452048d0c71d920fd2042d07f1952009c0488791001e009404287bd001e3e841348a89207e2a2a048c79104d20312042c00f04d226ca013c00f004e0214654827720fe29542648a8a804f02bc0428091004e003c0528b23164e2c7c0e48a4c814b003c0528a49099209bc54040a58d9a0c0c19780a5032e397c3f28771015a2c943de87911e5a2b2c1688a8302ae0a4c16b8792814b280c4ff81c91339009e0078091004e32a405f4027801e02bc0428ca909761244007868501720ddc7968d57025a1ef425b815702c20364014807f014a289434d80268173003c52a84c904de2a2a057c00f010a32a483f8aae810b024405c80af001e021437986450e42431c0614085801e0c0c197864506ba1a5465e82770fee1fe43f386db0176021452984c915110216379808481771a1415c86530d8902be00780af012202e4379864508bd02e60488ca90176003c05c80c38162292205cc00f06ba32f43fb87e7017240fc05fca53099209bc54440b9801e267c0078a07140a1e0c05c8fb88177003c057c0b11439))) (q (q (ReplayFast.packedGroup 6 0x41fc042800b00f6008c0d990c70e22028a005c0bf0f7a01ac0458023036602544b8800b0d2e0bfc3538099014702847458e76813302141f68cc30e2e24546e782691c520dcc4944095810a1e441068095001608241378a78812b02fc029408b882601ea005c08b001603640d9807b0045002e37983f5013a002a045c6f32106002a029c08b01c2014c588820d051625c2045c08b00462b8c07081b312e2083458882090121022e5838413002d002e005817506f20244114400b8016021613780cd050e1e4406c400b86f21ef404880170046021469c87f70fce0a1c1bc80231eaa397c2fb800b012224ea005c28704f60de40488509122a3ebc06b800a810b06cc4b7407395c208344ac4023827a008c4f78073071a02144ec4073804627bc09e820d041227b2011c07313b2008c80e89be804701cc4ec906702ae022c4f4809513e21ef4011806a812b01cc4ec84030279022e03989d9027a02ec77d407380e6021614388fe80e741fc09e83790db20242035c073010a022c03580910341022e83f806a810b01ac0d0820d04122b0a039d07700d701ac561828b129501ae0358ab300a60682035c94b036601ec4e54055823206140cf4019803201547ee800e80ab41dc0e78047009f0a140e44019803241dc02a401981d200640968e5f0fca1fcc07e8cbd017e049200cc05501d21a1419c908103620064027801b024901560e780e90d0a0ce403d812d0a6602bc7c4812500360812027c52f016e04c2023c7bd1d16013c0238ef101623e240e083691c7e00ac0d6815700aa0a4c17d904504e203a202acef101623e240e08e3f034605f40d8836304e640fc000404f9c7e02c40158ef10e260a2c0074047a03a02c471f802b1d1609c4062402b8f7a00ac002804e8057011c09b8005036e06240fe80550056191413b8727039e082c6e7405581d606dc04c81fd1a6a1fdc3f381890db2397c39181551b9e053c353816b1fe5011e02380050f7a013e0db827b051208840a5836d0141011e3de8005061e06dc09b80eb03fa02640238d35014200043fb87e71eaa09ec2fb822102960344005400586d2013c0028e6b029500160278137203a055419b800500aa14cc3c186850fd61dbc1c3871301d60c140e682b106223e2481f80a880ab013c0028d5b0265013e80e8155000a0da409b8e85026614cc3c186850fca1fac3f9876f00aa052c0ae80eb009e08aa02ac30b00960742027cf7300d5001609b8005009e04cc3878014809f1ef40e88f890152003c027901d02a9013e34d8e5f0d0a1fac36d8236800b00143de81d0800b01ac075800f06d209cc0e7901d000a055417b8293208a01260ab8f7e808f0a240db403786ce038a000c0010056003c01b9051005603d40078001006e183c110821702b500de07a80f7006d002e10b8fcb03050006015800f009e00041869021215201cc0c380ef0d2e071c18681f31f121a9a000c00f0056013c0c380f5010a03bc34b80a306863a640528367042e0154000823d1d560804005860b072618fc04580ad1dc6087c02480470d4e3c1409a40479ae2083c6124001801e00ac02780a31d32029411181b90686085c04a83670002011c0ec856f0c6e3ec2000c3671cf210bc000800b2086034c0fa4055842e0d9c1a181cb047a3aac100800b20b20e4c31f80ad02220cac1c08054814b09c40e340a384fa0522042cfdd009f03d40528017010900ae0158133001e02c40a48267009d00ae007802b0e3202f4012814b04ce40d40e7402b804a003c0db802b0e16028c13d814a814700940db81d103fa028c09b833103120d6407580991a6a1fdc0cb86cf0c1e42840aa82930235028e012807a8057009403d800f01fe00940db8137032e0744007814b0c12055405180eb03fa00ac04c837306e23cac11486a70166089411381571afa329c7d381a8814700947448058813315340354037850e00da04ac149012a026412081d50375021605f816e80d702fc054404f814e071a00ec0bf0451003e00e800f0142013c0b8801700d6031c186808480d7003c050804f02e2005c042806b037e1ef4081804f02e2003c14980a1034e007417b870f01e215348228cad02ae1344079812280d7013c0b887bd02061a6c0078017020a0cdc14980a1003a0bdc36c86851cbe01ac3f287eb0ee21dbc36d82b10d8a07c47e48f2c809f3e240fb800f81b6028c067812304261ef4081800f018e04742098105067e065c366804e801f036c051801d061a033c00740db8f2241fc06d80c71dfa35e4078811d004a1ef4081871f1fe21a4434b8d6e81b70074186800e81471ef406d81e90145036e0fc80a383b6007417b87bd020603c40a181710146138c06d40a38246028c137815882873f3c3de83fc8147009400e87bd061a1c7c7cc81e30efa059a00ec01d014603d40fb40a3814241fc051401d81461ef4081836b1b860ad40df8105067e39ac73480c70526397c34287eb0ede0072051c0bf02e2028c00b80a1010a0da400240a3823a03c405f81710f7a040c0588143093e028c08742138162050a0fbc0a100f60212055c07d015507160fb8213038a087462842378bae0c1436241fb8a720092090c06f1e2900760fd801c813703d403d40978136048404b89da846314d475740fd8462044c1b180fc84630d741ad80e8845f035434281008137) (ReplayFast.packedGroup 6 0x379a027c0e3000a3872023c0db01b23782013c0270465011603980d50d91010e058800f001500e683b800a806b01c40334033803e00f412b402d8866023a00cc019019e02f46f440199c42030c6f1400f801e093c00c8e8b00c100667458019051609c413e8a148033003c07a838d1f1200e480e87bd01363a2c17082710516031c4da8a8d151e0394531400f9d16003c02381de801f3a2c07a8059203a0da40078e85005a09ac00c80c4805b3a2c13881c8801f003c101804e804f1a6c34a8ad680433e040108f78804b00b40d9853306661b64013802506f214d40198509006a3db40878e8b04ee24aa01ac7bd0db200cc4a683f50a12431c0a7853512f61c84336849b0cd6027403a86a700361a0c04082ed143500b601680270db20de4019c12b218e024410a8711021d00b6016807b0f7a2732016c02706f200cc48080bf0452431c0168711051a043a016c50907ea1a6c16686d906f21a9c39080ed021a03ec08380d518ca32640328cd0804f0094013802d006604ea016c1b30089009e0138e990275009e0cc81b30016420c0134025804a245c0d9809b0281009665481468047066c0f6907c8043168433c401f81d2000a00ac043002714d401640079abe352405e8d42800706140c5817f0006004c0d58007030a062c0bf8003035a0c5c18f8f2d0082092c1648535218e1a341a04007800e3f32009c1ad063e06ac03f8117081e070c0974007835a0c7c655908b059d000e3de801501d6002c077830d008e020c0bf818b030a000c26690af0026007c00385e51e323d3c24c85bf08b5007e0c2818b099a01f403f8083077e15bc1d3873b09560142009c1850316133403e807f01060784816806906ce15bc09f83a702ca037a003c5690112029c2b480130192058c00340139b1a07ac6a44003802a03ac00580ef061a011c2b4802500fa020c0c5806f024201a41df80890006046408a8007010e02bc06481eb1b19000e0778047061a15a4075800b004a01bc03480830242062c04480151d4a01f41df8e3f00fe05fc0c280130b5612d41d380030cfa02ac049801e8007000c0578499000d007e03581d302e604940ee819a8027029c03581ff02ee054c05e8012802b03ac00580ef061a011c2b4802500fa01fc041817f0316061402b802101be005400f805500ba008c24880030069017603785ab1e06091c2794055894e1334265873b074e39042198fdd01ba000c01a811e803f17942488f1e802b062c075800b010603bc023830d0ad201f40bf80570232061403f802101be007c04680150046015425383d880ab17943a68fdd0865008e0448007015e022c0784015824e0e9c2d584a7099615cc2b78e4105421a941b5832b1fba0df400a402181d6002c077808302fe062c0c28e63095a0a7c18c831f070a008c010878d1e22015408a8e411dd6205a011c5e50e26008c1ec4021895a0f64075800b02fe03bc02381851cc60c6418f8385053e008403f8eeb00ba045405a80ca80bb03ac005818502fe398c0c5807d00ae0c7c077830d06320e1414f8eeb008e15a4044808301e6003c001805d006a001c0c6808b0b4e03c201ac025090a045c2b881e5193633bc6b58cd3006a343a02ec4ad1cc60c9c14f80250d22017426640f3853e12b438986a50b9a13ba078cd8903d6350a077c0eb001602c4745807980f20514133811281d703a407a822102fe3dfa074c17f20cd03961b0903e800b0f7c00240e387c20012070c3dd0009036e1ed800481b30f9400240d589f60012069c3d5000903461e98004819f0f4400240cd879e0012064c3cb0009030e1e38004817b0f1400240bb87d2001205bc3e7000902be1f18004814f176400240738baa0012035c07300d502962fb81b4804f0de4013406d80da258a000c3f90001028e10d80008097012c8564051890a014204cc5a10379025611481d70071022e1eb8004810b133478c819480f309ec13781c880eb07041148e4b007101ce0c08d0d09b63882035cd0b1bea13646ff40678b8601d41df4061850e0a2c1388a6e80bb13c403084ee80a7017420c800480030094000404b83f614e400040458162002a00cc019038d00de03c80a8805f105c0e28004805703e400240018f7a4074000800b04ca3a2c05740018db2000413c800b80f600aa002c00b000a00dc0178ae0806f0014005815f091a002c002815f1de6002c002850902bd00be005800500e5008e219874c800b001401790c6800b01140118067067600bc0cb83691c7a03540298645011604043668085000a41ec3fe822f00d60c6c02580370ed60424066408b8db20d1c2cd8000810b09f40334053808a069c0728004805f1ef4017871b008a009403386d9010a0002017c04500461ef4017871d0c8a0004299833f0e2603840358f8902ea006c80e822e805f00bc587820d12de3a2c13c8a7a805f3e2404a87bd00d60114011833f0a66022c38a805306c232f481f801b0fee1f9c0178aa9075e0fd42408aa4805f0c3438a8369005e17942848080812b00e41068b0481170114007806701ca0216142802a80cf011c06440459c7e002c0af8067001602140458e3f15b62b8414c8ae3091a3a2c6a580c314ce14bc209895904d628ac022806b04a600cc54c408b801638fc0af40859c7e002c039c0850016191413c8072810b3a2c533400b8016)) (q (ReplayFast.packedGroup 6 0x6c00080210016005c47e8531000a020c00180a100b601c434a8079000e03540398cbd00aa1fdc3fc86830eb61b6c7f0804b008a0cb41a88939055a004c0ce400d8146000c010836101cd002e051801c800b005404180030de60262001c009014600844b2800b0006003405180d50039000e0518015004201b4050801b000217e4041800d00e6008c0038003000a38743e9801f00220062011c0150bca388a010c015014600b200dc0830071006604180848027028c04b8021000100460bc838f010600e40d581ad062e004402e8e991df100467bf81ab035a00440098019002a001c05680090172086200cc05b0129004e004801500223cb43904011810602a2004c0830f7a0044051800f1f1203a41c3803904a201ec35380088023006c008830b075606540c9831d009a04a40b681e7005100460088f890d4e020404e401180263e2400a8093004600bc00c80250022003c01b401b8026006c030805280470204030806e803301e40b0808c8027020400a808d0bc9003603c808680070204041808d010600e40418081002a01c4003813900924074390802300060b9c009800d0035004e00a8083029e012480e80230006006400982ed096a424c15b401985da020400c807105ce001c09c87210062009c347823f0181009e00c851f001a006c06084c11f35008e00a8081010600640388007203a053c7268023008200f412180c08047020c00a808100e2001c09c901d07e21c82004c07d00fe024c004402188ba23f200ac02b009100460138022800b00140088021019a03440418e08800b008400280111be6036400a4021800a004462a8c5f0192005604180568023001400880a500a201ac71880d31c0900460028011014a0142008c06b18e5001600880050732020c0274005814a00440108015000a317c0458c6300ce31ca002c0110042005400280db1c12019c70c4021968a036c5ef401580de12cc01a81aa802300cc008803b002a016403a841b007e02240108eaf1cfa111201fc07500ee407a00ac033002a00ee5f98bc10b420ba200ac03b089600fc04d8c7d002900fe01d802b006617946f3403b807600446ee8083008d00ee63e80bf002b1fa400a81ee8043010c70640118066312c63485a100420e9c00880bf0fc100865a2841b18b212bc8158389004100ce0198c4b168a020c63180af18be00ec637844b098100ee04186bb18c500ce05d85d3010600cc3f481a4806702ec05b80831c122fac0408db6804f009c62b80cf18d5009e06880bb1bfd001e04180068033009404840078032001c048402398ca38840698df8803319ac0484007804a00c40348e8b000e0064035873d031e008c0ca87c90b4e10dc3de8027089a1304019857100fa0862019c03306fa0d241874033829a109c164807d061d009e2d3809f1e0206bc21d861a804711440328f01035e10ec01d4019817e1ef42f2806b0036003422886a703563bec39086e5099a05ec0474007804a081c034806b006200fc0bc800700ca0544216400780c6147c035801f007e05e412b80410066081c74580bf0f7a35a40e084cd0bca01ac78480690b4a1b9411c87390ae210b43e7834900be0b0c171831f0e12001c00c8073004d006600c80a70d8237e2003c007004600646ff402380460a9a031c03f02f201ac00f825700d23cda01fc01f00d6064401f8063035502a60408070814f36c46d280e11b5d029601585e481470094024400b86ca002a010c0210015004e009800a813b0eb4005409b8462002a04cc21100150256116800a81270ca400540919de6002a046ccab001502267bc800a810f187400540838a12002a040c535001501fe38e800a80fb1c6c005407b8e2a002a03cc487001501d6240800a80e3158c005406f8ac2002a035c55d001501a62ad800a80cf1564005405d8a76002a02dc5390015016629b800a80930fd4005404381b2387201cc0d70015002601b8008805712340054025891e002a00dc415005500563f080110f49002e0058e8b008601e2005c00f00710006005800112b60e344bc8e3f120214cc19f87bd00d63e244a6897b0152009449e830d002a006c34185091f1d009600587bd129a00044ad806b12f60d847c480a9071a25e471f903f120100061bc805912f6000449e80bf045200944bc87bd129a0be4149805b208a0124495402580b225ec1bc80bf0452000449e835d0d9e1ef400b894d12020be4149869d0f5a02cc0cb87f70ff2055c11a8775035a0b641b98249125500060128001005900964bc827b0049016602c806680b7002c13b82690142330c48b405986ee002c02e8069122e016c4bc8f2d02ae016449e8f2b012a397c3f8875880bb002c48082991e5a02846ab83c100b9016602c897900d201ac012895a80d7100c0054069801601a4201895a80d301a414180a080d30a6400540678f7a2532016c2890141002605285710011005600580150a6a141c25f84af097a1d0200ac00b08f214d41d68015098a019c0de80990059019e085800a802b002c29a8067058e065425a801508021582033cc7d001605a4085406589d242d2030c4511df50176141891680b31a34051405798c603346fb40558d2a32f43ee86c280a3014402a80cf01a6318a02acc55017637da028cc691c3a03446fe404f809e318c62580e118d1013e0278de10176) (ReplayFast.packedGroup 1 0x1e002400a80a30006008400d80010142002c00b88fd001a00140368fc3075d001600a80a3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24779 : (runProg 6 (evenMask 217) (s24779,get4 s24779 0) p24779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h64 h76 h79 h80 h88 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5181,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1857,(R Z6688 u64 64),Z1857,Z1857⟩,⟨Z2757,(R Z7786 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z182 76),Z4404,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1215 24),Z5572,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2058 103),Z6963,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z364 16),Z4759,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5760,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u106 Z2270 106),Z7316,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3246⟩,⟨⟨(R u76 Z600 76),Z4892,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1654 u88 88),(R Z6292 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z7583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z5443,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6801,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2786,Z7821,Z2786,Z2786⟩⟩,⟨⟨Z273,Z4470,Z273,Z273⟩,⟨Z1304,Z5604,Z1304,Z1304⟩,⟨Z2076,Z7027,Z2076,Z2076⟩,Z3043⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4812,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1490 93),Z5856,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z7497,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5098,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u106 Z1753 106),Z6440,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2551 113),(R Z7631 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5475,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z6837,Z1971,Z1971⟩,⟨(R u103 Z2833 103),(R Z7852 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z293,Z4546,Z293,Z293⟩,⟨Z1353,Z5667,Z1353,Z1353⟩,⟨(R u106 Z2179 106),Z7105,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u106 Z492 106),Z4833,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1527 93),Z6004,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7524,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5118,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7715,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4332,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5527,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6863,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2871⟩,⟨⟨(R u103 Z333 103),Z4692,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1388,Z5713,Z1388,Z1388⟩,⟨Z2217,Z7238,Z2217,Z2217⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4855,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1566 29),Z6092,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7547,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3472⟩,⟨⟨(R Z983 u84 84),Z5144,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,Z6616,Z1834,Z1834⟩,⟨(R Z2677 u84 84),Z7749,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),Z5188,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1861,(R Z6708 u64 64),Z1861,Z1861⟩,⟨Z2772,Z7798,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z195 1),Z4420,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5579,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u103 Z2062 103),Z6990,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u16 Z368 16),Z4766,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u76 Z1442 76),Z5779,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7356,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u76 Z607 76),Z4897,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6380,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z7591,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4036,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),Z5453,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z6807,Z1937,Z1937⟩,⟨Z2815,Z7830,Z2815,Z2815⟩⟩,⟨⟨Z281,Z4496,Z281,Z281⟩,⟨Z1317,Z5613,Z1317,Z1317⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7054,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5864,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z7512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5103,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1765,Z6504,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z7694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),Z5494,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1976,Z6842,Z1976,Z1976⟩,Z2843⟩,⟨⟨Z297,Z4556,Z297,Z297⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨(R u106 Z2184 106),Z7126,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4838,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u93 Z1531 93),Z6020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z7533,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5127,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R Z6568 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7725,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4354,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),Z5533,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2042,Z6869,Z2042,Z2042⟩,Z2878⟩,⟨⟨(R u79 Z340 79),Z4704,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z5721,Z1396,Z1396⟩,⟨Z2230,Z7259,Z2230,Z2230⟩,Z3205⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4862,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6136,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2490 49),(R Z7551 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3550⟩,⟨⟨Z988,Z5151,Z988,Z988⟩,⟨Z1838,Z6632,Z1838,Z1838⟩,⟨Z2681,Z7757,Z2681,Z2681⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),Z5425,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1866,Z6725,Z1866,Z1866⟩,⟨Z2776,Z7806,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z4428,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5587,Z1254,Z1254⟩,⟨(R u103 Z2066 103),(R Z7008 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u24 Z372 24),Z4801,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1473 29),Z5785,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),Z7386,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3298⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5088,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z7612,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z5459,Z1128,Z1128⟩,⟨Z1948,Z6813,Z1948,Z1948⟩,⟨Z2820,(R Z7836 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z285,Z4512,Z285,Z285⟩,⟨Z1329,Z5649,Z1329,Z1329⟩,⟨(R u106 Z2165 106),Z7087,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z3055 60)⟩,⟨⟨Z459,Z4822,Z459,Z459⟩,⟨(R u29 Z1503 29),Z5960,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z7516,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5109,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1791 u39 39),Z6520,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,Z7699,Z2575,Z2575⟩,Z3758⟩⟩,⟨⟨⟨Z87,Z4176,Z87,Z87⟩,⟨(R u24 Z1158 24),Z5499,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2010 103),Z6849,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2852⟩,⟨⟨(R Z321 u15 15),Z4576,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1369,Z5698,Z1369,Z1369⟩,⟨(R u106 Z2188 106),Z7156,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z502,Z4844,Z502,Z502⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2444 16),Z7539,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3413⟩,⟨⟨Z927,Z5133,Z927,Z927⟩,⟨Z1826,Z6584,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z7733,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5540,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2048,Z6876,Z2048,Z2048⟩,(R Z2890 u88 88)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4730,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1408,Z5741,Z1408,Z1408⟩,⟨(R Z2238 u111 111),Z7285,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3209⟩,⟨⟨(R u79 Z551 79),Z4867,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1592 93),Z6196,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z7555,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R u20 Z993 20),Z5156,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1848,(R Z6652 u64 64),Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z7770,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z5432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1870,Z6795,Z1870,Z1870⟩,⟨Z2782,(R Z7811 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z262,Z4452,Z262,Z262⟩,⟨(R u93 Z1286 93),Z5598,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2072,Z7020,Z2072,Z2072⟩,(R u60 Z3007 60)⟩,⟨⟨Z392,Z4807,Z392,Z392⟩,⟨(R u93 Z1485 93),Z5809,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z7493,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3305⟩,⟨⟨Z671,Z5092,Z671,Z671⟩,⟨Z1712,Z6424,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z7621,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,Z5464,Z1141,Z1141⟩,⟨Z1963,Z6829,Z1963,Z1963⟩,⟨(R u103 Z2827 103),Z7844,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z289,Z4532,Z289,Z289⟩,⟨Z1337,Z5658,Z1337,Z1337⟩,⟨(R u106 Z2174 106),Z7091,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4827,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u29 Z1507 29),Z5988,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z7520,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u16 Z797 16),Z5114,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u103 Z1809 103),Z6536,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),Z7705,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,Z5516,Z1190,Z1190⟩,⟨(R u103 Z2022 103),(R Z6855 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u79 Z328 79),Z4608,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,Z5707,Z1382,Z1382⟩,⟨Z2199,Z7207,Z2199,Z2199⟩,Z3158⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4849,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1554 29),Z6068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z7543,Z2473,Z2473⟩,Z3427⟩,⟨⟨(R Z933 u84 84),Z5138,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,(R Z6600 u64 64),Z1830,Z1830⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7741,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4378,Z141,Z141⟩,⟨(R u24 Z1211 24),Z5547,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2054 u39 39),Z6887,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z358 16),Z4755,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1414,Z5746,Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z7310,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z593 76),Z4874,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,(R Z6232 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩,⟨⟨(R u20 Z997 20),Z5163,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1853,Z6668,Z1853,Z1853⟩,⟨Z2748,Z7780,Z2748,Z2748⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3980,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5182,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1858,Z6692,Z1858,Z1858⟩,⟨Z2762,Z7789,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z185 76),Z4406,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1216 24),Z5573,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2059 103),Z6965,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2946⟩,⟨⟨(R u24 Z365 24),Z4762,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1426 60),Z5774,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z7317,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u76 Z601 76),Z4893,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1655 u80 80),Z6352,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z7586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5448,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6803,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R Z7822 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z275,Z4472,Z275,Z275⟩,⟨Z1307,Z5607,Z1307,Z1307⟩,⟨Z2082,Z7028,Z2082,Z2082⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4813,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1492 93),Z5858,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z7498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5100,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u106 Z1755 106),(R Z6448 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2552 113),(R Z7632 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z5476,Z1146,Z1146⟩,⟨Z1972,Z6839,Z1972,Z1972⟩,Z2835⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨Z1354,Z5668,Z1354,Z1354⟩,⟨(R u106 Z2180 106),Z7121,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4834,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1528 93),Z6008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z7525,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3376⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5123,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z6556,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z7716,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4336,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5528,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6864,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2872⟩,⟨⟨(R u79 Z334 79),Z4694,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1391,Z5716,Z1391,Z1391⟩,⟨Z2223,Z7239,Z2223,Z2223⟩,Z3183⟩,⟨⟨(R u76 Z541 76),Z4857,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1568 29),Z6093,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7548,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3505⟩,⟨⟨(R Z984 u84 84),Z5146,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1835,Z6620,Z1835,Z1835⟩,⟨(R (R Z2678 u84 84) u124 124),Z7752,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3996,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5189,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1863,(R Z6712 u64 64),Z1863,Z1863⟩,⟨Z2773,Z7801,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5580,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u103 Z2063 103),Z6995,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u24 Z369 24),Z4767,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u76 Z1445 76),Z5781,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7364,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3292⟩,⟨⟨(R u76 Z611 76),Z4899,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1659,Z6384,Z1659,Z1659⟩,⟨(R u113 Z2520 113),Z7598,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z4042,Z35,Z35⟩,⟨(R u24 Z1108 24),Z5454,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,Z6810,Z1940,Z1940⟩,⟨(R u103 Z2816 103),(R Z7832 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z282,Z4498,Z282,Z282⟩,⟨Z1321,Z5638,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7082,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z441 65),Z4817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5865,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2332 45),Z7513,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z5104,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1787 u39 39),Z6508,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z7695,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4170,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1153 24),Z5495,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 Z2004 103),Z6843,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u24 Z2844 24)⟩,⟨⟨Z298,Z4566,Z298,Z298⟩,⟨Z1359,Z5694,Z1359,Z1359⟩,⟨(R u106 Z2185 106),Z7139,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4839,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1532 93),Z6024,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z7536,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3386⟩,⟨⟨Z883,Z5128,Z883,Z883⟩,⟨Z1823,Z6572,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z7730,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4356,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1204 24),Z5536,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2044,Z6872,Z2044,Z2044⟩,Z2880⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4708,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1401,Z5723,Z1401,Z1401⟩,⟨Z2235,Z7267,Z2235,Z2235⟩,Z3206⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4863,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1583 93),Z6148,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z7552,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3563⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5152,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1845,Z6636,Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R Z7758 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5426,Z1042,Z1042⟩,⟨Z1867,Z6729,Z1867,Z1867⟩,⟨Z2777,(R Z7807 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z244 u77 77),Z4432,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),Z5589,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z7011,Z2068,Z2068⟩,Z2999⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4802,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u29 Z1477 29),Z5803,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z7390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3299⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5089,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z7613,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z5460,Z1131,Z1131⟩,⟨Z1956,Z6815,Z1956,Z1956⟩,⟨(R u103 Z2821 103),Z7840,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z286,Z4516,Z286,Z286⟩,⟨Z1330,Z5653,Z1330,Z1330⟩,⟨(R u106 Z2166 106),Z7088,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4824,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u29 Z1504 29),Z5968,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z7517,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨(R u16 Z791 16),Z5110,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u103 Z1796 103),Z6524,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),Z7702,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4184,Z88,Z88⟩,⟨Z1161,Z5501,Z1161,Z1161⟩,⟨(R u103 Z2013 103),Z6850,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u24 Z2853 24)⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4584,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1370,Z5700,Z1370,Z1370⟩,⟨Z2189,Z7158,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u106 Z503 106),Z4845,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1536 93),Z6048,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2450 16),Z7540,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3417⟩,⟨⟨(R Z930 u84 84),Z5134,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,Z6588,Z1827,Z1827⟩,⟨Z2628,Z7734,Z2628,Z2628⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4368,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5541,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2050,(R Z6877 u64 64),Z2050,Z2050⟩,(R Z2891 u88 88)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4732,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1409,Z5742,Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R Z7292 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3211⟩,⟨⟨(R u79 Z555 79),Z4870,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6200,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2508 113),(R Z7556 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5159,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1850,Z6656,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z7771,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6798,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2783,(R Z7817 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z263,Z4454,Z263,Z263⟩,⟨(R u93 Z1287 93),Z5599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,Z7022,Z2073,Z2073⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4808,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),Z5813,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7494,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3306⟩,⟨⟨(R u16 Z682 16),Z5093,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1735,Z6428,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z7622 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z5467,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z6830,Z1967,Z1967⟩,⟨(R u103 Z2830 103),(R Z7845 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z290,Z4534,Z290,Z290⟩,⟨Z1347,Z5659,Z1347,Z1347⟩,⟨(R u106 Z2175 106),Z7092,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u76 Z486 76),Z4828,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1508 29),Z5992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),(R Z7521 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z5115,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u103 Z1810 103),Z6540,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2589 49),Z7706,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4322,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5521,Z1193,Z1193⟩,⟨(R (R u103 Z2024 103) u111 111),Z6856,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2867⟩,⟨⟨Z329,Z4614,Z329,Z329⟩,⟨Z1383,Z5708,Z1383,Z1383⟩,⟨Z2209,Z7212,Z2209,Z2209⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4850,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1555 29),Z6076,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z7544,Z2475,Z2475⟩,Z3452⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨Z1831,Z6604,Z1831,Z1831⟩,⟨Z2660,Z7742,Z2660,Z2660⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4380,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5549,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2055 u39 39),Z6896,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4756,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u20 Z1415 20),Z5749,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2250 60),Z7312,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z594 76),Z4875,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6252,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2512 113),(R Z7565 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩,⟨⟨(R u20 Z998 20),Z5164,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1854,(R Z6672 u64 64),Z1854,Z1854⟩,⟨Z2749,(R Z7781 u64 64),Z2749,Z2749⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),Z5183,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1859,Z6696,Z1859,Z1859⟩,⟨Z2763,(R Z7790 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R Z190 u84 84),Z4408,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1217 24),Z5576,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2060 103),Z6966,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z366,Z4763,Z366,Z366⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5775,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u76 Z2275 76),Z7318,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u76 Z605 76),Z4894,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6360,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z7588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),Z5449,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,Z6804,Z1924,Z1924⟩,⟨Z2796,Z7825,Z2796,Z2796⟩⟩,⟨⟨Z276,Z4476,Z276,Z276⟩,⟨Z1310,Z5608,Z1310,Z1310⟩,⟨Z2083,Z7029,Z2083,Z2083⟩,(R Z3047 u124 124)⟩,⟨⟨Z406,Z4814,Z406,Z406⟩,⟨(R u93 Z1493 93),Z5859,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7499,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3314⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5101,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u106 Z1756 106),Z6496,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2553 113),Z7688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z5477,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z6840,Z1974,Z1974⟩,Z2840⟩,⟨⟨Z295,Z4550,Z295,Z295⟩,⟨Z1356,Z5674,Z1356,Z1356⟩,⟨(R u106 Z2182 106),Z7122,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u76 Z496 76),Z4836,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1529 93),Z6012,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z7531,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5125,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6560,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7720,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5531,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,Z6867,Z2030,Z2030⟩,Z2874⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4696,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1394,Z5719,Z1394,Z1394⟩,⟨Z2224,Z7242,Z2224,Z2224⟩,Z3195⟩,⟨⟨(R u76 Z542 76),Z4858,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7549,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3506⟩,⟨⟨(R Z985 u84 84),Z5147,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1836,Z6624,Z1836,Z1836⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7753 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5192,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1864,Z6718,Z1864,Z1864⟩,⟨Z2774,Z7803,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1221 24),Z5582,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2064 103),(R Z7000 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4799,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u76 Z1451 76),Z5782,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2286 76),Z7377,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3293⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4900,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7599,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),Z5455,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,Z6811,Z1943,Z1943⟩,⟨Z2817,Z7833,Z2817,Z2817⟩⟩,⟨⟨Z283,Z4506,Z283,Z283⟩,⟨Z1323,Z5643,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z7084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051⟩,⟨⟨(R u65 Z447 65),Z4820,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z5868,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z7514,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3318⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z5105,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1788 u39 39),Z6512,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z7696 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z5497,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2007 103),(R Z6847 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u24 Z2847 24)⟩,⟨⟨Z299,Z4568,Z299,Z299⟩,⟨Z1360,Z5696,Z1360,Z1360⟩,⟨(R u106 Z2186 106),Z7152,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4840,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u93 Z1533 93),(R Z6028 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z7537,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3390⟩,⟨⟨(R u20 Z894 20),Z5129,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1824,Z6576,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z7731 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4362,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1205 24),Z5537,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2045,(R Z6873 u64 64),Z2045,Z2045⟩,Z2883⟩,⟨⟨(R u103 Z342 103),Z4714,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,Z5724,Z1406,Z1406⟩,⟨(R Z2236 u111 111),Z7272,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3207⟩,⟨⟨(R u76 Z546 76),Z4864,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),(R Z6168 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z7553,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨(R u20 Z991 20),Z5153,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1846,Z6644,Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z7761,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z5427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z6758,Z1868,Z1868⟩,⟨Z2780,Z7808,Z2780,Z2780⟩⟩,⟨⟨Z247,Z4434,Z247,Z247⟩,⟨(R u29 Z1266 29),Z5593,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2070,Z7012,Z2070,Z2070⟩,(R u60 Z3005 60)⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨(R u29 Z1483 29),Z5806,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z7490,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3300⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5090,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6416,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z7616,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,Z5462,Z1139,Z1139⟩,⟨Z1960,Z6816,Z1960,Z1960⟩,⟨Z2822,(R Z7841 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z287,Z4518,Z287,Z287⟩,⟨Z1333,Z5654,Z1333,Z1333⟩,⟨(R u106 Z2170 106),Z7089,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4825,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u29 Z1505 29),Z5976,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7518,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3335⟩,⟨⟨(R u16 Z792 16),Z5111,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u103 Z1797 103),Z6528,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),Z7703,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4188,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5502,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6851,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z323 u39 39),Z4604,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,Z5701,Z1380,Z1380⟩,⟨Z2197,Z7165,Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u106 Z505 106),Z4847,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1552,Z6052,Z1552,Z1552⟩,⟨(R u16 Z2453 16),Z7541,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3422⟩,⟨⟨(R Z931 u84 84),Z5136,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z6592,Z1828,Z1828⟩,⟨(R u60 Z2645 60),Z7735,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4370,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1209 24),Z5542,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2052 u39 39),Z6881,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R Z2892 u88 88)⟩,⟨⟨Z353,Z4753,Z353,Z353⟩,⟨Z1412,Z5743,Z1412,Z1412⟩,⟨(R Z2241 u111 111),Z7307,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z556 79),Z4871,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1594 93),Z6208,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z7559,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5160,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1851,Z6660,Z1851,Z1851⟩,⟨Z2731,Z7776,Z2731,Z2731⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z5438,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z6799,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z7818,Z2784,Z2784⟩⟩,⟨⟨Z267,Z4466,Z267,Z267⟩,⟨(R u93 Z1292 93),Z5602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2074,Z7025,Z2074,Z2074⟩,Z3018⟩,⟨⟨(R Z401 u80 80),Z4809,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1488 93),Z5853,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z7495,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3310⟩,⟨⟨Z696,Z5096,Z696,Z696⟩,⟨(R Z1736 u42 42),Z6432,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2549 113),Z7625,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4140,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),Z5468,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,⟨Z2831,Z7846,Z2831,Z2831⟩⟩,⟨⟨Z291,Z4536,Z291,Z291⟩,⟨Z1348,Z5661,Z1348,Z1348⟩,⟨(R u106 Z2176 106),Z7093,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u76 Z488 76),Z4829,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1509 29),Z5996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7522,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3353⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z5116,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1811,Z6544,Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z7710,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5523,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6857,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2868⟩,⟨⟨(R u103 Z330 103),Z4616,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1384,Z5711,Z1384,Z1384⟩,⟨Z2212,Z7221,Z2212,Z2212⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z536 u12 12),Z4853,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),Z6080,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2478,(R Z7545 u64 64),Z2478,Z2478⟩,Z3456⟩,⟨⟨(R u20 Z941 20),Z5142,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1832,Z6608,Z1832,Z1832⟩,⟨(R Z2675 u124 124),Z7743,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4384,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5554,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2056,Z6951,Z2056,Z2056⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z362 16),Z4757,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u60 Z1417 60),Z5752,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z7313,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3237⟩,⟨⟨(R u76 Z595 76),Z4889,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1645,Z6256,Z1645,Z1645⟩,⟨(R u113 Z2513 113),(R Z7566 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩,⟨⟨(R u20 Z999 20),Z5178,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1855,Z6680,Z1855,Z1855⟩,⟨Z2750,Z7782,Z2750,Z2750⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u20 Z1004 20),Z5185,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1860,Z6704,Z1860,Z1860⟩,⟨Z2764,Z7797,Z2764,Z2764⟩⟩,⟨⟨Z194,Z4414,Z194,Z194⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5577,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u103 Z2061 103),Z6986,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4764,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5778,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u106 Z2279 106),(R Z7319 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u76 Z606 76),Z4896,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6376,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z7590,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1098 24),Z5450,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1936,(R Z6805 u64 64),Z1936,Z1936⟩,⟨(R Z2810 u39 39),(R Z7826 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z277,Z4492,Z277,Z277⟩,⟨Z1315,Z5612,Z1315,Z1315⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7036 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4815,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5862,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R Z7500 u64 64),Z2329,Z2329⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z722 u77 77),Z5102,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1761,Z6500,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z7691,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5480,Z1148,Z1148⟩,⟨Z1975,Z6841,Z1975,Z1975⟩,Z2841⟩,⟨⟨Z296,Z4552,Z296,Z296⟩,⟨Z1357,Z5676,Z1357,Z1357⟩,⟨(R u106 Z2183 106),Z7125,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u76 Z497 76),Z4837,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1530 93),Z6016,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z7532,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5126,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z6564,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7721,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5532,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2041,(R Z6868 u64 64),Z2041,Z2041⟩,Z2877⟩,⟨⟨(R u103 Z336 103),Z4702,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1395,Z5720,Z1395,Z1395⟩,⟨Z2225,Z7251,Z2225,Z2225⟩,Z3198⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4859,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1581 93),Z6120,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7550,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3531⟩,⟨⟨(R Z986 u84 84),Z5148,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,(R Z6628 u64 64),Z1837,Z1837⟩,⟨(R (R Z2680 u84 84) u124 124),Z7754,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4002,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5420,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1865,Z6723,Z1865,Z1865⟩,⟨Z2775,Z7804,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1225 24),Z5583,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u103 Z2065 103),Z7003,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u16 Z371 16),Z4800,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5784,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z7383,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3294⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4903,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z7606,Z2522,Z2522⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1120,Z5458,Z1120,Z1120⟩,⟨Z1945,Z6812,Z1945,Z1945⟩,⟨(R u103 Z2819 103),Z7835,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z284,Z4508,Z284,Z284⟩,⟨Z1327,Z5646,Z1327,Z1327⟩,⟨(R u106 Z2164 106),Z7086,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z455 u77 77),Z4821,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1501 29),Z5956,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z7515,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3323⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z5106,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1789,Z6516,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z7698,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4174,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z5498,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2009 103),Z6848,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u24 Z2850 24)⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨Z1368,Z5697,Z1368,Z1368⟩,⟨(R u106 Z2187 106),Z7155,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4843,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u93 Z1534 93),Z6032,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z7538 u64 64),Z2435,Z2435⟩,Z3412⟩,⟨⟨Z926,Z5132,Z926,Z926⟩,⟨Z1825,Z6580,Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z7732 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5538,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2047,Z6875,Z2047,Z2047⟩,(R Z2889 u88 88)⟩,⟨⟨(R u79 Z343 79),Z4716,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,Z5738,Z1407,Z1407⟩,⟨(R Z2237 u111 111),Z7278,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3208⟩,⟨⟨(R u79 Z550 79),Z4866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6192,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),Z7554,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R u20 Z992 20),Z5155,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1847,Z6648,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7769,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5429,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1869,Z6793,Z1869,Z1869⟩,⟨Z2781,Z7810,Z2781,Z2781⟩⟩,⟨⟨Z261,Z4450,Z261,Z261⟩,⟨(R u93 Z1281 93),Z5594,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2071,Z7016,Z2071,Z2071⟩,(R u60 Z3006 60)⟩,⟨⟨Z386,Z4804,Z386,Z386⟩,⟨(R u93 Z1484 93),Z5807,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2307 45),Z7492,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3304⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5091,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z7618,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5463,Z1140,Z1140⟩,⟨Z1962,(R Z6817 u64 64),Z1962,Z1962⟩,⟨(R u103 Z2823 103),(R Z7842 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z288,Z4520,Z288,Z288⟩,⟨Z1335,Z5657,Z1335,Z1335⟩,⟨(R u106 Z2171 106),Z7090,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4826,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z7519,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R u16 Z793 16),Z5113,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u103 Z1808 103),(R Z6532 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R Z7704 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,Z5510,Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z6854,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u24 Z2859 24)⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4606,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1381,Z5704,Z1381,Z1381⟩,⟨Z2198,(R Z7172 u64 64),Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,Z4848,Z512,Z512⟩,⟨Z1553,Z6064,Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z7542,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3425⟩,⟨⟨(R Z932 u84 84),Z5137,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1829,Z6596,Z1829,Z1829⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7740 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4376,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1210 24),Z5546,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2053 u39 39),(R Z6883 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z357,Z4754,Z357,Z357⟩,⟨Z1413,Z5745,Z1413,Z1413⟩,⟨Z2242,Z7309,Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z557 79),Z4872,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6212,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2510 113),(R Z7560 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5161,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1852,Z6664,Z1852,Z1852⟩,⟨Z2734,Z7777,Z2734,Z2734⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z5439,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z6800,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7820,Z2785,Z2785⟩⟩,⟨⟨Z268,Z4468,Z268,Z268⟩,⟨(R u93 Z1299 93),Z5603,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2075,(R Z7026 u64 64),Z2075,Z2075⟩,Z3038⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4811,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1489 93),Z5855,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z7496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5097,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u106 Z1749 106),Z6436,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2550 113),(R Z7626 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),Z5469,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,Z6834,Z1970,Z1970⟩,⟨(R u103 Z2832 103),(R Z7848 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z292,Z4538,Z292,Z292⟩,⟨Z1352,Z5662,Z1352,Z1352⟩,⟨(R u106 Z2177 106),(R Z7094 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4832,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u29 Z1510 29),Z6000,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7523,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5117,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z6548,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z7712,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5526,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6858,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2869⟩,⟨⟨(R u79 Z331 79),Z4676,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1385,Z5712,Z1385,Z1385⟩,⟨Z2214,Z7224,Z2214,Z2214⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4854,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1564 29),Z6084,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u111 111),Z7546,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3470⟩,⟨⟨Z962,Z5143,Z962,Z962⟩,⟨Z1833,Z6612,Z1833,Z1833⟩,⟨(R (R Z2676 u84 84) u124 124),Z7748,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3864⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4402,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5555,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u103 Z2057 103),Z6956,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u24 Z363 24),Z4758,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u60 Z1420 60),Z5757,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2269 106),Z7314,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3242⟩,⟨⟨(R u76 Z599 76),Z4890,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6272,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z7582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5179,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1856,Z6684,Z1856,Z1856⟩,⟨Z2754,Z7785,Z2754,Z2754⟩,Z3902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24779 ok24779)
