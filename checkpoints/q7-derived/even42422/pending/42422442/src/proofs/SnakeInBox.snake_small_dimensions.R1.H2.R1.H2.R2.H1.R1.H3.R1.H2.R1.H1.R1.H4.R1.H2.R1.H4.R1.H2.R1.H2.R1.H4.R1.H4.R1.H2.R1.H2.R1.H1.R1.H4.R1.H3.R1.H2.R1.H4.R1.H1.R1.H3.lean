import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s41704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 108863999754296) (lf 57349)) (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 11584834534455200006170) (lf 6641584558137745408030) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1777817) (lf 1098963531296833558) (lf 1777817) (lf 1777817))) (node (node (lf 11208417415) (lf 3457357) (lf 9076689904751377694788) (lf 11208417415)) (node (lf 10846892702916925472774) (lf 918839882200670272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307651620) (lf 864785696119324716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 698139315229851656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 138002668781648) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 810731500307120152) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 7895990173451506008088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486623812) (lf 747682759824424974) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248985273) (lf 17181016076) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335431) (lf 3326247) (lf 129756331606096) (lf 1335431)) (node (lf 846763051944411276) (lf 783720897659125804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 16845946950) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241189) (lf 1008918479804039244) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295801989) (lf 8265096202707324796972) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 130852286480432) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 3441023) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026184060971) (lf 918839886764146752) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436432455) (lf 1130512367248523272) (lf 5436432455) (lf 5436432455)) (node (lf 17248936145) (lf 138004547862632) (lf 17248936145) (lf 17248936145))) (node (node (lf 47830836371463) (lf 756690501989851164) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 8265105198911463276568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1071941932995690510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790460) (lf 101165002326036) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 8781397866791225835556) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1008900880973979692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 8265096195010743402526) (lf 12684992669) (lf 12684992669)) (node (lf 23623114840) (lf 2097307) (lf 23623114840) (lf 23623114840))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 954846693550620696) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027382921) (lf 8265105211006091182126) (lf 14027382921) (lf 14027382921)) (node (lf 7986798631) (lf 140754334187576) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 94567664214060) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 7526974227183351070744) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 698139315498287116) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 5534689829625983565832) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 918841536836894748) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 7895963154052764991516) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 891797948303196180) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 114359276273686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 9002839861568947552294) (lf 1543577607)) (node (lf 99517413531813) (lf 864790095440904244) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 7822230227550390878248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1130504672680280102) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3342697) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772000427) (lf 810734804009386014) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 8265105220901695832128) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 140754334285892) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801155093) (lf 116561319952468) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 7084306412609045069848) (lf 1482931) (lf 1482931)) (node (lf 16309199059) (lf 1130522263121756172) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 17180983304) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428896601853558792) (lf 810737553727979550) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 7527082315773431414812) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 135250937036836) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 17181376568) (lf 548871)) (node (lf 221195) (lf 864783498371137576) (lf 221195) (lf 221195)) (node (lf 1548443) (lf 7895963155152276619294) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643))) (node (node (lf 9740061028098481635332) (lf 3457359) (lf 1153040265016705092) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 954868679756505152) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 7527082324569524437036) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 107762541953072) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 3187075) (lf 2080497675) (lf 2080497675)) (node (lf 130303739125925) (lf 1008900884195442732) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 10402988040) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1130538760359821392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 7822230218754297856024) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 1130504671069667342) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134904) (lf 1153040261258608652) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1597579) (lf 3457325) (lf 135254426697816) (lf 1597579)) (node (lf 8117414155484147122316) (lf 864785690750451747) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532541) (lf 7527082316872943042590) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 14496784472) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778629) (lf 3211609) (lf 10268778629) (lf 10268778629)) (node (lf 31338833174537) (lf 1008922871206674499) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 7822230230848925761582) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 882806692436803640) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 98966985793588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049810471) (lf 954875280852942924) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399631) (lf 137997836943368) (lf 5436399631) (lf 5436399631)) (node (lf 15973843152) (lf 135250333057128) (lf 15973843152) (lf 15973843152))) (node (node (lf 87421443301523) (lf 878296495806578716) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 6641539521041959993372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254355) (lf 698140415546802196) (lf 65426915254355) (lf 65426915254355)) (node (lf 25636552766) (lf 134150351650836) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 882795691481890852) (lf 10000343173)) (node (lf 352291) (lf 864786796906020910) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 7084324435803647606824) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 828752501791981604) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 756690508969213980) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564237449) (lf 8265006135112823734324) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 972885282054144068) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 98965710602275) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260750) (lf 6198817661073102192664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432081) (lf 10403020812) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 82472499068936) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 963859940924637212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 7084324429206577840156) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068487) (lf 972862741596012564) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 135249997512726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 108858631045168) (lf 2617368583)) (node (lf 125906229469349) (lf 918833290969448500) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047669808) (lf 7822284270745919422504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942147) (lf 1130512369261789222) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3244397) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 963857191340261406) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 8265105231896812109908) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 108862053875782) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 123154966773827) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1990835) (lf 8264898033328603856920) (lf 1990835) (lf 1990835)) (node (lf 16309182611) (lf 1130533258238197772) (lf 16309182611) (lf 16309182611)) (node (lf 2023667) (lf 1098953083654111240) (lf 2023667) (lf 2023667))) (node (node (lf 119307280507029) (lf 878307491057238046) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622761) (lf 7527136358968959959068) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 882790749182656534) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 11140923430) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 954855490918711336) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 2056240) (lf 1827027) (lf 1827027))) (node (node (lf 1188972293469052934) (lf 3195219) (lf 140751447851088) (lf 1188972293469052934)) (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565911115702338) (lf 7527136367765052981292) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852597349) (lf 114359611818032) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 846771849111306380) (lf 954858788178526254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 138003205652568) (lf 909415) (lf 909415))) (node (node (lf 7822230218758660702340) (lf 954852741401444376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 7822284261949826400280) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130512367651176462) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753864687800) (lf 114358739402766) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 1089541) (lf 3506479) (lf 2097256) (lf 1089541)) (node (lf 1288063580369010710) (lf 918828887084204067) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4094009373) (lf 7527136360068471586846) (lf 4094009373) (lf 4094009373)) (node (lf 1008927826794610844) (lf 2056296) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 11342585993) (lf 3359067) (lf 11342585993) (lf 11342585993)) (node (lf 26940786647049) (lf 702645114417414168) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909063) (lf 7822284274044454305838) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 1130517868027969592) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697043081) (lf 85771571191836) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943850287122169894) (lf 1008922874427998292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449665551) (lf 1130534357481406472) (lf 7449665551) (lf 7449665551)) (node (lf 7852679251) (lf 1130534364192292972) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671562903) (lf 810737553593761820) (lf 10671562903) (lf 10671562903)) (node (lf 16577405095) (lf 7895918118056491204636) (lf 16577405095) (lf 16577405095)) (node (lf 65426915254295) (lf 747682760227078164) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105537) (lf 6789140490831622602772) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 140748494602276) (lf 11074117765)) (node (lf 1400995) (lf 918829986596020270) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 8264916056523206393896) (lf 516127) (lf 516127)) (node (lf 141302345441489) (lf 972867689868099620) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 24740957888517) (lf 3260771) (lf 24740957888517) (lf 24740957888517)) (node (lf 92919873962120) (lf 864776900026302492) (lf 92919873962120) (lf 92919873962120)) (node (lf 114362498449544) (lf 7896161325630509187124) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720617126) (lf 1062957274601717828) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 105562780467235) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 85221546786828) (lf 15101206673) (lf 15101206673)) (node (lf 16443662517) (lf 91268592222216) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 1008892084880957468) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 8264916049926136627228) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 1130533258775068692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 140751447654448) (lf 4765048839)) (node (lf 125905692565637) (lf 963869282075574307) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 7896125290236420390952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130522264866586662) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 810740301567524904) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 137999849668635) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 1071965573368102982) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626131) (lf 711652306357305368) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 7527046284777389129752) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1130537656284774412) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 90169349013516) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007061) (lf 954849988058832926) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416524441) (lf 7822338307344378200092) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1130512368188047382) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 13153894448) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 130855172161606) (lf 1335429)) (node (lf 1279055281468424212) (lf 1008898686447255592) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1400987) (lf 8264916051025648255006) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 13154607172) (lf 1728715) (lf 1728715))) (node (node (lf 9731907719) (lf 3391829) (lf 9731907719) (lf 9731907719)) (node (lf 1384489) (lf 954875284275494988) (lf 1384489) (lf 1384489)) (node (lf 14295867589) (lf 7822338316140471222316) (lf 14295867589) (lf 14295867589)) (node (lf 7315693637) (lf 10402725936) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763625100) (lf 918833289694380084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1130537661385048152) (lf 16040911023) (lf 16040911023))) (node (node (lf 17044108140563) (lf 1008913529116033048) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 7896125281440327368728) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 85221681463310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25502318700) (lf 6789077440436839301140) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 747687701318516772) (lf 4630585349)) (node (lf 855771350710796430) (lf 954857684640038947) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 7822338308443889827870) (lf 12953559213) (lf 12953559213)) (node (lf 123160269340830) (lf 16846274670) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 57727112224777) (lf 783709907710230552) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027382981) (lf 7896125293534955274286) (lf 14027382981) (lf 14027382981)) (node (lf 7986864231) (lf 1071957876786708536) (lf 7986864231) (lf 7986864231))) (node (node (lf 114358941237388) (lf 107212988088350) (lf 114358941237388) (lf 114358941237388)) (node (lf 131403384971431) (lf 6346382606463792283672) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262753647902734) (lf 1130538755527983112) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577896691) (lf 1108016360619688046) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 864776894858919964) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270038) (lf 6641584557038233780252) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65426780905495) (lf 828747553519894548) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 7969930269934786052116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 828753594659766310) (lf 13221798021)) (node (lf 55528894308389) (lf 1008901984982138926) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564847) (lf 7895990182247599030312) (lf 1564847) (lf 1564847)) (node (lf 1153045214564909264) (lf 1098968479434702884) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154485291) (lf 1008892088102420508) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 7896125303430559924288) (lf 630859) (lf 630859)) (node (lf 1621353597059760168) (lf 1098986071620747332) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 29139004465171) (lf 112159850332195) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369121227842879528) (lf 8264852997332330070040) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7718232147) (lf 882790748511567884) (lf 7718232147) (lf 7718232147)) (node (lf 16443416757) (lf 114358336749576) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 774706001822973982) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581241) (lf 7822203199355556839452) (lf 1581241) (lf 1581241)) (node (lf 9076798001593970114710) (lf 140754333892628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 7305793459875714990136) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 1008905283517022260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 8265105207707556298792) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 1130533259983028262) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3277173) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416805) (lf 963862688898400296) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 138005219033115) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 140754334302278) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339658901) (lf 774702703288090648) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1130485979371716622) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249001689) (lf 9396092940) (lf 17249001689) (lf 17249001689))) (node (node (lf 972878684850667668) (lf 1008913529518686238) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 8265096193911231774748) (lf 516123) (lf 516123)) (node (lf 14564368537) (lf 137998776467478) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 16375513136) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 118759604551736) (lf 155653)) (node (lf 237595) (lf 810740295393411107) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 7084306415907579953182) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1130537656955863062) (lf 680011) (lf 680011))) (node (node (lf 13355901063) (lf 3490125) (lf 936856481612562500) (lf 13355901063)) (node (lf 10847144907794660253730) (lf 918841539252813888) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1614019) (lf 7895990184446622285868) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1107976778201088038) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 918828891647868972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 1130484879457419272) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1071971070926241872) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 864774695634100248) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544182333624451366932) (lf 1130494775464869902) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443449529) (lf 936825693676109836) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1597575) (lf 3457321) (lf 130855843250256) (lf 1597575)) (node (lf 990878240020267148) (lf 878297596391964716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 7895990176750040891422) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 13959913552) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92918464454789) (lf 3408215) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061863) (lf 963886879429279828) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 8265105209906579554348) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 138004682096688) (lf 16443613413) (lf 16443613413))) (node (node (lf 783705509597364358) (lf 3473791) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 954868683783176256) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747531) (lf 1130517864806744072) (lf 7449747531) (lf 7449747531)) (node (lf 17248919761) (lf 130852286480488) (lf 17248919761) (lf 17248919761))) (node (node (lf 84023517438318590189256710) (lf 756694358065217564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 6198817663272125448220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1130534357884059662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986864191) (lf 114359142055956) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 1335331) (lf 1008913530458210348) (lf 1335331) (lf 1335331)) (node (lf 864795044384964764) (lf 8265105202209998159902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 23623114832) (lf 2097403) (lf 23623114832) (lf 23623114832))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 89462576903014139050622984) (lf 963853892805378072) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564253833) (lf 7527136372163099492404) (lf 14564253833) (lf 14564253833)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 107213927612460) (lf 3422724115) (lf 3422724115)) (node (lf 855780147877691534) (lf 7822122132363240767512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712333) (lf 1130484879725854732) (lf 1712333) (lf 1712333)) (node (lf 7852679253) (lf 81372987424776) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532423) (lf 954852741669879836) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542185) (lf 8264898035527627112476) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 1130512368053829652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 118757322850326) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1153035864956862502) (lf 2617319431)) (node (lf 95119098552453) (lf 864790088998453300) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568176) (lf 7896017203845363302440) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 882796796832153638) (lf 843843) (lf 843843))) (node (node (lf 112710479093899) (lf 3457387) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452171) (lf 864777999537930270) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 7896161338824648720460) (lf 15772246155) (lf 15772246155)) (node (lf 13355938164705535279146) (lf 936857584546742342) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 29139004465157) (lf 117657408552995) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 7527028270378879615000) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 85221547245580) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 738665108900970504) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573028832560971784) (lf 810734798842003486) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288703129) (lf 7822230220953321111580) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 85222217875478) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 17181212708) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 108864805060676) (lf 548875)) (node (lf 1286299) (lf 918826693899681832) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 8264898036627138740254) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635))) (node (node (lf 1188963496369373188) (lf 3539279) (lf 936857581124190278) (lf 1188963496369373188)) (node (lf 96218610196615) (lf 954870336271843392) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 138001863180336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497671) (lf 3219847) (lf 2080497671) (lf 2080497671)) (node (lf 103915460010125) (lf 810743600102408238) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 16845438984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 140751448268880) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 918823944382414872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 7896017195049270280216) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153056760913395896) (lf 90169483231246) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1335443) (lf 3506477) (lf 17181638744) (lf 1335443)) (node (lf 1302559) (lf 864785697394393132) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7822230222052832739358) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 16846094424) (lf 14832804045) (lf 14832804045))) (node (node (lf 11342520453) (lf 3227993) (lf 11342520453) (lf 11342520453)) (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912925767) (lf 7896017207143898185774) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 89620399390744) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049810447) (lf 963882480107700300) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747471) (lf 1062934733338279944) (lf 7449747471) (lf 7449747471)) (node (lf 17181819088) (lf 138005219033192) (lf 17181819088) (lf 17181819088))) (node (node (lf 10268893331) (lf 783715955829489692) (lf 10268893331) (lf 10268893331)) (node (lf 12416606375) (lf 7084261378811794538524) (lf 12416606375) (lf 12416606375)) (node (lf 48934106587159) (lf 1130485979774369812) (lf 48934106587159) (lf 48934106587159)) (node (lf 25636487230) (lf 135249863294996) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 891802890870849572) (lf 11074084997)) (node (lf 417827) (lf 864786790463569966) (lf 417827) (lf 417827)) (node (lf 532543) (lf 7527046293573482151976) (lf 532543) (lf 532543)) (node (lf 123709890961617) (lf 882795697320525860) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 774704907478728732) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564335753) (lf 7822338320538517733428) (lf 14564335753) (lf 14564335753)) (node (lf 16577781959) (lf 1130522266879852612) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 98966986424372) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664227982) (lf 6346391613663047041048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843409) (lf 738675560435449868) (lf 1843409) (lf 1843409)) (node (lf 7852433461) (lf 6789077433839769534472) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 963856087936163868) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 7527046286976412385308) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 1130522263658627092) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 7305739397988488773654) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 140750776483888) (lf 4764852231)) (node (lf 125905424130181) (lf 918833285130903604) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187618913452080) (lf 7896071247040891846696) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 548899) (lf 936839992360697894) (lf 548899) (lf 548899))) (node (node (lf 112709673787525) (lf 3309933) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 1008893187614048286) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 137997836312584) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 138001997692998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657363) (lf 123158389719136) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 6420241640352802766872) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1071941932861472780) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 140746615554056) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 918821190502998046) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 7822284264148849655836) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 1130511268676403222) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 135251071254566) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 135253084520516) (lf 1106053)) (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 7527046288075924013086) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 12349300792) (lf 1827019) (lf 1827019))) (node (node (lf 1188972293469052932) (lf 3293523) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745419399) (lf 1008911876090257472) (lf 11745419399) (lf 11745419399)) (node (lf 11953940561512599404548) (lf 7822284272944942678060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 138002668585008) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 3441021) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 963865987433283630) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629901) (lf 85221278351368) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 1130533263338471512) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957683957892) (lf 954846689523949592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 7896071238244798824472) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 936833944174329870) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 130851414065166) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3178801) (lf 135255768875116) (lf 872488965)) (node (lf 1288063580369010702) (lf 918828892922937388) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 499757) (lf 7822284265248361283614) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 15838961772) (lf 15101321431) (lf 15101321431))) (node (node (lf 11342651529) (lf 3391835) (lf 11342651529) (lf 11342651529)) (node (lf 57727649128485) (lf 711652313672171544) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430036103) (lf 7896071250339426730030) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 1130522266074546232) (lf 7986815079) (lf 7986815079))) (node (node (lf 79724123619464) (lf 107212853870620) (lf 79724123619464) (lf 79724123619464)) (node (lf 91277957943850287122169870) (lf 1008923973939626070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1504262754050588742) (lf 1098963530357309448) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852679219) (lf 1130537662727225452) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171548823) (lf 810733699330375708) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577257623) (lf 8264852999531353325596) (lf 16577257623) (lf 16577257623)) (node (lf 65426781003847) (lf 1130494775867523092) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248821441) (lf 738671709728833556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 828752498369429540) (lf 13221601413)) (node (lf 1466531) (lf 918841538044854318) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 6641611585233067819048) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764496) (lf 90170356203556) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143932933) (lf 3309923) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166412513416) (lf 918820095554846748) (lf 101166412513416) (lf 101166412513416)) (node (lf 118760544960648) (lf 8265096207105371308084) (lf 118760544960648) (lf 118760544960648)) (node (lf 197919140266084) (lf 1130533261996294212) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7748434236364146507923) (lf 105564056191040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 7526983234382605828120) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 137998104920076) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 9127198728) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 1008913529384468508) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515701) (lf 6641611578635998052380) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061571222) (lf 1071941933398343700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 11006246948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 130849266532400) (lf 9597689991)) (node (lf 125906229436549) (lf 963869287243235380) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 8265060171711282511912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 91269867831334) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3178869) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964941) (lf 864783497096069160) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 138001057775643) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 1130534361642156102) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 734173610880778264) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864371) (lf 7822194189957278826520) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1107970729880502284) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001717) (lf 9395634188) (lf 17249001717) (lf 17249001717))) (node (node (lf 119309428007049) (lf 954870333990141982) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 7896125283639350624284) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 936833944711200790) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 13959299120) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 135253218738246) (lf 1597573)) (node (lf 1279055281468424204) (lf 1008898681950724136) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2056363) (lf 6641611579735509680158) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 16845930564) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325703) (lf 3424597) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 963882476215304227) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369609413) (lf 7896125292435443646508) (lf 15369609413) (lf 15369609413)) (node (lf 7315693605) (lf 16845176880) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 954862086713409588) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 882790748243132424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1130538760896692312) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140551) (lf 734173611149213724) (lf 17044108140551) (lf 17044108140551)) (node (lf 103915996881045) (lf 8265060162915189489688) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 137998239596558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 208914994790460) (lf 7969669061156398088212) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 6789149506826970382372) (lf 1409392645)) (node (lf 999886538786652302) (lf 954857684640227372) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 7896125284738862252062) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 16846323828) (lf 1843297) (lf 1843297))) (node (node (lf 5033271307) (lf 3539291) (lf 5033271307) (lf 5033271307)) (node (lf 31339370061833) (lf 810731505474502680) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564253893) (lf 8265060175009817395246) (lf 14564253893) (lf 14564253893)) (node (lf 7449927751) (lf 1130534360702631992) (lf 7449927751) (lf 7449927751))) (node (node (lf 114358941237384) (lf 92369916657704) (lf 114358941237384) (lf 114358941237384)) (node (lf 131403384971407) (lf 6420169582758764707864) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 140754333794312) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1130538762373087342) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546515) (lf 878307490923020316) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675349635222) (lf 7084306414808068325404) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12618104419557713788998) (lf 1130504671472320532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195139) (lf 1153055654958497812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 91266444820518) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 1008901980485607470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 8264925063722461151272) (lf 1564831) (lf 1564831)) (node (lf 1153045214430691536) (lf 1107975678689460260) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 86321394720907) (lf 3228009) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 756691608480841758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876619) (lf 8265060184905422045248) (lf 876619) (lf 876619)) (node (lf 197919140266024) (lf 1130537660042870852) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 46731190509587) (lf 112159850332227) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 6346436649659320827928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839151123) (lf 891797947766325260) (lf 5839151123) (lf 5839151123)) (node (lf 134705544077493) (lf 118756383326216) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945329673) (lf 878296495940796446) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 16845553686) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 118758262374436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 936849884542795832) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 1008905279020490804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1071947981182058534) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3309941) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 1008898685172187176) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386436) (lf 698134917183275016) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726093) (lf 1130522267685158992) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525703317) (lf 783709901133471768) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864357) (lf 7084333434206809341976) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001657) (lf 129751768203276) (lf 17249001657) (lf 17249001657))) (node (node (lf 7969822186296669536392) (lf 774711505823563816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 8265105201110486532124) (lf 417835) (lf 417835)) (node (lf 14564368537) (lf 1130533258909286422) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 16509747248) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 12348883000) (lf 286725)) (node (lf 253979) (lf 810740302842593320) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 7527028273677414498334) (lf 1548467) (lf 1548467)) (node (lf 190221015138330) (lf 1130538756467507222) (lf 190221015138330) (lf 190221015138330))) (node (node (lf 13356032135) (lf 3359055) (lf 1153035866970128452) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 954868679756480547) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 140754334040102) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582788) (lf 3342711) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238057828838834188) (lf 954857688666898476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1130485978969063432) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 864780748853870616) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 85221681004558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248755897) (lf 7969930265536739541004) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1204363) (lf 3162411) (lf 135253889826896) (lf 1204363)) (node (lf 990895282651873428) (lf 810742501865848876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 8264925058224903012382) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 16846028880) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 26940786663433) (lf 963886874261880899) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 7084360467899201519662) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 138005084799024) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3506559) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026184060967) (lf 963875883037933632) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432399) (lf 1130522262853320712) (lf 5436432399) (lf 5436432399)) (node (lf 140753462198480) (lf 138004682096744) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10256777027746147745798) (lf 878294296783290396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1107970730014720014) (lf 1761367) (lf 1761367)) (node (lf 25636552814) (lf 118757188632596) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 1153012775078117412) (lf 4630814725)) (node (lf 303139) (lf 810743593928343587) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 6420241649148895789096) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 747687708499165220) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 101716168335525) (lf 1008889889079164952) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564335813) (lf 7822284277342989189172) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 936856485035114564) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422740499) (lf 95668451541038) (lf 3422740499) (lf 3422740499)) (node (lf 1071961176664260774) (lf 7895909108658213191704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432081) (lf 698140415009931276) (lf 14027432081) (lf 14027432081)) (node (lf 7852679221) (lf 6789068426640514777096) (lf 7852679221) (lf 7852679221))) (node (node (lf 14429708439) (lf 954848888547205148) (lf 14429708439) (lf 14429708439)) (node (lf 35737953542169) (lf 6420241642551826022428) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164807) (lf 936833944576983060) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 10067181590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 936849882931986480) (lf 4764803079)) (node (lf 125905692598437) (lf 878307492533633076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 8264952085320225423400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1130511269750145062) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 15772016811) (lf 918821195066474526) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 8265096220299510841420) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1130517868967493702) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 117657408553027) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 7822176175558769311768) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 137998105378828) (lf 16309215443) (lf 16309215443)) (node (lf 1684411689229664342) (lf 747672308155727880) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 84122774184073) (lf 864780749256523806) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 7896017197248293535772) (lf 12953526453) (lf 12953526453)) (node (lf 1549287205854937112) (lf 137998776008726) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3326221) (lf 11140464678) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 114362363281476) (lf 286739)) (node (lf 1302683) (lf 918841537642201128) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 6420241643651337650206) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 393243) (lf 2056413) (lf 2056413))) (node (node (lf 1188972292462395396) (lf 3244369) (lf 1153035867104346182) (lf 1188972292462395396)) (node (lf 127005338443943) (lf 963875879145439267) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 7896017206044386557996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 108862053597232) (lf 1876069) (lf 1876069))) (node (node (lf 3154370575) (lf 3375485) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884133) (lf 864786795630952494) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 738675560167014408) (lf 130306960629957) (lf 130306960629957)) (node (lf 909419) (lf 140754334384208) (lf 909419) (lf 909419))) (node (node (lf 7822122132367603810436) (lf 918817891968114712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1130511268139532302) (lf 134704738771141) (lf 134704738771141)) (node (lf 135256306548920) (lf 101164599672846) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597587) (lf 3359023) (lf 15972810856) (lf 1597587)) (node (lf 34636696838159) (lf 864785690951942188) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 851995) (lf 14832803997) (lf 14832803997))) (node (node (lf 92919001391241) (lf 3277145) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 1008923970718318659) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052807) (lf 8264952088618760306734) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 891813891691561016) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059469) (lf 83572547936280) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049777679) (lf 1008918476381487180) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 1130533257969762312) (lf 7449698375) (lf 7449698375)) (node (lf 17181802704) (lf 17181925480) (lf 17181802704) (lf 17181802704))) (node (node (lf 118207768879251) (lf 783712101566103580) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308711) (lf 7526983236581629083676) (lf 12819308711) (lf 12819308711)) (node (lf 65426915254343) (lf 10403086356) (lf 65426915254343) (lf 65426915254343)) (node (lf 210014640652350) (lf 17181081620) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221568645) (lf 3326265) (lf 90166933192740) (lf 13221568645)) (node (lf 1351843) (lf 878307492130979886) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 7822194198753371848744) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 891802896575283236) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957888523) (lf 3195235) (lf 24740957888523) (lf 24740957888523)) (node (lf 828755251310133384) (lf 783712106733486108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118761216065732) (lf 7896125296833490157620) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577781927) (lf 107762542248004) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 98965710725172) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 6420178589958019465240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 747682759690207244) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 7969669054559328321544) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 7822194192156302082076) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 85222084116500) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 7969822184643240591382) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 114356189265968) (lf 2617434119)) (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 8265006128515753967656) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1130517866820010022) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 774711504548495400) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 137998641618964) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1062958374113345606) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1130534357749841932) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 7969822176946659196936) (lf 2023655) (lf 2023655))) (node (node (lf 101715094446217) (lf 918841536971112478) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 15101272279) (lf 891795194289283094) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 17181229094) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 17181474884) (lf 1138821)) (node (lf 10478020865789331144716) (lf 963862690173468712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 7822194193255813709854) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 16845832248) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432583) (lf 3342675) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503581351) (lf 1008913531800387648) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 7896071249239915102252) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 118757658394672) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 1008901983707070510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 137997836484616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 1071975468972752984) (lf 909359) (lf 909359))) (node (node (lf 7822230220957885309060) (lf 963853888912908312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 8265006119719660945432) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 972862741193359374) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 135249460641806) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 135255903092846) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 918828887084392492) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499741) (lf 7896071241543333707806) (lf 499741) (lf 499741)) (node (lf 15101321375) (lf 16846258284) (lf 15101321375) (lf 15101321375))) (node (node (lf 6198790635083801870468) (lf 3440987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 756688309945958424) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 8265006131814288850990) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 138001058168888) (lf 7047274567) (lf 7047274567))) (node (node (lf 936828446616682632) (lf 89620802043934) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91277957943849737030778894) (lf 5829873772398985314328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1504246260973486094) (lf 1130537656016338952) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986896979) (lf 140754334613612) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268893319) (lf 878300893853155356) (lf 10268893319) (lf 10268893319)) (node (lf 855785096216887446) (lf 6346436651858344083484) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 47834326425623) (lf 85222083657748) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 6789149498030877360148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 891802893152731172) (lf 11074183301)) (node (lf 1351717) (lf 963865983540813870) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7527055300772736909352) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1062939682415673380) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166412497032) (lf 954848892573876252) (lf 101166412497032) (lf 101166412497032)) (node (lf 118761216065672) (lf 8265105214304626065460) (lf 118761216065672) (lf 118761216065672)) (node (lf 1621353597059760168) (lf 1071964473856475204) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1220629) (lf 105562780491840) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 7822131139562495524888) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 828747552983023628) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 101164197019656) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945346057) (lf 756694358199435294) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 9076770979996205891734) (lf 1130534358286712852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 101166076067876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 134148204068912) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 963869282075697204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 7896161319033439420456) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 137999850209318) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3195253) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 918826692624613416) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 138001863180315) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 1098987171132375110) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283283) (lf 711652308504789016) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 7895981166252251250712) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 140754333827084) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896665) (lf 101164465455116) (lf 16577896665) (lf 16577896665))) (node (node (lf 828746454143238280) (lf 963857187447791646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499739) (lf 8265060165114212745244) (lf 499739) (lf 499739)) (node (lf 15101272277) (lf 1130522263792844822) (lf 15101272277) (lf 15101272277)) (node (lf 3424537) (lf 852016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 118761215164496) (lf 1138823)) (node (lf 103914386137229) (lf 1008913530189774888) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056347) (lf 7084333437505344225310) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 13288128539) (lf 1728667) (lf 1728667))) (node (node (lf 10268778631) (lf 3473749) (lf 10268778631) (lf 10268778631)) (node (lf 31338833174565) (lf 963882476215304259) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758931077) (lf 8265060173910305767468) (lf 13758931077) (lf 13758931077)) (node (lf 7852564549) (lf 129752774836272) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189349415) (lf 963869285968166964) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936173) (lf 140754334449752) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830836387863) (lf 711654507528044572) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7896161310237346398232) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1062934733740933134) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25502318652) (lf 90169885884436) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 7305658340891777351716) (lf 2483134469)) (node (lf 999903581552459926) (lf 963864884029186092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 8265060166213724373022) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 16510050422) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 57728186064937) (lf 864774701003046936) (lf 57728186064937) (lf 57728186064937)) (node (lf 13356277897) (lf 7896161322331974303790) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 1130537659237564472) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358941221000) (lf 107213659177000) (lf 114358941221000) (lf 114358941221000)) (node (lf 105015105872015) (lf 6641530511643681980440) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 698136016963354636) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 140754334629998) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 918823944650850332) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974287171734) (lf 7527028272577902870556) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12617969311018801217558) (lf 882790749048438804) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3219847) (lf 101165136543766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1098969576328527910) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 91269867372582) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3260777) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 774706006990356510) (lf 11745468587) (lf 11745468587)) (node (lf 614411) (lf 7896161332227578953792) (lf 614411) (lf 614411)) (node (lf 197919140249640) (lf 1107993270875504708) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 29139004497941) (lf 112163273441356) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 6420223625954293252120) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 936833944040112140) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1103514964915290292) (lf 9127657480) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 783713199668355102) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515689) (lf 8264925057125391384604) (lf 1515689) (lf 1515689)) (node (lf 53332287348821) (lf 738675561106538518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 11006705700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 1153035866164822072) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547))) (node (node (lf 7526974222789667537028) (lf 3162487) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 783720902826508332) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 1130480481410842632) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726061) (lf 114356189265947) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 783709902542848024) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 7527055291976643887128) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 16845488142) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577667257) (lf 130851279847436) (lf 16577667257) (lf 16577667257))) (node (node (lf 972878684850667656) (lf 878296496611885096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417819) (lf 6346436652957855711262) (lf 417819) (lf 417819)) (node (lf 1843417) (lf 1071941933532561430) (lf 1843417) (lf 1843417)) (node (lf 3473693) (lf 2097200) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 135252279214136) (lf 548869)) (node (lf 221203) (lf 810740296400142376) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 7822176178857304195102) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3408207) (lf 8781623064364780814404) (lf 1122313)) (node (lf 10847144904496058220550) (lf 954868685058244672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 7084360466799689891884) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 138001057775664) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 963864887921655852) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 9127026696) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1130537660848177232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 864774695835664408) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593222676) (lf 7527082313574408159256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 137998239137806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753999134936) (lf 8707800028486463782924) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 1335435) (lf 3391789) (lf 17181573200) (lf 1335435)) (node (lf 990895282651873420) (lf 810742495423397932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 7084360459103108497438) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 14496235547) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325701) (lf 3178841) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 1008922875703066708) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 7527082325669036064814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 138005219033136) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908614) (lf 3539327) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060943) (lf 1008911879311720512) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747527) (lf 85221278810120) (lf 7449747527) (lf 7449747527)) (node (lf 17181819116) (lf 138005084799080) (lf 17181819116) (lf 17181819116))) (node (node (lf 10256777031044682629126) (lf 774708756574732316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1130538755930636302) (lf 48934106587207) (lf 48934106587207)) (node (lf 210014640652350) (lf 129752305074196) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 828752495148138532) (lf 9463472261)) (node (lf 319523) (lf 864786790262095907) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 6641602578033813061672) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 90170355744804) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 92919941079177) (lf 711654512695427100) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027366537) (lf 7896071253637961613364) (lf 14027366537) (lf 14027366537)) (node (lf 16040911047) (lf 1130517868833275972) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570224147) (lf 107214061830190) (lf 5570224147) (lf 5570224147)) (node (lf 1071952929991475342) (lf 8264843990133075312664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 1130485979237498892) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 7969660047360073564168) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 6641602571436743295004) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 1130517865612050452) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 130851950936086) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 101162049536048) (lf 1543626759)) (node (lf 99517145063557) (lf 918833285130780707) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 7527136365566029725736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876611) (lf 891803996086911014) (lf 876611) (lf 876611))) (node (node (lf 86321394720901) (lf 3195245) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 954849992085504030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 972886381565771846) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 123154966773795) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 7895963151853741735960) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 1062934733606715404) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 74773770403848) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 864777994370547742) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 8264952078723155656732) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564384981) (lf 1130504671606538262) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 101166210285606) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 118760409858116) (lf 548883)) (node (lf 1269907) (lf 954855485616750627) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1269808) (lf 1810587) (lf 1810587))) (node (node (lf 9740061028098481635332) (lf 3162451) (lf 1107999865462128720) (lf 9740061028098481635332)) (node (lf 11342766215) (lf 963875879145463872) (lf 11342766215) (lf 11342766215)) (node (lf 46734412128261) (lf 8264952087519248678956) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 138001997414448) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 918829991159496750) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 747682759421771784) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 118757658525784) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230220957885309074) (lf 918841536568459288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 7527136356769936703512) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 891797947900542990) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753998905528) (lf 108861181181966) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 16509747304) (lf 7158066364012550996100)) (node (lf 1288046537603203086) (lf 878307491996762156) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 499765) (lf 8264952079822667284510) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 1269864) (lf 14832738461) (lf 14832738461))) (node (node (lf 10268844169) (lf 3293529) (lf 10268844169) (lf 10268844169)) (node (lf 31339370061861) (lf 1008923977362178134) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736550504384708614) (lf 7527136368864564609070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1130512370469748792) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 107212585435160) (lf 114908697059465) (lf 114908697059465)) (node (lf 91276186993368266130636814) (lf 963886878154211412) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449698319) (lf 1071941932593037320) (lf 7449698319) (lf 7449698319)) (node (lf 7986913395) (lf 1071986464089030764) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 878297595318222876) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416508055) (lf 7822131141761518780444) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 738675560972320788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105569) (lf 6125057704176870785044) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1071946878650023972) (lf 10000375941)) (node (lf 1368227) (lf 918829986595848227) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 7895981175048344272936) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 1130512369127571492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932939) (lf 3228003) (lf 42333143932939) (lf 42333143932939)) (node (lf 101166412513444) (lf 810733704497758236) (lf 101166412513444) (lf 101166412513444)) (node (lf 972891882010476680) (lf 8265060178308352278580) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15503777959) (lf 138001863475268) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 107214464483380) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 6641539518842936737816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712273) (lf 1130494775330652172) (lf 1712273) (lf 1712273)) (node (lf 16443662549) (lf 90169080578056) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 1008895937198424092) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622761) (lf 7895981168451274506268) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 137998642249748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 7305793441184017317910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 1062963868517138480) (lf 4764917767)) (node (lf 125906229502117) (lf 954862082686738484) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 7822338313941447966760) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 972868789379727398) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416811) (lf 783718703803252776) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 137998775836694) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1130533262130511942) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235091) (lf 702645109250031640) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 7084324427007554584600) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 1098963530625744908) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023639) (lf 1153035862943596552) (lf 2023639) (lf 2023639))) (node (node (lf 119307280490633) (lf 954852741804097566) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 1777879) (lf 891797948437413910) (lf 1777879) (lf 1777879)) (node (lf 3277079) (lf 12348489776) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 114362497499206) (lf 1204357)) (node (lf 1279038238836817932) (lf 1008898681950502947) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2056371) (lf 7895981169550786134046) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 13153894427) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 954875276826345539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 8265006130714777223212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 138003205521456) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 864790094165835828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 1130534362850115672) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 1008889885857701912) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7822338305145354944536) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130522263255973902) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852630077) (lf 82473304375316) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 135256305746036) (lf 2483101701)) (node (lf 105014031999119) (lf 918841537910636588) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 8265006123018195828766) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 15973179502) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 57728185999397) (lf 774702708455473176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 7822338317239982850094) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1130533261190987832) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 86871082819614) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 96218744414351) (lf 6198808653873847435288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262754050588686) (lf 1107970729612066824) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986896947) (lf 1130537662861443182) (lf 7986896947) (lf 7986896947))) (node (node (lf 118207768879239) (lf 864780749122306076) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989974287270054) (lf 6420223628153316507676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65426781003799) (lf 137998641790996) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 7969822183543728963604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 1071946878650482724) (lf 13221666949)) (node (lf 29140078370853) (lf 1008901980485435427) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 7822203205952626606120) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 1071946881670430756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887652997285959254020) (lf 3178857) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1400875) (lf 963856091828633628) (lf 1400875) (lf 1400875)) (node (lf 118761216049288) (lf 7822338327135587500096) (lf 118761216049288) (lf 118761216049288)) (node (lf 1621353597059760168) (lf 1130534361507938372) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 15944596496403) (lf 107215269789760) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681343016) (lf 7895918115857467949080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7718215763) (lf 1130504670935449612) (lf 7718215763) (lf 7718215763)) (node (lf 16443547829) (lf 107761266884616) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846103) (lf 774708756708950046) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526425) (lf 7527055294175667142684) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002144061472918) (lf 1130537656821645332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 108862657576996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 17180721200) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 1008905279020367907) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 8265096200508301541416) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 1062940781927301158) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3228021) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 954855489643642920) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 138005084799003) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 1130537660177088582) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657349) (lf 756694357796782104) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987412501) (lf 8264916047727113371672) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 698140415144149006) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896633) (lf 114358605185036) (lf 16577896633) (lf 16577896633))) (node (node (lf 972861642219094152) (lf 1008893184392585246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 7896161312436369653788) (lf 516147) (lf 516147)) (node (lf 1777877) (lf 85222218334230) (lf 1777877) (lf 1777877)) (node (lf 3375389) (lf 15838576688) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 13959495760) (lf 1204359)) (node (lf 121506572181645) (lf 783720904101576748) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 7527055295275178770462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 13288824902) (lf 2056395) (lf 2056395))) (node (node (lf 11342520455) (lf 3539285) (lf 11342520455) (lf 11342520455)) (node (lf 22542605918217) (lf 1008918473160097859) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369674949) (lf 7896161321232462676012) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 138004547862576) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 3408255) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 1008905282241953844) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 891797947497889800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 129752774836328) (lf 16040960209) (lf 16040960209))) (node (node (lf 47830836371475) (lf 878288799225069596) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 8265096191712208519192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1130533258372415502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25502253116) (lf 9932505108) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 747687705076613156) (lf 4630618117)) (node (lf 999903581552459918) (lf 1008900880973791267) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 7896161313535881281566) (lf 12685058205) (lf 12685058205)) (node (lf 193520556769360) (lf 16846340214) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 5033287691) (lf 3375457) (lf 5033287691) (lf 5033287691)) (node (lf 57727649128457) (lf 918817896531591192) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564335815) (lf 8265096203806836424750) (lf 14564335815) (lf 14564335815)) (node (lf 7986798663) (lf 1130538758749208632) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 94568939913260) (lf 1204243) (lf 1204243)) (node (lf 131404458746023) (lf 7084252369413516525592) (lf 131404458746023) (lf 131404458746023)) (node (lf 184724396580940) (lf 1130481581190922252) (lf 184724396580940) (lf 184724396580940)) (node (lf 9224480056519836713138) (lf 140754334679156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 918820090991370268) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 7822176177757792567324) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12618104419557713788950) (lf 1130511268542185492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260675) (lf 108861718052886) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 828753597881057318) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 864790088797028387) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 7527082322370501181480) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 137999849750566) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234443) (lf 783713206245113886) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 116557896908867) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289920812058490978322) (lf 6641584554839210524696) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14430150867) (lf 972862741059141644) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 135249057988616) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 783713201077731358) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515673) (lf 7084360458003596869660) (lf 1515673) (lf 1515673)) (node (lf 48934106603545) (lf 747682760361295894) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 129753378816036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3440973) (lf 7969885260326791331908) (lf 13355835527)) (node (lf 1368103) (lf 918839882200645667) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1098969578946330662) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3211639) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 810742500590780460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 1130481580922486792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 114359612014672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 810737553325326360) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 738675560569667598) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985305) (lf 135249326424076) (lf 17248985305) (lf 17248985305))) (node (node (lf 972878684850651272) (lf 783718705078321192) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 352283) (lf 6420223629252828135454) (lf 352283) (lf 352283)) (node (lf 15101272217) (lf 1130534358420930582) (lf 15101272217) (lf 15101272217)) (node (lf 3490077) (lf 107764488110136) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p41704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242904c3230509481e18d8128a40b013c8a8520388fa1afc2d684aea403237c36951ff91ae1b5a410c8e1104147f645e881ea3f721e48fad1f50da547e634786d8a3ef1a0438d51f5917a237a8f9c87311ad47c619282848baf11ec34e8579092917562ea86110bad47be02b81f4a3db17ac8f5c55f0ba547a62bd849491c3216447086d48b731afc2dc84ae8fb7471c03288df011e0ef645e87da87770eec20683bca3cf011c09591a4a2af09148ab47ef848e1fba8f2c24705560a1c8b786daa3c7004c0e451e1848e0aa4142917d011d1fbe35b806d050d0ea647787ee874b0ea420283a4a3bf081422887a9214e08c28eec1b30c6e174a8edc17b0c5a16728ecc4290866321a8ebd1d71f42076c80151d783b2077c7d251d5a3aa475c7ee82b52009475e15c82c11fa947567ae8f55056e3d3a8e9c24d00a209d28e8c44922853f0e8e88fa52006073c7e151d1a3a23e840eb8f96a3a307740e88fbca39f05240c551cd8a9617f48dd51cb804a038c85f51c9922a20a64788828a38f1ad436c51c585b20cca8e1c6ad04f9470606080faa37f11641da51bd829207228ddc7af0cb146e643e8911110d42ce8598332a36f2164470425b848a00f417e825aa36b05240c851b38f621cb28d8c3ed235f1ec423b51ad830e0e8a8d5c66f0ce21c6c39451a98182048a8d3c0c1023d469606080fea3470524060802ea33705cc8cd51a188aa443a8cfc4830c4a189c253465b87da11da32cc65b0c0e196242bc40110ce215a8cec4830d52129c316859708d5466e316846aa3330c4c18c82df01f9089e1058226a32f030407e51958422082c07e51938ac21cfa8c8c87511eb242c47a518f818204828c6c38b0315462e12882df005d462622a846ea30f11f403884aea30b205447cc8ef11f1460e1b0841ea303093c364868aa2ff0a1c8bec1270fa945ee16486c900ee0a5a8bcc08d102320448bbc90b0fad45d646d8837920220da8b9c6d722e30a148b7c12711ad45b64848832a2d70b741a151698b02459e489889b920e226a39ec68b0f261cf4311425f848a43c412f490f888e118a3e5c90f0f9645964608640a2c7109c232449388f6124a439c90910e545868b091631fd20a6c7ee516385660a9c7e851619fa63fd41508fe4a2bf091412d515d85762ad28acc79322b1456e23d86930925456639d8622a2af0de434a804104b9455634986d8908f0f2c40d8909108d454e16e80c5023d45460a4818ca29f136427e4105836618dc12041018202005408250b988b642e28a1d1430c81453631584990a2d452e102844d021a08ca8a4c5430e5944ae223912aa28f10cc37b879ea28b190c8a1c4670f7b23144638862847b083411e42198b7e1f344034195840619042be8218831f063c00b819488f3093402586ab072e0b2c13d447788f2100c23b47bb80221ef43dd51418dce139225bc083096d44fe321913d8f5644ee48d88be8feb241c3fa48a98012000445444b7890a173436584b6a2731a5412d45938e2a2d722c4c5890b26188a89bc6b10db544d61b4841ea26718ac28d51318eb21e32897c361076d44b602b8190a25710a423348ad804a07223e0c7c1115a1792425c8ef109544a6241824d00b200ba893c55f0c4544962b585e4a247448436c48fb85ba0c423e2c7c511f536866d18da10c45448688e88d8a23f22f4437511d9216204288dc149103301541ce81908f931f2440c40c984220322454c5e51152125288cc8ef1159445636386cf0689200e88a8802a16f1c2c1a448098f9e2022444d0b711111ffe31487fea22f110411248858a6a190c4429115923a22fa889c18502e600ba888c16f02fe00ba887c2dd069108963168224a21b18ac2cd510b890a12da884c4850d9e12da87ac20b21e9441e21d8474a20b21b43f0c9010fc1440e3009094a1e7082c87948e9923a22123f4c8ef0fd1211648088e88fa71f4c4225101921621aa87fc00900021a6437c849311d2240443650fd917e228648e88a0a1f71fe446047cf8f9e2222413c911104d43e685688c0a1ef228448e890c8f9b1f3445250f58c5e43ce21d8226a1e321bc45e8816a1df10e486a48a990d6242c454509b8c5e426a876c6d921d721ac48588d8a1d308341088120a1cf210c4838912a1cb0b741a250e38fa2245a870c0cb0dda435286fc189094a168a86ec91b1219436e21c846e87c70f8c851434d877e10541a650d981ea089a86bc25104a6107a86ac2dd062d434e8618464904b21743fcc9110ff11ee6861846285b71ee441282daa1a3098421e8310a19f121c2448622a19b15542df50cb82aa1d042ce50c986c2431e16e843d083d43161018218a18742b442e50c1887e05e423550bf844e088c21f8190a17b0f6c0fe50bb830207fa85cc20d036208f2093c90910350496092801d024d21963e9886491971ee4465866ca16742cc3d550b791e2248a85ac1b503f942ce491882f91e220ba416c91d105942c60a4802e847f083411f50af8abe1672856c911121d42ae42d90a9923a200a853c9251017231c405491b923a246a852c0cb062d0f861f090a3886e11ba850c43d0625427e233909d9236247442d509b841603e43ffc441044d1f463e887fe844b082c0bd822488d7082c112446988d60fcc23450998406109c10c5097840a11241185095816607fa849c4df0a29) (q (ReplayFast.packedGroup 6 0xba48f352978d2a1b62926c045092a09742b5924ca2e71adc8b9451f8d6e0ab414245198a32182c28f5295824e482a949c6c300e2049c90d8284a5231c14394528f8682242a941d17f227149de22d83b8a4e71a4c941523580de48d2936c2bd16cd3f5e1eb846e9f173f5c7c5518d8b664426320888f118144163668296a0af0b943454fd7a4da3f5a81ec597094d3f5e7eb903d00ee4422827c45708e940f681e8f8aa0971d642cc503da4da40f2824c699017200fc17d80d9220a124a81ecfd9209240f403c9276a0933f648258079097a413c8248fdca09f14ac82b910b054e1b1c827504ba31a412a82ac2a724e5412e825927320a94a36279915aa5171a3c8fd52898ff24262943c407044d4a1634786d2a50721bc89c52818732166293fc45508e549f6363910aa2e745cc8a75049a4e649f48245273a4e6453a93ec0690d260a1a93dd10124f3236432e52778a56442c3639040a4eb237c32e5273824e1b6a82bc52b22161b1c82b527182ea054a937c6910db144e601f9138a4db14a47ec526b8d3a1252934d0eb0921499e34988eea4cb0c8c142526390960042930c7790e59497e20183bea4bb10ec235525b88ae08e28f9d1f30cb949661b18152a0a70d9c0a949119222414c81d82a7208d492e3178222a48318ac90cc59b2413186428b488d911a21b236ec80d0c091b6e46b865d8dba197436d51e189c20322727ce4d1c9e188a1a6c4590699463682a903d054e412a8bfd0eb22a945ce8b79154a2e34554349804311b2440424a514f80d20c8c35b828485db0bb41b8883ea27313d48ad50df8d221b7286cc459076d42fe06d802ea07f18d411f491d8c52088a488c911209a0a8c81f491185560af481c490b8d920a5a484c693238d241e3f480109207018c8f04901855245fa478c20b217d23be35b917291c71a3c92548d58d6e45c2360c6b70d81234e1069240908f018c42348d180be4822467c071243116e623e85b8918f052c8c648c5848a44e245ec53d229d22ee31590de8467081411948678c5e436212ec24504b9086e101821a842b080c10a42178406085a248c47b0921125e23d8496846b081411a4231840a08c2117c205045d0a061238280895f11f42574285848e0a12141c24705052036433880c9003219c4004891918e2242441c8c71189216646388828f8f21643e3484d90b2213241dc85910751f9642c87e48fbb21643ee4841917a21023e1c8bd0f8522be45e88ae90f322f443c47e7917a1f9a3f1c8bd0fc51b8e47886e2910323c4440482391e2208a421c9071085223e488888e907f244441f487d922221f2449c91d11251efe47787be917323bc481488d92022232429c90b10a50d7e485835e8fbf242c3ef48519212214241ec90910791ede48487b68dc7238c371466d91aa19b245bc8d30cd922d6468866c9167233c336460591761812458c8b50c09225645b8604912722c4302489191721812447c8b30c09157644a855c90a722442ae4851911e1572420c8930ab910064298400907f2144200435f907e0d7a41ec83d06bd1efe420835e80231efc00847b78f6e00423e1c7c300211f1e3e38010a443082c910520b80e2482a8e1c24d2385464e3c9919284b71a6c12d4105841a04128a0c4872281455e15b9156a1b7115486d47ff84161ffa0a9c20f02a51cfe3c9873e85cf09441734297849e0a5a272c48709c9088610582208447082c1114229841608a213ec24d04f909ee126827a84ef093413b4279849a09e2253c483094d1bae3ca86ea84eb093413a423b841a08ea120c20d048108e61068238a4af10d43ce5255882a103c1db5253835200ba143c6b7048e208414343198d2621bc8bd4315862a101c18c52518ede1e32927c07922152156302840110aa22e28bdc04323d145ce1539172a19311648644855918e215219fc24f22f60ce419f91f4a49b0db40c8524b857a1b5a924c4e10a3547d61d5841ea2e30a9c1239137064a45c28b9c247064a45ca437d1f510dd491e0128122a48b1a4436952438086455487591e8914b181445285be8d830aac41086c0a483116c11c47bb8f7621d28e5c62f239522664888898a3d311ec34991e8a47f2094230523588fa48d28f2c6b723c948f60419108a4770214884449588f6125291cc247050d48de01a81db011d48d62d784aea3e3091c8f852338d9e48ba452c8a5120e22d2904c6b7241148c60618622a45f01fc88551b78d26241635886d691c31a448e348cd91c21f722e4d1b70fb917162e485c48fe318ac2ce400d8d721b7c3b288ff120a242c42c88cd0fe219b400681a491cf242c473522d8d3a15fc3a648478552211c360522b85f61a6427c921ea453206c1ac522785c60d0a427c91d109e1002904c247054a48222d1c76f0775167e2cf86090b4547f603891fca44b10e418852238ede1752910c62d0445173e30c86130b9d45b620a8342903745b440d47eb90d20e4e48487ea87170e4c1c5841ea3fb480c8fe86c0a43f1b7c37c521d8732063a90dc31b0245486623e85b9241647f68fe88788b8b171431152179216233433647c58f8a21ba90ac8f311fb242447e4093804a040a048c0910002024a909c47b00721252908c7f9100945de172841e90d745dc435520f843a064a906c0390bad1b0612386c1050d482e12386c3050d45fe12381d322fe) (ReplayFast.packedGroup 6 0x844a358299057e33ec025802f0cea09e2a35c211041e44a46ac86b1049e519c01784850cea356c13c82c70dae33eca34c8df007201941de808ca8cf084410791291ab2012c02a8cfb1a8245c436b857f11be35bc1de86ab012207646aa82c504ed51962428d5b0a6234f4a31c54f21d1518614782d28f8316b43e09202a8bf1b3c042930c84ef0e5c13b545d81aa086aa2dc28928b30f6c169545783020f9c0fd545585a20934017826b0d15514e1f881fb00aa0b52a28c6fb0e021a2aa27d0d30f3d513631b876f038a174aa25c251049e0d0aa24c62d018e0304311840b044d511e2a1849d09ad51160de81c3005d510e101888ea8830e741a5543f85c60d22a1ec483090e1452a1dc45b0c6e071411e543988b606c411c54378c6e06cc11d54358c6e06cc11e5433889e1c54859543188b6070411c542fa1f6190aa16c4b1099950ae07a8228a853186430985d2a84f08cca12c8030c81508e2f59402a8430a241a3541f851e0eeaa0ec0cb020e04e2a0dc74b0f42459ca0c45ed8c6617b432954198aaa177c2c2534fa69e4f72a05c42506a2502aa0bc0ad02795056340875ca827152428c434b8d5609f21a3c34b081e0d1aa08c17b24414fa621f93e8a81f4dfc8a3540d869e502e16c8302a813081426c88930aea1402a03c5551125501614483baa80705ec2cd540185124ffe92a8344a7fb06dc0fe53fb90ca18129fcc62921814fde49087a8a7eb42743d453f381de088a9f8d351208d4fbe0658220a7db159c0a953d5a7aa244a9f5c4510f554fa60bc8220a7cf1a9c13c538f82aa4e3a1f1c45507c542de08390b6a7cb1a9c13b53e3a7ba438c10a53e181de43d29efc1550b094f7637b87a0a7b709f49ecc6ab0f194f5e05683f105a913fe26c84fea7ab226c2c253d3852646fa37ec7030dfa1a2a9e8c0a102794f3e3a09256a79b112c3d453cb8786243a7ebc4531fad4f26217874b0f394e7622080ed044205ac0bb8095015a462c9ce53c781d24f1a9c4c5ff27114f1e06e802ea78b0d841d153c38c26146a2a8c55102794f06861879ca77f224448b53bd8ebe4eee0cb83baa7730a3c1da53b788c64ed6861879ea76716749d8c6190a354ebe9a984faa7131ebc9c453ad81e204f29d5c4d909f54ea631487ff08d6013c070816b005d439e21790e70f394e7e220939ea74f246c3d553a58ac6054a9d1c29f20b5227e08b83428fa7227c3e98386a743200444f539f8c524d329cec0ed04420c5c188817727371a9c13d5399886a1bb43cf539782f20e8a9cac26107414e4e21c935ca723157c2e8538f8e820e8a9c6c0ed04414e2e3d89382a713154432c538783020e8a9c2c07d005d4e0e1f78476a70301cc094537f922e220c31e537d8e0a03c418b4235821a08d2404c8090a6d4dee229937987b211ba8e4d1c906014dde4178330a6eb114c1ec8472a6af11749ab537388a21ea49b8d0a704654dae26c936aa6df1c543d5536d82ba4312873d0e707094dae3d588890a6d4da620a8312a6cf061c235536587ca11da9b1c85912494d864488924a6bf226c2c0535d88aa11d29adc42b01aa4d660b38214a6af046481f535582320d223f9c7f303c14d4e42c8916a6a31aac13b534f922a220427f534d81da089a3f9c7f90fe5428e22983cd21454d2e1ec8476a693015413a5347832e1d7c1dc534585120d0a9a1c27704ea19bc0098296a68318a411352d38d424b4a99fc1e523794cf655c810d15654cee0258278a673017c04452d183b24b4499bc811012142c603d90b0a66b1b0c142533384fa03e40c75331806e45e498244018c6e08f2199c333105e1002997c6b7252d4cb604683bd11be471a91bc035246e21ac8f4526b8afe49aa995c0390fb54ca646f86d6a51f01f494753278d6e1b62992c6b722a94c8e21d846ea6431adc02f931f8faa4c760939238a63700d495e531980a209e298bc5c322154936350924ca62b18dc11f531380a204da988c13b02014c3e42583caa41f013c907530d8d5a0164958530b80aa1aac1ce827aa613228c2dd530780664bfa982c69525a54c0e3568059094d45060619140a60349d404852ffa4ea023297ec6b5006e4bee34a92ea85cf0b9c20f52f98072023a93ac3bd24e94bde34a86b122464b4a97ac6951209233646692f380664bc602f808ca5df05241ca8190a5db00cc35892eb919a02323f4c7e904b94ba61de88df226d4b9e0ef8090a5cb13fc4408894a5c70bdc1ac51f18d7a47c2970c39504f54b7e35084928dd7137c37552dd86c20ee23f4c7e902d14b6e04692d9a2fa0a1296bc6cf052d4aee1c892baa1db43b424952d580e604ac0609292a5a700f417b915ea5a3010c1bc825ca59f01b491c52cd913622c2965c6ab04f54486890865ca5930d8422c83b8a2eb0d648ba865ca58f181c2e952c58cde09e2961c43d21a94b060788518a57f06b40a952bd8af6125295ac2b325694aee1858274a5731adc94c52b780960c5295ac6a122be43c424a52b3a2462312958c29704f6432413c52af8d5a09ea956c351156d4aae21c846f2553103c18b52a78d5a09e2952d2350b5e1f063e088768f77050405c803b0f754a8e03a81eb01691eee23e87bb24694a860258274902b1a5489147e98fd2205294fc3c103f14a760bc929b887e18bc2355299808a1a5436b88d922024474249915f09ce))) (q (ReplayFast.packedGroup 6 0xf41f08e3728da1aec67d4a3380c647c235dcd4b0d3600c4158915f223a23644828d62823f35243078621007a013428e840908320c5c1f08e370dbe51b4108820d0d76047c34d825b1026211441b922b0df2522c40d947b1b15206e1938358823f0134108820d1c9613e463f8c4b064e028c08f8d7e8d77013435d8c451c951aee02682b3146613e476643e19c6e183c3108211041e44a428e803d00aa012c2048419062e1aec40d8d5919f6350434c83e11a9a0a5c3578d63057e519a1f0c2a507c1206e17d881b188b13e4519c71518fd206e17d8d1b1036398c14b86cf1d863b34032868f057e4bb240dc325054a311235dc05500960844107912900620a6435d82fb1466346c6de8d671cc60c9435e806306b2206c1424d67853208441079129058a3aa476681d90d6234ae4718d138b920242519c4f90d3226be91588eb223e124a35dc29900aa012c108820f2252356467d8d410d320f846a68d630d62519a1f0c211041a0c9435e8063050a2074880931b1abe04a469e85310a56356c25f8d5c807b102420c83170c42083c307821107c200f412682552252222ca2a802f0a3a28cc35d82fb28ea51cc6b146bb890a183c310851d0832082c2088d671e5e3b4477686bb068a39dc1928a5301aa26ba35dc6bb007e0a641638d2b1e3e0194a3e4a339c66102420c83170c1e1884108820f007a44a428e824d005e515412a83e1082251d41a29486807b0f842048419062e083c20882111a264acca368a33007a0d14127802f1caa51bca328d62a8df120c27c8e189cab51b410589a91ace39540699478807b51b4107821128de51dca438f2f1caa0c9401e8e77049e51e40175487a8de08441068129041e084474e824f005e120ca445477a8de08441068d6b064e04a469e546da8ee51b46b352b39a260f842048419062e188410784110c1e084428e8483005e093c1a28d9d1d3a51bca3b92b31acd51de17b82fb1ca93a7674e8327064639ea74ec6210c2e183c30e8d81064a36826cec211041a04a2689c3e10812106418b8621041e10443078211041a3a746a88ea11c8e344c17e851d090600bc12783451cba51bc19681291b090f862048419062e1884107860f042208341f08e9d1aa2515472382fd1a261474241802f049e275c72e94770532367412d8e8d101e1b0c0388127050a0c6c094810d1b0951de1278e5d13f60a8474c4d139c8e0bf41078211146613dc27c8e911d12120c017824f1cba131c68982d1053e27eaa2acd511d3a102420c83170c42083c3078211049a44a4445802f0a3a3a2414c848509f21a6401f8e8d12ba124c05888711a261f74a3b52b39a9a34f46a5832305f251ba445c20f0422222a511cd4d054e358a1f0ca230812106418b92b3041e08441f082f905f6352c1269129005e121433a8d5b04f20a64a2a8d5d0a5234f4874948181621342a2ac2fb090a356c108820f05f2352c8948d590c1e188428e8d4d08321044a2a83431a7a0c8c37b8a52a8ab01c4361926519f600e496dc211041a04a418d92da93b745f404643e19446102420c831725661884107860f0422515428e94871466522c1f0926505325204445c279049a19d401743e18812106418b92b31446515430786210a3a521c519948b0a76041c385820f082208441069485291a0934017867513b627f413e84d907c214dc517888b08922034119548d841e0844a46802f05a227f2a46c2d113f528de22484649467083c1088a33146e00baa45d48b09ee13cc6ac548b9aba13e476254878832083c2088211041a0d0ca379489005e275ca438a32a913083451b89db290f04346c584f91a7952161078211290a00bc4fe80b112855216a4189faa8ab102420c83172566083c1088483225200bc99489fb28aa520e058893ea8ab27ec342867f0d12083c1089454a903520414d82b11a1d520672282a51a194ca699482b3054e3912994ce53053639ca932c12f21d1288e2048419062e4acc10782111ace39dc511802f049a395417b829b13f6102420c83170d0a19fc344820f042224fc05894549b3b12f41684a238812106418b92b31cee359c3858211041a120c2428ed11dda00fc36180711446395417b86a10536457c6ce880e944719d413c8a231e3d36760939265050a481c6ce4a23853239dc2428eed00e21b0c2418ed1007e1064100820b08221a4c994911f10f212542499139095e13bc2aa888f110e14dc0838323068626bc06a8a22a6531b0c994547b825e047a959c20f0422093c0178483090a19d49598d671da23bb401f947b1caa09e414c82c71a563c7ca3fc0650d6a51f634992eaa8f7120c768803f05ee51e678f8943090a3bb415988c513fa205c05883bd1a5651de032808ca567183c31084830a3a1214a3a82f90d3628dca3b8d591ab601149598d62a8ef120c01e84f91d9a0be424284831d861a6c959c6b505664acaa3ac675090a120ca3a82fb146e13e427b8ec50a9e250aa3ac20f041635646ad8d4b0d3209e414c82c5058e355467d8d630072019435a86d711b2237c88083bd092a023c2b581cb03b206346a054659ad61ca4a3294739ad6359c347840908320c5c6a8820f082208446a68345064a51bc17c8d4b049a00bc2428d5b28e301c4477546f841e08445118a1f005d51961078211049e5194017546d85f2352aa35c24f041e) (q (ReplayFast.packedGroup 6 0x34da700c20f04220934894802f00aa371489c8dbc9bd3083c1088ddd1be644a489c8de89a6f00cc04892f3011a072c03180611896377c1008d7690270afc17b93052662204c40b805f00c220dc1de835901220c6c0e58c4b1b3a35da68fc2bf1abe347c69b8d4b006e38041de88df057e1972700c091011a072c0308e009a6f0afc68f8485041e084412686a7225200bc6ac803100aa350469b80910112072c700cc4b1a8934de3eb83bd2202237c93591b722aa35bc6b586b30d6e1b946b98d4d0e72460268fc20f0422356c69b86b500ca44a46ac803928f9345e6848d17007a1c7c70782bf0c42185c307861d1a3e34dc7008e4f25ee3bc2700c033057e0194699808d25d2395a69bcd4b1ab634ce03292fc9a3f00f438f8e0f057e083c10891291a3e35646b58d5b007246dc03286ba9a3f08441079129057e34cc76a8ef10d6a347a699c211041e44a415f86b11c32347e019915511be0ef468dc08d00ca387a68bccfb097e38a2686c5c122153406159930499f7383c10782111a02345c67d8d1b225234341599305223a2364108820f22523434159865c9a2f383c15f8d171ab2197401982bf11be0ef4048808d03be07540318ea91bd20ebc7314d179c1e0afc107820b042244a468b8d4b0d2a00dc32e88d911be44741de825d01220db40e581d503b635146a08057239d345e68b8211041e44a415f92750066024404681df03aa018c7248ddd075e391268bc2bf22424c12680cd011c1d343e03284ae9a03340415f92751a020afc68f927b057e00e4349917b092a175c2b58e13012202340e58d0f00c6082c73f921d1b61343e10580910396075468783af031e0e647004d0f875e36a2680cd1f0d2633ec68b803f1caa0a6415982a71a1a343c69b917b0bae34049858d329a6f0ec469b86b310dd395672a86b30d6e34dc1d88d0e9cab00fc349820f04161b6492188d91a02440488e84950bae4b4c2b58d331a1a0e6402a81929a3f1a4c107820b057a347c36c924311b2237c880911d077a4b9c67d8d01007e4b4c24a85d71a1a15ac6998055073a064a68fc2bd24f21adc35a82bd041e0844880911d22f6197446f83bd25ce33ec68f8d0f1a024b4c1278d0d00aa12140174dfd8dca46026b3c2a11c8d31fe107820b0c1e18740c692810315312e107820d0b860722466c6930d2a3a2402c8e4690771acc36c481b8552077c047435b86b63a323ecc6790e11125e74685271d210d6e74885291b09097e99b825a807b00f4707424589160d6c12f8492817713d4581403d807a38ca044c061039a022201ec40908320c5c01e80bb1a1209140268e190c1e1884026851d05f613e40528b02848b00c467d804d009601246ac946d1a9635046b182b3118a205c88f928d23d235742658d5e8177352405d803d0062102420c8317092e1f640328245101e36646ce83411ce60a9436192da901f019434782bf26590916032847d05f600c405c881b023e3b3402c80571ca6373412282b104b6203c40988170f6e1f841de80d702ae022240dc68f057e1ad446647d980621f6417d8ee9057e20ec3eb881d106a0d6418d881b00ae37046ce8d8f229e4ce473381cd03b237bc473c3af1d59206e310860f0a3a206c761483b8d1e188410786170c1e18741089101223a096c72791291d8620e627c84928fb3188430784b90a3a1f64a3182fb1b16206e27c854f16051f6608f8ecd057e49d4979449785f6021c01e80310812106418b86210c1e146c3ec84f729163bfc02c82bf1fb20914982880f1026205c41b83bd06b20c6c6ce81371b26017c24b93388fb31884307851b05f6021c2048419062e04f458144978062082c5818acb128213dca4580cf00ae1edc0ab8dc486b7082c5e5860f0c3a059c0ae8c9916e217e42cd4201842208341a08128823f13e482440bb8fb202ec15f8e2e81771f6401e88390176122c40d8c4a817720e467d82fb0812106418b803d0822047c1a48e3700621884100820b0c1e083428e8d1b0d3248ac27c88eb11da2f2c60987e3223e20ec24b8107063603641ad80bb0892109c11988050ff2223c2ba90c4907300f40528211041a1064208811f02420d223ecc419023e0c6c01e8409062e1f64018883911ce33ec026804b1ab251b46a5869918fd34be88e883491cf0bec1ac883511ce4474915825b1897312c02c804d1a19312e68d804b1c9520e6310860f1ad634bc17d804d0a3a3b5427c8c4b01462c0a3ecc4190822047c1a2831b007a00c43ec946d10721a6c63fd15f188b204c41b83588fb31064208811f068a00f4204831700aa0c6c0188c450fb231fa693cde9075e3aa23ecc211041e44a404687d9106e0d6417d8d590d3251ac6b14c7f863635ac17d91751e453116108820f2252311404887d70fb2440441b806506b20bec6ac8d411ab61a6498d84931abe12fca454c4580c20194108820f225208340e58c4518fe072469383af1b8207647564d2780c231fc1d78d270b8607640ef8dc898ff1b7c6a28c7f1bd1349e36f8d551d5231fe17d84f921fd31160308dd31bfa07641d78eb8907351b46a58e5706b220d441c88e7077a48ac72580571b5e02441f0c1d9039a39241d78ddc823f0f8408f8e068d771724046411f823e1aec158881b8566349a35dc6bb07c238dca36825b102620dc40d8211041a04a46bd46bb823e) (ReplayFast.packedGroup 6 0x365604292d69a9720a44304d418762174a164cd9905923bfa622ceb91c1d294e5298e5d057e39ca529c2a5055a3a624fec71d1c81241e1068adb0c42106430b84110c1e18741a48aef021a36146c98da11d3a149c0428d8e9027311468047c9864a48a48f84169920e05a2090c84f117d02ee409803d098e02ec05880ab1c1e1064107840904220484017824d062227f449f4121807a204c26084c7017602c414c8e0f0832102410589331a9238647178e1f0d261f24188812101aa250a3e4c299058e3824122c071050d04867038d411c3102ee01e88131c1e106420480bb049a093c188932913f6048417b9265049e3534208944b1a7a0c8c4ff41218416268c1268d4b01aa282c2a2893a8177204c05d8049006238bc01e8e0f0242352470c8dad1a02205c88f91e9099638a2090c04b1c0d02ee71788131c1e083c108802f01760af41598245016a19d409042458a9e00f2090ce071c260f4413d40bb807a153c49e403d824202ec73b803c8243204c090824f14a6383c10782111a92091414c82c71b2a1f247668e531ab313d46a0c03f05ee1a84697d15f21e2124a3e4c6210c2e183c30e8d2f22724a0c43886b50f9234047274d2f9d86392c35a8815902a3402122cd41024202ec3858813049e294c13f82451d8614a470042458422083c090824f048a00bc05d928f1a921884307881314a6145c27a813912b909166a08e0f048a0484310860f1026093c529851701764a3c6a484190812012c1888d2f227221c43e48d011afe14a47264d419c1e091409086210c1e204c1278a530a2e352420c820f08120844242802f00960c44697913910e21f246808e069a5f012c105921d1dd9091609086210c1e204c1278a530a2e02ec9478e0f1a921064107840904223b3427a803f1a5e1214017804b00920c447298dcd05ee1a841224d2f9b320b262948ee88177204c090824f14a6083c10580bb05320b241638d2f1a96358c6b58d591aaa011434a91b711b2440488e849504ba455c2b5836d1a8201240c94d2f9c1e204c090824f14a602ec14c82c71a5e392472a922b21fd39563108e0f10260484307824f14a6145c05d840908320b1c18882991a5e392401e8e551e293926127820f0422365624280ab005d34be6ae8ec51e063bfc7ec92d30d621a4c89140bb9c46204c090824f041e084405d804b005e121476840bb9c1e204c0908e490c42183c1278a530a2e00f420c840906223c54024928125ae0c6c95980bb1d9a392c90e8d951a5e3402959d2b31ab14a06310860f0a2e395290ececd0566392a72ace551b9202ee05280ba9b9337247614f15841e084401786750d061c22724c2e91116392490e488b8096222a724c24f14a63c5410786170c3a084494090ff090a1b3c017804925660bdc7298e570d624a0c15e8e49075e0ec488584c30ba54ace6a58d631ad6350415986b122e215ec2618d5ea50312a472a922b85ee149c72b521d9aba0bdc7ec4f159e2a3562903c3df037244863b783b89da3388c70f85271c6d3aa60b0941a9447381c1578e1293fb288c6a441218242204c4fe84bd1c3d27f670788131da2102420c83110242188430785171d5227f46a450ff8c42185c307861d1ab60bdc72750499b320c8c7394f399c8a0c8c6bf4f2f9c8a4ca48a78e5294a7083c1088483009a00ba090c1211c46195e2948d7a8243048420484191da20c444098e0f0c42183c32b8a530a2e27f6994820b13fa3bb605580a515922bd406a8aec93fb4ca4107821113f9294e994820f042201344fec02f1c0e0bdca4189fc94470bdc70346579a9a352c6b1829b0d8601c4108820d265e235c0939207050904862048ed11c46383c01e86170822183c24181211ab235346a58a2300e21b0c02285271ad61c746b1915511b2235c880911d024e456c462828506a214f423a865715290486529840908323b4418886210c1e120c28b801b1c46204c7078211041a4ca409094851dda3c5617b8e4a9ddb13d40588a0c94a7106476886210c1e120c28b8e231c1e10441a18eed14a64ca478a8e731cc63c7e35a92829e2b1b0c1918d8b1b323c2e153928294a7294c27a85291b153bb62948d3c9da3388c108820f2252188430785171026383c6a48211041e0934025802f2252386427a895d0162283475cce09054e38ba754c4851c3d27f6107821113f627f40174e778e3a3c2a72acd5b0a4e35aa700ced51b164a3c7314dc98a4e3b526dccdc903be36e26f9c08d22fa47c26cad2e31c95204e4098e2e9a3f0ac49694d1780aa5102686cf15236e3b2267dc05f097e3652409ce0f1a120afc67d803d0422083468b8d1f0066204c6868df30d6a01946998fd90a4e14a472b8d7f25b604a41a08e449be70afc31086170c1e1874727933125ee018c02f80611de2399c6c78def1bd34a3c1d782d49a6f3b0c6998e4a9a1b083c108912909a1204e684803d1c1e33ec68b8d1f041e08444098d0d1ca244a426b4d0d857e4cc497b806300be3c5473782011b29204e01e8e0f19f6342468f88131c0e345c01e8e0f1a1233ec68f8d371026121415f820f04220934894802f00aa343476a8dbd226e00cc46c88df22020ef404880890396312c6f44d0d890a00cc15f8d0d11b2237c88083bd1c0244e404880890396312c6f94d0da36e455435786b31a1a3ce269bc2bf24ea)))) (q (q (ReplayFast.packedGroup 6 0x21c01e8e33041608446a88d5b02060c3c7ec8e4b1b5e1a9425384c50b2e31fc72c8f2f22de23822c6c58d11ce00f4719881100ca02343eb91011a363526273915b1aa1346e01e8065011a1f5c88e8e330416084408182e9061e231438f8fd8902300f4719820b04223b8c285888b025a040c6c782e9061e017c726808d102223122c6c8e7007a16343eb8d1a8b1b00f471986210416185c307861d0422440488e858d1c32456c273810305d20c3c4628d491c9d163629d8087007a38cc310820b0c2e183c30e82110d4a1444253810309aa1634174830f118a393c72c80651a6f1ad434892ea91cf01440278053007a34dc3eb808d00ca018c0308ec31b8239347338def0d264b444734d37807a34dc880803d0d2635246e08e4d25a249ac8bd8ead1dea1e0c7734d49807a51fa466c03d1c66082c1088e8d00ca34f404687d7077a440488e88df1a92353408188cd238d3536273851122b63a226a4c03d1c660ba418788c51c8d34f610582111a79125e3f7803d0416125c1278d4d1a923bc43588d5d236e1a4c46c88df22020ef424a808d012215ac03081cb1bde0ebc75681d9240a37026aec03d1c66083c1088ec30906014c017890100ba4bea6a4c03d1c66082c1088065011a1f5c1de911d11be35746b189091daa352428888c505d2040a6b1c6b5007a014c8aa8ed49abb00f471985310a4e46dc6998d5b00a6014469b4d5b9aa2082c1088d4501fa040c0968d55861e3f626a8c50b0a223b126a6c24f007a38cc107820b042200c401c80371a9224042988d4500fa00bc2418d37061e040c28585271d892406310820b0c2e183c30e82111c9e24047614d498416084476a89011cad351610582111b1624046bf4d3d806234f2467c12d21d1125e3f7841908220d144678e8d1d4214c424b8d849a7b00e401b8e891c8e2406288830f0205125e1068497025a0492467c8cf0fde38dc031803d1c66082c10891f111de1f2440f869305d20ef404680310206142c2888dc91d89233e3f7803d1c66082c1088e671cf634cc722830f00a2040c28585271cd51fbe01e80bb00ba352469e807d00f61fbc46789011a9a399c6ef8e7b00661ad4293808d1cd61f541de887311be48d46ee84c51cdd240601e80bb1a7a01f43f78d49119e01ec02e86b71aba00cc6a88d5b1a8a35cc6b5947112021a446aa87771add357605d805d007a1adc98f808c919f02ec02e8e991ac639cc79180331be51fbe71986e5017634f403d807d1a92017438f87ef119e366418d803d017601746a48d3d00fa01ec6ae8dad1ac635346b986b50a3e1ce40938d6f11ae49ba6d6c0bb00ba00f4019808d0faa049c05d8d3d00fa0174717851f1c11233e05d8d490042008c0438e330d161a9426847ef807a1b144678ee91ab6399c3f78dee919f00f46b9803325fe39cc6fb88cf1e5135ce6a28d4d119e35ca6cccd3d1c661c7c043820d1b59357677493071ab534f66a48d3d1dd2363c01e8d5b25e60ef446f803d0cb934f66cc8e331ca600cc69e85310a5235ac38f8d5c9ca702ec02e803d25fd384e273915a9b3336647098e329ca30a4c1a149fd8e3e38ca483c9fd120d37767398e7b236e398a6a4c0bb1bba01fc042805d007a35246b18d991ce6412487f4d4980fe020c042805d007a35246c08d771a7a1fbe01987ef01193526042803d1a921f54093914f1c1135269798d489bbb02ec03f8085010600f472e8d851d3235446f192f30fdf1f5409387ee9acf43e43cf4a539cd60c8c6c9403d9c660a6401e8a531ace176405d8085053200f46b385d90176294c03e8ddd057e36647748e138a6214a4791871f1dfd377601e8a530532359c2ec80bb00fa3a346c285310a523a846e6c71f1d21359e6b38e990572391a6b3c2bf0562394a01ec03d1a11176602885d898ff1a942418e51049e188410786170c1e187410880571e2a00bc72780810d6a37740ea85af246a21dc88c9125094e141c26a47c58f8a48b2622c1b903f1288e0f280b48bb31a9c1878278807b31147048077007a0a6470780bb0bb2288a622c03d1c260a8c707403d87be00f2445c50b23291eee09580ba8ca7082c10880bb232a1c1407d403d807a194c03b80751bbe378c1538df68ca700f414c80bb0bb231fc1d78ddd1bc60acc6fb45d9861e222a1adc5fd0ca500f601e82c98026011c05d403d988a359c62287bb053202d401e812b18fe065c10786170c3a084412783b1005e12142ec8f8b06b60acc1644d6780ee31fe9948e991ace3972622c2990d4e09e41878c448f771eec0988c45817601dc62247bb898e065c14c86170c1e187405a84cb0982017403980770ba231fc2cd912322f21a9c13c830f0f763b346e68ee9223e3c3a3ddc2470d6e0a9c6c28d511d2a3a343dd8db4a2f31874307859b0c2e065c2e8917922fa47a488f8e5105423c3a8f4cee9054239328bece4b05423b328bccdcd054236ba891c61d0c1e166c30b81970ba239bc7338e631b62447e2d7857b03a22e72116c22d10a91fa634f837f0fd143fe979917d050143c620c84090416084407e810100a20c4a78ac20f0422093c042802e9ddb1a84022917922bd3b4616081d301213ae62fb84d49cef0a7c35b92fa9b3b01fc6ce488d911a124a72ac68f055a1b5a724c07d025138a6a3e8ec49c0f10d43cf4e01a15611926d6c13d0249) (q (ReplayFast.packedGroup 6 0x174a6bdc46b044e03048894d778bb21a9c13d8d73830a08a26b7c4290f3a35ae48689192152246c432823327d60c9c8954d6388a21ea26b0c4350ff242b4862938f24ad357e0af8d5d886a43126adc289237d355628a85190c32032c2d08155042935463b4876d28a1353622093a89a9303b49f44d45851a1c648724d3d81de5042697cd611abe188a10cc2190461349e21f822482d302e401d81689a3706741184d0d8c82342689d87a899f717748664c7f88b24d12625c4d90c09294e0d8845b076928061a2834901824e124fec43d07d209849b4939493b7103c2018705062d241e3178226920316cc44748e781da110413083e921a20b5420a809701460e7c0b8918a91a3098416a48cf80a20c3c13e48cd8a061434311488b8d4637f2408c0390d261f6c35a8693238e00e446c88d7220221cc24a85df1a1d1fbe367910b0c6e1eee22d823c8e730fd444a46a1806e1a543ed4093809e0874049920e8a3f018c28f46538d2621bc906461d8d4e0c3413c4617a2024474926458d80ae40f2100c20f04220802164c5ef0f1d0a1624c84d6813f2084142405d80f604a201ec05d1a12027c01e80730f7500f604f82c9007a38cc04c80bb0e720b24107821101621634017848510211636208824f289627fc7048d7b0646383a04fce330592194c2c6803d0c2e187403c8077013e027403980750ba2104420c8343041a2bbc55a8adb15f206746f18ddf064635da32bc6a10cad16363f784c30b19195e0228d2e8b1b01742c68d088c1f1a9402985110bee129a2c6c88b007a38cc26484cb0cae011c307858d1dd23a347338ec3025645cc6c74657807a38cc05d8099013e01cc483460f807a38cc20c8411008e1634058812b01320d0c307865714a63a42445ce330fde01dc26580bb008e16343dd88119c46195c70f47ef80ba342239cc13111151c7e02286a122bd183e107821113fe2804017458d8416084407d850b8e0a03f224bc4971576057c567449782ce058455843e190e21f740484201849a0144017405d9c5e1fbc0438e330416084424b84850e7201740188039006e00d478a8d510b1a040c25c8d5480bb1ce424b87ef1c66080402e83e1119a38cc2428f1500a61c7c76243e18fde125c1008485007a0f8478a8053009e014448043e18fde125c39c820100ba00f4107821107c244a425c8fd91e063a4473586950c410f8673183e100c602347448e9d1021017601e805d010a01fc46784b9011a398c9908d8a84031ce424b87ef007a38cc105821109160804307801300ba01fc467850b0e3e040c174830f011a3bb47238f391021233e74888cf1cd5183e10087391c66183c466c71f1cd6018c466803d0d6e27f496d88cf9b26276c46848cd9b9a38ca307c2010d26122c39c8497090a1fbc01e860f1cba3a4403188cd009e36d491b84bf1d292336719850b007a083c1058211005e040c12682e91dda391a307c3e11d3a183c02f808d10231f541de812711be147c6ee460f9b02183c310c06311dd0f8608390e90c1e04b43588e6b00c638a2100c7ef092e121478a8051009e1a4c39c803d1c660f841008dc5236e1c7c6e94201807a125c2428f150fde013c028869307c2021439c80871c66082c31087d7220244746a4917b102208044fe8fd9118a0ba49884811891646dc68684bf1e0518862428f15009e014434983e1010a0234048805f03b6188410091b70c1d188602f8cfb1b25183e31086170c1e18746d088cf1e051ce624b87ef007a2334408801300a6013c02888e70e72080448086930cba0f8600988d911be440488e83bd092a0234048806103960f846d483af189636e21f0cc7f07c124067258dbd0d2a3b5435886d711b2237c88e83bd22ae0224693473980a601440278485007a38cc4808e4b1b7a362c34a805f011a1f5c1de911d11be097436b837f0d661ac476c8edd0e723b52480c051009e14ec2428087007a38cc1058d1b22b6139c09d810105d234f43eb83bd223a237c46291b722aa36bc359926b120134f6046805f1af5346e43891010fba2364046915500be01843598d770766369263fc16104b9240672b8e5b1cb21ce637287390d464602473c7ef1022013c00988cd092e00f4473808d0122018c03081cb1b62377c62581db1cdd239e3f7881100a2013c0298019119a125c01e83bd11be239c48080631ced24061de88df0fae4404242803d1c66398c6ee8db10dca1b1c93591551cfe1acc3518e830e721a2a473ce4b264a3912408c8cd092e12143f7803d1c66083c1088f151022139c28888e7120202343eb87d52202049c6a6915b1c96398c12688d1005e01fc6a24901841e084402e8063005e093472248e78fde23344088497090a3c5401e88e71c661444273803d0fae0ef488088df22b64cbc7314811892e121478a88cd0fde00f4105821102060ba440888c5102e0ef4473c08d00c63822408ce330422082c081830f090a3c5401e8e471c8a018c35b808d0faa0ef409388df11a2147c8aa8810919b125c24287ef010e00f4719820b042200c401c8037006a34f478a858d0a22040c174830f1c8a41548ba88119a8a0c6c6ce458d9c9636f435385d9061e09f41ca82d2892f1fbc0438e33092e23342c68031007200dc01a8901102214ec47385111c31239e105821102060c3c7258daf0d4a129c2c784d49023) (ReplayFast.packedGroup 6 0x157c2f3949f8c5612642cc549d8a761ca2a4dc1c1037600ba773c7931dcd526602780510749449e31591269e9f3d747a882a11e9d525e0098122a68f506c023801d01f5483e317843f241d11869a38460a60f10fc0c19306a92b1094233536988b64da2a49c75922ad52363ac862d29194c66a489319073d4ba622890a912364ba2a48c39f0d560e8aa47c43f03060e940288220a72b116c9ca4e7b86c239eaa33c5df28cd52360c390aea9170bcc41f4f2f87421a9c79741e1900e1fd40f051e99236358a181d1e9060552260e2945ca69b111c213934ca5b7112c23342ffa5b60bfaa43c2d905fd42be2f490aea5b7055496d54858c6e0902a41d0c324ad51563158514a7871f44492505b856e416a9d1c80128a941369e183b8a00b186c306859a85530aa47aa8fe7055a401281cc82508c93d8e7b1904d27463d9a7b1cf63055a0ae481c547f884e51f60af90c4a8f701cc03b8342a8f306d49e94f65882a0e3c1894f639ec60a847b25477894e4c0c0298310a6db10f4136936ca8eb006c016818ca8e7115c239546f88a20d841db945d25e71d7c0cb92f2a8db184c07080c8a8d715943b387511e71519e2aa8218a5db114497693eaa8cb17cc2ea546383f60e743c6539788a24e5a95ec435257951761b083b4a773032c9dc545592321e82285c50b0621512611e807b047d510621e818301e60882a15c1532847184411e51a9a35208e2a0dc0470169500e8d38d19057a34a28d3cd151d0e0b0474d5153a2a6469c18b53dd882a0c429e1c6cd00fa0a5a154d3c305560aa47ae53c39fd20b047a847f3886a1fcc862438d871a107a9e0c15503f54ee63e88dbca72f0b741a190e5020e1c2c9cb8232a7670a541a2446f88ae11ba9d4c07722094e7602483a4a72f429c9f5539583824ee29c7c57d0f39078e2ed81e2a18f11748634e4b8e06392a9c2c999079228729b6c0f3062143362ef90cca6d31dbc0e283b8a6cf10a49b34e9d8c5a3a729b3c447269b119c9a3c85b12364dba9a2c4f70f3d4ca61b0826f21921e4c994533f84c20f3c14482cea67318ac9d95185a30a1d3299bc36302920e7a99ac3d3266710f41b08d60a66310a43ce532d8e164a42994c361219211643ca8e58a6431d640c083a4a63f098418a531b8c021e42988c70506294c1e133839ea60b01cc03d81f6a5fb0a241db52fb9d2a249a97bc1b709661752979cd6325db429c11852e99ac64d1c11852e38c12186428e52df8c0207ea082c45d02094b6e12a83a4a5af217423352d384a63c8a85bd3eb216e08ca968d0e31b794af685687f91b7a1e7c06586ed25854aee30393c2a56b10a422592b3a782119a953c79505c2107a137c43d04de4a063ab83a0a4ef1c2c3945253835e494a787c0f91e1d49ae8bc90c4a4cb09bc3ab83a4a49f06a49d252378e821bb43cd522da15608c2915c261059d476e2f5855f23b548a6856879ea43b083c1b190c6a40b10d490290c4a09304748244fc784da05f41d24fc19f7e3f042938fc6a41f060ca155205a1c6495a8f4c8290ff9472e2a192908f8b1cbc3e251c3893614628d6c081052d46563188622a2fb05c40c1802ea2f32094233516f893214628abc43f2359453e2bf9170a24b02cc0cb81faa247111c2248c24a23f1b941895119a256216c854914aa1ff032c6de50e989363b1282bc415080e106477a5055882a101c1d05049823600ba81ec16d005d3ce61b2873e8f8b1f146d84f2f87420e8c02a82789e5318043c64f2386c600ba78ac43d218e435c1b2868a9cdf18ac24c8e6f0b313c3e31782289e0706047564eff9d8a004c026910b09a93bc62358ef1044d3bd686b9057083d3bc602780fe9ddb089c235804f23493ba615c8fd89dcf0d9420f4ee3890612142664ea1887a3a8276ec26f06293b6685584609dab014c2534ecd8d4a3b1626b924f09993b0e24c85149d5b1264754c5f90b3d3a8618983898712107a74ec187045135ee3168d7a9d330a2405982d29cbb17dc72e4e9590ca1192748d25702aa1d042cf4e8d8bf2500a744c44904653a0e22080f9062d39fe083823e9cf7116c20f4e779052502a739c80d1895369621f8da49cdf186428a4e6b8302167a733c2e318fd398e1e48fee9cbb12642cf4e5b879211a272cc68b1ca60a541db4e578e86485a729c7691ca5216613482ce905721644154e5586c249da729c76d0d15393e21f846a9c9b02cc4684e4b887a09bc16e83129c8f1c5c38c868a9c8b1dbc3c74e37809e4cca719cd49273935de3168d769c5f1adc72a4e298416512270fc429289d206e031881a9c1f0acc9984e09808a4ad26fbc01523951fbe04287ee9bdf1ac4942483b8d2220ea6f1c42f1d51377e2af942289ff14f427f4089806a02226eec43f272d374e216936c9b9b0aac9924dc9887a4e52699c2b91a65371602192bc90831204420485189022142429c48110a51576240855c907b092c41e47bf84961efa1afc24b06bd0b6e12482da9b8310c4a2e4dbd886a086a6dcc04525bd36d6038933484ef1aac13b4db1808649aa6d7c075267d36b621993dc9b5311049a64da58c5a4d9a6d0c05125753676153914e8b7301bc2dc48678416219a6ccc43b0449233e35388ce8b1b1aa42c64d93890a3c526c7c059254d362e02c91c29b0b1144854891b1afd360622b94349aff358c118875f032e))) (q (ReplayFast.packedGroup 6 0x40e410d5607a422426295fc16d257d581635484a6ac07438c8a356018892346aaffc081237957f63fc8dbd019610f418b84151ac157ee1a9912aa14b35846de84152149458e2249162abf30c9ca6255f7a28e2c02afac8c10c8557ce2c69054abe31b3c34555efa5d22432af6c451227d3b562888ed4abd7109c8a255e988624312acad595124934266848642abcf05e40ff55e580c64792af1c025002e03faaf0c4f91eed576612695d8abbf17e426a4f63a60613421c4cf6307123a6c68a95cf855a397a8d3c44b227d407e80f91a6a80752648cb527180fa573a7fac0c5083d3a7621f8e9c9fcb158c9384f539ea63fd41568fe48ea70d943a94e7b841a39ea80fd40305760afc75a4f59a2fa11aa774d01f1dd23d62aeec43d04da3f1c7b2839eabb7109c10d55d984a20c4aad9d5b315b54b6e21492daabaf1a9c38455d5a9324692ae9cabd0bc62c8aae8c6ed00794afe2b392beab9f441496e4f8785f20bdc7c355cda28e2b72ae5d59716415726ae48b910bc23372ae4c5e30bba2e4a7b2c43d1ec9571e55985e315cd571621f818300a60882ae1c781074d570621f92d307460e84126917cab7f18bc28a55bd885228daaa4c3e703025522a12c24d284956ee3768728ab7330446e08baa81d703ac017527186c649c2342c6770d0a1c22adbc6a726754afe1b192be8fb319bc3ec55b5a9ae03f2ad9cadd06aa2b8a3a9c753232556c60818138ab5f02c409d503d809e40f2a12c24f05993b563528ed487235094118438987220e22ad6d5a515c556ae03d807d28b9565e587835116052bceacb8af29e4710fc10590d71e46107aacac8830c853126861846895e72c34aca8af318914ace21492b2ab532b7c571835315b5569e0778906ab4b2b741a88adeab471124401c643100608caad0ce010465567e226942695e70d3c579559d8c12054a5aec35506a22d72acdc449284d565eacb8afd06aa2bbaaccc43318f94d3e37b8433269d565e1a8835315d956561a78b00ab272dbc8a38b8ea16f246c85482dd08b242daac8c62d1b51560e1ef80ad2b05563e00f8013032553763a794dcab1b3704412949486630d3c16c8330ab17363c9f291d30a3156262fd911103fd54fe21a87f9215a36f43cf80cb2a7d437686e879eab0f06d414983baab0b474c9a48220ab070a441694ddf8c5a377aac0c62d044d55fe1ee828924aa31faabec6a704f955ee6c5827d0d4e1452abcc62d0b3555de07981770441525e00a9496aaeb012c05a55738d521d72ab8c3e704ce029c1665359885a4d62ab7c25718d955b61018205176555ae0839438aad31a8c3ae55578c5e05dcaab550183565402ab3d0c3121d55969e48555277d4e1e3ac9386aac707d40fe85fb032555860db807303f9557e02381f49e1f110478754f188721154a784d738c5a11040798d72aabb10e49ba552b82ba54aa8f5c63723d5556e22c94f283c30784118555984ae3f4aaabc0f504454bce1b392f2aaab06c40fc555388521e7aaa6c7672a9955463a08786aa9f1d9c3b586fcaa9b1daca28473d8d961cf2199c35d0665552e0b09418a09f10ec8274e838e0a3a0a3d0c42f0f4147de33d91f6a5e70f746ad479b802a00940c8437588b20a242288d5b25e60eda180c79b104e20fc1ba8300aa9317e484a5547a9d62012a73d4e7218955161328314aa8709941675541804a007c091553f8dda0c52a9ec369076d54ee1448459272d54e6144845921c954de22594ac8ad315a439f5535aa4a1eaaa99c79306d6107aa98d0a9123642daa97c70b0f490a162fb8284aa5b431492b81552a0d54ae0b08bf8aa53539487193c8aa3718dca8d5525886a5492a93c3c52072374aa92c91f124e548ea758e94aa43093412782ceaa3f098c07b8314aa3b0d9c1dc551b8bd247aaa8cc90d0fee10b4862837724ad545e22b8475887211d2a8ad4f710b5544e05981faaa230f741db550f85e6213aa86c1550bf607e2a85c4050771542622d9314aa07540c63f55078e8242baa82c6ed0e4d540e20a8d5a865f0b64223832f107e09fc1ae8a52a9d710d4a75550186ce356aa7fc15902c61f1a0f1c08703c54136a1c81b1209a294aa7ec31129eb1a9ca7a54fb86d253e63a79192a9ef42a4a6254f5809609eaa79d0a912364ba420a90b6a9e30b74870891f100a42da3f9c15d0fe553be3b781b90b463654a32516f8a8645baa76d4b30c324532a75c7f9215a4314a74c37d24ad539e1bf9256a9cb10b40b390c4a1c310d43fc90ad21c142de22890b6a1c336f4870879ea9c71d7c9e654e18ff243127dac37f1f694abe02c92aea9bf005c00f80b4a9bb1d5434553a3886a4e8c6de54db862e0c4c965c05125955366013801901f9535e028804f073d5356309823ea3d347a442d54d3884a0c02a68c0130319533e8a894a6a99b0e8c02a83a0a997012416654c986920d1403e918e81f700a400d80faa98f114411854c588a208caa61c62b0a3a18642d054c1809a1462a5fc60109ad52f6a53804b073d52ee22c828928dd44860cb9120a9730b8c07191e0a96f1c2c0838346a96b179c2af94b389324432a58c1c127a552be0c1827384e60e92a56d2fb0f5552ae128824f068952a614993d300f60d1a9b8d3eb08a24dc2a53c39f292209e2146c28d068d529630084d4a9470d843ab87511cb145de3ca9176a943) (q (ReplayFast.packedGroup 6 0x132c80f41218d261afc29d847d04d6455446c88d7220221cc0908cf30996346401c8d0f22b616cc26c8893117e18fc3b08ec10e461c843288eb71d76285c36f92168243390c35f915511be0ef434986c119fe132c29d847d0e461944742915511b21a4c1358ceb1a5a04843bf8d349d0b1afca3491549c73019479f4cff99fe1c8471c4cff84d63cf474284cb251e34ec67f8f3f807202323d1ceab0f463b8267ac2bd1d151e8e7678ecb19ea1afc29d847d04d61c8c39086511da63a2c76b868f11c60af446c81210efe3b6a090c6df0e5e485c124824b142e1e8c09046c180e21b026cbc04b1d961a4c35f860d0c3611e42cc8f190da6236446b910110e636c42dc8dcb1bea0e54b2b4cff80ca01ac6cb84cb19fd1e5e02a92e082431e5c090863c9bab3cdc9858dd49da337449858f329b473b8478e920d1e7d23de20d840b11ed342e135861f0c1a145c2ec851491ef04c418b47e18a4e368a104c24d0d5a36d473a826b1b1e3a6c15282088d7723cc47b88cb0fc2002c06c45919b6a397a1f0d31d11ad09ae1359662850301840e992f884d709348d18db504d209ac35580850d9e446c2c88d0b058a0a0414c83e11c623b446f380610d761972768c65d11be0ef47688dda87c30f8498b564ba1d636c21f0c60d0c3612fc2cc966700723ad47938f112c960f842eb56678072599c75e8eb324f6175ab33d3012c97072c8da964aa237386c2c8c5912346093488d5317a62e135ab31c5911c4157c601c928ca2371ab47108db58f2a1e4c24295f09a6f3adc819865d11be0ef476883b31bf5342e1408d0a8b230a042c88d0a99db1c5465947db8dde001490b45919c62468c2c882912ca1164603291a3058a0a642c88eab12121aee01c86ba8b2334dc35a82990b2200e440887db19ee36d40ec96628fb71a4c01c829922360e743ed881100721ad40ec8ced2cc7242446c88d7220221ccb30915b1a1e15542c284d92599446e35587930eba15ac48490eb2cc1164669b8edb2cc6072c0ef81d903a63b2c6df8deb0b22446ab32c39d119d598e14c93009a6f386c14c8065007234da977c05525dd468e70582812346342ab2ac6ef0921468e8d181272ca959863499212acb71e54b2c52938d261e4c1cb86ab0eba15ac24a90eb264d172636b85c92c5d468e14c8e310d6e018c91c4dff90e6368c6b684c5097204b40608f171de64a4c91a807b1bfd33c673a80631d363c948f8881f077a58b46b2805110f21af41268483098a12e47888eeb0a6248d46cd8df919e201ec01980351aca468c6e74df38f2a106c20983431b361c6c29486c71dd533c673a80631d3637cc79247c98f0a1cb2104c2e92ca2018c74d86c70f923c92103c207041233c412387c2ac97077c0ec8dcaa7b300cc01a8d42a61f4c3c46e532ba52a235a967c6b724dd482e7889101241936d6349932a85070d644198837024e236c6da86d50d223a02140d64b05060a047754283ac960a64b2a8127058e482c73a4281858e592c74d82992caa049c73a82811bf24b3c79286bd064a0a0a967c4b727b10a063ca806d259e47c43578281264a3c92b25c2cb058e104c20b83b505320b1c32e88d92202596c35b96612c95596e14c9655024e596c91c82c71c15598620b8413058e0b2c1db84850f2a187c20e86150c1a093436584c30e7a594473884c10d4e1aac7328e6d1cf2593c740565bacb612dc163965f9c4201c4705565d9cda01c477253d98596130c24287950f26093436393d90d15596e20b8413058e0b2c1db56598d8e1c6ab2bc1e52369595614c88d70cba38c2b29c6c50e3559463ca8793049a120c356868aac9f1a5c2bc84f309214c9618d871aa1bf437c73093251d55437e24287950f26093486f868b0d5e1b1c8aa91371dad593679891b71da5437e35386ab2c9a1adc86f8e80ac9b238c9378f32ac971ad435b8e68ac93049c6ce8e7d0a6239a26bece0b1c2236746be56479ce23a5c6ce8d96911b1a4c3488eda8a7f13cc34c888d0a7d457e1538071013d0c8e17c915e80d301a41538323013d59168fd9234a4ff1ec41f2927eac8710ec11056418b5a1afc3b252098c5648242d0409f8d6e027ab1fcf4f05720ab47e8563d88924512b1dc85d10c658e63fc90ad110658de0ca9256ac6b057c6ae90fb2c5558ce01c869909294b2e1cb92caac6303bc28c562d806658b2b17c0632c5b0a9404651878d86461a4d7c4f9007e26bab15c5dd0c814fd622593f525b558a6315851cab2b56549e656278c4a1662b12c6190c161662b11c62b0b31562603b8296a9a3007ca68531b87de1ec498d4015802a004c0549588ac4335749088230ac3f374c9088d1aaa2b5454234561d8852112c32188bf1182232448d90ad10ca4f343ce84650ebe1d041e0878ca7ab4f243a593d4ac3710b48625501889e3432a39c8ff0ec948ae1f4922a9d1b18b47464e9987b63a62350c2b90d4145ce15391729bef082c6fb536f87b65402927c43b28e515a60b7924e8833113c9b7436b86d615a2204c419007a1bb42048316845b08141164a01a95628026b7c44f1add514e0539452ac332fcc2ee8bf0ac13109cb045533841e54cab0bcb370bc22f026b5c4471ad544f689e8640ac2b10cc3ce56138862086ab08c1b92445583e9e19098ac1b100c1dc560ba28e2f22914c42924514c861f59320ac13) (ReplayFast.packedGroup 6 0x2422408cf011e4e13cc2bf8c6e8fb704bc34c86ed00de010c09087db0d6a1b5c8b888d90af615fc880872d251a3bec3bf8f068fb704bc34c86ed00de010c0908d0b095209ac3ca841b0f26102c78084f3141a124c268886910da012c422827905d2487c7929181062e37cc96a8e74825f01bc090812f1e021ad48b8857b0afe3bec783877f1e19174678985d91a5d04be097806f0242342c2fb85d10fb62044790826b0bb23592408c26b09ea31bc2bf8f268fb701bc2e88f1f1212592c36c45d18efe3cb478f8f3504d617646ba406f84d61744985861b0c1a01bc2fb85988db309ac79985d91ae101be037869d82423892257c03f107101be2e8806f095d07c62938f3083df149c6b6406f89e613d40f8826b2616015409084a9099a13440f787db0db245440c694df109635c46b28d470d3a01bc14385271022353c9478d6c909709ac2ec812b0a52367a36cc4f509e609ac02a86d9016a01cc40885d91c6920462948d3e8db309ac98580550c1a1b6433a8da904f11f6e02a826b0c1a4d240c781911b52537a0f8c26b024212a43cb83950d4e4d246b484cd09a207c43ed80ed031d12be2e881211a1612a4135860d18de04bc257839503e213449a4818f1b521f6a257c5d1025e0484685826b2616015425484af0e96317c2f785fd0c0231c46398b632c6a2ef42688a0d15ea1b66205860d0132570406d8226895f1744097826b0242342c98584a919ee134479381ef0d6a2d8c2578f330bb24a0c6b844af8d261ad436b88d911ae4404439928d000214842578555259a5062097c121025d17460908d0b095209ac6e388110db21744637884b1b96133c2bc84791bad212e3c28dd88db304846e3860d0c3615ac2d090050f06373c36c8dba902309ac27984f50ee737442ec8d428db31ad436c92831a851b66349826b0bb237446db84f324d2238a2e8c1211a16371c36c85d11b9609ac3b9877f1b9e3c7c6a185d90e591dce09084a904d6102c20b83a304f6012c26846d984d6102c30684170c361a9c35594911ba2375c2d084f318de1d2c62f45d18242176c097c4a90999048613587930242176c3b98e310d6a04bc355930b200a1d741b683971c3620448aa924311ae23746dd8d0310e6212c02586b5246a36ac03a854f016a072c1e5412f9c621ad43b981210bb612a4306861b0b3222342e88edb0db2235c0938873246a37ac097857d1b7e21dc269412f9db6176c30d860d0b3209ac205841709a6012c43b8dbf025e285c755412f875e4a8c0978d7c8ba304842ed861b0c1a166471886b50ee612a413585d109a6012c4548a0f11c2236446b9243220221cc2eb9235007e36ac6a181312545283e35a8cf28ba338c43b981211022176c30d860d0b321ad42e885790af634d46eb887722aa380c46b887324691746718888d0242176c30d860d0b321ad43b984a904d6102c20b8a0f09a6012c2e88877074609ec63086a719de33ce9218dd699df1ad423e88e10e8a236446b924311964404b2a8dd08ba31ad42ed84a90c2a186c2e88c750b5a16bc2d38e0319de49bc46c87912202124426c888f123e4f343d88c68942f0e8c1be8c608ee704842ed84a90ee6134a47bc397200a1d7243acd2d057e3a7a3b9c26b10ea4c2c23c8e310ee623dc6dd82bd1b6d1dce43a84790ee638c247bc1211c621ad418c487590ea38c243bc075009609ac205860d03ca55d48a88131044d21d609085db0c3618342cc86b5111a21dc76d8875246a380c47b83af1d020a9c75248f790ee23da43ac875220237146eb88a911ef33cc75e48a984d61e5c1ca87db0d4e23dc9a44877911a1ad4090964510ee22a450b8e61057a397a50bc2ab054e3a1a454c8a91bc20a9c6f248a9809609ac2a792a2914b39941538e8a90ef048444686b500ee2294454923510ee22e450b85791dbe1cbcb204a17809609ac67c92a49153048444688a500ee012c1358a17075e38146f58579115233e60e58cf58a9e02d2454c5ad11521f0250bc1210bb622343c688a58d6a04841d883b3114a48d46f382bd1bc9229635a91fa8ee733d4755420783ae4a92090ce2b0996285c80f8cf9142e1dcc3a087891c621a4409088a5040e3b02452ccf9099634ea103c6b50db2235c43988d92202237c7708065077a11f414088a5007233bc1d9820699f3132c3b98e310d22285c090877919f23b7c75f8cff1a72242446c88d711be440443983bd114933fe67f8ebe8ee704843b98d051c75229635a803924260a0468784930aaa13644524d0582421dd471f47739e363c643b98f1c99ff0af47084cf3857a3a9250bc1211c7e1df42548f110d6a3b2c788869304d6183430d854f09a611e42cc8f190fb6285c6e547db80960e540f694df0321048625481210fb63c446cb84d28fb7048435f847d04d61e0c2658cf319fe34a469a86930da6236446b910110e636c42dc8d031a0a1e5c0f892ef0ad61f6a67fc12119e61afc1358cff0f2e07c43468e310da6236446b910110e6484c2dc856b25de376a67fc12119e633fc3c28f2c99ff00e403287830d7e1a4c36988d911be44041de808d057e33fc6d88ea499ff0afc6db4cf38f0a3b8250bc86f1b611f6e34986a7075e1e8c69a8f331d02484c8758e2e8f471a4c39786d311b24404b30849509221f6c69641219c56048471846c18a5a224a090c7a30242))))) (q (q (q (ReplayFast.packedGroup 6 0x106c3c984130c1a186c1268f211d9e34a42ec86a71aca36d43458e9b09ea39d43638f25068a0c945878c55098612c405782a31e2232e45be8eb50bbe07cc2cc8cb6827f04fc7188e1b09860a0403c824d1b6a1aac367910b24a2185430d83af1a810a0601884f30d1e1bb4242853b1a1609ac3ca87930c1a186c12687290d8e1a2c35582811cbe3a042618e710b32593c2bc81a710da31bc33088450e5a1ec437c835519ad0a0635b8281054e3a940d384c31d2d069e0d3964e85031adc363868f0f2a1b5c46c9101251a0004992809e827f04fc3768485006214ec3ca8793049a34a46988d1d0d1e1b1c23d84f30d161aac69a8281250a236446b910111fa4a34b278491000a00046928e570cca0d5c6888d15054e027c18d965a86af1b1c042910b0b4a17043b28d38850334a43598d3924c2135a13bc12b0182465c05a802f02d611aa0d3d10111b24a1209fc6ed00df1c2ca4e803180de389413b80310d3a3baa018c27700de3bac13b82811e4a3b3c01c8e2500621a64242826b0836104c1268e9b135e3594028835707c2365436780851b6a0d24500910b0d5604b48c7813f0b4a06fc25f8f27045637e47888061034e1fac90643e19d6a3a6c7928e750d7a0c9448184bf03be3c421abce2504ee0f8474d82811e4a3b3c0f983571e4e39d403191f1103a12fc90543e19d36021c80f82a506ae39d2140c2771c4a1c8479642779c4a09dc1408ed70e423b82140c2771c4a0a041f0465380ea288a1f0c06f1c42130469887211a750a0613b8e25050201bc77987211df10a0613b8e2500621a3c14081f310363cdc3298e7d0d6e0ab403183e11c5d194e1d88f3b0d66194c25f8f168f470ab43d1481b8f2a1b1c38d831b06ae206c15f95ce9037382c3d1c063013d0a0671284bf010e09dc712901f10361adc359886b2202197446f83bd0f463acc7388f1b05020ecc6fa486b810e407c93c481b810e407c018881b220223648fc481b810e407c24280310d1e1e543c9824d0dae237c1de87a31e2e1b1c34586ab0e42368a3d1c039241a45ec3d1881b10d638ea13bc2771c2121ae135824d0d564c2c43a47a384d63aac7598ebd22f64c2c6dd41f384d61e4c355930b03e509de71288690982389443486b100621a3c13b8d1d057e1b5c46b88df024e0ef43d18e6506ae3aac25f92e71d951e8e192851e86af185430d86cf010a0ebc1d8910b097e174a13bce2510d21ac4018868f0dda09ac4d7835704ee33f49658d3510de11ec358886b0af2175c3d180011a7223bc1d88d1090d712fc69242778d1e26bc35886ed04d60afc8db88d9220209dc9658e3b0ca612fc715427784d6106c205831704ee35c46d88d43072a4d221abc86b203e46dc46d883711b2440471288690d6200c4347826b0c1a186c248963322e221dc681930b06ae12fc2cc43578dee12fc2a583572c3a31da435d01f236e23648808e2510d209ac43584bf1a4a45ec2bc8d03261634d243bc31b064a3654688486b9c4a00c48db88db106e2364880803910d6456a43acdb51b6521ae37b871506b121a60378e20806301bc0188eef0e463be23edc86b2c5d00c613587950f26093424280311d9e3c842ec86a71aca36d43458e9b007e39d435786c71e4a0c942dc869d898234a22dcc2a500c64b64b174031890a1e543c9824d00621b1c34586a70e423cd2138d17f0bad00c6126803104e236d435384c110e909c670882a71c1500c63ed827100623cc42a1812e80631ac48db88d9220200c42dc8039098234b22dcc03104d61a7413c86ab1e66175c2dc484b850237ea34ec04b097e1a72018c26b27ce04bc0188e128fb709347698ed71d161a9c6da8e6511aa018c2608d1c84e3121413587950c3e107430a860d049a09c43ed964d236e17643538d6d1b6a1cf401f8e7d21be3cec949883b1e6d1f6e34989051d4509c6242826b0f2a187c20e86150c1a09341388e9f0bb21a9c6a98db50e7a00fc72f8723097e1e1c949878e84e32364880826b04e23cc42ec8d6d007e12fc78b917b0bae375234ec26b1e2634b48bd86531da109c635884850f2a187c3c9841d0c2a183412682710d961cf437e86ab1e66130469686530b7312fc789427191ae049c2dc848504d6106c3c9840b0c2a104c30d824d1b2a1b3c0428db50dfa09c48858317140212fc0df85d28b7316e43918e7909820c9428f8d2c8b73382c192851f098234ea0f9c78311ed04be3ca95d682430af4749406f8d3a1f6c135812f00de17646b28529109634fa037c12f0fb601bc09084a904d616e474d8d650a52366c9478e75054a0a8c69481f31d6916e63ed812f00de212c29486b51b3e20e46c382bd1b120ec41d78da71af24a2c2dc484b80de0484254826b251e212c4348e5f057e0af468881f31cc121a60378121095209ac15682a70556345474381f380e604ac0f995749097354c1538d4e825f04bc42588111d35212e425812f0fb601bc090826b0e5a14a425488111b364a3c73a84cd05461e1475a484b825e1f6c38e88111e5920e66cd8d87054e360a3edc12f04d6149c3ed8f310bb235b479288118d6a49ca3edc6ed02421ca2097c12f1d9d07ce0f984cc825f0484763806f04d6149c2948ed71b1a4a3c452406f9c3604bc037804302aa0484685826b0c1a186c3ed86ab0b42204435a8839229e3c1a41cd28d21d6) (q (ReplayFast.packedGroup 6 0x434c703420980be07bc01886ad04d6183430d8479064907ce1e9913080bf09ac0188d8f0d5a120c3ca87932606017c097d1812395017e018930304d6363c8e58031260607bc264805f04d6363c09787051e2504be01886ad03de1324b2886c52606017c1358d8f025e0824123930b0f2e1e32097c03103de12f4b2886c5260604bc02f86af04d6363c20d840b03e611e4140827726fa2bda104c03103de12f4981812f00be09ac6c7857d041211e414082770e0a3bbc73c91fd20650a067478e871cbe0f847534277854e0af473042478e0a37420f9c1f304131c1479941f38d221b4c38288d71dde39e4819887300e2480a0f8c72f240646443a6412f83de017c018826b0d5a363c306861b09923c8409784790f2e16743829302825f07bc0188e9b09923c443308eeb2ca21ab424187950f263ad40f88e75230204ba0f8c2a323fa149c79586c51e4907be01881ef03e608240f9826b00621ab40f88797255e0e5c0f796510d5e091c77b8dc30d2200d474782bf00de1b5473488df077a02241d78df0848f093401886ad1b6a382c018826b255e07cc12686ad1b6a0a0402f8063050507ce135803103de363c17496510d5a09346908db50d8e34546948d111a620a9c43b917483e307bc01886ad09061e5430f841d0c2a104c3068417049a07cc6908db503e107ce0f780312ca207cc3678e2083e707bc01881f30413082477541f383de07cc75795e51cd107ce01886ad09061e5430f841d0c2a104c3068417049a07c639e83b683df12a429d84d503e6019401881f10f2a120c3c986ad2302017c1358247203e07bc09742478a761e5401884830f261ab40f891810f0a1caa0f9c7950062120c3c986ad0ba207c601881f10952017c29d826b1b1e3c8438281f283e3091c2e0803100be09ac9578065050207be93a808d006607bc2ec81f0848f017c018826b255e091c03282810b2239e42ec827725fd16461358031255e0a04032805f05070a0c70892752c5d0a0e01886ad04d600d413b85d91ba247943cb8eb684ef00c4356826b00664f643cb8590848f00c4b2886c50e1611f402f86af04d64abc1b68d8f05d21ab46758d151a2234e412382a700e2479468c83970f2e34d4681872f10761a4414188d9063a23d490b874d0aee1484371889480bf14ec01896510dda09dc2e4805f1a4200c4b2882770b9234a43478d150d5e188468882a726561b5a310c2770b9200c435684830f2a1e4c2e8d1810b81172613580311b1e1bb420d840b062e594433085c90d9217443108d911dd63a3c734868f00d118862e4826b0062363c376841b08160c5c2e896510d8a1b2435785291b06369c6cd883900e21a3c36b88d7024e21cc26492032c8d172613580311b1e1bb420d840b062e18842e485d184d600c495780590906105c30d824d0ba1188633086211de5198625e80308c431bb413580311b1e106c2058317006212f413592af00b2120c20b861b049a14ac6c885d180e604ac060918f016a44a4929903d02a5172629487e08b83149c69845b984d644c495743e1855647f213bc6ed04ee0f822c8cd651a9e57946ab43e18a7600c4b28805f010e14ec26a4389a78610621abc1df108d0c963cb859c8503021c20d841d0826407c15f838884ef00c4b28813f0d9212ec37685f7260645243c28e152cbe382c8f28e3083e73ae4981413f8a7656ea097c5271e49017e3638728806300c429d813f010e21a402f86cf010a442c2f784d680bf017c434813f006204bc34781f31d16399403187a311de0c6cb2d8ed683e700c402f813f025e57c488088d91c5e382a097cecf1d3639d401c869909e61f6c249405f827e04bc7698f2100721a4c02f8e791d3e01be15686b70b91017e097824d0f261e54434848500de3cc4363868b0d563ccc09f8ed300723c84135928f03e6367c02f808d0fae0ef488088df241a20ec78990330efa34da037c06f025f09dc4348485027e00c429d8d0b04d61e4c12685d90d4e04bc37e8db50d8e0a0427a8d651ada354c6a786930c410a0612688690d4e36d409f8ecf05023a2c732806311a909de43480310a76342c135841b0826093413b8ed305021a9c3858db51d1607cc1a28e65064a315213bc869090a04fc018853b1a161e4c126803904ee3c84353812f0dfa36d474d86af0d8e39d479283250b7109de09f8039010e21a4018853b09ae1a4c8ad887122021f7446c81f304ee24141ab42778d2607cc13b93271cf109de0f98869027e09346da86ab1e6620ec819877d0766212c75b41f383e621a409f824d1d363a7c15686a70b2107ce4348485027e00c429d8d0b0f26093415f82a51e4239d409786cf0df904fe434803104d6093409f81f304ee34b468e85d90d4e0d5c67e8db51a2a1ac47858d1084ef09dc1408e3506af1214018826b0f2a1e4c12685d90d4e36d434586af0d8e35b47518f0b1cf90a0624287950f2609347698ed70d4e1b1c3454277806214ec685824d04ee3b4c353812f1b6a3a2c1748e65054e0c948ba42778d6200c4135869309861b4c46c910122720a048bd82770db24c2c3b9428184d6187c30a860d0c36174213bc6b100621a4c36988d9220244e403c804b090a14ec685826b049a175c00082770bb21a9c6da8d5324ce353a13bc40b0c1a35a413b852b1b3d07ce09f8485006214ec685826b0f2a) (ReplayFast.packedGroup 6 0x133430dc53b2c3914fe30d853f08520d5c328865513491a6e4608661a15a4f2230dc4290b2219443308483091214fc746869b14264f2487c861a8d370f0c332c4290c9519863248a7d0a7e287432ac3c30c9519462c886490906122442e90ad0ca2195453e8e8d27922aaa32ac8631106186e30d86428ca3218c44183570c92121424189d30cc2190a2c8c65106ae1924241865513a627342c8885d10c642b444193310c821d042ee8e6b138d19561f586550e820d846ee46618a76133232ad331123221942c8c3eb06ae4b6c29f86550b2224ca32ac36108be006c105843f02f237741cf94a72aaa1d040188d49219256a46b789468ca31214b08464f832e425a326d13b0c79189631289568c931ebc2a586588c8f115c98a464588aa45aa191c69b064517d617c871e8b931174a1a45af8c0e11aa238c45308e210dc9e489b48b2312142418601015e134a2bac45d047d153629390348a5b17246ae44efac06370220bc249049620fa1cbc43724fd0d5e20b83570a5a16bc2778aab072e25ac2ba854d1556084c242802d0036120c26780af133206340af8fb88aeb16bc29684ef082e084c2a685751f461804a3a45759556057c30089988a9b14b432684ef882e13bc2c88e231c4a191c813454188921912277c4ef090a120c2a684cc89df16bc1ab841709de15041cb89608a834074327902a89df006c10980290a8203f41ab84170c920e5c2fa895d06ae080c27c84ef1c0e243448b87d11aba15d444946498b5e25822fac487091234bc7c286491f1116be32885f50b5d1946296896b0bee189624284830a9e13322e0c43706c20f346b0452d882e190c2e0852d090623043fc90ad1b7a381c06586ed0c3f150c28c45c186ae170446087f9215a36f427c8e068b83105c321452d882e190c1ab84831182170430f8a9886af189420b8357090614b430f88c10c861932296c52d0ca914fe24284830166134a296c6250a8615ac296841706ae084c10184830c62194432188bf11821fe48568d5d1b7a495c70385770afa224c278853f1d963b24867452d8c4a105c10184870906181c3288643117e23043fc90ad1aba36f492b8e0701961bb428e86610aee15f444984f10a7e1214241908920fe14b439090868cc3120c20b86510c86230430f86558c4a153c4b046518c4a105c1ab864d8a9e25aa30fc5f70c3d1746242848329010d5e2e88357090619243278e1b1c32433a312c4170ba3120c80645418a82189220bc4350c36105c2e885db0bde17f430085f7155e266455585550ca1191e3268647219d1946a3e815f0ff6226c2c145d18c36176c2e8862122c9174630d85db22ca14ec24187f91b7a032c8568e070dda146430d86610a7f357c300898e882f186c2e8853b0a7e194420b8655118242b470384830ff236f406586ed0a3219862fb8a988cab176c32046518c3614ec2fa86251531105e5558aa10c56105a29fc5d10c36176c29d8435042619d4242802d0036120c2b585c1118219443008641031a2a844b5899928fa057c40089191c0e1bb4960853f008a134405882791f3919462fe861a8c97112c232464587921192312c627082d188621a87f9215a4d146de461f8ff242b47488d5c8c3714ec77145d189ea13cc1d645c9a1c6381a2e0c7f9215a35742bf92568b5f120c24486250b5e166c2dcc74102aa48122d7c4830912589a2c9c801189516463288e410ca219143258e43219d12be30390b8882f121c241943d0a2e1bb41f0c0cb075b4b4470343978af215ec90243578906405218cc6b306310c961d691f4850704c4a0d428182c205745df427788764d72135c6350ca9082634c84ae83e307c47df85b1203507c62d785ad1f9107be2948f94825f0acc09082b720c9048683d82af20d9017e02c80311b26517a018c24d0f261e5413580310906363c35692af2ca20db402f81ef04123bec13b8eb1024215ac9818e931e0204bc24187950c3e107430a860d1cda07c425e873d1a460d5c78441f19cda0af4772965d23fa235478486c51e090486104805f1e02082402f82771d6207bc77d80312ca209ac090930b1b8e07740f88f050d8e1b243628ee52cba1f0478441f1841209ac0908031255e363c385875925224c0a090c20900be09dc75880312ca21abc78381f1024249ba0f8c05f041200c4b28826b255e0db40f78efb1e0e1a440f88f0511b223d43a6872f1e121b2c3668ee51cda51c4749427783de017c1048efb04d600c4957836d2ca21ab46c7860d0c360e5c3cb8f070b3a371c981857d1e021a4494881f18d8e1b243628ee52cba07c4784420984d600c495782090eb209da104c26b006207bc10486ad0f2e183430d859d04ed0826018820904ef150c981420983de00c4b28826b255e0db42b584c70972082468c8eb51d663af4757869100ca07c475f86c50d9a3aec73088d51d0d0826018965104121b3436284c7203e09dc6788d2884ef00c4263901f2ca2082436686c5097209ac957840b082e0e8c0c082770cba235c09382811cd23bcc5198e8e8503106c20983451c2200c4b2886af11ae019446f83bd024e07bc1359649050239f4b168dfe850347c473881df0b2509de6908d151a62344403888d4841300c413592af226207be0f7805f1c4907be262803080bf00c40f784c9006259443b6820900be16e40184247886a))) (q (ReplayFast.packedGroup 6 0x4dea07dc48703c624444b580fb2716236c29d8357135210cc32188c1215a1ecc8a3879d0dda270447a87b10afd25ae2a788da92bb42b48a34943886251f2499c3cd25b9244621d937a8543114468d429d92220a7415782b30536417a14ec2a1053a416a471c7b10f1d23763d8924e91b7006c3d8872a915304ac43b46498c92408c2988f9090ef006c32485270a523e4a40dd50b1fad1ece856879f1c0e10cc4d446998f961e7a343c2fd05ee41ba341c699135d19f63d8904e8ceb257437b8942890f1ecc243465188362372243c54b090d192600d8485202e3e3c2959018890f006c39544758aaa05849ea4471a1fe04e21c5c03106210a8682c82a120cd0cee2ff86488037006c014d1cd03c5006e328801b0e16206c8d3895680371ec49c186830cfa1c6c34384570ca2206c24384710d0619d419d801b0e3a11d4384401b8052006c07e848311c60d5c4e0433b8d0e115c106865108e200b400d80290876413c991871d10ee03fc77896430c0e1834316823f03220cec1c5487788ae083433a801b111a0b741898ea107aa09ea343c65110361c2c43b46519036121c38586870ca2236c22e89330d3a22a246dd1a7227e11444f446878d0619f438d868711ab1ec413b46878e16206c23891a70d0e121c341867d003600a489f845111aa1c6c7128119027204ec46d81028d0f11c440d870b227e190c228844f0d0e27a4526896182325422454c81b08e21c2c31e88bf0d0e246c31b88a8928f02b4a2c490587de4c8a412c3d721b5206e2388487120a251c34e867d0d061c6c08c845d0e16209440d844b227920963d88824928f121c238870b0d3a251c228913c928f14f44f6490588e214f44ae49018bde3b8a44aced92c01121e29d870b2bda121a343c70b117e230448d88e90f561e941fc844b15062a4426c89010a65121e24384710a761c2c8d3913f0c862a0c4f483f9117e230448d88e90f4a136429b8533111e041c2d995091521121e24384370e421a0c33e935d0e35121e29f853b0e16469c390848726962622243c4870bb61c8429d870b227e190c1f988bf1182246c85687a50f3a1d7caa8448786ae1a1c4da848714c91a1e390853b0e161a1c217863d117e230448d90ad0f4a1e743af87410db317dc3c344878e42121a343c7210a761c2c33a802d00361a1c3ae81910db2271c545904f11291b660b0874b1f751946341867d0e35121e341867d04ee1c6a238c65109ce1a0c33e8485090e120c238862f0a8656fc28b871d210a423483890910d6a1a4c36c8fd90bb20a6487680391ede0b1c38d90630636457a238c3570a8619443858487090644fc32183f3089623044dd90ad0f3e1bb4a2a89c70f620f64238465785f2195a36cc693008a0acc8764651890e120c29d86510a2a56fc48292c106ae26a430386d89273041c9b846d98a761c2c341867d0e361b644d289391376115434e913d08a224cc4cf493988960d543d5909d25b515d608c85749267046411f490586ae24ca34ec5db1dc5194632883570e0a1bb438589050d3a24e448f90ad0f3e10cc4a149398e164fac49c49059352267c2198903a1ba4faa328c3570e3a1c14376853b0e161a0c33e89050ca226a438d8433023211743cf890d12361eac22589bb120608e2482c6ed0e0a0d5c499871d209e251c482879e928f0d5c499871d209e243448d870b0f56112c4ab4905885210cc517490388ee4d7420383af068523de3fc96128ca3121c241865091eb121c241962891df041c065813691b710e471188da91c74034af0902091bb00c418948a9a27a4fac45448db8c8a0cfc86d48d586ae267a454c44b13d1229621882fb043515ce2b9888e912b57b44f9488d8062106c205831290ef44fc22889388ca318bc328487583b23e6a438c429228521beb0090ab146d21b61ee940490d7109cb1e4869885258f23b9c4410ee5217e2f0819d0721212e8569330908f0d54a4a483b8f7a119241cc53d0c8504be2a780af027504860978120904b441c00d802908ea56c240ec44d2c3d206e29e8a828ff700c495847f58ebe1fae22d81b125b91f863ac85fb1cd51f7607681388ee703b486a458584ae0d548234489a9ca4e842c241e392d6174454a842908961dcc29f899903c61fd442f846483c7122424284830a9e13440f184cc8ee71dcc2e88a950a7e4e123edc5f70b3d1e8e3a58fa88ee71b644b5469d890e120c31785490ca303bc28b45d187b246ba237c43708dd1226244865088df0f942374489891218b44b584850906153c26885d10d39122629f899902aa12243b9465193a614fc32885f70f451f0610285551ce6580234ec1550a7e2664555816114fa10fc3dc8aa1143a19d400d8e4f0442181c06580ed0256290c13c869d08661f043a08dad121a24544148881281a502452e857513f11f061e983a4891305542fb84888ee72aac0b087728f7318bc07782288913120c24495788f4714fc4cc8155090619440ae859f0eb229f23b9ce4f14f91ace21b86b28e7b226c48993308dc718bc9f946d98a9e174229fc6010a7d1b5621787b927911b1e05781fe8d7b209486246b386c20f341d1469d8dee290a32ac53d281d1946555815f133115fe2419015005a006c0c68357138e15fc7d64625889e44f22c8c1970ebe175229fc53f2716189229fc5910a7e192453e84850906) (q (ReplayFast.packedGroup 6 0x3dca702c3dd2a410bde17b8e089c07520c2324e01884e40e4a3f4dffa98a52dc9f54dfb832e16f26f9c4652c12216c43180cb2152220c1198643020e14ec09b4dd1849e094422e868499eb26f44c58dd314d128563768e1e8f470a7c2fb84992c4911de2f1864088db11b43d1899088db37446f98a6c87db246c42783210f550a062298280853f150c76142818502102c9bc428185020a7c8d7937908da11dc37683ed0e5a00640108cf488ef46bc9bc846d27050a7e14087b126f211dc21d843707da4e0c14f8a1513f50a7e127824d053d28560158019031609344d18a0512ee05747cf82f91f391a1608c8342850300f486b8dbf087610dc6fd89fb140a268c00c802b049a473450c938b031625dc140815d0bee3e7c7ce8fa71f4a0bdc34285e1274618aca838a149bfb152409e4dfb87da54826fcc25104a610e4aec95d1083d1e8e4bf816712d90a0633b86890eba284450282810f4537d621c801904a20934013850b8a1657626f9c15d13850a7eb1f8f4f1fd20a7c7ee4df19fc63fb414d8ffc9bd71fe485694eb29ce3f526f3c24f04a643626f2c3f12a41243e4cf890e9bc30fc46edc0ad28493766127825308b607143b783be9baf0f743c64dd588964f2486189889ba3057c0b089b09b9f06e42d14dcb803200ac129824d07420e7c3ac818c9b8f0bf417d8fd29b870f04a904dbf849a093c8b04dbb9faa3f9c14d8fee9adf116416e83490416110420f836706d235bc07080f3005d0b360538263059936de144912e952b0d2454a83429b6714f4572488b869252ac675465186c227b43c980310ca2222c1d04db18ede55fa6d5ce010461369e1b093d29b0f00740098d869b470d841e883a29b3f111c1a8958c9b37117408c82389b2f11246c8c6f71ae936360cb870b25d936261a8890e9b0f18d467b81150475360e50693c884331d7c10c4d7d847e51245504d7b804a007c6854d798bc21902290c5210a4e223c48f87a49aeb10a49da84668f971f2c9e44d6f85ba35ba6b8c2dd221e35be1a190d513760c426b6c3eb03f11af621386bd10ed35a63fc90ad2a5935960aa87f91ab9355e38a913e933f267c42d4d53a152425a6a8c44b1a9f108ca934d4d8c6a40fc00d823c9a8f1fe48568d5d21961e726a1c44b1a1912260b384889a830674a334d3f86120c3420f40a9815202740174d3b8ede06e4a324d3985f6036269bc0c1009e006a69ac2c125cd34c611f8d2f8806089a696c67907a60d8433d866f151534a66c795b70a3134961d28d8f29851fb63728708811f07340474589a2b216243ae4145828a0d7c3f681a49a4714646c58fd89a4317f43c34d19923e24943fc880b1a313476486891721521f4468cc23302d335740b48dbc9a2b15542de4d11825a469200dc01b2161005600d80149a1f006c7ac4d0b80365702682c01b25a5340e00d8f2299ff006c81e4cfd803645f267dc01b29b933e600d949a99ef006c9294cf380365532678c01b2a9d33be00d94a299d7006c8244c7580363c525b3c01b1de92abe00d90569557006c9944aa1803635ea54cc01b1aa12a5600d8dfc9117006c44548e78036239a548c01b1a991bf600d86fc9517006c72c4a838036391a53ec01b1ca5299600d944494bb006c8884a4d80365142521c01b222528ce00d93c6945f006c7194a238036462a50ec01b23011a2e00d868a805f006c01748218d6e018c15a92390d6e1a5415a88208d771aec3a64a1787a644ba509c55527a9283e88283b8811f00dc030808e941b267c4864617829207940248616940301dc337829693f31ad494b49f3878a21ba4f6c01b08b20b741b090c9243a084420494d7005e56ac72849e9886a03549f149d3882a101c1cf481385660bdc40940eb8036037c07549cd8036039c85f49c79f7a3d540e68fa0938327044e38c770bc231d24e3c5e30bbe31e24e0cb6516d217745b349afab9226ba4ddc01b0d4e37f2100c01b040202ea4dac01723c526be66f8ce10bbe2e52152cf53135e3d741528fe8935f0afc1538f509353539460a446987860d54234495782aa42624a7c419214e452a49ec3d1259124be1e0955a90ff426443b8155253d1b0629791088d3b0f7caad461b86be213a29fc45b03620f4496e44af895e430207dc119287100a644d887e803714fc00d40238aaa18f445f891b11421ea43d285bb07f21b0200dc0290036008c2ed861b0d39006e00d802381f6008c4ab46758ebe33ea00dc0230036112c49784290c82230446490ad10ca4cc43cf84650e821bb41e283c9129e24f44fe86750a861ca2438c44b10e1269645f899f923610623dec6410f7a21da4ccd2891181263e08c845d221d262621189888b2342a448d90970b224f324c4c3c508c925ae1e992e8920314ac89e48f58e2a44f2454c45d26a92046432864988b228dc1e094f2890b1dbc436448388524742016d59b23a20c9c89e4023805203ec242848311ea008c2a784d1005a1c543248a4c805b006c242848320324044811902d115220447be40238a9e240407d89e91312006c242802d00460724548819d1f81192608c864891eb23d446090ad003610a43cf89338dda153c39448f58c86190429d869c90ef109c325464990ee006c32448db8a4e40923d9c45312650f361e6912e8aff1154872448781da0c421abc54f0e5503ee07d81e38872) (ReplayFast.packedGroup 6 0x113c12695d9088226dca9f891f0a9e1ca438587aa84a7090c065896d04a6111cb0482030196093c1268dbd0fee200448c925706e60dec427831d1fa1094e8e6850a8057008449f82530dda09441268329090e25b48e6837914b20eb40658311087a00aa1bcc251049a121c1bc43298dda0ca2285c02b14b10de6223896d084e080c376824f049a381c123890d122e0f043e889a71aba090c1b88379109e0c7419090450e3a4102194c44b128a0d4c49d84290f3e548448c82a387823a52129c6ed127e094c06583ad136e03b44a942538dda24fc128824d0622110421e89b714c2381c48b87d11ba626144a98de11b7e2822010c253127e093c128824d00420a8c2bf898b0872191444683110e3a273a151c24d04a2121c6e889b713ca093c126953f123e20146ff4021927e093c1288021049a0a8c2bf898b087219144468311231e37d438e904e8547254c129c93f05460ca4129892b07820f24515425384a6084c194801904a2093401386770806142a33bc25304260ca418d824f04a20d1433b824d0e0a0c54065867f8896582233bc24d29b20c5438e90311fc6204c7c042538cfe19dc12782510d12094c4b6820b0882576422c834516ce1c74721432984a20934243896d084e0ca4213824d2a7e21743254329849a09442438dd11b860ca44eb83c912e50ca64bb83c506522812151c93f049e09341518a6d1ba229cc2258a1f0782376c4ea89bd138654946ff4a1f884e093450f846494e7093412884871c1129b61518de5127529a622582469457548449d4a258896513a4cdd22910b924d6914891e8547093c128824d133610a422589d7126a11741a2870b0f56249c43282a308c9266e128824d090e266c2138e089337093412884871ba2275c4cd844b2a7e247c42e93cd08ca1d7c1e08de6943f54fc42e44878882121a4ebc24f049a28441e0829c927f0a045158e0513f60d4c49f8a1f1ba2275c4f7c45913dd28467098a3693df093c128834506861c2c49c49e1a98a0c9c9f549cf849e3fb41268fe302563d848188037055f1a5403742a3855e0a8c7e849b19bf20a024c5c4551bf125fe213926a9297112c8a2464f88b20efa236c3df29dd090e1218a6086ff1d243a2866c865310f41e98dca8057090c4b6802b089654941bf84270406093c1288253049a4f343d5875f0c9e216c42e90a90ff242b4a7590991b7a539c9988e0702aa0ddc065846d109e0f7c17983b70776379c81d8403032e0c4419490971819193ea9293cd0ebe109c1278465078253ac1e183bb100a065c84b952113a900ae121837f12da109c00c802b13de116c0c5846d0c9e1d7c2259525279924a63fc88c11af1193e1278253076e0f0443b446d90ba218c3fc90ad1106374c6de80cb0c82190c2ed853b268a53b44c5424386fe15ac8e6896d14f211b445f88c1119242a448d87f9215a219484c933102aa1d043278a73048625fcb0089e108b6093c12993cd10ee1d7c1e083b6848724a412181cb13de27842248233212e019c0cf816888db15ac4d8846d0e8248144a593309363093c00c802b02aa062c84c83df13de1fdc6e789e12152246c5399097132319043aec5b11ac511b6213820308da086c3fb8801215224643278e0714e619046bc864312fe27bc75689e114d2425c27585ab112511b6213846d0fee200485489190c9e29cc6bc875d12fd193e6ec855f0bd242bc3b789e10c0e193c2e9446d8ad6109c84c894b08da381a4a5c929049e090c48690a91296072c1ef89ef1b9e278453984490466425c033819f1a39252e48690a9123225fc6bc8a731bb227844d881cf212d11b63ae897f1af229cca96862b08da33d23aec643268a3ab4534446d89ee190a1bfc6770d121d744b689cf005600640c9837f14da252c236897f21321fe446084769297252c4f789e09297109c127824d089258ec23284670782252c6ed8a0505460abc1aa90431f5e28942be8e0a86ff00ac00c81932a520dfc4c849ef849e094c1ef8a52932311b44c890991a9e1fe422488c113de35e46ec8aa286ff54a4127825307be0dfc5088aa729d620144608a5313de190484b85db22492a9ea948427049e094c5538a3714a627ba553c427049a37ac42e437f87862a9c7d083c3049a3f541e1837f053631249984aa7849e093481d8fb520c1273e8e6896d14f254a455349c988b652224e1d53f100926f650289fb134f10f44d349b1884e21944008a371aba25cc0ae89e08eeb1df43ba83a493570f3c6db49a784a609341cfc3a10b720e7a178c20310b6217442787f905e2584a4b6ce0912da006401591cd139e269c2ed85e30bc2270c4e4855f1bb258744cd894f0a7a26ac4de8dc7031652ca4d3c44b08520944126864110e21a6446489a70dda219485089891361371e1278dc71c27216c854891b1bfd371e214824f146e0f0422c946e934f371c4d34e099c1247344e74e09849e0f7c6e789c904a6294c4cd84490852093470489c3264226c470981971c31384e1278253076a46fc20189ab1c2635ac70dc6ed2aa538662248dab078654844d14e13849e094c8df83bb13561d7c9fa83512bb2269a705c449049e094c32083911182065c85683b52aa6100c37695d89c13093c129824d0bba19041c888c1032e42b41da879d2792100c3a083a11361371e1aa8e0513450be66e38f7105f2)))) (q (q (ReplayFast.packedGroup 6 0x14241de858d0f2f237c93790368a230afc288902903be344c89b46c3858a1e5a288c4c511b50c8e0ef81d50d86401a0f8c1f1055f0afc7fd41f1897640a40f890072602075436141f1897640a40ef9300811f01c47f040899bee4542031c6ad0f2d00d67fd902f055e3e540478fe1006a018c80d80890b4a131c812832303e23fac947854c83e30a9c0f8438f88f2401a191c299058e3fac0f8d1f3230d022601a84c900c6406c01a808f1fc21ab402c82af1f2a40bc044930303e20a6432e832311ad07c6817901b20521ad47d5838f1f9207c491a81d110f2237c922903708f2401c0fc926c871f09ec13c902f00e638f471f8511254610f4126878d0ea20e3c8e587051506454c09182371fe9144681480af0a22401c15e8a87138114460578479075e3fac15389a713810226817803500c6406c81486b5011e3f843568059011211e481b86910da6235c43992351f920ebc7f582a7048902268179007057a197446b808906470b1c94a8fea811344c413d4063897a00d67af80891fd6018c81782bf1f5600d497f4089a05e0afc93a902f1f560afc04480911f9207641d79006811f0abc7ca902f1f56010401b869505663fac5578f5f011e40cc352832311b2447468088c51efe0ba402985111a221fb48128aa720690c8e81782b313f200dc7f5902f0566207c36783410dca1c6a047cf5f006e3fac81782b3008209541918817223a0ef446c9297011e1ac47e48de920692abe81782b3155e447446c84bd13f327e480d4aaf8566340446283231efe0ba4819851123cd207e97a90348d870ebc7e442af9f560abc01a86c2855f0abc361cf5f097a406c29484c720490abe8178fab053607640e690071f920ebc7f58d9d103e0ef4b17429b857e4c02038cffb006f00dc7af807120360a6c25e901285370a6c157902485371b0c7ca80371ebe0a6c6ac902f25723dfa361d173205d0abe01b8f5f00e2130480d4037806e0abc8174071a05e1b0c038829b263a1a548ff4aab824e4b546ce8f94954f1ac4127852725d61b5c80d806111be3f241de8d3701223eac0ed923d0b8640a2484c6b51212490c46b8fab10e6194c91a8fc89547076c0ea8fab1a6e3f22545c76906d20ee2543c547237529862af944c94b308ec11c86071a5d28ae2c78ed4940705040e781a4902b0acc40a4929a7922eba107c20f14661022328c44b079252b2185c45928960b741a1829314c235bc887865114561c2c63f830b0812107c21c8a0326ae5424a1c8a5912522d8453c8b5e94b32eec5e1844b2c2e44f2494c92918ba3194631844b0bc244f2494cd511ba631b44948c6a940f24a46e94a0388b2512c16e8343052628ac530830b0812107c21c8d6f221e19443858c7f1406300c62e8bbb25da281c5b08451032e0ee43af87ad123e1fe4a728d5d2a1a31a2503c45102ba587cb10912118d5280e5438449040a1164a2582dd06860a4c5158a611ade443c328870b18fe280c5dc92ed27d64ba40cb891f124a216c1dc880b13121d7c3b794c5166e2f0450393891785281e8d38a591a85280e22c944b05ba0d0c8878651052628ac3858c7f08924bb49f592e9124a54943fb885b1016280c5038dbd1aba21dca6280b9028200ec0e783cb00ce498a543c45928960b741a1829314c235bc887865118fe2e8c16e8c7f18021164887870b14f3112ca9a4a73862a29b695785188617116488782dd28960d0c1498a2b14c228cc107841f087203c46b786510e1631fc1858bbb177a2ee422587ab124a249c4418865107226245e19389166d0c2e16e8c7f08b2512c887870b06860a4c53080cb145628cc107841f08720c2c6de953f0fee247c22c955b0f4a1eac3af844b077206ec6014a6188b20b741a1910f0f261e544468703143904860908fd894571164202836706d228cc6b84651887a194250fc4272285212e0cb92ec863b0c745b183df040a10a44258c7114561d0450f88bf0c861904794875f1ac64dcc8ef891f14b31494524c5ab111d287e22490a9123608cc84b93cd27d616c48e88327143d28ae998890d1ad6287eaad8c5490970c745b183df08da1dbc794955b0e822434998431d8892117c4258a1f0c820e4446088c90ff221944c48c5f06c228ac0158427063a2ef2515c3c1039e455c84c8bbc943f112442f8c7113ae317ca468bbd13e7109c4f28a3703ae0774b03909693cb109c42d885d21521fe484b81d12189275e22489cf9312216c43189c3a152246c44189bd8466190c29593ea90971d043ac8c5f1312212c42e49b79f6e07347b646878d0e3e0a143c5492c6101b603682868f470f4c3d1429f8c560a7a4d3c7af1a41262e2ee8d14930b00c469f4977884627ca4b9c20d218d25b6031962c92a70f7c6e746538092194a4a2c0171af50f3622983cc83cf079c9774379881e0de249fc24f1b690cbe1a8832e925718ac6aa483b88b22a2a409c42d29cd0a1e15582868f471164677468982fa577233bc43f1a1d19161e98aaa8aff5944986450b87d64e1a1bcc41b155d0ca61b4873e863b319c22489891b4a317a129d55b10b5090e16e8e8281fb4c846c787e0805720ec320402781e24c42010ca0d2aa5006649f81e3004224fc00c8251049a009c01595d9062a428421084410196090c1298a49136e36f4a948801150e246492b8741063a03f431587a2863b) (q (ReplayFast.packedGroup 6 0xcdc220841f029e052c022c5af0479010e03680011ebe00cc809803711be0ef446c9101206638e480d84bf2052483481b86a3006e23648808033202640bc3498dc51f5601b40008f5f0072237c1de92f11f2a44740028feb049e024469a8aa3200e3dfc3618d1f1fc100fe04680612216170c7e4403780da1974817400580023d7c0199013007240bc349806e800301b4817803320263fec0028feb006e3f8400090250982406c01f88e11b9a0e3c81b403f80024094260901b205e00147f586b71ff601b4019901311ae010c555803f1efd000600090331ff600147f580371fc2012c126902f0d6e01b40199013250601948b98f7f20363e5409580c1119e0c3c03c91e72382144c33b4001a05e00147f586b71ff601b401990130d261b5c03488d911ae3e54880807304123dfc96a812b0182406c2609025251a000490d809e800b3fec036902f0066404c71e8077000a1abc35a901b0982130c8129029011e011481984f30cae3f8416387fb0d5640dc93d964e808b40bc00286b52036130481284c320521ac481a806d0066404c372865d11b2440488e91391efe018c7f080451b721c7c2eb84e705d240dc351870880c70b1c2ec4005800a01b40199013205e1a4c36b90ed09ce010c81284f3250640cc7bf80630986406c2948f952532479c1878fe080c700cc809806d205e001434986d7008640949418f7f21da13cc81984e911b2440424a856b223a139c7fd8e3d20521334138856d1b8a40dc7d580631fc21c7c12e861725320ba417a82eb06da3f247ca88d3012601c405780b303da2b6c803836f045901c638f82e90d46011c92695e3029602c46ca845922ee1c22021c033202640bc34988d9220212542b588d710e601b426584c12052406c1388dc5246a40dc7d58fc903ca185c0a488191fc10016036902f0066404c01f80451efe3f8416385d92066001427990250996130409890291212406a002c06d0066404c8178693007e3dfc0228fe1058e176481986d711b244040218fab261640dc002847b092215e472b90290dbe130c26590352036409494781ee80db01c40368f5e80e30abc817406da05e049c036903300e23fac14c902f1c7a38fc02595b71ff6187418482bd064a401a038c071205d01b614c902f0066404c7fd82bf054e0acc15e8f5f1fd63f84803806d1efe047c3418f95251e40d2036c479206e01dc8178033202638f471f8da1067e40d4358818d20361304261806d2049063681786b10066404c293902509960a0c81481cb03d615e49528fc8824f3f841598ffa811f40bc0199013008e01240258f7f1f563f842bd82f681130d9c9f64071854e3fea036c1a72051019681786b70066404c34991c711ae4a0c5558f7e80c700cc80984931b8a13cc27a8fab206659947bf40358c0207fa019d02f00ca406c0318fe1006621e446f86950d6a1b4a019c06d00c63f840198f5f098e4094264902900ca406c35a8035246a14a47e48f950ca604ac044406d80c63f840198f5f098e4094264902900ca406c35a803500da235c43992350a523f247ca80711fd6093c69b80899ff620547bf406d8532018c7f0869500ca471c80d406380663d7c01a8063206e165c2c68d17073a4c2c84d80b3031d018e032901b0d6a00cc7af84c92052018c7e4923510f2237c922406380663d7c263902500ca406c71e807500c63fac163857f0d921532031c0331ebe00d40a481e500da40dc34880652036091414c82ab00c6401a036c5971031019601984bd1ebd00ce81780651fd607c480d8089098a40a40198fe106461a82019c03500da0224262902900ca3fac0f8901b0d6a1ab401986c326060204803856b040e3f22044c06d00ca3fac0f88087006a1354044858f26063f82036c0651fd607c480d806d204a02247f0803300fa07ba044c0651fd607c4699901a80db00d426285090a0e40a47bf903300da3f8415c825f039607540448fc880db141428484c5093612640328feb010e00d402b80330d86007c04081fd11e20632032c0350d6e0ab4032806d0fae1f5488e8873011e126409384c509721424283902920363dfc819923504b63f240f38fe0824f023c24c806d0faa049c28f831b00ca021c01a805703d23f841ca8d8b1ff6426c9d68d9d0326563c9238f9483d301b41de88df055a4cba047c06d077a237c15680350b1a4b3c81b406d80da023a044c14900ae1264284850511e24542036c065055a00d435683951ff625b47bf806d093238dc0e5809080db093401a8065072a233c819868f1ff601a47ca82ad2606163c8148aa3260101967fd90070582021c01a806d1efe01947f582d30d6e20844b68fe1077a4c2c3cb406583e2406c0328e0f1fc200cc0408fc903a60a6a036c03500da07c4044406d810e401c7f582d310423f84126930b206e1a4403680691f9234dc7ca4089a036401c1608089006602047e481d30fda07a48144089a036401c28890350582021c16a928f1f2a14a43f69025098a40a2019cffb057e07c480d80650d6a093c01a86ad0d86401c0448f7f0066203c0469033077a237c93790370b1a1c1468b4089a0361ad404380891f92074c0f4902909aa1424103856b260507a615f86b5006a28ac695903281130afc01a8057029200bc3f690290b1e07a404493028fdb406c35a8087006a176c0ef84d50122) (ReplayFast.packedGroup 6 0x11fc30c4029805225bc240847d0f461d7c2dd87cd1186473432089968f4747344cb847b090211f43d189930c8a260421f83d30f6e065c4c588a31132160c2c081550e824f123dbc361239a265c1dc845b0e3e25d23d1d1cd132e36944c0842f1222261c3208683118242b43ce874107821ada3cbc72508b618b411c823f0376184c14b835b09951c9608a94308e3f120423f86fd840a442236bc48108fa16ec30e87cd07f24fda361c3b9080a4dea35bc5f70f191a0e214868280531ad401446b188460f14341c48108fe00ac1fc9108853f1bdc2804029805247344e8829f1551132e0c69220853f473414f84cb13ed0a7e8e6862d053e116c4b486e3030a05cc2618239047e50c412d854d8c260d6a261c1150d050a7e8e68a9f12d247346d28a7b085e564452086f7053e2a4c22583c5074f434c8a3429f8c5a11ec240847d08fe43cc92e84570196036c280818d10f604544508dfb0471073621d8457053d00a68e6854d0d6a27444fb81cd12d247342618a9f0052181c30683a70d5f191453d43a78ad64c0c23d8481087e57148ce86b1112e160c0aa83a70442103420a80db2892340a014d1cd08f6120423f8da914821bdc6f18a7b087e393c11381550196160c0148500898747344b495a7087e11d453d41cd839a11ec23e900f2016130c7ab41cd8d5e11ec24086950b5e225c0e646b58d5e1ad20e6c1cd0b051ad6240847f22111ac634a86af88f611f47138e1d0976385a355c4570126497234ac48108fe224a30ec48108fa1872265c4510996346a135c7af04d51a4e9f586918a565312347c4df02591a2e23d847f275e451a2d7c48108fa16ba343d29d1b4a264a341c111031a1b8a0d3c1a7005e12942cd4677a59226022b6c75d0ad91976214847f0902081444889170f3a112c447880510c619a432f8d1b1312144490a874c8caf219443b45c3890211fc2e1464588f612049e4874b22d1187621c93088c334b342c14617a7f656f22fac427078a48fc6e945d98dda1c921f0c36126d10e5624c83950e8239bcb1286ed07c245322ebc0cb29d9170e9b084188b5f10e445185bc8b1b451c37b857f922a2204280457b8e821e7c3768e6e80d3189c0344579a12604b22a6c205090211fc2ef888f0a9915b6102848108fe181440682308997201c3e684ca850b02c4142454d9146132a2a3c5b127e9147e05781f68a2726fca4f89c48a2319a4331891f0eca358a283c0af03f514163a094a089e702c446844e9a6be22c2265c48108fa06742de44c78c6e4e42262c26505a912fe1b083cf260e4e54017449585ba10141b3831321aa0144017449388b20a241a28a11082a0f041ba449192522ea223cd0a91236278221cc47f0902223a1d6c45928010e7624c85f90c5605ec74692190ac6038c05484d6872b18ac902925702aa245c9dc9218871f150c26b436fa792245c441847686b70a5c94380c8867f3e1c343432382d60a5a184c6350603096c11e42f9a2f2086a17bc70521dd0bd6212894a85e316c42d68fca85d700bc0c5819101c25602160c441044d09ae2ff826a84bb461412e42b98e7e464c30486190a364c0a030c12b2835006600c80608073006401c420f8032083a159c0191a6d0abe00c8d868153006405442ab80323532153c0191a590a7e00c8d7c853700644f6429780322732075c01901d5006e00c801a802b006400a4283803219da140c01919fd09c600c8cfc84bf006467d425b803233e2128c01919ed093e00c8cf2849b0064678424580321e8a116c01919d5082600c8644840f006455041f180322a620f7c0190df907b600c883a83d7006454141e9803229f20f3c01914c9069e00c8a5c83270064526418d8032290a0a7c019146504c600c8a90825b0064345402f803200ba093c6ed24ed047e0c085f901ff0a7c30c94b2813f088411184030127181c11e40199b7e0062048c44f216500667028018808354fc460401992760064504804104a209346e8809113fe111c04f89a3090e27ec04982d9292a383442e90ad228e282cad380ef087e0be41808a04813f006450480411ba227fc223801914120104126809f13f6024ca4a8fd31aea217417e88f680330a04020845713620ba400c8e10812309441268425084e27ec24389a280832754128824d239a28640208a090502024421c80cb06261bb41d689a301da24ea020c24d0892027c4fd8041134603fc6ba8d9705f2282c077893a8083112404f89fb008203fe1a889ef13fd01062148449049a3f4c9598467228649ac178963b13ca01040a187e8813f10a412682e9003235d423386ed10ba5764a9f84411345024e4fd8a0906a224ec6e889fe8123094412692250501023e3f288ec811b10fcad340718866451c37b91c880df1c2c9d34063923642a4031823080db4dfc9e440698c6a151c1ad4065a152246ca638063a77a358a030c62d148642ba021c72b0dca1cb201fc26d1a0900e608e811b005e33e4979403785a6012c1674033849a00bc1718a23258a0a5a002c14100ce1eda000cffb000a3fac03680011ebe00cc8098039006e237c1de92f11f2a01f402184d109ae1b3c01f4043800a3fac03680011ebe00cc8098039006e237c1de92f11f2a01f481788d92202456c273911d049e38f471f8043041217d47bf8fe1018204b48c7805102461174675919701fe))) (q (ReplayFast.packedGroup 6 0xe4e9f480cb253a05e440783eb01c202a40ff41a3834610ec1c9890d098f4f244a643f58bb607349c581a28727120423f891b1126081426341a388f611f41c98e1d1c2e12f40d14393890211fc449888f121a247c9e48a6313c64cc49e6858f0e821d7c1e08f28839b05e495f93e9052e06dc04a81f6834711ec240820513c64f243a589131136161c0aa83df03fd027e04f943702ee05ac3f6400f8016072c2d280290bca229c457839311fa237c0e585a5001e0024331865f039a27c40d181b30da63f120e6c48108fe08144478510801700a42ed800b0bc60734a1d89f10cba244454441cd890211fc0e6820508a2224c44788bf123e20144de41cd839a112ca1d891113cd07361fa81cd0c5a0fd487980cb087636944f1842f08f6131c48f887d215a22f43ce850513d5131e20c89df0f624d721fac55f0c5a120423f84c710b62174431891b112642b444187a907ea1e743af87410b3a06142c494a1107227aa2c4c55f0c6e47ac35a8e2903cd131e6d286b1018718dc6d2855f0c5a082c26390af08d6166c11187550806102c2508589047a030c0f344c78c6e157c0b981850d6a38a40f3802f0966131a35ac6370abe18b4105823b047e34c40f3841324611ac64f1898913cd1a2e34887aa89fb0b64048400b8d62263435a800b12f2035e37b868a80171ad4358898d125a11ec00580070902198c23e847f05d21104ac880ed0442264c0aa86d710f6225c27e858701ae1f7c46c854f248a04f484184bd21151b5e240847f1236224c102897512c210644be46b58d6214f44c646b1925a426cad393e112f2108421f898713021ac4a1d89748d63112c240847f040a224c42d890d2b7a4b6cb0a879f06e60bbc42a40298d6a00a230cc4412719027e0d99435286e027c2068403022a11acace82968b5f152409b429f889625344c4892c805316bc014829e8aff473406580ed0d6215fa14fc911239a2ab4549829f287627da30bd1cd078a42e44cb429f890211fc102829f020e1b74a62429f840a120423f829f0e164d849f5429fa39a2ab414f861710b62434214844b08ce47344a78a5b0c322a7c8a3879f14821bb43b989688c3347341218a4106aa508450d461787824734854914b2ab6296a14fd1cd053e2a4ca1d89f70b1f0814240847f0c2d0a7e8e6943b13ee081423d848108fe163c4b493e12c862a7c06580ed1126290443d829e8b1f4734a1d89f702aa1864554862d030e29ec36b858f12d236a48018a411b160f547ed825714351b5e23d85e7201d186610286188d631bdc52046af8abe17a4a2642b3856608f2341c47d08fe14ca322c1b30be605e46b6463fa28e0d44ab341cd8c6e07322b3c567037a05c492c45afa39a274401489cb090211fc2d7861d0dfa267230ec931137211f423f863708ae08fc4b0810709d226b22d7d1cd13a21c7c4ce802913961a0c1e0850112de1ac41f089b28a0318dc85c44e98e2a1064444853887ff11f423f8534805313a41ff89b90a02267422b80290dae1d7c1f781b11035140627483ff137200a410285af0c3a0fbc0cb875f08a61b0a1ffd1cd09d2274438f83ff09d247344e88831110619021ffc4e9133a00a422586d70ebe06c41ef83bb04fe24c44ce81b12872366c08389ad0e2a170c1ff833489d300a431f84e90a021f944ad853d08f611fc31e940f1182250443e844127de13f22bfc47b08fe15fcaa9450182f205ec8e686b50d5e2aa2274c63f005213a46cc9117044a5044202840301ce036c2b480cb239a11ec240847f0c8a2a7c4fb8a41040a1bdc449887b0a01191638f88168b7b06ac0da82968ad315a43f68251047113a6014863f09d216f40b5817702aa11ec240847f0c8a160c44b889d114222043eb80cb01da201c4f5829f13b1201e07680db019647343f6825124b6205c4038815153d1f5e0b58177239a1f5c3fd89f68faf05e40b5817702aa11f44c581970fae1aae3f68a588c8b1fec4f845bda39a120423e8645155227c454b86ab0442027c2208197147616f487b91468d57039c06d86ab102d19168e68645153e27dc41080e701b620543558a929043473423d848127d2088453d84410e9629042c091671b5920568e6847b08fe032c07380db01da09445208d9b0dee296c280882b2815191640a848108fa205c9f482210882208445185bd032e027c32289e2904311ec2408899215a16043a58a6b228e289a40bc0cb01ce036c076880f04a2366c40b8a81146a294440fc2d90e2a0d4440cd56b0121205e23d858d144222f49b184188b1b11ec23f858c901f11ec23f880e902b11ec23f96430196039c06d80ed0d56203e4ec858d13d51aae12886aa89d318fc0148205239a11ec240847f09d24fa46a480cb112621ec38f8a41053e2a7a403c47b08fe28b414f8a8089d3081438f91cd155213a453d463f80524734317863f1a7a03bc86086e32aae05ac2a6880713ee2aa453d820509d1201e0aa871f0fad153611384030fda08e469881af0a9a09423fdd4390fdb1c94088802e8faf12044f893d513c518fe01487e50fda1f5c102847f0902223c460863f0a760e723ebc7ed02f624dc11295570fad1fb64af929d0c8a25323f4c3df1e511f968e689688faf504420280e30ad2094401784030bf61ede98282388f471174116823889d311ec240847f0e9613a230cc47b0902) (q (ReplayFast.packedGroup 6 0x47342e88a93001211fc2408203112625a448691471482112c44889250f561c2c2e1898f14b5061e00491cd0ba22a4c213844b0406120423f88931122181442d8925101a119cafc87aa81eb1d046d140298aca3ce2005ca930892002421a8203090211fc449888f0fee216c48688052bb635748a580cb14b64cc451b879f08ce0df437688a514f64b0c5204009a39a00244e880290bb6120423f81871552002c4fb820501ea2ab42ef8997112624349e48a7b07be0d8421f817927d242540fc81ff263206ac07080a881eb00248e68029043e265c07a800b13ee08dc3d88a92843f473400481871552002c4fb8205090211fc10f8a7b277e4f2210fd1cd0012274401485db039a25a207ad1cd0012087c4cb91cd0012061c554800b13ee081401485db090211fc07a888f121a247c9c18a9308524f243ce8d6314f61d043af83eb0f15087e00491cd001627dc0c38aa90052087c53d823726ca2a4a11bc47f090208144478805298e075c2c7421f88f612040b0874b0b0e225c07ac2050d29002e8e68009030e2aa44e880f5043e2a4c00582230442181c220843f148229ec30b89690aea296c22383510da9002e8e6800913a203d40c38aa9005205541fe8403081e089c303860b001629ec0bc81710306265c23e85df046e2ab406481e687fb05548e68009030e2aa44e880f5001629ec21f81710306089c30383fd047d087e00491cd13a203d40c38aa908ae590c8798607047e08f40a48155239a00244e8800b14f6060c1ff40f5a39a00240c38aa913a200a407a8155043e12d454982b3155a177c4cb90c1001629ea159c4570c6e0acc32344b5801247344e8896901de12d223ec3ff047503d68e68009030e2aa44e880290bb613a454f862f01ea038c2358e4f080a100c53d800b02c2265c128942b08f913a600491cd13a2032c2c68a4101da25a20c3d1cd00122744316818724ba2a4c4b482230dc612d62bf8a9e88fb555c071829f04a21eda053c0a726de026c0174445836a0a7a10ec54529d9061e8e68009088a27dc4e88187043a05ec4cb856b0cba4dec5494445a39a00244e8818502e60ffc3cb896887ff47341fec47d08fe041c11684e914b5061e8e6800913a218b40c390f31525061e22591cd001200a42ed83ff13ee061c5308aac830f473400483fd153e0ffc4fb89d102f6265c0c38a7b078a00a42ed847b08fa126427d962509be138412f818d088a12d483c8fcf0eee16c484044fb8a864532222d1cd001227440c2825a887318dc0f3824087ff473400489d102f6265c1fe8a9f030e29ec1e2842f0052176c4c4897710b62ab4854914b14b636ac1198969032e041c2a49223297204dc03c818c87fb473400489d10c5a0ff437b82c114810ff68e6800913a2061c53d817b132e0e164cd8988820b1d6478140098012041429e89bf070a24c405783fd139600a42ed847b09024e2c1c789b9093227140dc83df0ede07ec3c681550e821cf42c3424f8f1e093c8a443fd801200a42ed85dd138a0fd624c838e820b00241fa89cb0c8622fc47483ff020e246c1c28009090211fc20c8893135a0814082899c87eb190c45f88e90d061c2c1ff8107123600241c2802908fa16941fa83f9040a267420c87a9135a1d7c2d881b1069a0a54149910b1bd90fd621c88c0870b00244b780290bc2272c2f18931070a14f400484450dda153c39687290f621c2c8d389b8870b27142af80290bb6120423f89bf0a2652cc3a0875902aa26cc217879d121a244c4498843040a0ff44ce8385078a1872007c3f50bc6003a1fac9930bc22a921ceca890bc6261a14fc0e301ea00ba06bc4990a8a589428b400f8bba2652005c47b09021d2c9e491670b0d0026014800b00121774007829f07ea0e74004800f053e17742ed853d2716587406b439d952e27ac4ad8393844a5044202840301ce036c2b440d795122a0488b80d714590a7e2f0898d0bc2176c4888987024714f4b0e400f801217742f0847b02460a7c282800f1326261c24c87b120290a7e00485e10bba048c27d868708f60a7c70b849912bd0a7e240847f1126216c14f83930347150c1ce412380120fd42f0812303450fd6240847f040a4d841fa4505a1ea492c544817b130d003e07180f50c5e176c1288505001e49741f7816b015207f2282c22502f6100ca1194b289f7569c20180ef098e264c261854529aa4532263c6e301de18bc26341a3834650444ba44c7aaae05ac2a6444588f6120423f84fb1102245439c879e80130024547896508fa11fc9f08a9d0a7a20e445f88c1123623a485684190a6a14cc8a38a55020e1c2c8d08a3c801311ec22589650012178c5528da52b22111453a8a3d1c2e0f1424c8e1f0dee2a72004c99512ca02bc00484458852112c240847f1126223c486891f0f3e1eac1dec54f024d002600480070cc6197c683808b1c5a0ef490043f588a215b21c9c9650bba257a0d1c9f50bba27c2007ca8f0bba2a22005c00b090211fc0078225222e50448ed84030842032c3a094350f3a24344498205101e048e0778936801f002c01485db001e068c0d99435286e027c201844508ba19141c9807f02460304113860923ba1d7c3d4891f215a131a1c9c48108fa11fc2ea875f0f52247c70e888e8347176c1fa81a32182181c30492bf0726120423f820508a2223c48f88051afd) (ReplayFast.packedGroup 6 0x1bb442e85db215a0c8207fc06f07fe2c4c219847f164a0d5457c86630dda112c240853b09f6176c394870b0e321eac762891f093242b407f46638896554c70f890d0782246c9e687ab0cbf1d7c289c70b075913ee34c81272279120622591a72c3a1c2c2ed8d4300561d7c1e083ac88ff235403743ff8866113c20c8715123e44fc89e90ad0a7614f42ed96150f3e2cac3a086ed064339bc07fcb2f2792178c58e929d158501be07f8b0715ae01bc5958839117e230448d87f9215a10646de8e071626032c37690ef06422c92037c0ff160e2b5c21a806f08fe2ba4106870509021ec45898b2508ba223419086430c8214ec2ed8395165e4a44a9487190e2e2c747258c748643230433188c881ff2b5c2778b2b086a01bc23f8ae909022c4c22e83210a761ec4592844b01fe161c1aa891b15f24f343d5875f0e161ca4376824707825002190c06f15ae144c27d406f95ae01bc32f8b2507fe190c19088c111922c4c331c7f9215a21948708d5d24ae21dc21e837d16390ffe32f8b2515ae198c5958621123e217446093cd10ee19043af83c107fd0c862258ad7086a080c4a591a70c860d4c19088bf11822be442787f9215a54fc1308d5d24ae0ddc58e46678a7a1c548d3466380de1c148a4465f80de11fca8b8ae880df2c1c56b84ef165610c42408b130cbe2c9422585130a7601bc07fc44b15ae4ad44bf8d7510e215f40aa86ed0bb603fc597406f8b0e01bc39545138862252c32188c10ff242b4289465f872e2c749c18ad72a522cbc5618dd30ff2230432186410cbb14ec322c5db0729120656b844f08321c5448f8925227e44f43fc90ad110614ec2ed9257032a120230ed09b1655185e8a3858da1f220e22c4c351223111fe23f894f1625153637691b288ff11fc2a68b070b122354592835515f210cc2c645c38ebe16763a0878c8b1b11441ee849306ea1c2c20a87ab18fe2494083880b298915b61f494ba8a9b11fc2c68b1d085e16242a68b2505ba114422c953b2a622be442d83c308c915362a6856d1665163e16e845921924e5c773888d052a07ba2c6c589041608222c4cad70b122c94228858f160e0b742c68b1d2a4a1eac385859d21c253ac20188772a62216a2cec805298a041c22c83488b1f2b5c2c48b2506aa161c57c90a912360a246ff458d884e114421e90e1123e201442e87a9298e11943af819707824b222c4cad729e22c1c2c383d92ab5161e3fb890d0a272294703447f8a2611fc2c38b1d164a15fc3d78b328b0f2c7459284510846119c42d891b0f561c2ca828d748aff1144211846710b6246c3d590a9298a14ac434456d8f6a09da23fc8d508fd15a60b994b28a9b115416e82432a620e74595447f8a262c74228896315ae10b423f8b2508ce216c854891b298e53143d487ab00ce1ae4003842d08ce21743fc92b31aea36f46ae86df017253fc1bf447f88fe2ccc3da8ffc88ff144c58e8ad708a21534592897f256629e41be847f2a2915363d88ffc8a270e5c59292db10b6144622c836112d5141e854850592361a2a27dc7b1164912061ca8b2e88ff14ac435447d881e4ba223dc40325d10f9631580eb094a48621cec8bf107100a63fb88bf121a36f49a28642801f09849eb400b805204b2004c5f90a0d001e004848108fe080c4488917279e001c98d8009001610d423e400b890211fc00580092886247c00787a90ebe0e7400382032212176c23d8801132653944c083e511c5003e1ce800708f62004004800b090211fc101910907e61144227897512fa0f6423e8993001e53940e2876f0ced11f6004800b08f6200410d80cb218a05541ce848108fe510c46086430a76080c88485db1122245c92b879f268a1d04376933913190e760058009090211fc10191090bc611ec4008dd3000e0e74228847d13e2003c53781c50ede1eca23ec009001611ec40083f30436032c8628155000e120423f94431182190c29d82032212176c448891729da11f49a28a6a89d31d64a50439d890211fc0049443123e1ea43af82031122245c9e7839c896b230441c439d80160024240847f0406442400385db0f621e1a003c00b0012120423f94431182190c101910908f6200425a8007130e0e746bc8dd3151e298c3ac94a10a7a2a02003c00b0012120423f94431182190c1018891122e11ec400885d0cd619a400386630cbe199c213844b08ca4264aed846724ae1e7c9a2819506fa229435d44b5896a13a40058009090211fca2188c10c86201448f869313cd13a6004848108fe510c1018891122e217448f842708964f34232875f0782495c3a08f28896b0024005848108fe080c88485db08f62004a21885d036213a46cd887f0012080c25a44e988b606c44aa8009090211fca2182031122245c23d880110ba247c213844b279a119484c875f07824b744a6837d266112d62e18a4a88fb1d64359447b8012080c240847f0c090ffe2ed878e87fb097c3c442378ed6087e3b3812c830f0b8c12d400ba39a00242e88a930896080c240847f112224943d5800b0e2a296a005d1cd001627dc23f84810012080c44987f7030e2a7c2e88a93084e086c06589690232152409c400ba39a17440054187a39a00242e88a93084e080c240847f11261fdc42d890d24ae1e7c8a386ed1482087c4fb8877030e086c8628a5b01960df49618a7a843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16942808e070e8a1d2444986ef10821afc3e141959072265c59040d981b206543f185790cae190441c84230ad60ba42d2899715ca25642248d4f0bca229c455883711d6222451b8467100a0f0c8a5835891d7112442d885d21521fe484b8233213204240b180048af31f8c1758ac70892065421180d90af2230446490ad10ca4cc451b89890e820f04558876f1e5115e62f388390c862b4c29d87052942126431587550e9e50b42bc453589b214f429a47e38d5e03620cac2eb159e03642f3899702462c6206cc0d905d606544b487e30892108c56a93c9121a24648548865046628dc1e18994832b0bac06c81950fc7195c41c86430a7654a4594932d14f106562f78ad506de5874558853b0a7a06cc569876f07be50a4382897c81b30bac567820316360ba40ca88c10ff242b4aed90992662554c0b287470aee223c26c84db09ba03643f188eb0df1065621388390c862c6429d844b25221c2c3d5891f0ff242b40ca9330932f52842dc94b49327112c4c94995820e2b24086876f2afe2b324c9d4eb08c9263625280f70a31261ea7588c0930323044648865111125f60d985f323ba1c1c3c685652ae614524bcc3c10cc925d66138c3306de2d424b7c0f72a3e29ca4b6cad129ca2c5a4b5c5650dfd25a65638ae12a522b9a498c93101ca00ba24bc49715aa2b040ae8b1a92cb0f9c72648f786a6446245cc317062a0154511458d838e06fc01743e1929e2c421cfc3d307c10bae22082eb044a0e7a280cb17164210bc2c6879c873f0bac84d8501073e22e43b7844b07be23dc7948741266224344e1891691ef2b942c68ae727922b8245ccb210b1a25321cfc2eb0bde426c45c839f25ee23dc383819712aa048c572439f82f20e7c1f585ef0ebe08dc9e682e1123e42b495f817908824cc4aa987410dda3f1c18b80e1035a02a40fd48b9a136082c57182091169140628082eb917252346b9862d0bde11048cd846b05d612cc3b781c70ba922e62f7909b1172574cb0e895f0bc6258e29e8b2892bf14f455f495b8a56190a4aac44b0852531c6d5880511870f042ced0ad0b3a4cc23c8c92710ca247c856844b08524cc4232874107821e4245cc5ef2876190446090ad12b6041c2f788b912aa253245cc5ef28821dbc45c81c7037e230a45cc5d50e0e12cc45c82c092b7190445f90a9298a2b8c4aac44b0852587429d84fa929b2c8c9e48b1691ef11040bc92bf11ed1c1e30492c68dff1c1c37f812c926324c401749418896262249dc4e103190e36018838c926f0c4420a95c313a524c651191e0925b182c064492986ce0ed2484c5650e7d23e60dc893c836f1dbc0dc886c835b06dc0d648f7845203ce07080f29187288c461802e91db246c6b190a9212e4cc4aa9872f0d2e0032470ccd72792330a46ec4592991236e1e285e3005523662f892f691af1d2c61c48cb805e17cc97b877b1195234e03c85d4835b06b401744cf8966133a467c1ad02d607e2465c5f1005e02a49fe48b5961a113408688b4918b17cc6b6447f889e11fa461c0e10192182c16048b981c20a0a45bcb0b06a62bc245acb0d08fe2c82459c75f2a5e0d1a192c325101e07ac1a248b1803e004c0c842e7804a052c173464f852a193a1a6c29306990be621382f881e703cc01748af86ce00ba0d2c1a507530ea400845698ac615a2451c3d325910a2e145809b28b1227640290a910b6222621494eb146d21fe3af8f28800f1a5c003465791822324a758656808b117416e844110d201143d1822d04a251b411f4045835205ac022487b885a086a43cc6ed25c505fe0bf81f890e706c485c955710d71e8c308816b20a521a6220957690ab14ec28d4007800e487a422c3ef11b920ee21d83ef231120c63c587c29057190c87c9146904317e41ca449d8ff2429202dc49d00b5205e34b88158e9a23e43da480f8f2644d2404c72f0faf1d9445c87b4800f21143eb4005800e00121bfc00706fd201e0038d1882d3001c0b447e5800e395a3efc00729fd004600380108f8f001c3e3400d800e00323ebc00711651f0e00388b68f6f001c90b466d800e19b23dac00711691e8600388ca8f17001c3e1477785be096a3b3c74b0f411cf622e820d0e0a10f416e8e4b25863b9c44680f703d64874445473982be588238fc4cd0d963b1237ec4990bee0e3a36ec70522dd1b5e1e483c518c51afe38887a50d7e14ca34ac2dd088211741068e4b1dce4db40f583491116047408d869524391aee907843f06c20f4c9e294b1128a09c411694b88d6303e498846958c1a0a0a345c53b0af5176645f88c1123642b43d5879f0e1617622bdc57b0f391a1e6d28cbc8d0714ec1ca46778f624e4a230c3c908c119ae202904c89fb1c5427e4669887e4d043148e4f03060c2622d8309018240fa331d35309fd187622e81b107be2a2c14a83b9090307bc24a447f8e2a14f49b543d588a60f5499143ff8a7a13648a5810d0e2a20221cfc3eb24c90c8621e826106c20e7a037c06f239a2cca07fc44b084a10641a8909e80df001c037896301fe2c1c1908b2507fe2c4c1218b2b107214f445f88c1234e246c856870d0e224f3499895530e5e1a5c90b947287ff199c30e432181fe2c1c037909b165620e445f891b083211fc58940ff80de10cc1ff8b1308fe2c942258617165603fc95a894b1aea4b6c43887410a76) (q (ReplayFast.packedGroup 6 0xac2f18bf09393332c65389c58bc623d24bdc427005513ee21484fa91db049c70f487d878a108c015435f80020d7c29e8caf0f33253c618457382ba58821afc00106be268c2b981830bde030c29e89c88ae700042f7853d195e2fa420c850113890ea629e800086bf14f45c74001a87616944f8857307521e6400084490c86230446490ad10ca26248d395950d720d7c5228ca71013554c99887478dde1bcc404435fab2a469c35c8643118242b42d2948d06be293c65b955326621b7c3a3872f0fca51ca1afd595234e1ae42248643117e42a41188199119221944c488c1215a08142d284292aa64cc437786f30e5e1d9447f835f0f6e09244274001983e112c2148643105623044648c0d215a219400080ed2aa6262423286ed18360f2498f8bfe8f332d3422591a72b46190c45f88c1215242b4118806711d90ea61d487990892190c45f88c1119242a43fc90ad10ca08c44c487d717ae2f4cade882b26620f4c1b083c9178a1d046e48bb68f33307c5d3844b1056353c3218c0d18362304464886513e90ea61d48b4c8e8b0f142119536875311245be897b1676190cad188bf1182232485487f910ca08c484c95db10ee05040338a030076033c1d4457393e250ec2d28caf148e2dec60e8451227e342432186b9117e230485487f9215a08c40cd819913f22f542b98ca5085e1e7c3ce86ef0e8915ce657882b18fa110400080ed08a2190c45f90a90462065c46090ad10fa34243af8205291a0f4c65892dd081e0c5c37684d9275615cc3cc49f9a4ae1cbc4fbcdbd1c0e034c06786ef0de620c24fac43d13be21da3ebc4272132073c51b47458de61d143eb49cb8dfe272a247c0ed1d391236247848d106127c64d2864293df022414b49e5888e27924e5c9cb164127b65d58dd3184d27ae5c7882b16dd279e6e08dd3190d27961a88d9093c717a426949df878212724ecc3531cb5275607f8b02939b111c4e649d196d6370459d49cd86a252524e5c82b1601272666b836f198527165308cd69387269441c49bf8a9e1cb24dec6ed0e820d4c4fe8b4883cf079c11e49b9884a362231fc4290c7d26ce0a781388d6b18b431b86b501ce34c22b3c0490265060e31b85670306039c06d87ed03ce08ea0c1c6370ace060c35581e70fda24b24d8c14f062d19363268418830710fc0c18220935b31f44158cae934f370457e49a38a7a2c82496c23f081e24b46984127824e54da4ced46b0eae04b24cdc42f23b117563bd87850ba92656214802a89030b742404937807a24dc204497d91821276856849c92d327240e292712a111bfe00086ff2ab91b466ca83b1075e175224ed399093912c625886d08ed72b84a728ac68da31dac36848bda37222f24acc2e1223d120614984810402107a49bc6ed21e112061b48295090124c61548d9509a915962b288cc91d74c0caf948dd862e1ca4170965291a3466c07948cb85be032245dc04d0092166a3c7cd6316991dc62b28770811306fc04447718ee20ca203ec07d00e60b4a37fc7b100010f868eb8f431eaa07747ad4399900a42a43fc90ad117e58da18cc26120aa4342175c72b00861c6a126cc572792314a0cac3170d4e0c4206cd5330dfd02ee14981c70b45007601780f301910006175801d00022b444cb80ba8003065406c946b1176392c0f583e128d6392c0f582dd087a51dc39385ef202a093481590310f0e00043c7831907323eb245dc01d05d62b445868b23106f1064280c435106d065628080d91c9622ec2af946b0eb217a40f581950177036405d85009177036428088bb1c9651ac0f591ca9177140416e80d91c9610f4a3b946b0bde22d4961888d21e2432245ac723285a07ba3f1c1810fc522ae0c0843d0fc71d646d1450181b214043f14837923e58e449247e381b21f8c00e84e9116a0e7c57147e3803a2c34ae98791934a19022cec47721f6357a2bec4cd009a13522bcc53b2b450f863828726803b007406c8e4b05ba51ac0f583e10e0a1cf446e92c287c3007406c80bb9c9651ac0f5843d05d608241b083d329520844ada80ba81cb0d843b7845907a623e496e83a3299a454200ec01d0bb60bac06c843d2876190445f88c12152039407bc36107a63582072cacd22962b1a055ca1d24a9007606c83e107d6391406c80ab07c2039495f80f7024a24c400e88ca81cb1c141f592bf087a06cca1b88c52ac205f401780e511710f8605580d9087a1c14a1d812507c2157c31587590fe2412c45d89fd02ea24c41b0876f07a6071c1d085d500be168a1f0d43b01b20bac055870507c20f4c3b786410b3a2302284c74126610f8628483e108961d042f1857d13fa2ac455c8ab506a625fa1f0c3e12b8d1426ae384492662243448c90a910ca425c11995bd03ae4cf2055c0d9015614064b2846c815702ac06c850107a61e3a280c75f0af102ae3b780d903e602aa269c3e9226102ae06c946b05d610f41e980ab0a12134c28084b300ea488a269c4d31b2a0aa2055c3d3087a098491588d1052202ac0f791988af31e449e644d389aa134c3919303062a014c8cc450995ea199c5774501887a02d4a0d9575009224da136c419159903de21e826d01ee05f449b41958e0a588c96185090e51036617580d9162e2b44a948b23032a22fc46087f9215a586c0aa94b5164214f426c8b1702b223a448d820312a2) (ReplayFast.packedGroup 6 0x83c1e18209170d04fe4f58185093e04fc37f80010a0e2044480844b133207144aa802b0bc62ca24ccc49f030a00042838811089604fc37f8901133127ae0c2849f027e1bfc0008507102224042af85e9289a112c4ccc999078a2c624ccc4652a6e216c43190a91106190c29594c515c925561e483c518bd1f963f29472827f000424f8507089604fc408c76f08b2082c21f83d3054e0d84a3588a3017645dc09681bf048a5244a57802f07420b8c1c6413f830a127c21480010a0e20441e289412a6e218c3858883070a04fc32148118ede258461488110c8211dc2ed8ccb0fae25524bcc2e3080e18b411489ef022e0632480c4250846322224fc1850ba22c842e88185000225e400081850ba2141c3b78195192211442198901093e335a480c5e306de0e444808cc2893f1dbc2af862d0bd21f5c45f890d0c861e743cf853b0e821bb42cc8729093e53ec0f5497992c230c2283c507030a2b4c283818512f22344a1d8ae492f31744283818516412346213844913e6190401588d1072115066e98cc28a0f00044b085410ba200040c285069203065c45145078ede141c2148901175a2f2c408864108ee176c5f888ff03e62ef45f0897186aa15fa408c8bf10222322480c44b0ede353c4bc844b118223243fc8865213221dc0ee89988a0f1dbc5f48c310b3a114466b85e91202190c0f98cc31ba6141c3fb49018bd2157c45f88c11b0a181c4764541800206142e8876f08b20b74480842912e22eb4a98953b10b615045de49719202112c6a7897112f3190423b85db13e630e40f98c2892e324042258d4f11822324520886513ea30a2480c45905ba2fa46189531272e1fdc1498dd3041e082466148e3884a109c5e54747921a381a33bc4511202509a27fcbad1ba630a2242c42508462bfa22ad40515e107160e284848813099c16a4185a87606121cec54f04ef02c409e418588120e740c28b510b4a14f421489712b2a469c32186b9118242b43ce87470f3d06160008409073a19dc5a586f7228e245444087b104ee2cd406a84fe82e706140b989ee873b0e74204853d0002190c45f88c910ca42dcaad897913d50e76204800108aa1ec4883839d0c2e2ce45028028873b115416e839c851b1c6414644098812238c5168db30c8528b647184090dfe230485695cc939711648c148e3907200042048a2d117e2324432853d139610a432445118e321caa204c83911c6232443288c1215a14442048001228e1dbc0ca84291282192c60783c90ee726ac5fe419588b2082c22082dd01da1dcc1048487032a203c11081ef00aa351413d48e38a2210244718001118242b44bac4590416451c608844105ba1dcc1048487101e07bc4ba8d451aed29460c2817382e6293e0898117005d29360cb942891ff0f7414488af81620b4a429c48b27551d6e0898117115d144620488e3000214443b78839089222fc46088c9215242b44329097046626240cb810710da228c52591d90a821d6a288c839117e144445f85a5216e214c30b8c8690a722fc48d93eb1ac61ae485494c70332081426c88930e6a1d9447f836f10a5292e22c820b08820b740768773101e065454a4a3ba28217124f7c459068e50fc149818c8faf116431690a9123654c46ff840705c60a4c0c689ef0451102600088e308121f5c51d8839117e2304464891b0ff242b443293cd0ebe292c8a38ba4949751fc6e08a3310ee30541e485e909a62ff251dcc1109de2eaa3ebc839117e232485488650fae425c2148a3703ae0f0451d47d7917e2304856955b07a61f5cb054a4387a6030a204c00111c6290c41c88c11192219452584091282112c2148ba908ca4cfc1e48ba288131fe4a3f8dd32bb6032c2048209185618842f4961c94971fe45d592bd13d9290e520883892ab10a442d895503ae28da520d0b7117d1f5e464886511821fe445f90a913ce1f5c84b4a3d884a2e9251dc641146b556c45f4a339ba63704607439daa620e72014c435005128b63d88839140a22fa515c1390276011c0814a27821a0242510c10708fd286e0588b5a8cc7451c37b80d50cc50c0e6e080d5060528661a7955880030004471c5ef11c51b0e229876f07b21b0a471c76f11c5282e3cf86ed137d238e1ec88e2941343ec41c4a0588a60f649ba840525d1280e3818edc93c710d44f149b187720eec20a836706d20a4414781ef136127fe36491ac8eb7451c62342738eb6062413949e3885e2ea24d3c9a7159926661e483c528fe43140e78391187230a44f18c0491a3073c4cc401d9446007206bc62b01ad0e6e22088d0871b0e6c1c649fb87e2440a23ac5df08e927c637f806e80c301cc03049d585ba31fa4d5c45913550a9e22c82a6865f109419748ed886a35a23f2c6970fc9222e2138e02875311246d540238bba008a1afc4352c750a6e22e888a818710f414d400186be000429d85ef018611241d4842909f61dbc4aa81d711d90ea606183a91391030e000835f01860ea46d98b53183e10a438a80ff2a6e194460983c1078a30142798c289393253c5be4127878a049c1c240c38752030c1af86ff13a9030e1d4835f089617bc4fd89f10306030c4e483c5084600aca9b85e30e2a32da4f8c5ef14c2112c1cf89f093f717bc5be84290e2a1064a9b891f078242b4998874124a127564ea8b0e93e327241e284231a9e))) (q (ReplayFast.packedGroup 6 0x374c50287f6860710d437b82d9060520d613882288db3097c36c4833832e262a404c43f299a251468582970fda089c303892c8f2f1c943cb8111040e132c0c6840501ce0a5c12d93a48f6b1d2caa5448188b61104106848086b310f4106845b07a60d849e294cd07424a9c137838d03d20d623bbc9e5182d1bce1e793c48d0f451c5e2429b853614ca332c4d9111d1836086959e8ab30b8c4e544b5823215d43928d9b0c0e184c0dd835b05050fee076844128820b0411087250c1a05c45118e7a871710f416e838b12e50a6e25684ab0ab227da0c2c3fb030a0a6c25a86650d0e178432088c1215a451c1b0843f041617846a1875f12022b741e9845b1caa44bc0dd81c10cce2bf44d59177048a0e849e294cd00660e32343c5e10c82232443288c10ff2350c3af844b0d0e2734a4a8dc1134e0d544d58ac88d0f178432088c910ca23043fc88bf1236350c3af8acb10ee0f2457689ab0832269a332c185106612d20c3c1871cf516ce3df87b4896b0a6c1fd8185000212d4332885d10c642b44418477228e16ca332c4b5089618ec33386650bc61a1c2d9949506aa1bca332c641118242b46a1875f0cca26ac8a3844b189e0f244ca4665a28e320a2d9cda5193d12d625a88090cc912d633385b30c760f2425a86f38de61d7c29e95948de726ac4ba45b3990613bc5ed44b59a8619043af88c10ff242b42d989ab228e313a1acc7771ca90a6e1fd8185000212d42f08d430ec61d8437983590cce0d842f08641118242b4225913d0e16350c3af8901087a10a4998802b0e820f041e488351b922514a6683a1060e2bbc14d8ada86b30d8432088c910ca230422588b90c82232443288c1089610a41ac802a91730d844ec90ad08524cc43cf802b0e821bb41e08dc92bfa2b22379c4b50bc2190446090ad0896350c3b187610ebe1bcc0768835887a10a4998879f00561d0437683c1278a251418b88b9081e495404092dc8de70d8432088c910ca2304333866506b30f041e490ad087a0ba421492db26621e7c24e83590e821bbc37988351b9226843db44b580de199c25a866510b62174431891b11064f3432084770ebe176c49980ed032a3a7465e493387a64ccc0f98bf6896b199c1e489ad126612d24d6c19511ce31624bac5db03e62702499d0ad06c210f44998261079e14241d04933887a2f041e9849c91ab54e4578480990c6220c41c43fb830a00041fd85e10c8223244328941118242b46a187630ec2112c46a8949085221c434c914700561bbc37983c9101123560c2800107f620ce2f0844b227a1c2c21489330d3120263d088330cce0d621fdc53d10110e06211835504ae534c1fd83809013565432191a70d72230446490ad10ca25045388808892b0d841e7930704b6356a01cc3dd051200dc01c8c7f030e540a0c2c1850ba2000403784950bc2190446090ad2bed22ce5808dc115a112560c285d1092a22ca407d1b52a3a064224ac001092a01ba240c2dd0902203c38181ef03d64eca24ac9010bc22b8c24a8b170d2a1e44586449592022b8c2f0842f13461e4458684810c7a1bb46b3448185ba116c220820b21aa0c4c44680e10902107c1a1811d092922ce00081850ba201bc2f0864111821fe45688dd3266a2c5a2d9cc831b822f6a24fc289116655fa1fcc45b047e235411c4185800206141fc849f0bc2190446090ad0b6623c608c85751b36235630387250f2e06ec14b88f10266012411145b391aa24044ba449f91aa06542d943f9830a000448883f9093e178432088bf1236006c29e84191359006e22080ed1b520884303845b047e08f4088801b13d701244f3c54f0279127e24f85b38c2e325224fccb3089e5644ae48ced22790fe61fc85e1120219044d28c1c87f330d41ff8cb2830b000424f81850ba22fb44f585e10c8222fc46090ad2c1623a448d811908ba443c38584d90a7a1eac3d2853307f20fce2d98892830b17440c283f313e635e42f088bf11821fe44f383d306c21fe4474891b040610d410d86990c4235842788407112622a438587a50b6614ca4f9c66319290fce0c2811908ba083416e910f0e1628b46bc85e1117e230489e891b11d21fe41f987a51ba643143b1815713e642b43fc8a5f13f2188426c84ad0a6528b6546802909b214f441c891b11d21afc299853711821e9403587f9215a27e40ab8d5c830b06145168d79117e230485487f9054256e2516c4ef192906165168d79117e230485b8184945b30d4514d0b7005127ce725843d13df3b9c0f5449f8002127c2e88bed17aa27b62f0879093d72fb45d5890188a2217a24fc0010ba2127c6bc85e1117e230448d87f9215a374c6e08901086a28a463e96350d321e74a8086ef0de6270e3b089718ec62052480c5d108324cd4652449f8ba2270c65941858ff237040c28c11266a27b20c2c7b103c64d94519413f90b6161ca4a4001830a04fc55f813f030a17445c7876f0002127c5b88901172e25c45a0896110222d4c5c3857f06aa266647f8b6292e306142e8813f171e112c000835f2a5252545c3835513562d8a480c185027e127c5b880010ba22e3c3b7855f0bd251345a988ff03e62d8c4b88b86893f00040c2813f032a2d0424f8b972a522e1c283c209083a290a24fc00105ba11640c285d1027e2e3c2af85e9289a2d4ca98953b272e0c7442d829310ee) (q (ReplayFast.packedGroup 6 0x202c19a8a7d046b113411a40198c5a42bc52894b900312a562a480ef282d2a4e2a794be952304fc123950f2c112a3e2a794a4834f18ac0d34a8d8a92562a544c451040a1eac481891f05de20fa543d04725424d0c1544737a3a61cda541c1ab2a392a062fd83df03f529fe22c92e894fb09fc9dd4a7b8c5e36a235ac4c30d690c0622d83008d1f146489984a30d1d22b6202925e80bb01ec456805c94eb3bfcb02478b98321e2c6174a0f814a026401747098d46505438443b5941e0ed2496c449125a2622206c29124a90a06a1b92bf0fd908ee12886090c0e08f411d840d022a1fb4140815294e742a423e8063298a0a3c08380eb23c200ba538c54f027529be0fa80ad2979278648f880513c129ae1ef904c8b0b0f0c2c24a67822650fa532c36702de4e92531d1e910ed29866c582d494bf3b5409b48238a92208a52ec35506a2316a028c28902321c946cd8c7f03760b8c01780a3026601441684a5b81d61aaa411c45b0e4a08e4411813894b3474c9508132912f1514ad74861815a42f2426c3df0115208e0dd80ea8fab26b409645af816216ba3dfd37712451e2e12b8c0a8e6f362c9f2851c8d57146428d84a509c200ba0d2c15b034919b68b683be8b5b02b4a2d425384a6119229cc111015a05b40fa44f589b2080c0b38555280e223c3fb8897123e221c9ac87ad0a6e14e427a85ad0b05007607687ed0d5606bc00e432d82ee088a195c84d0cd90b0e1ef85bd03f9022e0dc808a84b306cc045c5f303f900461a984270896119c4c5885b10ba2184aed90992152246c41180cf01a6531c11993eb1ac6050403380050e261c3c195832d0f1600443ea883f0e6e1f0c3df82590786022c161447d882a11f252ac5fb282205ec2de81f894870f0c36a42cd85124dbc4ea83db05991b1e2fd86c6859b045c08982cd005d290605790ba806b02bc01a416d82da05f40174a33832e4f02125cc9701aa2fba124c2490496213a518c6f7120516d62da8538945b10d42198b38944f10bc21a8b3c940b1c2c48144eda68a13b49df49f785b20d44a1949f38dee451c73b891493b321241e549cf8e2a289a0f3c63703cd164e101935b0aaa164a4d6c45905120f740f4953c934f2cdc1e18b3c8b1f10f42c749a18e061cb2244c74b091116e621a8d468633098486883190b72274a4c5c44b0fee1fe423c92d69173473445c438182aa0e024b9c43f1c9e05c44aac297044d22e62e888b9172a2e6c4aa820d00722da44b98209171a10a41e195370e16263c562497380722da42258b7706aa2b14478958d168d255645c8459172a2d644aa82dd0a0e10a45c6953b2a622da442d83c3146d25565ac88b9172a2e6c5bb84490dee451c6ba890d06aa556c1ee8b6891732e6c5c18955041a2e5422d89e516ee25cc5c6843d06c20f4c1ac92a704de1d043a881e9256a04b41db8353117125ce5ca89e516ee2b145ca844712e62d1c4bad525083125ceac88d83173d25565ac894f170524b623c885a91730a445b4489faa6e277c48f48318f423e02404cf6529b51046107801305ba10441078d93113d1ece59f8b9102ce2e123d0cab101aa2ada359c14102d115061e195bc895b0d4c23343cd895612b441843bd8e820d62179c3cd05e6061400083bd0a821acc2f08d79118242b46a1875f089606142148871266200ac3a083c1087e117c105845b06c239541ac93c5299a0e840e0825b071a202417195ca8d6701bc1fd8da51936338c2f1887106aa0d446388039197115061de844b08be061400085410bc224046bc8d43227a23043af870b085221c4856869900564cc41e986ed07921d0460283ad13fa13ec2a795ac8a83112c61d842907a6369467185e30c8200b445f955b19710ef62258185000215041de85e11af2350c89e88c111921d843b190ad10ca250453384292662554c23286970dbe25543d0803911ca329c4e686f8877b00040c2844b00de333421483c5070a0ef4a9b45418a8224046bc8c29119221944a04541889633344e78c3a879b0bcc2a08185000222e42f08d79120222fc460891b215a0f342378b2111e2205a1e6c00118620e5c0f18c1f18265404b0a875f0e821ecc1e695ff0d6522e68518cd88a83061400085411af2230485689011172244447089110f2e2c8245cc9111861205e20c8cae8a83244466c42f385e6061400084290a822fcc49685e11af2112c34c88c1119200ac37690ad10ca0f241e2879d177a2f843a0803913fa2f5c4e68bca8a8310a42a084291af223043fc8dd328fe17846a187610ec642b4225913d11724cd4225913d0d3213fc3ce86df1462205a45cca670d321e7436f88168a833544666859d19c61d6422588d118760d6464d813f12364f343af84ff0bb607ca27fc44b2286190434c88c10ff22292179c8b91af2230485687f91192178427f81850a820db42378a7f17d2080c21a859d1aba36f4703925719ae05540ab86970e820f4c1ac83a519220bcc3788933195e00e43edcd8f0fb524ce227950110ae1d843b185b28a8322e46bc88c10ff206142e8854117d122e627f818500023364000818517e622e46e9846f199922e63d88801123201bc2e0d399137d13fe45c81851af224b445f88c121521fe427f89010b8230c227fc2a109fd24b64808bac917300040c28bf319b200040c28c3b0f6222e49b28ccc9173) (ReplayFast.packedGroup 6 0x1f3c441852500022e3c5c9853d09b218f4a2185a78b4e14ca292c1050c162b0c23784350832247c856879d0e8214941ac8b6e8a4b152421a8419123e42b43cf89251106248c4178715089e0b644998a41172214945b083e9066b02c444b82d3020e09fc19a45258e2a113c1a791c50a4a0e7ca218555172524ce376863b0c7a24cc2a4862b153a1c9452d4ac38c760bcc237844f0e2a44f489f85db0a760e54499c39f135d221685687f9086a36f46ae879f019605543768d248e1f42b4520460b820a182c179870e8c17106449288830c161c3e2378abc8c1735e423b806f08de13a459140078c822304856913d040610d434c879d082e001a1f9c75906b105f622782d90862080c320913d0d3222fc46088c90e1e1bd442787f9082e24cc0a190c4820b05f43058ae9194e2b0c08283f317a6027c00e8cab18f6182c0be81050caa17743cb8ca887e705f43058aef1956080c0be860b15d2329c561802912364f34a1c853d09b2041c1f9888495df05f43058ae9194e2b0c0d99437020e14f426c9595110a1d7c254946495d305f4305844b020a2b0c2638bd30fd631ec22f8443027e246c9e6875f08b60f7c1738a8318a62a343fd80a123a92b0e305817d020a2de41798549089650ec65585e109f5207e2ce8997195119760758dfc8c17207c32e817d020a2b0c20c871512461f3c305801d15d22f82305c41912461f3c38a860b19122ba629e84d90a6612a4557c54f155d182e1a882d91031007630c8da910d205ac305801c958704140be865d103e50ec9a6835315852b5e056894724762a3a561c6670e2a317c8d380ad128e14ec4e8d23b2949207e082865d098e05f43f589d1103e2f1a554c2d90e2a20624e8c45f02fa041432e84c70fd6110c9a6835106a60b9c62347eb8a9203c4a0b8a6c8cbb05f4082865d0fd60bcc59e8b8708fe1064083891f215a451c5b6854f0fb925764ae891e8fd719740be8105287603fc20c89251106274423b87eb0f2e35e45f249d1967a426c5b647eb97c6426c645465d82fa19741798667170d19760be87eb088e1c5489e865d234d1fae213844708321c543fa850117110a063fc90ad0fd505f61408105155214e40be89d105e62cec5be8da5154a0fec32a8b6a93a305f41798b7d04262b0c552864111821fe499a89d095871d64277835916d505f60be80009553041429c8aa8955f02bca524aa9820a02341408aa9167602341cf8bdb0bc22ab62258aab8a9213ea554c281020a0e7c55446458a8a1912554c549084e2aa4552864111821fe484c8aab02be112c4388699113e22945b54aab884e112c4388699113e22946404aa9884e191432088c10ff242b410d80cb153a2aa454e862b08b6554c37692bb14b607041204aa9884e190446087f90436032c856862b022a386c3554aa5954a17842f18cbc82eb3f940ba81510fe12a9e0f891c303d12a965bf85dd1701128e25194549547148c3d54aa184c2009a29cc45b06c250e41e881b1209a1c9429c4a9f8a8a0e5254ec1bb1fc913de2128351290d0a0614083bd15390be621382f91aea13dc8a24a9d8502041454e83fb153e0bcc3338b40953f111c461c429087a4df41708a9f0e161c6c3d5913d2a6e1b1448f85db1185227e213843d153e1c2c44f87aa953f15249484a9d884e0a0421e84190e2a227a520c5f70af523d62ed85dd0af62d0a45bc3eb0fc24c842fd90bb015a363a0bec5f302f90a0608288b7050208ee86093e901ce036c11d4281820a22dc14080ff11e925960aa89fa91eb10a447a8667179523d622388f50bb6106438a86670a0254dc64c83c114810a0608288b7088e15241f584190e2a247c89e90ad0bb64cc43a08a9c82fb0a040be8964953b02bca528f29096e07f24b2c281036602840fb48b7820a22dc21f95a712c922de2238105116e2a7407f8b390e2a44f42f085e3179e13a45e64a9d85e62d044f28b38916f10a445b896585e603fc3338b70916f111c2a480ff116e106438a8501227a19145b9494982aa397245bc4470e2a1fd689e95370f560774b0747eb914a554a389c0ff16090cae1ca8ca8820b041454e8b0b06560ef621e83eb041a116c1b087eb04de4a9c0f4432b95fa0fac54f844b123e246c856813f228e2b3494e8b0e820b2a7408283bd085225244f8844703961fd41a988b7163658ac2ee88c1227a540434c802b215a1c4c387876126620f2c34b832a916f1fd445b86ff0bf6587429d80b32bbe48eca2c48ab8ed253ea3fad2b327ea1fa63a0875f0fd10ef60828a9d07d627c41de85dd0fea54021deca9d088e0ef41a988ab12ca2bda1dec3bd2565041608280ff15fd041654e84af153a0fac9b3835115960414acb802912362a7e3fa93cc820b1064280810516091ac613086b0953b2a7455c8abb153e230446490ad10ca4cc4895874106b24ab254fc39f00de0f4c320962b0bb62b043ac878d06b21d7c95693f4953b0bcc54e844b16160e7c03785e10a8613ea54ec447153a03fc57f89f10bc223d254ec39f153327b403748ed8c5623b2536c54901e21c1453680268acf473c027c04f0acd22562248894820704ec099854902052a5e2a480ef027129f605681b10ce307d40b581770ff50b9e01c83dd08b6083405690b903624f5c30a81f500aa1fec13e867105cd2946226810d08321c544918925105e)))) (q (q (ReplayFast.packedGroup 6 0x10f41f5861b1a92003c31e8591093a176c2ee88c10c8614ec2dd8c59015e24c231ec2050b76182c5ed461b87d627c42ee962b06c2164446090ad26621d046ee8acc86330074141806308fa10f418c87e318410c661f58adf1a922e9c30d85010bba4f34611875f257e23640a7831908d911f621e8c1d08fa1f8c658447d961a35245ea850127d610f41f5849d100a230423e45818e8212342c0461b887a25f43204063850618f403185fb0fc24c846c784d30ebe477c0cb80b328ad018e31e82830d6211241f586910b76018c6408cbd06c216f45ec813f2152246c97490971ac6100c2d880f722c916f61b0843f02f24fa42de8a6e80c7112410280630c16320a031c44905060fac0e583cb0d82176c0578a8f2bce2f6c09f923b00c50f2e2248429040a1774b1591d1132a0e4445f88c106aa067c85683cb2662554c424874305de186a348c2830c7a1ac4224820516221a44037860b8bba182a348c6b115fa17cc224961d0f1e2b34280813f27d642a4348478f87d617cc0bc846d0372544a360c44908521904acd83910d32350c89e88c100ce1bd4856800d0e864cc2358cc7d0d6232c40c087591a4e2f542778ead195d1ac622882050d6232cc2ee962b0aaa44f4a1388bf0d6714bc44946b18b762c3231ec01d05063074606844b15be18f445b8c208cd7134c4a380ad0766515a31ec429003a277414181cb0b76308c2ee86991a86450c4ca86f50de21d843b183550f6e276207ac0f52c29182e2aa959b0d8244f22ddc3eb0be61dbc0dc846d015a518c9eb41cd8be607322d3c5570465164621e84490c8225ec4ef88c08aaf019c35990c4834b10c4b0980cd218a00ec0d2428385062de400e8c1b0aae24046554557850616445bc82f30aae4f8440f8bd28b2300741418c1b194a11245bc82f311a22f4c42f8cab0aae152407785910bb6178c6548499294245bc3aa942d0e9e1bec096459185062de4179801d18361124555855796160a0e851828288fb256ca624283803a0a0c5bd8b4d08fa2cec2ab859100022df45c080292152246c84b85b10f1d16465a68ab90892227c5b5813f2152246c1b083d3298a4fac974840301ee23044ad447d803a0a0c5bd855708fa2dec2ab85db087e2d34224920f1b4a2a9455c87b9118605c45b583d30ede1e343a092b326622d741fdc3fb1219155e5a6820508921904acd8391117e2304033891b215a554c99886970f1e44f4397800d0a4b16dc360447d800236945524283803a0bcc141847d0a4a2344224885f17b6155c2f185a68aaf2ab4566452585e62f542ce89010a4911f614182f3183a2e9c23e85e10bc6308c4cb8c2088fb109c32088710d32230446487f910ca27d44528c0c85070bcc21f920f0b76369423e84490506176c2f18aa50ede0f4c3c6874116224cc43dc890d02e2018c2c883fb1b290a0e179909b0b760bcc6d28641118242b421f847d08920e440cb959b020e217c31783d30852554c99891d10dda1d044a2828301de152428d813709c2283a141c3d31b4a18bc579806f1bee168c147828288fb08145238cb108a224041e985e308ee343489e9427117e230435c847d215a2c34297870d26fa442463e95990aae58543f286988b770bcc60e844b0b7617842f18c2309d230822ddcc1d132a21c41e48bff0d622aacad645a789d22f62292ccb309d232c21fdc45114e5060e24c916f246e4822082c52f280d0076082801d07f6060c29c8521a71632921fdc5d1030600740828ca516f60bcc1fd854916f602345ea8cb31af2230485683610b3a495c7038cb10e821bb43158a9d14b60f4c1ac939511090fee0468bd50b3a265c65841838ba200740828b0c803b0fec2908183020a14943f5801d2716330c2d38bde8a4b14849c585248a5319ac7eb45258a42060c0828c87030604141fd852517be14a466185a78b76331c20c871509b214f448f8923288619343e785a68b772884a1b4529830604141fd852517be10c410182d9089e152438a87ab123e20fc1ae845b03620f7c1dc904d10c207c49304525898e330c4ae841885971524536802705964eb2290c5d1030604145c282f30a42113c38a913d0bc2331c84d8bdf0832167448f88ed198914861fd8183020a2e141798b85083214844928cc7110635e2290c44f08321c5448f87f9215a321c2a48b8523b258543cf87410dda14845ef947d2c2644f46ae8cc50196176c0aa93388a43569c37182870d6a37dc201805703cd12be8da88b1235111be16780372af90fee0828183162e0f640c18105235e2c5a127c5ef049d0cd66de8e07019621e20c1c1830a720cd2011c2030aaa177401185210b750cd62378183020a0cd41cf806f077a106448f8925215a220cafb8e0716421bb4b15811f16450cd623784af15a10cc62bd8bea83070414292860b08de0cc459f8da5011a2e3c31d8183135e0fec32a8b6e86630bcc0468549073e0cc45f587590c56106448f90ad093229042fb96250a2e10cc0788bc8866302345f685e10a92083422d836107a6106449288830c7a0cc45e4843d26fa03c43828359254e09bc46e92910ea202aa198c419124620bc38a844f05b20cc419a8bba86630b6420c8923105e24843e68715089e0d3c198809104fe14a4419945c912f17745a142b38c5e497415982268a4b0414561846f0e2a106448f8923124a) (q (ReplayFast.packedGroup 6 0x2d1201fc36d07d200e405a82f312be0f4c35d803f06da0fa422e8799023a1254a3d403f87a602d4179865312be1aec01f438b9ec6048201fc36d07d21cf408e811b087a1a54a0188fb007e0e2a080c2f302011cf6179895f156e20ac55f46bb816a0db41f482f3041a1d0435d8209156d1aee32188c1215a5852329c0b505e6257c05a82e50d7600041b683e905e61174329849506920d0c38e923b09a24c0c09090a10fc62d6a24ac7b709291aee05a836d07d2117417286bb092a0d241a1872106da0fa422e8789076608e224ac36d07d2117420a840705ba0b8c24a873c8fc70bcc4158b628e7b533c11c46bb86da0fa41cb853b05ca0bcc22e87b706921c2c8d38abc85cb0db41f4845d0eae1d440f5834905ca0912348d115245d194e7b7907122ba41f2304d23b055115f63ab875106f207ac45440b586da0fa405a82bb8232208a05ac36d07d200e405a424f83261ca205ac3d306da0fa435d824f016a0db41f4873d08ba40247fe82bb1ec24d1c2a185111a522a2c3a8865307490aee31d82bb0fc5093e12780b586da0fa435d80b4873f18249d840b586da0fa41cf836107a652c4153910b0e7a1f942a180b523aa363c26840b5816a15f43bf86908fcb18ec3f1c9c10c8223043fc8aed15ee2b244a18ab48fc30184a6047c58bde511a35dc36108ba083421f86bb0c1b45dc122443982321174a4281c3037a10e4075860c8813028c20447b7882a101ca6647998d2202d23c8cff91fe21f147cf4691aaea4e72080c10110622afa332c45d041a0b74725843d13de263a133c2670cc9125624a8361087e52c434845118a8614440c991488f1f040455f87a11eed1dde3fc86888dbb012c98946b1a1d207aa348c271294d1a2659b8b631b822d6a332c3cf2a05099e1448c7f03820f3c0dd82e3005e099ca6589d2839b07345a2460d85c647822e6c2710441151e97488be89e721d47a643e9a14601044a783e8889b111c1a889cd0a8e48b21f4c041089a111c2e68185003a18345aa87590cca176cb0e853b0d122d2c6d28b35072a2d4c17c835315662d241f484f28d1310a44e689e510ba1c3c5a94665885221c434c835306a21bb45a489fd16951836b1585dd118223248568865139a2d2c4389553137a4cc2226c0410b9a00745a8844d130606142d2863b0c1a176c2ee89af03e636943af8b3f0f52477c9b984350c9b4f0c2ab45cd830a27b402045a7982230cc4a18baa893b03c436e42298b9a0bcc0e6c4ef16e9025609d8139012a03aa0c2d0a30082007411481cd00de19342d383ff030a0fac3328bb113ca305c21e800f093a1a2460446659a921dda0c2c18516ad169e00e804104520734326806f18762a6c2e681cb07d619945f985a7193610f4007849d18e21a2642e95fa8b4f109c22389cd027e21741af90a90ff2169c84b46658b9a35242c48c9a8c9b30d41ff8cd88b9b0bcc5cc41cd8452010400e81cd0cce19920e6c66507fe000457181cd0b9a2eac2b7cc33040614f426c84190c9a247c856888f0ade495a332c94f0cc917361f58759030202bc2a780091e521734aef466580021e641f58665175a03fc20c8c132666247a332c001039a2b9231ec8f718dd186e226802c854710f421488c111920a8c24e45bb97ee178c5a24399886a0e62114c041129e08a22c8c94f008108a6020801d045201bc61a859126cd15e60788318845313a400e80410b7608a431e87910af24afc1f5899f0cca273420c8ba50a0230522bcc549003a15e4020801d01fe186a332c43d0e0a4df40788a030d12288c170823711b115e621e937d01e215e231ec6ff2b4a4d9a30dcb4b0bc63052114c08d241e18bc21f85bb0dfe569489588631106186c95f83eb0be605e411480e3053e06b404e81fa8c37571c32045bb98662b8c2dd8837175516ee0e68b51134a11da2c8c35306a230245508c168af30b7c290c139270204f2195d143143e28f20a2c145109d0a0e486891721521f441188a331ab904ce1798b9280830a0c0318521003a018c60d8a450506072c22480410af204cc5e984270656329c01490a91236425c11985910aae1fe446089908b230814b1585550cca2302195c0630af20cac0998bd30082007460d8449148a0a0c0e5854925221c2c97693eb0342067c28088068af3018c5854041803a018c60d84490656291414181cb195627c40998bd3084e142c65380292152425c11980411412155a020c063065627c40998bd3195615ac03182830656142c65380af15264c0c02088388a1703c453683f113b61dbc0dc9207080a26c2099c32b003a018c60d828301da28bc099813d020e15e2195c063065632949c582828657018c63d801d18360a0c0e5850b17a613bc5858ca70a920cac65583cb104232a2195c06318f6142c5e984ef194e2c2c2a482830be60cac14185f3003a018c60d8c7b0892142c5e9813f2152425c0cb8b0b06be5254ade83550782314c9eb945306964942285c063003a306c22482830396142c65583cb195217ec0bd8591194e1bdc6cb8e1f06aa0f0484a8c528b23068c141450b80c6142c30b8ca68a17018c1418b0b152a11b223ec06703490c660578dfc80c70a0c9c5828307d60074031843d08fa112c18c861b0c7a35242dd83610a162f6465e8591093a247c4028d630b62425a31ec61b087a0d842858b108c37) (ReplayFast.packedGroup 6 0xe946c780af05a60bbc4e844e988620514035810f072e13fc571432b88960caa0a2c06b0066190446090ad2c2a1d041f5845110fe3432035c10f0066176c0a2806b175e2b1c2ee8bb1257e02bc54784b30946132630b8bac80d70514087803309de132461c83e31866112c09f891b0f521d7c1f5806b1e51132627785db0bba0af601983eb05de0af461d42ef845200ca0a2c14505de2b5401983eb0bb602bc2a7822909aa0d84153947922150bbe0a285db0bba1324177803307d6176c057854f09ae08a427496192606365c16a8355178113a61f582bc85df177417744c9872e00cc5688bed257e02bc54784b3094608b630b8be8828b0e5c01983eb0bb6051411684c9089204fc48d803307d612d43af8d6289930e5c1b6803307d610c42ed81cb150a1144255875f096b02bc7948283279d12ae8ef93730c9a358a116cb23089208b409f414589de0db401983eb040a176c0e585dd0a020e641af82ef0956112409f9097292a08cc0338145015e0a0a255c39707d602bc547822919b2531c6ff80df032e02140b681fa8947037ca23802e85df00cc156c22900dd051621892571c0e1d0c1778144845b0d8453f42298ede23e2108cad1159211244234169a4ae58545d2415384221562087c03306c206c429f83d128f242e4a1c8611023605b40fc81f502a61e8c0258774816f22cc590403fa0ba3da41569074806700cc1b6850707d100ce019810f1b4a08a405b85db007e0bcc116820507a60d841b683e908b215ac22892e90a8e1fdc4868643145a1e7c0f9875f23be358c9b981a10b56067c48f89251122105c2758169168108b65a98b4b09de2cd2115c0011732185c5ba410f86da0fa40198001007e0bcc05b85db045a043c105843f08b20d841e9917725d2091445f93c50202190c475878d0a761c7a087c03f00660bcc00080b7045a0db41f4845906c20f4c9748229117e043a05bc36d07d200cc01f82f30c8222fc460891b215a0b9422883910456358a019c36d07d200cc05b85db07a60af6153806b0a861e343b481f10d621ca2116cb550bba2d5a05bc0330bb60db425a83e880670db41f4803f072e00cc25180b682eb081432088bf2152114489e8d0d298a1494a6340b796962d44219869908961bb489e8ab30e161524394403386da0fa401985db0bc202dc408843f041601bc22c836107a601ac077854922ee2a9c3c640b7816e00cc2f185e10bb60db41f4822d11a205d425a8bf6845b00fc2f085e30bb60db41f4822d02eb1d640ba84e900de037c15e422d8bb612d461f40b7816e00cc2f085e3007e12ac2ed836d07d213243ac845906c20f4c15392e9117e190c29d8499045913262ed863b135e12d61e9806b24a112ae61984e9186900ce01984a38c8222fc854836d07d2114468694c70457065c1154033816e00fc1b683e9094600cc608844b132a350c1e4875f0ee500ce94d8171241e10fc1058641118242b41b683e92c2a1d04255844b132a350c89e83c10ebe1c2c22c8361020226ac89783a1295200ca255c03f2536369421f820b0c8222fc450836d07d230cc22c836107a620440808c3505c609c414993d3142e065c33a44a3816e190446087f909ce00fc25185a717561d644a48d5c8947190446090ad0ff200fc1b683e9089621c44ca8d432aa64cc489e83c90ebe1ae436f872f0946229400344a393562e8a1c5c6b9215a495c39790ad086a381c92b8417109e1a5c36f85b2863717a489842e596a6451c5a541cd839a2e6202dc0df141e151409b811700b600ba06fc2e30226138406f80c8857b1514507813b027a045c07542738a8a4532080c361139600c41d040b786da0e5c1f4406b854e1d5c3a8824506f2064c0f586ea807f0db41f4803f041a082201fc3d3007e02dc179836d07d21d6413981192baa257c74e8abf00d604043d087230e423dec7bc8f731eea3df46f782bd261d09ce1b683e90636366c1b0836d07d252c401f8a9d0eb21174139802f05c60d0c1d985f7226109ce13987b706860d241d982e4863702dc179836d07d20e5c01c8ab5156e2af44af842906aa252a172c75303d502de1e980b6845b18acb11962505ca145205bc36d07d202dc01f418988961fd205bc75908ba0d841538a9d016e08b411f86110f46117412d82e309c250fc1a1871707660ca43c4819303da1c8425140b78c5612940c480b70b420b962b0819284f3538446042678932151426640b7894a0624a4c94c2816b5334685406b85e61e3a01fc36d07d200fc08c826706da0fa4172803f115202d43858665096a08a408780b707a601ac115c75f1145043e179962b172e2d0c2778b72816f22fc48d87a480d702d41b683e9007e0b9422e88a90e3215f4385811906860bcc1cb83b30f1a176c32088bf123601ac29e8b8f08961eaa035c0b505e608341b683e908ba0b9401f88a90e32199400084b50afa04641a183b30f1a176c32088c10ff21a2445f88a10f121c841cb82290376065c91d870b04560c6c1c58121014a1324507838d04f202dc346806b0c0613642df8b71171e0d543c8406b8c8222fc47485370a6601ac255810f0fce237c369908f1dfa4632172c36d07d200fc08c826706da0fa401f88f107a60b9224ac77b0e590b9601f836d07d219941728407082a1edca678d9a85cb0db41f4811905c908a617980010452))) (q (ReplayFast.packedGroup 6 0x4e2c1f3826d038a001457f832f885a0cbc58043e784da0714565426da71609b410181fd038a00141af8643118223243fc8865016e57a4176961286bf2c6458b80d5285e576a136d38b04d907f60e281fd15960d7c0e283e727162c021f3c00515fe0f8e216832f8c862304464886513250bb6215844b05ea0bb4325426d800a071432188c910ca09b45689595139a11a41ef81b10ebe0cbc566426d803a2b3c58b887705ea56540d8845483fb4e2c0028023038a266c0fe826d06bf008c1adc5fb0d0509b629d862b04d907f6315864311821fe485681fd15a257a4b0a90b902aa1d0430885fb0fe107f632188c1215a1fe445f891b05ea07f4452879e84db07f4387891e83fb17ec0d890b907be18440fe826c865b1a0c32141fd83fa22ec177c7a302de07e20e2c0230bf6038e07d83df05dd02862fd80af07e9008e01181c501c602845828b1108321c54491882f108a2c8c22783512ad647120e2c1af0045038e05080e3038a0f8a0d7d0b903620f7c0d7860702ee557c11141c58aaa17740e293d502aa180412cc3df2aa907160028aff0caa2c62071c0a100460014317887301c650dca1a95410806089c14f807300fe50d420181b31b02072c12c83f10baa2bccac2907720a23dac350906a81c7008c050806f0aaa1774439801d00da038c0aa93d481c714ec43995570c5e492c23580e30806094411c91a900e601fca5241afa17206c443540a18046028485c872508b60f7c3038a7d209a10141b38954814315d46cd81190c0e184c0d781a9052e0d6c196802e804707141af8d810046028458883d78e262c8a0e2c35f0142008c0028d8116462c6c582876f038a0f7c57b8f2904ae0f0c1aa93f086bf0d7c01180a107cd0d7e050806f06be008c050871316210d7e1af84270406008c0508005160a2c6c225803915ee11a41e1835510b6218c4bd95372bd6246c29193cd0b5222421afc02301422b52011c0a106be13dca94801d08ba145428081b107ae1d7c037962b21fa008a28ac0051b022c5a280c005162d13de1af8203014213dc00e94e50fee1fe448d88c12c5601bc22593cd0c82190c3d5875f0bb647742a984ff8a46224a27bc35f014206c4a94844b000a2bfc27b8e9915e20d5427295ea89ef112c3de8d43143e11561e0875f06aa1152272c44b084e080c4bf84670ae2216c449891b15450d7e27b84e501422b4456687151b020d7c31244f789ca0284278cacb01fe2b32272c5c901420d7c32088c1215a00149e48ace87af0f5c40d432fa80a2b22050c0fb003a13c421681b108b602841eb82ef0bb6190446087f9218a05540fa80ad0a510bbe22d82ee814313c407d84e5014232c464982d90e2a106440c817d9236161a050c01d085a080c002817d190202843318cb682fb50e408381b102fa1c54a9b86250786176c4308c4c82fb273442d885d105a0f7c19740a1a172184c30383df0a92028400b83672af605f2050d0b90c26181c0d887250ff603ac05091ef0a2d13c627280fb17b22f3407f938b17d5139607d84e52a520072272d38b01f61394a1d8bed17b603fc5e744e581f60074255c69b2c55128e3438bd688f703ec00e43e7a7162c8a1f1d43b00dd0d7e2ee806e85df06c443081fd209a02841b387fa83031774509417d88b64f5c535414583021b1a07ac4e52329025606f8095022e03ac9e8802e800b03d417783e707c60db401983eb000a061400e8063028a176c1af85dd18660d4423d414586da00cc32088c1119242b443289cd228e05f4618929d175503d61b68005003a0f8c17795ad07ce00cc1f5818500c6051421f817901ea1904b158da508f7176c619844727ea170c959414586da001400e83e305de0f9c0c28063006611ec2ee814515cd11ee32088c910ca27340be8baa87cf0f9c1f1836d000a061400e8063006611ec45b8c1488f72694b1543e786da00141f1801d15b903d646090ad01e90f8e1b68005129e018a1afc66b01f903de23d80f685df4e2c01942bd939a352c27b41a5889204fc6a990a9040a08cc124855682cb0f9c1b0828926de51e4ab8802f0226399a002c033000a0516aa480fc800b0014019810f82f210fc105836108b218346d1410587a216f2035c92f117d001e2248431040a1904acd913d072222fc46080670ff2105c08281a4800b043c019806b000a30545d283e31822112c28087ab279a1ae400385db0bba02e446088390579001e5d285010f5610d4320869911821b7c3fc90ad218a086c0b485770e86510c2788006800b01ac019800515962f341f58a350c82190cb1585db0a762f3c95f80af294a12cc251883917950016035836d0066072c21a8145089200142ed816505de28e4255875f07d612d2177c06b028a14041cc835f212e56f40cb83c11ac61d7c964416586da00cc0e5806b028a001458285dd0559051601983e3192614041cc8d63298e1d7c0cb893c817310d43fc90ad271e4312002c449086a0814320959b072223043fc90ad082e431410d85570f3a1e7c0b280b90d2e15dc002888f11ca136c26c86f880d7043c019806b028a0bbc563843307c62eac34c844b0dee2aac5d642ef80d60bbc32084e9886223043fc90ad2c261e7c17d887085df13a401983e309de10c40a2806b021e30c42a483eb0d32190437688c10ff242b4b0995e902d2032c0aa87410a32) (q (ReplayFast.packedGroup 6 0x71405c800703460874002871316362c442bf83551d322bda10ec449040a182a10dd3f50fd24ad2108c44b0055071605c80070046001457081c503462b9a0e2d3c9123221944e6846904222b7a0b4c49b03d206ca05cc00701de0c62003c02302d2071405c85b1043615ac1018007020e072c0028451298a4dcc4019427100a42a4405880d0ff222fc492853327d6586c29181590c0a16a439a8851114e179210dc0b902d20714002832b0ff2200446089190c8614f447040b9817205a410d40b9838a0874116800502d2071400381071336080c0028451298a509c40290a90ff242b46de80b929ca324ca8c948b0f3d02e605c8cc4845b05a401181c515c614a410ec549104107160b48ad102d22f24116802302d22eac0038107000a2f7c5e4842b298a201485684510a92509c9e485db066105a60038107038a08742248233215204fc0e2821d000e041c22482332152216c8b188050ff242640aa8169000a2bfc1e189fb15d908760118169038a11f40b48007004604940b4802315ba05a40e28023000a087442e88630ff2220c84c95db0ed605540658ae70c82190c2ed832e843b008c0b4800515c211a401182119d322b6a0b4c1c5000e041c00281690892568c11988052152216c108821d111214f4644421d8892109c14084668423041c2248233100a1fe484c81552b3642a442d95db019608444448005043a02e464542118892109c08382332152216c2338281100905a60e2816904220bb40118c13004615d2176c023038a05a4108857d1b3e169a108c02305da304c41c88c910ca0842176c02308aa0bb429d83e510b6217448d90ad08960d6c3d543e588d214f447f8c0482d305a40e283e5004630340028c0f0832247c3fc80a113510f9601181c502d2151c1f2885d0ff2539405080ff18410f96011800508d227342648bfe82d307140038023000a05a4607821110ba1fe484c95db29ca0554065821d182908460118005181e109c32583c30b5a2ff20b4c21100460f9442e87f9213242b4213820329d6112c2e18168835706ac53243e588d2008c2a4952910420d7e2d68c068423109c108885d10c61fe444190992bb619040aa80cb0bb608741fa42118896008c002846706aa300422581170a9200144a393d706821ca427d957d0bb60fd400b805507c907160038107004607141088ac6838b07140038107000a0d7c2248233100a42a4856885b09260f9c2118a37078613944e684a289cb2ed4264c0af0b0e2a4a249c107089208cc4058925215222fc42d80051072238c5e58be1146e11a49b993eb0782197c5de435f838a008c26441c5800e041c0e2835f0423112411990a91016216c4928acb084a08444e681fd15990d7e2de81c5800e0d7c0e243e7800a13945e3435f8a92041c22482331016249440290ad27d60d6e3858e1b0e5107f69f5870b092507160118005175202840fe85db038902de48f88051182145c3204007800e04bc1ad89a30c8623043fc80b686b7008c097800706b611f41af83e70ab22c0a1afc00515fe2c6429e835e88fb00145708add1b660bb21adcac7089213c45658ad3107214f4464913f10ca1c2ca108210865b0d6c3214007825e001c10dcad100462b8c0028b17160210ac0d294e50436431459180cb02aa18ac2fd832d065f14eca76432d88a216aa0d2c7f70ff20964afa4007804604bc00285bf000e2b7457f84f7160a001457f85fb0d060cba003c5bf0b9204bc00381cb0bf606944c0832c834b15ac21386830c8643ec0d24007800a001c1f3c4490a01001e21381cb1636001c2ee83e708fa0d543218af104b227ec3fb89568b93008c2df812f01fe2b7c225800515c2109c1018a790e165084ad98adb12fe4ad41e185c386ee2a422dfc12f159604bc2de800509e22b3c2df8ad50afe0d5456480b30df916fe0028acf0f9615fc2ee835500de36c456445bd80462b1a2d9c6f7121a149434c45b19822198c61845ab8c86200c89f88c10a5e16e42a994428b4f198c60645879b164f5a193d5a32c7a0c9c8d3457d983e03fc60945758cce3032264c4c9174915c641c8c288ab3260441c45578cae20e2176c6431182232443287f92bb6426410182ec8a8f001460780ff008114fe21383a90b62298a10ec5f9043914de8a58839195d14ce41c8cc28a53008c0028bab184e54a46194525a152246c28bc75d298d13de22484f729c9145644e914a89ef1fdc3fc90a9118213da282c44907be16b412983c318dd140609f8981215213de282864288fb109c2248205117e230485482490ff2425c23e823289cb2734020449186ea105463f438187860e0222ac005181e13bc61441c587ea008c00280af071e12446c5891927ae21940e243f5804600146158c0f17521094057838f1b164f5c600835507cf13944a5432b8656324ca728c8686573704af48cd702ce330a136d14b00810966854891b0d2507f60fe8641130e1ef20fec023174a0cac1aa8351174616b45d341c5974a11a45d141b387be561c22c8a83005d069e315862309c2069a011c02303fa0714037863703661dbc8f641fd804607f40bd85fb04b107f60fe826d07ce071429e8b0287cf4e2c1f3826d03fa14f40e2800516322c8421880ff161e3a6457a83c308d21ef4a9b885b10ba148c48d94430b524f321f3c1c503fa09b429e8ad284db) (ReplayFast.packedGroup 6 0x15140c24009828a1144300816f096a1d7c8ef8d63032e247c6b2800880c702bc03181450a9e022c050853d102d0286492880b110614da045c00708a205bc321913f1006230438581072a7e1ca4187813680c7001c03182cd000e018c16e80a1015e2a4c251800700c602bc0a2860102de112412e83c10116190c050853b151e104454993030c76084c31884b505061b2c25b9553063a1bb4ac7888d0e520c5451d910a811722fc46090a90ff2425c84c819702aa0c72031c0a1028a001c031808b0a76061605780f10e0a2a3c09b872900fe49f42d281850a15022e0b78643117e230446490a90ff2219484b909922c6065c0aa83c10639018e224816f084e001c136853b095a02bc300808b04c608b4119818500c6177429e863c8467001c11983ff008108ce224816f046614541264263898a0b5426b8263094d09b60b78643117e42a44c0826c863b02bc96f40a181420514254853b0686001a050c0a10b4a001c0c2850b028a17ec05784a90a7612b41168493063a12a2050c0a1028a12a429d84ad015e2a3c91d894705520c72256c44902de109c1e095a1283a582218ec53d063912a60b78643117e230446490a90ff2219484b909922c6065c0aa83c100111156276960906e3109c101837107da1fdc48694e921310dc61b8837324090a8e2fd8007118211341518c290c4258720a2c007028a0b3422a447b82aa1d0475442cd859a0f9a22ac16f000e051407d82dd015e2a4c22a93032a7e2304321847b2a5215c4251c43d1c9651da23dc53d187111560a28455000d051600384a3087a05149be82e1015e2a3cb2c91ca828b001c1b6847b07d6003c031816f028a12a42b78c308953109c2258667133e12b460244a3800e1fac1ef84a3015e18042a7849301c608b460144a387be02bc300854f01c608b42498bff0cce3012249c0af151e1804549894727ae48ec0dc876f1bae4c0c23ec597150111562a7834388b20b7405781ab08aa04dc1a18293029d115605785f90356293c25084d6889b10b4460952311910ffe53683ff18bd022e0458a33072108ce486891721521f4411988ef10f50fd6297810b0212224c3e385b70e6a15720b7c00702de28bc07689e687db113c1f643e987a2030a0d4c42306a64f2a0b7c00707d202bc549812f0c02153c547813d00fe03c407480dd029e04a40d481f702de129c76a91aa87d3001c07d80af152604bc2a78a8f0916041c089813d019603c407484a907d24dcc3af81b287d32eb445e853487cf1c14013835f01e24b0a099c00102650f9631586aa879718ac52d438388b24ffa1bec41510110dee380914886bf29b4546435b8ce626b219ac0fb11e10cc64af88b8820b352408242b388760aca197c0fb0a710c960208cac863f072c01942f386da0fa20c2c36d0309018e1b6806285db072c17942dba1aa2372161c44b09f509e622c832484bb109c6f9422d853224c2072c81101c9086e34f825c836f14ec32188c10ff242b419a85b8835b0cfc7ec40a9815242d401740bd834a5392003d38b000d02e605785f10a9e04bc09e80c101ce06b40fb832309661352045c2790c81001e0458007036e2c02003c617000d02ce0578a92800f022c0598b21000a022c0598cc3000e07f466c84ab0656335a045c1b7011602cc5818839000a10a405c808b036e02cc581821b0892081400388bf1182232485490ad10ca08cc51b8467078608b40bd85fb2662554c3a0837306fa0dec377859f10ae362c05e831f05b61b6c7d9422da7922c1210dc00515fd07f6057884c836f001c30080af0a9e0b0c09e40b98116008c56e8023011600140598c13015e153c5498d8b27ae14f47748bfc8117185c003821b03fa476c3a080b9000a008c059808b08924acc1aa95cb036e0c720fec0b301722ca400280b301722c6405c80050046001c059821b0116112421293c90e962434959891b06aa572c0fe8af48173086c00380b90166086c0028023000e022c116842505da17cc28281b910c211b2176c5f327920bb4b0e422d800a02bc5498d8b27ae317c1aa828081172b9404580b982f617ac6ef922100a6036c0d6851e811730a461c80b91226210c116808b180908b63a5842506aa095c1e1838307ee1b52045c3f1015a022a10ec4ab15cd086e10d806f043a0cbc212822d016600b40028b19161e15fc1aa8e9906390cbe059802315ca112c37b89e51aea2b7c74c95b2843b086c03784250166072c10e822d038a2ca210ec02315ce112c2ee9143227a350c1ef95a50cbe56ca10dc21b0656001a10dc0b3000a086c10e8617199a338c3a593c9256a35ac1aa8cb90b5a31c210ec617043908b62d99146805b112421289cd045a00b210ec425000a08746658505196e113430d422d8a4a216a10dc02301660014116821b107230ea10dc32f2c56279410d8c2106aa0d7a197cc29095630e2195c3df14a908b646090ad0173451c99888d7185102ce00380b3000a008c05c8ae3045a0c66486891711060964321422d83462532059c0b30346001a059c0b30172008c56e8b05000a2bfc11683190c8508b6002869b15fd071625583ca8167071405c8007045a01bc0d185f3000a0a041aa832b15ee587429d80b2865717cc00285432c3a02cc5788319a7920bb612c890c81670fc40598a61297d0a062248425292a58f412c885a845b))))) (q (q (q (ReplayFast.packedGroup 6 0x50e2a480ef0dfa12642fb914d04ce01e449d924080c715141424027804e018c0a1831f0bc201b42a48641117e42a410993e1038a0a846134213804e01b42a481c5004e018c0a185e10c82230485687f9063e01b42a48901184e2ea44f187b10b3a36f492b8e0703c630ac3a086ed181e24ac45282fd1b1641420e2c5e10585050e0368063003a08ac0028135004e17842a485d11336190446090ad02862f7c2ce8a411989050e0368063003a009c2f0864111821fe408c854908e2009c2f0806300da007409a822b000a190445f891b02322f1c438849f06aa2ee2031c0270bc211d432088c910ca050c031842f118242b403693e10a9224044a08a411865060619f8d2280c710bc4a0806282fb1ec44df4143885e009c2f08641118242b43cf86ed00da15248d980270bc219044648865118242b4503842f08ea01b42a4894114822faa06bc3c50421024650786fc80c701b4ad3840321364f840778549026a1e5c6498cb1089e106438a891f12460e74856882f18d21e7c1a786ed238a4aec73f40278ba200240198027170a01b42a4809100c6090c5b68425026a2d3c0e681c5121a29045c440638012018a048c0090066009c5c2844b00da2cf4213809101ae2d3c01681cd027e2db206bc009004e00cc0368b8508962cf40488427040604641158b6d027e246c9e687ab0ebe1c2cabf88a916be0b5c1aa884f25b625fc0a1838b10b90246004802700c716440314027812200240368549004e2d4421784ab172205d4292890d148100b6a9d83e6804f024401680270956108c036854901ae05f40ba852510b62434ade92db2aa64cc4376837324ee2a220bec06d0486108c0048033014207345ad885b0a81035e036824301de00240198b55169602841af8b4906aa095c2c290510f0a1e0406b40a184860a241ee82cf08de362c1434027895600240508027129e2dfa013c42300da1524013817d1ad629020bec06d00122dac2bf828516b9009e03680ef001200cc2a48705004e29b49608f0f08823a0c13289db0b2e1054170929105b60ae450e9510814300245a68b5504721274036402d812200b422580a102fa060422695250c82145caa3853e8303002459c857f06aa23fc59b417d8896108c036854905ba03c401383e7030204f44ed870b058e0d12050c4ab00da002459a822d16a900b60048091014212ac12e817d16fe00b45b9417d8142112c211806d0a92084c119817c84bb00245a6823981fe2d2a119c06d045b11343228640845704644ea83e682fb111c0048b39139a0d4442e9143215a05f2109c06d001208ac59d40a1801201b42a485a5085e4a4438580a116f6113c89e849d2b91028600480a1088e06060368549227a1eac48f90ad14f205f6036800911e9028653c8b3a812301b42a48091014204d608c8a96812301b415d8135030200241098b3f16f60b640368823020e1c5420c817d0121084e09a81810012084c07f806d001208ae0a2962b0c8219145bf421381fe2cea0c0c00916de2ce40b78b6a826b0024019806d0a9203c4382896f02724aec4ed87ed037608f2099c99f035101ce0778549152e01cc09e40a180da569c20384030dc6055484d80ef0012060405091e1047204d4024825a8143041c2618b73172227dc5bf408b81e21c1416592aa80db022c488808b0f62002401982ed00da114c9bd83d9144e1014974890d1415022e00482ed006602845c28133171e01b4217821300120bb4050806d171e022c85b819500522cfa050c08b001200cc036800105da02845c38b990846073442d8a3707862662050c00905da022c050822b00120004176822d032a2d12116ca2900d90736292955b07820842050c06d0a7a114410281cc81170024176806d0142022a109cb6f0b66564a050c00905da01b44e4806d08a2253c004806d05da00045c08205014207363218d0909b222fc44990a90b6e425a045c94f16f501b62e8800900da0bb40e68b4d00662d3c5a8808b032a2d2c172891910ca11a447f8b48839b0024176806d16a6199c5a8406d81160cd4045879700d9022e00482ed01162d4400482ed166a2d4c00480330aae2d3a0c2c44d1071022e004803305da06140458b85167a2e1c0e684ef16d907364c7870b0a7a469a045c25d02320024176821300020bb40e6808b0466080c1f1853d16e2112c291813f2a4a11343d488930b521902045c2ed16822ce4045822d10720bd438588c106aa50843bb425d80120bb44c7870b04662e3c4c18133167e14f441c84d900522304a2188e90ff242b4126c55b053508ce1768a79045b022c8d3418580120bb40c2806284272e3c5b784ef167d061600482ed028a190c04580a110722e3c0b7c44b12e9051645f891b0832232443288c1085e2dec4c98b3a80db00241768063000201b45c08d83173901b600482ed00c605bc036810707f101b600482ed00da2df45c789f716e101b600482ed028a14f4036414580120004176863b135e17745bf854f028901b6036940f16e505be00482f30c3203b46d486070012116c11e89eb2369045608a925b00ea04ea0a2c009083211fc48f8927020e42b4432813b228e06a450d40a18a7a2df2045c53d1681018e179801d169d00269c5800700c60b340048007028a05bc0578a93260654fc48f880511821a4c321400987be0022031c063000e) (q (ReplayFast.packedGroup 6 0x9c033938b1571019e0138023157203e405f802702de112c0c28023008200740338acc830b112c0118041003a2b340c28b0e82df009c0118b0c81f303e405fc027004602fc1728ab8817f009c01180be822b008c020801d06de2c4207cc023008200740138acd038a2c42044c089053d022e46088c90ff221946e9894106de2faa011c02305da010400e836d01f205bc10680270a92022c08a82730c56269420c891f0ff242b46e986410bb60b2c119855f0c8e06f415942cb979e10ac2bd42b38fda03ac45d813c84e7269423b8419123e1fe48568dd3179a10ac2a6879e841b0bb41068389028905be01180f900820bb415993e1153103e60118041003a03e413982cb134a0bb42a486410bb605ba165c9a508ee0bd41c48bea84e703e40118041003a106448f89270ff221946e9894115a103e607c802305da010400e820d934a190432185db0a7605be20c891f215a0c7207cc02305da072c020801d01f2009cad386e31bee100c4d284770832249c432894119ba079c02487c481f3113c07c89f1134a11dc1eb40f98bc203e20a2c36f15a903e60e5887d05ad008e2e880230082007416582f901f209cc179814502de03fc59c41458082007401381450c8614ec10680f10e0a4aec899888d09be1ca4385871b14f21b141878b4485e705bc55842738046010400e82cb05f203e41b6827305e60cb6078839d14d909ce0118041003a0b2c17c82731562071456042f9808200742118007001227c417c84ab06e605bc56a42f9801205bc3338ad28597113c1b682cb157a2cfc38a841900da44fc89e891f0a76176c3fc961b10f605542eb87b28597113c00480bd15a21c5489f853b1042268a07cc42f089e01b455f8ab1157a00a417c820306e20fb435e8377111502f6004800713e22b440e28b228047010400e836d00460a1407c82cb00f202f207cc02300820a1422b844f120a0cc46ab402380820074011800900da009c84d80f90f2e0bce20c80ff123e19845b940f99726106435a891f0cc22e42011c041003a008c13984ab05e60b2c07c870522de2b02179c041003a09cc25582f305ca2af43338abe85e70a6c3338b2884e727c4011c023156e03fc55e40bd88ae18bc21d90f524ba219c2574067889a0cb2020c067001201b405e827300822d341798ba71ba61fe446084770c82191461042f3817a09cc0338009169a01040368285183a2504431888308ee3084013811f184509ce05e806700120bcc1c889e304e60dcc036439184e60e440334373889e1c5420c913f123e14ec387427384e602f4033800905e60dcc1ec8c2b0b3a2ea21ecc36f175e0e261c48dd286e7113c1ec828506de0dca1ecc9c518550dce61982f58e2a1d12139c0bd00ce0024179806d04e60bd459a89970012009c5ab42f580ce002405e82f3072209ce0048b4f1b062d5205ec067129e010405e837300ce253c1398451017a217c02083d917b60bd44eb8bd485eb01b42a487b105e90f66033894f04e60e460a1806c84e7114405e885f00820dbc0368cbd034a374c5ec828501de18bc1398cb0817b01b40048391167602f40d28d5d004e0554a5a8b8087230024036828516f6050c0208b7f07174f243e5890d0bb60964b0e419f808232f40cf8cb2817b010400480bd16fd0bd62f48499285a0baa151c6ed140909ce3b782f4833f108c46d411f81de1514139406780ce2b7c033819f023e0bcc1518ac685fb0bf45a742a395662b84176859d140e0c9c573411f80ce067c1c58007158e0a8c08f81e315c5047e003870502de047c57042a380ce067c1c5844f000e27c42fd8ac7086a080c572802912361ea43af81e315c60be4ad482a309a619043218ae10b5211521c5c38b000d0e161c2933517550e2e4f88ac715ce58ac25588c1266a2b821c2cc27095630ca0cfc067033e0bcc5598ae105da0dbc03c8ae6833f019c0cf82e515cd067e00389f1088258ac25588c115c242b40bc83eb27164f142848ae280cf019c0cf894f00822b3455c8373834a374a193c99700dd019e00389f1033e019c4a78041159a02dca7585fb07be078c586853f2005067e033894f05ca098c55c406780ce253c0208b112a522b32033c0670596253c0208b1106de2ae2033c2bb00de02fc0cf938b00cd067e15d806f05da0bcc56084ab157502fe02084ab1621019e15d806f08a208140338b29164635ac214955326620c9c1ef861b0e8213ac292885b1e52119c3af89e11492477a033c00708820aec0378451040a58ac2aa85dd117e230488494270722540489e8479113242b405f86e100ce067c3b1876106e605e42418b2112a216046d14373890625321a1c04116f60dbc658433f8ff210b4b0d84170fbd0c76217857a8337066c085822e861f449c2f484df2cb2173a17ed52916a90bd61e28423089228dc1d48385132a218c0cb86ed0bb6220ca1488550c850b9688b800685af2af41b78b228597426c003429b89562c8a139c27309c20a6a161c00716950aee00086ff000d0ae64b68b22853752d42f384990ad2283c267818c850b4f84036428380f22afa136c0331575099e148876d07750996288874f2941098e17680798a861bf424c85f70ad2133403c829f229a24eca76425d80ea072211cd1d32692088a119c457080108b62158257078e0e1a109c4052c1907162ee85550911) (ReplayFast.packedGroup 6 0x10bc00480010056022c5f587b112c226fc1ab82a3175d022e217844b024d00ce035842f00da00240008027168a00cc3ce93c90e8252845a14033921a245c441864304b200ca035c09d004601ac0459529017a01bc06b8dd31aa21fe440088c11232190c703853b0dda265c8d98b2281af265c56040bd8bb6178456080b7872a18ac24c81b6813b008c035808b085e176c000801d156217840a2806f093252843a087550e9e1e7448c88650a8607ac4a0942d15a2064c3d88726811701ac01185db01160bb455f84ef156e078c198961d1579022e1768001156101ae011806b013a001c2ed801d104a001c045844b14f2113438586430a764a42045c001011602f204ec007003a2094011806b040602fc2ed809d089629e4b0e95250f521c2c29d85a90e521bb470384ff1219027601185db017e1774035809d000e00742168b211d3220e446087f9215a54fcb0d879d255e11ea04ec0bf0536258cb0e408b8c5612640db882080d7008c2ed806b013a001c37f808a813b02fc2ee800115a9022e24c86fd0a860274948927d099901ae01185db000e000400e8ad302462094568406787be022a015c5bb0bc2225a011c023005619042e8801d040610b445f88c10ff25394b0d816302b201146e9800900ce009c4b086571725019e32b8b50808b246c8548451298a531c9f58d6304920fd2015c5d1005500ce0048001003a2cd40138961168900ae011800900020074019802b12c2019a015c02b006617a4011806d0a9219dc80e4033808a008c004800100662fb2015c023001200cc015864080cf00cc5d54045804e008e2e88023008a190432b864111821fe46e98abc808b0114011c02300ce01aa050c11b0c39022e0d8817f05dd01ae000842f003a2b4422582111a860f7c89e83c30ebe1c2c1d68ac880cf190446083df0bf653ac8014045800200cc568402b8002022c59f40238002190446087f9008a586c24b8641008a008c32b80070002190446087f9008a21ec0658067085a007401586990dda05d41c280392a7e4abc30f40458002011401987cb0ba22faa022c01d000e02fc03584230896084489e83c30e1654e4022406b800e000400e87cb104a2faa033c0bf0002190446087f9092e586a019c44b0846000400e8d43042244f43af83c1078a144c4d3402b803a0aec03786410066001c01584230896084489e83c30e1654e42268045800212ac5df402b8c8223043fc8033004600aa019c2bb00de0bb42558ac08057000415c402380460072000c00104c60114015803300020c7c176801d00ce17842f18cd112c230ac1218c8b01420a041aa8c6080cf011400082ed155a00aa022c02b050a00cc000831f05da019c022806700560a140198001063e0bb400e8641117e009c09a8cc70fae309a033c02b050a00cc000831f05da03bc00e8cc50bc6019c64391d90d321bb42a48135184e19dc0c0406794f60bb2022c5e1023e331a015c00105da01e40008033063e00ac2f18b1a8057011400e800105da090c0158033063e2bfc01c887106aa2bc2022c02b0066000418f867d162d00ae00e800105da090c019831f15c2244458b8485005601e458d402b88a200742f1847700d600aa019c033084600041e282ed089654dc38585432b76387a020c11b297100ce488842f00020dbc1768033008201e400082ed003a04d42ed81cb0c7626bc61980450dda0c643cf40458a9203bc31782870a361ca424d84df0e1608dc52692ec808301e459140338066098c0004033885e1a643768641117e007400082ed04860dbc18f81cb05ae324c0778549026a0a1c6198d8b04b206b2011c825000d000600e80010012008c03680410066090c09a82c3169e01143a5807916a9011609a92b506aa02845a44023800201b403c80410896008c000806d001200cc077801d048610a40228b6d17120a0436083550bb62d7c2d780b1020e0e3cad08d8b07820b52022c001001201b4020801d0066090c022828106aa02841c58b64808b0e2c5b94041804600040368285001200745c9896116a2047c0048033170a2e4418c93c88047009c000c91100462af402089f100de2adc000807904da007456087cb27921d2c2ed890d256a42a448d83552c3a1a4c55a8039156501060118abd089609b400e80411582011455b8067156600e455a83c31c3e1bdc141406780462af40228ab700822b0405b90ad228e0a0a022c023157a00740228481156501161368423003a54ec55a83c3039a216c325404184da112c211801d0bba08446a1913d07820f0c3af870b075a2ad2011c20b003a001c0228825004601041048ae080830b9405f801d0416001c412802304122c6c2ee817480470074003804500460b9405f821d017e112c2118007003a12ac1ef953b04a60f0c57b4023800e02fc88b829a803b174403382ed0046010400e80d701f2108c1e2844b1282217443187f9215a220c6e9847717b2265432185db0d1503e606b806705da008c020801d17aa374c3fc88c108ee190465886451619035e02081150f2e03e408a806705da0104ad384030896035c0e58023033e37dc0f3816f814a1f1208ac06705da01e408a40f981ae019c0e58023008232cc357834281af019c2f0826300ce072c0118041003a0d0c21180d680cf008c03380bf170250ec02040bf800e00244f840678046))) (q (ReplayFast.packedGroup 6 0x294c1639562821f100c95440f9800202a467080e301f2000465a8c3701ae15e466d40f9800202a45f780e3000233246708c37196a325c31c80010e2a0b6421680d70832273c4818cdb123e0d3c17d87f918da4d6408a8cde81c700040548ce1000233245f7943901f6041c65a8715089e038c2fd8cdf09ea336c0008cc917de10b410185790886000407d8cb5192e0b6422787152872041c22d82e718da29ac1a78332819f1c2c88740a9819e4e2422580a9002a03e40878ad72a5200046748c4119ca29b40798ca0821f00045fa8bf9279224341ef891b0f564f3420c870b0ebe2f741d682cd06be047a07cc001185e253c08780f881534e2400a81270152033e30080e281530004225956d025e04c409195252a5213bc3d58ce90e2a02a41ef80ce824700046218123188104c60008bfb02462fe2097c0012ada10a453b8be719aa30bc66984d90aaa501c44787f7121a247c40288871aba36f49a293cd1d121afc0ad810b13f1049e27380ad27ae4c0c549412389b2559208fc001178616145e840f980022f9c66a8ccf185e29b407c41158a924f5c01885fb0356560c01183cb0402064c2b081a6821f16b419240f981e6323a067c42701f2094a054c0012a4a4f343d586b9084e080c6128c5b14ae0f0c386960908ca222c1d480cf10ba0dfc0d0833e802b17ec1ef81ab015e00542a7812f027a030405440f9800253ac1e1880518a20c2c0838e8881e7112c101813f2152246ca6394c51ac64fac2db86b2812b2a0c04a40d7840a136420c891f1246249444787cf1016035a070c3551fe501fe03f927c81af08d438a810d0b6902fe85b885a8177000400f8b09163e009c03785f301ae2cb43179557034600ac4868913122a246c421882908324f3458a875f07be213469d80bf017606cc46784c10dda0a7c92440d78002009c037801f16121bdc58f9147121a244c48a891b108620a420c8b15017f00042f983df1d3231141c08afa8067009c0379437006650d205ec02b0d3a243205bc001191e4f2465040a78002323c36a8ca08143000464b956f19910276000878a813700045938b0906a22c52048c441144603cc188401f804e01bc00f88690be611043b781b903661c1c0708226805700040158b1e805b000465a894f186d009e016810f004d00b619d802c80db1da4194406b88b20a4c8b69478805b000458f802710760004013806d048601ac014844b085e2c2457d83c306aa1b542318b3110b617ec48d802d279901b60148001004e06bc2178b2d15d608140368b090dee451c481890d122a42a448d8881279a136444994070aa616dc598822f0c5a05ec2fd852b10a6166a036c001004e06bc575820509b2445cab28b3080d718bc1ef828b26de0a24a2d829f059e11bc0538d8b2972031c28e402780d64fe40138b0b271601ac314826b00d64fe40138b1715c204344fb8aff003f0f7c03585ff02621ffc43480e1003e02a2035c001162a24440138067087e05e46d1874100022c9c2148a0d0f39019e0008b1e8067100c776402ba7922cc2013d1cd00022c54019802b239a00042fd817b222e504458480cb13e62cb41ef8026806747340008b311b062c52016c75f005900ae8e6802a805b5044112817b03560a7c0da81f700ee22b2015d38b005300045934027835611140fc402381360a3ca2c401d8ede4bf2004c5fb00cd001e201823c800b163c20e83e88003000400e8507000900062e88007003a00ac4b080010012167421a8007003a01b4015822b023215240138023198e3234668844b031204fc385891b11524f3420a875f29f2093c14687290dae2852004c007003a00ac0138009004600a2015c007004e00040368009004600ac016859d006623444cb8c2a806700040118007001200b42ce806d004e00ac4cb8cc4805b000421a800700da008c0048549169e2e140d290c51b7a05540658139020e568ca628259073224340c18b88805730b45c588d1198d00a64b08b8a8003001c00e80230002009c5f2802912c22ea2014c02300020074003806d004e2f940048b3d00522f7c3d8802b0bc609945f1402b8002008c0148bdf000e0074036802b178e1ec421984510a921764320402b81e20bda014c02300020074003806d004e2f9406f802d0ede2f1c1408355177221b41ee8289006e1632003c5d1005200ac003802304da2c5c57f82ed0b3a2c6c19385e109d235e2014c9f1005610d40038023003a09b458b85e103121ef438583c911a9001e00e8007104a00ac05f8023006622fc01486412c562c642ed80b7163500ce011802b162e112c21a80bf003a001c16e891b279a1eac3af870b08b20f7c0e683830692561c0508ae08057008c0008ace8047008c2ed806b00da00ac54f809d005635446e988011232381c376801d00d6008ca948091034a05f40368033186502760358009005654a40368023004e080c04e8b91089629e4a9293cd089a17943888643065a229c2918b7311fa04fc3b28735112502760358009005654a400e8023012210b4101896105fa0694a78887b2c362dcc3d880d102b226fc02286ed0e8d024601380090c762e746e98d51100226bc48c87b10b8100ce0b784388057008c0358033005601b42a4801d01be176c24c80910ac652ccb11814b0eaa1d3c0f585110f021ca437d81ec805701b42a4801d0bc6) (q (ReplayFast.packedGroup 6 0x34e06983c9078e0832069c1a3078a06b2068c0d103ee08740b3828c81a30bd41998184819b29d476240ab8dd202aa061d39f003d0116225832c805713649df8dac800300ac15c800105760db40228287059617ec1ef832b01520e240ad404580560ae41ef80010576117c217836d2a524f243a5815b121a244c48c80bb2152226c4328465067e02b442681450aaa08c40cb886103ea176c9ef402b85760814000842f05660f146a7897702b6375451b828710b6217443290a9123642b4165823103321eac388870d0012050c0b1400998964cc439880088047106415d4011827a04ec06e8e48801321043a487c2800b00140c08011008a030ca1d806f287200a41de806703620f7c22d802300720b7400481750d220a7c01583c302ce155448693d512360bc49e64023800a030c0088045287200a41de80670362116c1659541292e1064099891f02ea42b401195532352288c3768315062e101408a40c3808a00a40088005030205bc6a8806706b21d043ac920502be0a7a022c1e30023079c00885d10052112c002816f0302116ca1d804507a604fc48d87a90ebe44bc061803901fe0b2a061c06f089604fc48d87a90ec21eac1668175079248ec33f82470d7a1c3480080d1019a1bd40ab83cc808b00442e8802902de06046a880668023079c0028181002211749c5802907be00e40ba943500de002485c9439053e181c309811d02360114033859305461cdc2c2404583620f7c0b6860103f100460c081e708620014101801108ae0fbc3d884730cb6101453540118596079c04d844f05b200441ae883f123e1062008c3df0362116c16c8a53077209fc3af8715089e1efc3d64005800a4e2c0614005846e0014151818100220b2c27781e7126e082401484ef03ce0b2c213820300ce0434a94867f22c60ea435e80d310b605040224011800a030c0c082370052109c15181cb04060b34008898b02ea259484c40f784c20aba05ed4e521c61d9a002c0c3030208dc07b82cb271600a405e800503ce03cc15640bd80520b2c21a820300ce02f4a94810303ce043433f91630d7a216c01d815900890436033802907860432081c0f3064d03de4a78236818708dc0c0816f0186040c0148d5100ce0f4c07b92db10ee0f240ba856d0596026c99989e08207040c2b9961f032e1b0c037410daa7605d2081d0a300cd030e228823680af015c0c2819f0792030c0d083551fdd030e0cf83c91c2a3fbc1a980c302b5015e13581cb00ae0e2c1b6819f07920a6422481031f42063c08685e903c2473c2d1922304a636520f0c04900aa3d547ea82b11fdd0436086826a820709ac081810d821a0a02081c2f502aa015c1c5819f079217a47e181970751015e08182f5021a0a042f4838b033e0f2402b902b03a20ea2086c977033d040e1c5819f079211240818281033a22540f08087057e0a941d78fc482070e2c0cf839900af0f24224846510b642a43c287810ede0db40e594c7298a37540cb810703061754383855f215e166402b810d0316056c0c08025216e12f4081439987921124232885b04b2409c2a781808497092c1194395833e08cc27781b6872310a421981b6871f0e2c106842703090e2e211842d033d0e263b784b48017267400583a0870b096c494802e82f305e40dc88c48703366c1d9868486ff08ac8a3822486ef09d48e9804b02790dce484836b03910dc60d3817d09de05ea1b7c33924a90d96115818509de08921a4d2ed04c50d0e22c866c867f06ac19283c302690b4616883b105a90cee225844f02690cce0af8214866319fc0ad432d884a0e9a194c02905960d4c0ba431f841a0c7c0cf42778a8a09da191c21d078606ca157c43d06ca1d441d041ed87ba07b2138c25b2a3a00ba0efc2710c31077611581b71aa20b5a0bbc2af0c6a18a419181770fda34c207bc3d306c2216c07b885c834347340d041d9938e3d240ec8f9683b7076c27981df03ba3d020edcf4b1f9a076c7cc431faa520a2a18ec0af0c122a3a18cc2b9021a0b9a188c0b114e10c3e21f87b8801709a4005430b8d4a1cb217fc40527b90bf600082fb88524eda17cd14b02690bde0ce87388003000489142f5800254aa179c00114b90bbe00088b88497000412542ed800255b2173c00116b10b960008a3e85af00045bb42cd8002259a165c00116290b0e0008c848577000461242b980022e0a159c00114ad0a8e0008b2c853f0004598429b80023102146c001173d0a2e0008cde850f000465f42858002328a141c00118850a060008bfa84e70004673426d80023382135c001176509960008c3c84c700046174243800230da11bc00115d508d60008b948467000466d422b8002323a112c001199d08760008b8c842b0004669421180023352106c001199108060008ba083ef00045a341e780022c220e6c001183107160008c9c836f000464b41b5800232820d9c00116d106be0008c78835b000463241ab8002316a0d3c00118a106960008c0a8347000463641a180022f420cfc00117dd06260008bf4830b00045f3418380022fe20c0c00115b105fe0008c7682fb00045e1417b800231ca0bac00115f505be0008ac482c7000465d415b80022f720a2c001198104d60008cb48107020c03a84d082631c0caa2412f85fe0852093c1eb06f20d22091c7930f2a04b208ac3f10362) (ReplayFast.packedGroup 6 0xf041e1817d0ede17cc0569453010900562e8819f000a112c212846510ba42b49e48015030500c626a803109ad05660ab82ea8177095c1a780ba80e7037c37180730319055e2a7854b0009011e023804b05fd052e86292050fee1d0448d94e30f1905262a482ee828700240b140918866095c1e381610e961f4c3da40758092052403a81e50122062a0a0d1cd053504ee17c824282671064143412588520cbc19d812503ee056c230817c824b0cec214846710ba1fe43ac83d31aba05543ed83a4821b0f4c0db81350516067c1c882d90eb22a743928419123e42b40868e070196092c376854907c9015e0fb805702f9047e0db8233060604d208ec40f29fa043a08cc45b0709045622d8270803b116400e40fb887e1732072c16b02ed0366202837c819f50e41fc40c78d020d6a060c45104a502ee14c8a868113098c1738d4f04d502169ed82d48103071c08b8293068501f6527922680f31bdc132407180020c9202fc2f305860d4c0d3402b8aaa00aa020c2431b7a484417c4031806212e425e804102760012018c4b900be0d04018872880831ab402c808509721b3c885919f0bd900c6367922f00e24c0c286805f066e0cf401880591b261ab436780890082184403c807d04fa0c3406c407d86c60e349f640418062010202fc0712606017c162803100b2364c36786ad010201f405d85032466171406086371caa188c4b5827c818301c405d81251daa017c13b930281771ab402f80712606020403e84b909761b3c91786cf01760e7c95d851b0ba6137c10f40bb810a03043f7812880fb189c287807c81031b3c04081bf245d020602c8d9300e24c0c01884b900be1b3c042802f01820204924922f0113171c2e588cc8103189c03ec277000901c6038858b00fa00c402c8d9309721ab40408341067a0cdc1c6827d011201e66c98085005e293c063800500f2188a044c14b130a1ca2040c6cf010a00c402c8d9300fa01c42c5910b0972017c16284bd010200bc094836726d1020606080c70c4601e409e800480e3017c16284bd09761264038407d893212ec02f82c5097a165403840798d9e0214319910a80e307fc1f082ee80df01c403781d880e3076c4db81d103aa3d12037c1cf03ae074c7a34067845211b2028d27d09a9013e93e8728808315940c940398eae1d44093402981a60c8c11a40098ba20464a1c935700721994014811908ba08fc303861112c2366c19a805110460bbc0208d8f00ce09b40cf8233036e092c027820309b21bdc004853b269e4b943a085550b420a2a033c06706e20f247f78fff06aa071433f844b09f2091a033c429031206840be844b0dee0d541e493b680834d5c08c882305de014419a80390cca00a44b0804108520dc41e48dbb1f1a48ec80085312a6d010601c80290082013e9ab8119104608cc01c8665036e0cd40cf845d1b3600a411f861502aa013c8a889e9030e1d0420383810d6d01064e983a511521c5c12240398052366c9ab811901f60cd402881c10376208c2b382ef01a600e4106819f02ba010452c80a11f6101062a789b280734d5c02880fb0232208c17780d3066a0e3c22e80392a6e033c1b24039889603ec9ab811910460bbc6cd81bb0382014419a802912c211746a7828108ea060c01c910f05ba26cc38b87190e420e041fe403994b2047a014c45d0232366c19a8823075e1a1416e82e30a9e28aa004c1190cca00242108407087e22a4385871707a609141d286dd01f6096c06f82ef072a19441b840098232117411f813b027218540238186800b0024002811d00520d8421f820b00721d04998890d1236106416584590c1900e608e80290072079c033844b00120f4c1b08005087e523c1d0825500820b2c04d82d900de01c40658907054501be08e8029057a079a020c00907a6001421f8361074200c40b78da5053e054c07284591a1601bc6d381c10526177c2aa8197046e086450b40398012001410582090596019c1e9811d00520d8401c845b046e35ac99887411b9205d4194804080cf002400281790229010608e80291cc605ba01cc00906c20f4c13780052882082c21f92a703d244bc96e8081007200c420f82df060e173201cc43f266e0242004c11d0052002414f8067000a02ec6ea816e801300e408e802900ce001405d816f078a108c166856b008208dc84d820512ee28dc151885b10ba2194854891b215a358ca63953703321ae438680088083001401c811d005218b40338481059604cc0ba83dd05820e6c03e943080730014044829f03ce0474014844b00ce02ec0b783c50282108c020806f10de08dc01c817506aa118c42e90ad228e01e41514089823a00a40338005017605bc020847500dd010608e8005005202ec0b780670082375414f4041823a00a4225814103ce019c00280bb02de0f14211855f0112065c232832d10b60a8c85494c7046e070c0de8041005e063425285e922190226002811d0052112c0f38067017605bc1e2842308ca0cb442d82a312364f343af951b023a00a40338005017605bc1e284230896119442d891b279a1d7ca9b870b2152050411b94c5020e0d34a5c84cb031a02220a0c1e7059604740148067000a02ec0b783c5133e26e2097c91302c2210c116411d9222001208dc43f106904560028027804e01ba086c8270ff204ba081c3cf0641)))) (q (q (ReplayFast.packedGroup 6 0x68c1a7810c8007006c02580050012001c2b580210676018c0db813505b2003c1018391049608cc08f96130dee0d3c3fb87fd2746213c4148733060a1a7c10d874d000620f4479404b804e08d40078dd30fee246c01d8419026900ee00480048043009c00383f3000a00243cb800f00760bbc02586ed00420156106815d0a590086007833b1a9e0084192404b82ae001c00286af00aa004c074831500b2012c027c04f09a101560028009000e0fcc22d8055038206ec12d8a23029e1fb40648315062e138c20287290e3619bc3b686c92a2209ea02ac00508b6015408880dd0482184c4654055800a116c003879700120fcc01386af00aa023c04988ad07760efc20a80d9118e0c4c39692af0f0a167a049d23b0e52242c03b8eb8811f01540028009092a023c3929104811f1c9408c4055800a001c35783dd0e5a023c3bc805505a6025c08c4055a4760152047d41f022900ee1f988ab0a9218ac38280f114da2634924868f07ba096c133401b800e1e5c0024017851611d410640078ba2005c01380070516083411a8475287609b2003c00500120cec0038017001e006c6a7821500760c9200dc0050012005c013828d0572360c10e4017800e003c01390a3000a005c004833b28761c941e9801b0376023c04982ef057219742a48823141a1fb470386ed0fc1024e21a80c3079205fc01d81aa811f00141458235026a26bc136815f0aaa080c20c891f0ff22264856888f042e160c70384d90196122c3769413046501be02f84668037009c00b80050012023c1b0800708b6517496e83b524761b349d494d1003613540378148811f116c4b44017a8760f3c22d801728ba0a4496e8005001248ec00d815700ab02c426a401b8ef2056200bc005002e04441884017879e102412d400788b6001c00280cf0e4a044400b8973097e06ec0494017800e0f740028725000e005c0dd82970739005e002872508b608f43088607002e088c8298296802f001400380b1000e009c002801b2876116c02a82d3002e48ec40782d11b16055c2684055800a116c11e86070e4a033c00382970fda089c02a82d10425009e22d81b1286a038c0478007004e02b41ed867081c70cbc002408f8ba2038c002403b8832247c85693312aa61a5c49388650ff2109c10180ff1aba36f4233803b0aee223c26d84dd09b21be40478d388187119442d891b0266380420c82b8813f1dbc1644091841a0a2c12182350542201444c87b480d30a2c136820d036e02440d1402b834a08140154033826a051414382bb0f82058a00fc32506a208aa003c007003e00cc04680048067007c003803300d2426c0b74069803e0012030c1ad1baa05fa019c4c70009007e034800780c2007c06186350c5200cc072891d08d6039c06d8251000d007e030801f013e05f4002409f80c219f4002800902b60e4c11d809f1c1a00ac07d8ff702ce07140da822b05860a142aa81a910ca312a0b3c6f7044a058c1e183df017503ee9f281671fa500ae0d6817b02fe069c0d7874b005501861778177000a002400d815b02fa01847f783c9019e069c0d5810709f901860ba8177000a1c944b98607078205ac0bc82a5019e044403080fa82f30ebc3dd416b82ee001400d815b001205aa0bbc66902eb05d40bb80ed02f205ba0bec00900be056a0bcc0e7061105de8e6800482eb47340028175003605be0b7815a82eb18d43149341123a34c42018111055601242a8416f8012017c33e879702de3f4c0ab837682df0cec02f816d014e06cc0bf80d30da9029e1e18257014d05b610e832501a603820b5c17b034e18fc0d5416780120cec02f81670456290c0da41678012095c554832482b719f4004803f0e4a033c4b981110c0e03ec0738300807f068c0db8135069e08340508fd304724d4495093430c5a00fc3a5828a803f006c00f40e18852243a06bc76f142d02fe1e9876f063502160d2894f0355019602f8135036e0d3c0d14057884e080c23392b300ae216c42e869704921fe4a3e8065038a0a1437789c327e90196213846710ba1fe4a3e820310b60924959869709de1bc416c8273109e4fd4399897080af058cac682c2808b458c42e87f910de374c1084015846a04d4106881d04d9003e032804504d6001400a81a100ae003c283815b0af2062406b80670501015e2e8806506c201141358085129e0f040ad837500ad01960c285d1033e01940fb83c5010b01141358015034217440cf894f2b7a02fc0ad40658ba2067c00280a903fa0012022c0050012056c00a81a10ba2067c20c891f215a01140c2850906b10116002800902b610644938865123e42b42e8819f03524f240be81830d5e1c942e8819f000a10a43cf86ed02ae02c40278eb8802b001400a818500ca01140b2817d07a208a418e4045802a0614032832f04d61744022819e80cb17440cf8065001203fc0ad40658ba200540c2819f04d601941a8835502b615b40be40658ba209ac0fb8015030a067c96d885b10ba42a448d90ad07a658049f5914700ca015c140870b03120a44a358549049d01162c4815a802b1744002819f089600540fb898910b6246c02280090832056a022c0050ba2067c00a81f7078a01140c485490896262442d891b215209aca6293eb129e041c385815b28420964070817c802b00141b682e90ba2067c05481b9002a) (q (ReplayFast.packedGroup 6 0x7600283d5041a0044376801d085e000c121800712050046002803102ae000c39687290f621c2c1ee80110ede007401b813504864fac48f87f9215a0164036820d27920a2c455806f00b901b6002803102ae1cb43d88011006e1ca4385800304864fac48f87f900b2007409a876f07ba239c02ec1b705b2294202cc235001e10d46e9947d041a02fc1454037800a055c008801d0e521c2c0188003089601643d5891b00da0174044401d8ede0f7400e82892afe0d9c01b8a4e80db00140ab872900b2000c1ee82bb23ee01bc0364059800a055c39680310f621ca4385808a8023001401881570e5a1ec4394870b0096112c008870b126a1eaa008c00502ae1cb401887b10e521c2c025844b00221eac48d805900f2022e49c800c80f30f741b081971ab60014225800305760174473806d81fe073202ec00300b90166002803102ae1cb43d887290e16012c22587ab124e219449087cd1236004400192ed0506016402ec00f020604fc0e64059800a00c400182e706c20f74a4988e702820734866875f1356273415d404b8006090c11a826d033a4bb2008c00502ae1cb43d88031000600440cb804b048608d40ce826c809700140ab872d07ba1ca4025877f0115012e225800502ae1cb401887b10e521c2c3d5892710ca249440583dd0006012c3bc886d23ee0162025c44b000a055c39680310f621ca438587ab124e2194492880b07ba000c036878d01461da4025805980e20164037914b0111016604d914b011d012e6ad875b2a05004600281570e5a1ec41ee87290e1600c40018011136a012c22c87170e320a243ea82cf05a61ab4aa1834b04ba36bc1b395110ebe1de42cf801708961e9c48f8925001a42b44058107025602dc117851900f1005e11a801704d9012e008800502ae1cb43d883dd0e521c2c018800323ee0174058806f152e0bbc02580c900b101be0ab80ed088204c416d806e8163000c000802c802300140ab872d0f620f74394870b0062000c058877910da084c1dd86c90e36036c4ac82c70021036e001809b005a032619d800300e21eac493886525da023e001808f1372073204dc003046a0ae418c809a816300140ab83dd0e52022e058806da8c20142020c24b0081018e3cd852080af0d4c00181a5125a06b2024c2631baa0502006c0010852000c002800d00920b9c15d871501fe54dc0e6808f0792239c0d24049801a0004001804900ae112c3d5891f215a10a4a9b8361087e0f04976819726e210a40018005129e0c640ce83c9028a06ac48193310ede168c9838291051e1bb43a092dd00161ca4685840f0dce036c0644049801a0004214844b000a1c2c02492910e521bb403183d3061e483c0b88d750f3e0fec03240638006015e4a7807080930bbc01cc0390e160814214844b00061c4438684d9129e0acc0388da5050e1ca4376879f121a2454854891b04b2224c4408e890462066c6b193ab0e6a051c084848c8073253c0b1400d8002003401c8459089610a4232885b2a6221748568429000a03041e98a11052a54dc3858a4b00ae01243c0835680af10a406083d305de022c1bf4049880e03bc3dc824f026e25e40248191029a01b201cc0051496116410583c1092200a421f8361054e018c4e581530072251479787b7005e1ca46c68da6801b000422c842900060b9c006870b0e321c5ca9b83c1011e0f2401c843f06c206941d082690fa900360028a4b0006073422c8429089650841a38a67034a0a4c1e4835500ae03bc31781371a52046c04e8fd28003000c002800f000200341738139019636f433f87f70792246c0d2849f004500360078429000a00340dc85f1015e04dc065867f078207ec0aa814a801b000c000800f000a02a41e880af026e032c6de87f71236008c0b2831d03490006007800508e210a43fb87f910ba19240028003000204e4065844b0fee42a41188e8922960c64150833103ae09640a285ef203900063fb90a91d12042c22582312296200448c842900060bb4124891b039603746b193eb0f3a554c000872f0e221c342978697001a501c40a40dd87be556c3fb40d9a67656dc8d540d5834e16240d540ad81da28bc09e403182ae02b44a393d70c0200c205cc0b90009033e1e987690ea21e22061c3551cc502ae38e95690f0d026e4fb82d6812f1d64145405386a60382026c04d00a5024e9cd872c811f0f14001826280df02ac18b40638f2a106c20e840b07a60914080405380a604f202fc1cd01aa099202cc391036e090c0038a3080af0d54231885d215a451c13280e10285012e0b181c504661624132403b86aa1bdc11940278792069a010c0030109006e17081e924a90026a9b820c800f1c5409a40038ba2001c35780210006002401d801b01361e5c0078203004e0a1417282c3038a136438a8419123e248c3fc90ad0c42223c3e7824c804f0d442778162803700ec19d802700120bbc0018021000e1abc0028797001e17d402b8d74801300ec00280090006001c2a480211156006c1ee804b06c22a7420493950fda03ac1e5802f23c207c420681928097001c3cb800f0676000c010802703ba03fc1928d4f0571006e0d380ff0355002600180070f2e0084214800f0676009c14c805f00de049442e835f0ff242b47e9881302d9000e01080070ad606dc00d804b041a001400481350006) (ReplayFast.packedGroup 6 0x3400882e7046a00a422593eb08524bea008c7190ede11644a983df0be6481c947878d06d202cc3548126801b1dbc004800b0006019c1e992c910960b9a004c00502ae002c0e5801100120e5c22c876f07a6141c40880d701024b240df8013251e003409c80eb0729004e0ab80010e510026005801301a600140ab800100221ca438587170e3200740ca8391001254dc002876f0102000c12181b727d6247c85693c9228e0a2c119825f0031007600580d30006003c1c7800902ba586c3fb87f9123621744a093eb0485004e00081572365004600280110396055c00585d100260f4c1b08507003a112c0068113022e008c21f80b48047000c0078023034a030c0e640238ba20e44aad80c1027e009a00ec0110026141c153815700021744001824304da06dc22882a1100a1fe400e800f05ee37046de828b0466032c455868e803b17440ab80010006090c22883d30416369421f828b02023504394875f06dd004e00280010ba2072c005800301a6008c121826d041a11440ce8573001e0654009801c804700142e88003089610a4232802310b6065485b80888047055c000839124ee54da009c1571b1609d49508013009d007600285d1032a002c03480a1036e068c0028fd300023f7c039803a80230044000801f0e2e1c2c00585d1048a034c106842900110046000801f0e2e1c6412f870b0e82072c002815700061744008800f032a00740b0828b0116050200fc1570e5100761b6800b01a610bc1b6879d21ce244c48c83f71086219423280a1070d00460ae92048003002c002845900020074008876f00ce481c0dc8f2906d202bc059847d2ad1004600880050ba2002c0d1801d00020c72008c00500220a54000801d00461bb400580032aa6243400f88ab065607bc1b880fd27ca556c0e6858504c5008e22c815703e2025200fc01d00220a5422c8005003e008c28381ef01520da49034023803e003c00286ed00020074aa9890d122e1f44001955b00be085c0aa8034803f0014000801d0016055c0018105015a02e418e802a803b0074214844b00021bb400595530006243448c886508ca556c0d283c905cd007600085d108b21bb4005801f004600740db4023800a1744283819500810076001824305d210cc00e879f06c257ba00fc5d10006090c0008011052a22ac0f78193036e08cc8a3955b121900061e983df078200142e886ed0002007c0ca800f01a214b200fc00b0722289400ec1a3046a06dc106828b0ece1d2c0974001800a1164000871d14ce1e043c28011075e0eac14986ed003a167c9d284a1005d0076002815502e614b4007400187a60f7c00882950ba2002c0ab872b00864a3c00e923b000222ac0f7812d13760c2c2688f8b001a0282000c011000a055c395801d00164a3c1e983df0ba21bb40008195152e0bbc0068068803b004400281570e560ce4005928f00860ebc1e983b1052a1744376803d0bde1e1c91186a304be24fc13c800108822a5c384400180020102008c023000a004400e871d0dca007c38c83d308b2055c2f786d90f0e02ac1b483bf037e00dc26b80a500fa283a01bc3d307be00140058157225a3b54957805b009a5812011c011003a1c74372801f0e320f4c1ef84590dda00f40ab80030c721b64011812d02460da41df80310e761e0c06688cd1d8900c6001800506d60dcc12e807b14be020a011c00b02ae000c4d0837b0d4e37c4015401f82ae1dbc3be81e906161c7a00ec01102ae00743bd872a803b00740028459068a1054533801107be055c1df801f0b1a1cac3c287810ee20de435280a509ad007e0028347022e0d1400181c902a210540ab872b0f0a1e0439f8ecd06f100760028347022e11641a28407082a439400883d307be0f042e886ed02ae000c3b687d90c9e1cac3c084b1237a39743dc831f14d2003a008c0110eda1c641c1401188b20074008801f0ede0e0a00fc459003a055c008872b068a0e0c1bc87791d9900763b4953c80231c2c2e886ed0016000c0f781eb07221a9c14e89030349002e00288ff000a0f740058291115d002e00e800500620f7400886ed0006002c38281ef05de22ac07b8071003e35acaa9401f80060122005c01d000a00c422580110dda002c15c82d706a235d2005c00b003a10a422580110dda513a005c01d089600443768d750046007400886ed039e14b400783c5003e00dc0ce800b003a117c002803102ae00e4045400b887e0d8400e845f000a00c41ee801102ae07c437d800b01161c540a24023803a00443768023006e531c9148804806f000c0e683510575008e00192db10b642a448d94c70045007600886ed000a00c400e800f006e46c402a82348083003c14580bd041900de00e800f000a00c40018037018e22ac067946b0f6209b4121823506760bdc145403786c20f7402c8041250200da020c3dd002201641678291032607bc144801d001e000c21b804080b30d841ee80110dda000c13480370806108421b82432bde1e7a01bc361003a003c00280110dda00f4018800326f608d401b80591aba1fdc854813a80b305540af80970de500de22c917703d900761ee80110dda00f400e8361087e00dc22c80c7051245dc42c81ec806f00141ea801d11ce0e44001824300221bb448183d5000d0076002803107aa0f74008801d0096001c144819508dd))) (q (ReplayFast.packedGroup 5 0x1c2c00480010ba20014008800b002629b4001802905de012c006c07100ae0382004c0110002002c002846d0ede0024385871d003200343c2801b0042071c46940218ede00440028021082a103c16f83bf037e16340a792b680430004002815700221744015401b80160044002801314da0bbc2e88029010e000c4568441032e003c3f98348801b0eec92a81c7037e053c18b810f0019006603b890a8013002c009876f000a055c00880090e521bb4a7a8019088203b408e82ff077201d4110401980160044002801314da0004236801905dd002600580110002055c00487850e521b4425881ee80130da43b48009004224240128781003500960ab872a804702b407c40219156008c376801b07be008200dc0230016004ca7a85d1000a000433d95890ce60044001801b053a121c0d181a5035606b428a800e8047002400f4021802617440018021012209b2010c00b002200140098a6d05de00042e8833b000601c401180608027004421e8001000a055c1b083d304de004c05780990042006c012802d23ee1d4445587690e5200c41dd4025800618e40028011087a0f4c1b0826f00364df410786790eda0eec50b91bd0392054420983a3004a1d640ef80f4805b00442e88001000a055c0f7802b862e009e076812b016100860028099015e004c00080110016055c48591cb0e521bb417780010ba20cec008800b0006001400c848f0066001c0118020800f174400080070095008e1a983c905f5006600085d10676002c001800f005a02141e48246802751ac3b7801107a60d84137843d0bde027c0f980110ba20004002815700261f740584013800a02642f780110002000c094812b018a0c5c9be947711690046008801300020f4c00581570032008c06c82a88047363c6ca84d114024cea00cc0110026174400083d3001601940ab8fd300320adc15a80231b2a3d9c09090692b121b2429390728047004400983d30539006600985d100020f4c00580651fdd004e008800b0ba20004032800502ae000c19d801308da03e4195803f06ee3f4c038809d014e162411540138ba2002c014801300221744000800b02ae04d40db820d143202ec6c593e525421f2426b40138ba2002c01480010022000c02980708023002c2e880010006068c06a81a4801b101410989ff076d00268fb80018ba20014004800b00060004009870b001a0f9c1c8801105ce08d410082d708964fac0798927001e2194046802908c90046000800500261c5c38c800d01be055c30080b31dfe05a2006c013000200140ab800905de0f7c30080af155e014403f806a8003055c00087290e160014004800b0006) (q (ReplayFast.packedGroup 3 0x8a003c00b00020044002815700121cac00c870b0026000c003876f0036005400681c7002e1f74110820700c5005e0058011000a004c53682ef02ae0024395870b0ba2007200ac0050022055c2e88001004d0036456811d077e011c04982fe800f002c0088005002629b417785d100520004001800d000d002600085d1000a004419d800b002629b40018009004a00a41778017001e0e3c00a80450111005601285d10002000c00a8242802f004c00480250042004400285d1003e1bb40159591002d00ae0058011000a004c5368009004a0bbc2e880290002000c038805705f9009600885d1000200140ab80228043) (ReplayFast.packedGroup 2 0xc0ab80050cb20002002c5fd0001000e3d780018006001c00082a4800700440028157000e04f400180ed001e032c0048107001606946de94f70fed00060028157000e04f400480010016365494784d109aa183c3944009800e29c4002400780221744000800b000a055c009800708da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41704 : (runProg 6 (evenMask 217) (s41704,get4 s41704 0) p41704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s41704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R (R Z7435 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z618,Z4260,Z618,Z618⟩,⟨(R (R u29 Z1483 29) u61 61),Z5195,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6282,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨(R u65 Z128 65),Z3675,Z7739,(R u65 Z128 65)⟩,⟨(R Z957 u27 27),Z4519,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨Z1117,(R Z4802 u8 8),Z1117,Z1117⟩,⟨(R Z1949 u46 46),Z5962,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2772 120),(R Z6608 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z501,Z4071,Z501,Z501⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨(R Z2157 u46 46),Z6118,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3091 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7463 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4315,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z5228,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z993,Z4604,Z993,Z993⟩,⟨(R u100 Z1753 100),Z5489,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2532 49),(R Z6478 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3883,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1152,(R Z4850 u8 8),Z1152,Z1152⟩,⟨(R u39 Z1978 39),Z5996,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2874 120),(R Z6656 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨Z2187,Z6154,Z2187,Z2187⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7191 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7497,(R u1 Z43 1)⟩,⟨Z776,Z4351,Z776,Z776⟩,⟨(R u93 Z1534 93),Z5293,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,(R Z4744 u8 8),Z1009,Z1009⟩,⟨(R u100 Z1851 100),Z5572,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2590 49),(R Z6532 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3991 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z4912,Z1193,Z1193⟩,⟨(R u100 Z2067 100),Z6034,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2946,Z6748,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1413,Z5082,Z1413,Z1413⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨Z3324,(R (R Z7299 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z7585,(R u1 Z90 1)⟩,⟨Z920,Z4426,Z920,Z920⟩,⟨(R Z1627 u16 16),Z5345,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z6408,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3800,Z281,Z281⟩,⟨(R u93 Z1077 93),(R Z4771 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5738,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),(R Z6568 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z475,(R Z4024 u8 8),Z475,Z475⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4941,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2115 109),Z6076,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3011 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z586 u16 16),Z4202,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1450,Z5118,Z1450,Z1450⟩,⟨Z2249,Z6244,Z2249,Z2249⟩,⟨Z3375,(R (R Z7409 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4270,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1487 93),Z5202,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3684,(R Z7753 u64 64),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),Z4527,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6454 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3866,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1128,(R Z4808 u8 8),Z1128,Z1128⟩,⟨Z1963,(R (R Z5970 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2785 u126 126),Z6624,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,⟨Z1335,Z4984,Z1335,Z1335⟩,⟨Z2170,Z6128,Z2170,Z2170⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7021 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R (R Z7472 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z722,Z4325,Z722,Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5238,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3726,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z997,Z4655,Z997,Z997⟩,⟨Z1765,Z5514,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6494,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3923,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1161,(R Z4869 u8 8),Z1161,Z1161⟩,⟨(R u39 Z1984 39),(R Z6008 u116 116),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6666 u116 116),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,⟨Z1359,Z5060,Z1359,Z1359⟩,⟨Z2192,Z6170,Z2192,Z2192⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7199 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7502 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5316,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6358,Z2469,Z2469⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨Z1023,(R Z4752 u8 8),Z1023,Z1023⟩,⟨(R u100 Z1859 100),Z5603,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2614 113),Z6542,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3997 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1198 u88 88),Z4921,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2072 120),(R (R Z6042 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z2964 62),(R (R Z6764 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,⟨Z1430,Z5091,Z1430,Z1430⟩,⟨Z2232,Z6206,Z2232,Z2232⟩,⟨Z3328,(R (R Z7305 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R Z7654 u88 88) u116 116),(R u1 Z100 1)⟩,⟨Z924,Z4434,Z924,Z924⟩,⟨(R (R Z1631 u16 16) u64 64),Z5366,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),Z6416,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3813,Z285,Z285⟩,⟨Z1095,(R Z4778 u8 8),Z1095,Z1095⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R u113 Z2720 113),(R Z6578 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,(R Z4031 u8 8),Z483,Z483⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4947,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2128 109),Z6084,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z6826 u88 88),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z595,Z4212,Z595,Z595⟩,⟨(R u124 Z1454 124),Z5139,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2271 124),Z6254,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3417,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7449 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4286,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3699,(R (R Z7807 u64 64) u116 116),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u36 36),Z5455,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2524 49),(R Z6462 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨(R Z1142 u88 88),(R Z4819 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z6632 u116 116),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨Z1344,Z5005,Z1344,Z1344⟩,⟨Z2178,Z6136,Z2178,Z2178⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7074 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z35⟩,⟨(R (R Z747 u16 16) u47 47),Z4333,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1508 29),Z5259,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2381 u126 126),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u100 Z186 100),Z3733,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1001,(R Z4733 u8 8),Z1001,Z1001⟩,⟨(R u100 Z1799 100),Z5535,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2576 49),Z6504,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z392,(R Z3979 u8 8),Z392,Z392⟩,⟨Z1170,(R Z4884 u8 8),Z1170,Z1170⟩,⟨(R u39 Z1996 39),Z6016,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2901 49),Z6676,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u91 Z544 91),Z4138,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1395 91),Z5067,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2199,Z6182,Z2199,Z2199⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7204,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R (R Z7511 u64 64) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4387,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5322,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2478,Z6374,Z2478,Z2478⟩⟩,⟨⟨Z264,Z3771,Z264,Z264⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4757 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5632,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2626 u116 116),Z6550,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4005 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨(R u120 Z2076 120),(R Z6054 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2976 124),(R (R Z6780 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z569,Z4171,Z569,Z569⟩,⟨(R u91 Z1442 91),Z5097,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2237,Z6216,Z2237,Z2237⟩,⟨Z3337,(R (R Z7398 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7666 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z928,Z4445,Z928,Z928⟩,⟨(R Z1654 u88 88),Z5384,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2507 113),Z6424,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1101,(R Z4786 u8 8),Z1101,Z1101⟩,⟨Z1934,Z5902,Z1934,Z1934⟩,⟨(R u62 Z2743 62),Z6586,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,⟨Z1310,Z4957,Z1310,Z1310⟩,⟨Z2140,Z6092,Z2140,Z2140⟩,⟨(R u91 Z3041 91),(R (R Z6932 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z607,Z4227,Z607,Z607⟩,⟨(R u124 Z1459 124),Z5158,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u100 Z2277 100),Z6260,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3430,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7457 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4294,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1496 93),Z5217,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3708,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z989,Z4596,Z989,Z989⟩,⟨(R u100 Z1749 100),Z5474,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2528 49),(R (R Z6470 u88 88) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R Z1147 u88 88),(R Z4829 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u120 Z2820 120),Z6644,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,⟨Z1349,Z5023,Z1349,Z1349⟩,⟨Z2183,(R Z6146 u116 116),Z2183,Z2183⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7177,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z7489 u88 88),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4341,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5278,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6336 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1005,(R Z4737 u8 8),Z1005,Z1005⟩,⟨(R u100 Z1845 100),Z5553,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2586 49),Z6518,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3984 u8 8),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1187,Z4906,Z1187,Z1187⟩,⟨(R (R u39 Z2003 39) u47 47),Z6024,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2921 113),Z6694,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u91 Z548 91),Z4147,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1409 91),Z5075,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2209,Z6190,Z2209,Z2209⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7567 u88 88),(R u65 Z71 65)⟩,⟨Z898,Z4402,Z898,Z898⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5334,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2486 u80 80),Z6390,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1044 29),(R Z4763 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5719,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6558,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z465,(R Z4013 u8 8),Z465,Z465⟩,⟨(R (R Z1224 u8 8) u56 56),Z4932,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u45 Z2095 45),Z6062,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2988 124),(R (R Z6785 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z579,Z4195,Z579,Z579⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5108,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2241,(R Z6232 u64 64),Z2241,Z2241⟩,⟨Z3353,(R (R Z7403 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7688,(R u65 Z118 65)⟩,⟨Z932,Z4450,Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5403,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6432,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3847,Z293,Z293⟩,⟨Z1108,(R Z4793 u8 8),Z1108,Z1108⟩,⟨Z1943,Z5946,Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R Z6600 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z2150,Z6108,Z2150,Z2150⟩,⟨(R u124 Z3084 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4236,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),Z5173,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u100 Z2283 100),(R Z6272 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3452,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7437 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4261,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5197,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6284,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3677,(R Z7742 u116 116),(R u65 Z129 65)⟩,⟨(R Z958 u27 27),Z4520,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5425,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3855,Z298,Z298⟩,⟨Z1119,(R Z4804 u8 8),Z1119,Z1119⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨(R u120 Z2773 120),Z6614,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z502,Z4077,Z502,Z502⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨(R Z2158 u46 46),Z6120,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3094 124),(R Z6974 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7464 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z4316,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5229,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z179,Z3718,Z179,Z179⟩,⟨Z994,Z4650,Z994,Z994⟩,⟨Z1755,Z5494,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6480 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3884,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1154,(R Z4852 u8 8),Z1154,Z1154⟩,⟨(R u39 Z1980 39),Z6000,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2880 120),(R Z6658 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z534,Z4126,Z534,Z534⟩,⟨Z1356,Z5057,Z1356,Z1356⟩,⟨Z2188,Z6156,Z2188,Z2188⟩,⟨(R u63 Z3229 63),(R (R Z7194 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7498,(R u1 Z44 1)⟩,⟨Z830,Z4352,Z830,Z830⟩,⟨(R Z1552 u126 126),Z5298,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1010,(R Z4745 u8 8),Z1010,Z1010⟩,⟨(R u100 Z1853 100),Z5599,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3992 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1195 u88 88),Z4914,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6036,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u62 Z2952 62),(R (R Z6749 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,⟨Z1424,Z5083,Z1424,Z1424⟩,⟨Z2224,Z6200,Z2224,Z2224⟩,⟨Z3325,(R (R Z7300 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7611 u64 64),(R u1 Z91 1)⟩,⟨Z921,Z4427,Z921,Z921⟩,⟨(R Z1628 u64 64),Z5346,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6410,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z282,Z3806,Z282,Z282⟩,⟨(R u93 Z1082 93),(R Z4773 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5796,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2705 u61 61),Z6570,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z476,(R Z4025 u8 8),Z476,Z476⟩,⟨(R u93 Z1286 93),Z4943,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R Z6078 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z3016 63),(R Z6794 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4203,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1451,Z5120,Z1451,Z1451⟩,⟨Z2255,(R Z6246 u88 88),Z2255,Z2255⟩,⟨Z3378,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R (R Z7444 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4278,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),Z5203,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3688,(R Z7770 u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨Z968,Z4528,Z968,Z968⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6456 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3868,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1138,(R Z4813 u8 8),Z1138,Z1138⟩,⟨Z1966,(R (R Z5972 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2787,(R Z6626 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z506,Z4086,Z506,Z506⟩,⟨Z1336,Z4985,Z1336,Z1336⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u124 Z3101 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z724,Z4326,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5240,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3727,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨(R u39 Z1782 39),Z5515,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,(R Z3974 u8 8),Z380,Z380⟩,⟨Z1164,(R Z4870 u8 8),Z1164,Z1164⟩,⟨(R u39 Z1987 39),Z6010,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z6668 u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4134,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5062,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2193,Z6172,Z2193,Z2193⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R Z7503 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4379,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5318,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2472,Z6362,Z2472,Z2472⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1029,(R Z4753 u8 8),Z1029,Z1029⟩,⟨(R u100 Z1862 100),Z5618,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2615 113),Z6544,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1199 u88 88),Z4922,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6046,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u62 Z2965 62),Z6768,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,⟨(R (R Z1437 u27 27) u60 60),Z5093,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2233,Z6208,Z2233,Z2233⟩,⟨Z3331,Z7344,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R Z7659 u64 64) u88 88),(R u1 Z101 1)⟩,⟨Z925,Z4435,Z925,Z925⟩,⟨(R (R Z1632 u16 16) u64 64),Z5367,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2504 49),Z6418,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z286,Z3816,Z286,Z286⟩,⟨Z1096,(R Z4779 u8 8),Z1096,Z1096⟩,⟨Z1927,Z5874,Z1927,Z1927⟩,⟨Z2731,(R Z6580 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z486,(R Z4032 u8 8),Z486,Z486⟩,⟨(R u93 Z1299 93),Z4952,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6086,Z2136,Z2136⟩,⟨(R u124 Z3033 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z599,Z4219,Z599,Z599⟩,⟨(R u124 Z1455 124),Z5141,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,Z6256,Z2272,Z2272⟩,⟨Z3422,(R (R Z7421 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7451 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z671,Z4288,Z671,Z671⟩,⟨(R u93 Z1492 93),Z5213,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3704,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z979 91),Z4535,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1735 u36 36),Z5457,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2525 49),(R Z6464 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z3876,Z329,Z329⟩,⟨(R Z1143 u88 88),(R Z4820 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1970,(R Z5982 u88 88),Z1970,Z1970⟩,⟨(R u63 Z2805 63),Z6636,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z510,Z4095,Z510,Z510⟩,⟨Z1345,Z5006,Z1345,Z1345⟩,⟨Z2179,Z6138,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z7481 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4334,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5261,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3735,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1002,(R Z4734 u8 8),Z1002,Z1002⟩,⟨(R u100 Z1800 100),Z5536,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2577 49),Z6508,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3980 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1172,(R Z4889 u8 8),Z1172,Z1172⟩,⟨(R (R u39 Z1998 39) u47 47),Z6018,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2902 49),Z6680,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,⟨(R u91 Z1406 91),Z5068,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2203,Z6184,Z2203,Z2203⟩,⟨(R u124 Z3309 124),(R Z7209 u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R Z7516 u116 116),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4388,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5327,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2483 u80 80),(R Z6378 u116 116),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z265,Z3773,Z265,Z265⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4759 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5633,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6552,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z455,(R Z4006 u8 8),Z455,Z455⟩,⟨Z1206,Z4928,Z1206,Z1206⟩,⟨Z2083,(R Z6056 u88 88),Z2083,Z2083⟩,⟨Z2982,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z573,Z4172,Z573,Z573⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5102,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2238,Z6218,Z2238,Z2238⟩,⟨Z3339,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7674 u88 88) u116 116),(R u65 Z115 65)⟩,⟨Z929,Z4446,Z929,Z929⟩,⟨(R Z1655 u80 80),Z5385,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6426 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3842,Z290,Z290⟩,⟨Z1105,(R Z4788 u8 8),Z1105,Z1105⟩,⟨Z1936,Z5910,Z1936,Z1936⟩,⟨(R u62 Z2751 62),Z6588,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,⟨Z1311,Z4959,Z1311,Z1311⟩,⟨Z2144,Z6094,Z2144,Z2144⟩,⟨(R u124 Z3079 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z611,Z4228,Z611,Z611⟩,⟨(R u29 Z1468 29),Z5159,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2278 124),Z6262,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3433,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7459 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4295,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1497 93),Z5222,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z175,Z3710,Z175,Z175⟩,⟨Z990,Z4597,Z990,Z990⟩,⟨(R u100 Z1750 100),Z5475,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2529 49),(R (R Z6472 u88 88) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1148,(R Z4831 u8 8),Z1148,Z1148⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨(R (R Z2839 u103 103) u127 127),Z6648,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z517,Z4122,Z517,Z517⟩,⟨Z1350,Z5024,Z1350,Z1350⟩,⟨Z2184,(R Z6148 u116 116),Z2184,Z2184⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7181,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,Z7490,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),Z4343,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5279,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R (R Z6340 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1006,(R Z4738 u8 8),Z1006,Z1006⟩,⟨(R u100 Z1846 100),Z5554,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2587 49),Z6520,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z3986 u8 8),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1190,Z4907,Z1190,Z1190⟩,⟨Z2030,(R Z6028 u64 64),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6696,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1410 91),Z5077,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2210 u47 47),Z6192,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3319,(R Z7291 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R (R Z7572 u88 88) u116 116),Z87⟩,⟨Z906,Z4403,Z906,Z906⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5335,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2487 u80 80),Z6394,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z275,Z3795,Z275,Z275⟩,⟨Z1065,(R Z4768 u8 8),Z1065,Z1065⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5720,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z6560,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z466,(R Z4015 u8 8),Z466,Z466⟩,⟨(R (R Z1225 u8 8) u56 56),Z4937,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u45 Z2096 45),Z6066,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2992,(R (R Z6786 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z580,Z4196,Z580,Z580⟩,⟨(R u91 Z1447 91),Z5109,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2242,(R (R Z6236 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3357,(R (R Z7404 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R Z7706 u116 116),(R u65 Z125 65)⟩,⟨Z933,Z4451,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3848,Z294,Z294⟩,⟨Z1111,(R Z4794 u8 8),Z1111,Z1111⟩,⟨(R Z1945 u46 46),Z5954,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2763 120),Z6604,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,⟨Z1322,Z4968,Z1322,Z1322⟩,⟨Z2151,(R (R Z6110 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3085 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z615,Z4254,Z615,Z615⟩,⟨(R u29 Z1477 29),Z5178,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2284 124),Z6276,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3454,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4262,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5199,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6288,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z130 65),Z3680,(R Z7747 u64 64),(R u65 Z130 65)⟩,⟨Z959,Z4525,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6448 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z299,Z3857,Z299,Z299⟩,⟨Z1120,(R Z4806 u8 8),Z1120,Z1120⟩,⟨Z1961,Z5968,Z1961,Z1961⟩,⟨(R u120 Z2776 120),Z6616,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,⟨Z1330,Z4980,Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R Z6122 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3097 124),Z7009,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,(R (R Z7466 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),Z4318,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5230,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3719,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z995,Z4651,Z995,Z995⟩,⟨Z1756,Z5510,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6484 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3885,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1155,(R Z4853 u8 8),Z1155,Z1155⟩,⟨(R u39 Z1981 39),Z6004,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R Z6660 u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4128,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R Z7500 u64 64),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4369,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5313,Z1553,Z1553⟩,⟨Z2466,Z6350,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1017,(R Z4746 u8 8),Z1017,Z1017⟩,⟨(R u100 Z1855 100),Z5601,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2612 113),Z6538,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3994 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1196 u88 88),Z4915,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u100 Z2069 100),Z6038,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 Z2953 62),Z6753,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u91 Z557 91),Z4163,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1425,Z5088,Z1425,Z1425⟩,⟨Z2229,Z6202,Z2229,Z2229⟩,⟨Z3326,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7635 u88 88),(R u1 Z92 1)⟩,⟨Z922,Z4428,Z922,Z922⟩,⟨(R (R Z1629 u16 16) u64 64),Z5347,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z6412,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3810,Z283,Z283⟩,⟨(R u93 Z1083 93),(R Z4775 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z5797,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6572,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,(R Z4027 u8 8),Z477,Z477⟩,⟨(R u93 Z1287 93),Z4945,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z6080 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z6806 u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z593,Z4210,Z593,Z593⟩,⟨(R u124 Z1452 124),Z5121,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6248 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3380,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R (R Z7445 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4280,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3691,(R Z7775 u64 64),(R (R Z164 u8 8) u36 36)⟩,⟨Z969,Z4529,Z969,Z969⟩,⟨Z1729,Z5437,Z1729,Z1729⟩,⟨Z2522,(R Z6458 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z320 39),Z3873,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1139,(R Z4815 u8 8),Z1139,Z1139⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z6628 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z507,Z4087,Z507,Z507⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨Z2176,Z6132,Z2176,Z2176⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7071 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u65 Z32 65)⟩,⟨Z741,Z4327,Z741,Z741⟩,⟨(R u29 Z1506 29),Z5241,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z184,Z3729,Z184,Z184⟩,⟨Z999,Z4675,Z999,Z999⟩,⟨(R u39 Z1783 39),Z5516,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z383,(R Z3975 u8 8),Z383,Z383⟩,⟨Z1167,(R Z4871 u8 8),Z1167,Z1167⟩,⟨(R u39 Z1989 39),Z6012,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z6672 u64 64) u116 116),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,⟨(R u91 Z1391 91),Z5064,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2197,(R (R Z6174 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3587,(R (R Z7506 u88 88) u116 116),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4380,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5320,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,Z6366,Z2473,Z2473⟩⟩,⟨⟨Z255,Z3767,Z255,Z255⟩,⟨(R Z1036 u88 88),(R Z4754 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5619,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2616 113),(R Z6546 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3999 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,Z4923,Z1200,Z1200⟩,⟨(R u100 Z2074 100),Z6050,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2970 u60 60),Z6772,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z567,Z4168,Z567,Z567⟩,⟨(R u91 Z1440 91),Z5095,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2235,(R Z6210 u116 116),Z2235,Z2235⟩,⟨Z3333,Z7346,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7661 u88 88) u116 116),(R u1 Z102 1)⟩,⟨Z926,Z4442,Z926,Z926⟩,⟨Z1645,Z5368,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,⟨Z1098,(R Z4784 u8 8),Z1098,Z1098⟩,⟨Z1928,Z5886,Z1928,Z1928⟩,⟨Z2734,Z6582,Z2734,Z2734⟩⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨Z2138,Z6088,Z2138,Z2138⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6832,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨(R u124 Z1457 124),Z5142,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2274 124),Z6257,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3424,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4290,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z5215,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z172,Z3706,Z172,Z172⟩,⟨(R u91 Z980 91),Z4536,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1736 u36 36),Z5458,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2526 49),(R Z6466 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨(R Z1144 u88 88),(R Z4821 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,(R Z5984 u88 88),Z1971,Z1971⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6638,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z511,Z4099,Z511,Z511⟩,⟨Z1347,Z5007,Z1347,Z1347⟩,⟨Z2180,Z6142,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R (R Z7484 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z750 u47 47),Z4335,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5262,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z188,Z3737,Z188,Z188⟩,⟨Z1003,(R Z4735 u8 8),Z1003,Z1003⟩,⟨(R u100 Z1801 100),Z5537,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2578 49),(R Z6512 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z3982 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1174,Z4904,Z1174,Z1174⟩,⟨(R (R u39 Z1999 39) u47 47),Z6020,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2907 49),(R Z6688 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u91 Z546 91),Z4140,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1407 91),Z5073,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2204,(R Z6186 u88 88),Z2204,Z2204⟩,⟨(R u120 Z3310 120),Z7216,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7533 u116 116),(R u65 Z69 65)⟩,⟨Z883,Z4399,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5331,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),Z6382,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4761 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5638,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6554,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z459,(R Z4007 u8 8),Z459,Z459⟩,⟨Z1212,Z4930,Z1212,Z1212⟩,⟨(R u45 Z2084 45),Z6058,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z574,Z4190,Z574,Z574⟩,⟨(R u91 Z1444 91),Z5104,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2239,Z6220,Z2239,Z2239⟩,⟨Z3351,(R (R Z7400 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7675 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z930,Z4447,Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z5397,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6428 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3843,Z291,Z291⟩,⟨Z1106,(R Z4790 u8 8),Z1106,Z1106⟩,⟨Z1937,Z5914,Z1937,Z1937⟩,⟨(R u62 Z2752 62),Z6590,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,⟨Z1316,Z4960,Z1316,Z1316⟩,⟨Z2145,(R Z6100 u64 64),Z2145,Z2145⟩,⟨(R u124 Z3081 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4231,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1471 29),Z5160,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u100 Z2279 100),Z6268,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3434,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7461 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,Z4296,Z714,Z714⟩,⟨(R u93 Z1498 93),Z5224,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3712,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z991,Z4599,Z991,Z991⟩,⟨(R u100 Z1751 100),Z5476,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2530 49),(R Z6474 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1149,(R Z4832 u8 8),Z1149,Z1149⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨(R u120 Z2868 120),(R Z6652 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,⟨Z1353,Z5036,Z1353,Z1353⟩,⟨Z2185,Z6150,Z2185,Z2185⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,Z7492,(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z4347,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5280,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6342 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1007,(R Z4740 u8 8),Z1007,Z1007⟩,⟨(R u100 Z1848 100),Z5566,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),Z6524,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z3988 u8 8),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1191,Z4908,Z1191,Z1191⟩,⟨(R u39 Z2032 39),Z6030,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),(R Z6700 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,⟨(R u91 Z1411 91),Z5079,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2211 u47 47),Z6194,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3320,(R (R Z7296 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7575 u88 88),Z88⟩,⟨Z907,Z4404,Z907,Z907⟩,⟨(R u93 Z1593 93),Z5341,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6402 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3797,Z276,Z276⟩,⟨(R u93 Z1070 93),(R Z4769 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5732,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z6562,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z471,(R Z4016 u8 8),Z471,Z471⟩,⟨Z1254,Z4938,Z1254,Z1254⟩,⟨Z2107,Z6070,Z2107,Z2107⟩,⟨(R Z2997 u126 126),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z581,Z4197,Z581,Z581⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5110,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨Z3359,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z7711 u64 64),(R u65 Z126 65)⟩,⟨Z934,Z4452,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z295,Z3850,Z295,Z295⟩,⟨Z1114,(R Z4799 u8 8),Z1114,Z1114⟩,⟨(R Z1946 u46 46),Z5956,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2764 120),(R Z6605 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,⟨Z1323,Z4970,Z1323,Z1323⟩,⟨Z2152,(R (R Z6112 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3088 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4256,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1478 29),Z5193,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6278,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3455,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R (R Z7442 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4263,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),Z5201,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3682,Z7750,Z141⟩,⟨(R Z960 u27 27),Z4526,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6452 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1127,(R Z4807 u8 8),Z1127,Z1127⟩,⟨Z1962,(R (R Z5969 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2779,Z6620,Z2779,Z2779⟩⟩,⟨⟨Z504,Z4079,Z504,Z504⟩,⟨Z1333,Z4982,Z1333,Z1333⟩,⟨(R Z2161 u46 46),(R Z6124 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7011,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4319,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z5236,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z181,Z3725,Z181,Z181⟩,⟨Z996,Z4654,Z996,Z996⟩,⟨Z1763,Z5512,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z6488 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3886,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1158,(R Z4854 u8 8),Z1158,Z1158⟩,⟨(R u39 Z1983 39),(R Z6006 u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6664 u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z538 u27 27),Z4130,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R Z7501 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5314,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R Z6354 u88 88),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1018,(R Z4751 u8 8),Z1018,Z1018⟩,⟨(R u100 Z1857 100),Z5602,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2613 113),Z6540,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3996 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1197 u88 88),Z4916,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2070 120),Z6040,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z2963 62),Z6757,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1427,Z5089,Z1427,Z1427⟩,⟨Z2230,Z6204,Z2230,Z2230⟩,⟨Z3327,(R (R Z7303 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R (R Z7637 u88 88) u116 116),(R u1 Z99 1)⟩,⟨Z923,Z4433,Z923,Z923⟩,⟨(R (R Z1630 u16 16) u64 64),Z5364,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2500 49),Z6414,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z284,Z3811,Z284,Z284⟩,⟨Z1091,(R Z4777 u8 8),Z1091,Z1091⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6574,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,(R Z4029 u8 8),Z478,Z478⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4946,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2122 109),Z6082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),(R (R Z6823 u88 88) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z594,Z4211,Z594,Z594⟩,⟨Z1453,Z5122,Z1453,Z1453⟩,⟨(R u100 Z2270 100),Z6252,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3388,(R (R Z7412 u16 16) u80 80),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R (R Z7446 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4285,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3697,(R Z7806 u116 116),(R Z165 u36 36)⟩,⟨(R u91 Z970 91),Z4531,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1730,Z5438,Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R Z6460 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1140,(R Z4817 u8 8),Z1140,Z1140⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u63 Z2802 63),(R Z6630 u116 116),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨Z1342,Z5003,Z1342,Z1342⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7073 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4328,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5242,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2364 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3730,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1000,Z4676,Z1000,Z1000⟩,⟨(R Z1789 u36 36),Z5533,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2575,Z6500,Z2575,Z2575⟩⟩,⟨⟨Z386,(R Z3976 u8 8),Z386,Z386⟩,⟨Z1169,(R Z4883 u8 8),Z1169,Z1169⟩,⟨(R u39 Z1993 39),Z6014,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2895 49),Z6674,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,⟨(R u91 Z1394 91),Z5066,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7202,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7508 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4385,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5321,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,Z6368,Z2475,Z2475⟩⟩,⟨⟨Z256,Z3769,Z256,Z256⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4755 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u100 Z1866 100),Z5620,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2617 113),(R Z6548 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4000 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1202,Z4924,Z1202,Z1202⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6052,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u124 Z2975 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z568,Z4170,Z568,Z568⟩,⟨(R u91 Z1441 91),Z5096,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2236,(R Z6212 u116 116),Z2236,Z2236⟩,⟨Z3335,Z7353,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R Z7662 u88 88),(R u1 Z103 1)⟩,⟨Z927,Z4443,Z927,Z927⟩,⟨(R (R Z1653 u80 80) u88 88),Z5383,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1099,(R Z4785 u8 8),Z1099,Z1099⟩,⟨Z1931,Z5890,Z1931,Z1931⟩,⟨(R u62 Z2742 62),Z6584,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,⟨Z1309,Z4955,Z1309,Z1309⟩,⟨Z2139,Z6090,Z2139,Z2139⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z6862 u64 64),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z606,Z4226,Z606,Z606⟩,⟨(R u124 Z1458 124),Z5143,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6258,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3427,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7453 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4293,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1495 93),Z5216,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z173,Z3707,Z173,Z173⟩,⟨Z985,Z4595,Z985,Z985⟩,⟨Z1737,Z5459,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z6468 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,⟨(R Z1145 u88 88),(R Z4827 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨(R u120 Z2817 120),Z6640,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,⟨Z1348,Z5022,Z1348,Z1348⟩,⟨Z2182,Z6144,Z2182,Z2182⟩,⟨(R u62 Z3176 62),(R (R Z7173 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z7486 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z767,Z4336,Z767,Z767⟩,⟨(R u93 Z1527 93),Z5263,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨Z1004,(R Z4736 u8 8),Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5552,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6516,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3983 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1186,Z4905,Z1186,Z1186⟩,⟨(R (R u39 Z2001 39) u47 47),Z6022,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2908 49),Z6692,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,⟨(R u91 Z1408 91),Z5074,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2205,(R Z6188 u88 88),Z2205,Z2205⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7553 u116 116),(R u65 Z70 65)⟩,⟨Z894,Z4401,Z894,Z894⟩,⟨(R u93 Z1582 93),Z5333,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6386,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z268 u8 8),Z3793,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1042,(R Z4762 u8 8),Z1042,Z1042⟩,⟨(R (R u100 Z1870 100) u116 116),Z5718,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6556,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z460,(R Z4008 u8 8),Z460,Z460⟩,⟨(R Z1223 u56 56),Z4931,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 Z2089 45),Z6060,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2987 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z575,Z4194,Z575,Z575⟩,⟨(R u91 Z1445 91),Z5106,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3352,(R (R Z7402 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R (R (R Z7677 u64 64) u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z931,Z4449,Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),Z5398,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3845,Z292,Z292⟩,⟨Z1107,(R Z4792 u8 8),Z1107,Z1107⟩,⟨Z1940,Z5942,Z1940,Z1940⟩,⟨(R u62 Z2754 62),Z6592,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,⟨Z1317,Z4961,Z1317,Z1317⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨(R u124 Z3082 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4235,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5172,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6270 u116 116),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3451,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R (R Z7462 u16 16) u80 80) u116 116),(R u65 Z25 65)⟩,⟨Z715,Z4314,Z715,Z715⟩,⟨(R u93 Z1499 93),Z5226,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3715,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z992,Z4603,Z992,Z992⟩,⟨(R u100 Z1752 100),Z5488,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2531 49),(R Z6476 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z3882,Z347,Z347⟩,⟨Z1151,(R Z4833 u8 8),Z1151,Z1151⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨(R u120 Z2869 120),(R Z6654 u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,⟨Z1354,Z5037,Z1354,Z1354⟩,⟨Z2186,Z6152,Z2186,Z2186⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R Z7495 u116 116),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4349,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5292,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6344 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩⟩,⟨⟨(R u1 Z207 1),Z3758,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1008,(R Z4742 u8 8),Z1008,Z1008⟩,⟨(R u100 Z1849 100),Z5567,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2589 49),Z6528,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,(R Z3990 u8 8),Z406,Z406⟩,⟨Z1192,Z4910,Z1192,Z1192⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z6032,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨Z2942,(R Z6708 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u91 Z554 91),Z4155,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1412 91),Z5081,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R Z2212 u47 47),Z6196,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3323,(R (R Z7298 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R Z7582 u116 116),(R u1 Z89 1)⟩,⟨Z908,Z4425,Z908,Z908⟩,⟨Z1606,Z5343,Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R Z6404 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨(R u93 Z1076 93),(R Z4770 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,(R Z4023 u8 8),Z472,Z472⟩,⟨(R Z1278 u27 27),Z4939,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2110 109),Z6074,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R Z6791 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z585,Z4199,Z585,Z585⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5116,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2246,Z6242,Z2246,Z2246⟩,⟨Z3373,(R (R Z7406 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,Z7734,(R u65 Z127 65)⟩,⟨Z936,Z4517,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6438,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3852,Z296,Z296⟩,⟨Z1116,(R Z4800 u8 8),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z5960,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2770,(R Z6606 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z500,Z4070,Z500,Z500⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨(R u124 Z3090 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4258,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1480 29),Z5194,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u124 Z2287 124),Z6280,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3456,(R (R Z7434 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41704 ok41704)
