import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s36234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911810115) (lf 140750642544708) (lf 57349)) (node (lf 22542605918217) (lf 1008911881324724270) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 1130534359494672422) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 140749837549582) (lf 16577896691) (lf 16577896691))) (node (node (lf 13355901063) (lf 1116992774085738550) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 1144031961552699470) (lf 96218744414351) (lf 96218744414351)) (node (lf 184723389923400) (lf 138001997496390) (lf 184723389923400) (lf 184723389923400)) (node (lf 136905775325369) (lf 972859988790083606) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422724115) (lf 123157383184436) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 137998105378828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 140754334695542) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 8781541981979301953572) (lf 3440927) (lf 3440927))) (node (node (lf 12819095703) (lf 918828893258219560) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 1130494776001740822) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 828744804203675660) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 135252279214128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 819747502097350696) (lf 9076861042636729712710) (lf 1335431)) (node (lf 828755251310133384) (lf 918844287226544180) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 10402725936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117027414004498612) (lf 9076861011850404134926) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 13691543630) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381430828) (lf 1130494775062216712) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443285653) (lf 10402725968) (lf 16443285653) (lf 16443285653)) (node (lf 210015244632126) (lf 891795194960723990) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 810733704834072708) (lf 123158725361736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 85221681004558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 828752500516749320) (lf 17248821465) (lf 17248821465)) (node (lf 3457327) (lf 1098968476817358884) (lf 3457327) (lf 3457327))) (node (node (lf 352291) (lf 1008911880922071080) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 1130534358420930582) (lf 8523341855) (lf 8523341855)) (node (lf 13282196222757368004680) (lf 76971183046668) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309935) (lf 118754235842608) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 1108004263508639832) (lf 2483200005)) (node (lf 59926403964965) (lf 1008923976489680950) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 138003206307928) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905775538359) (lf 81370840170516) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11610988677) (lf 774706007795662878) (lf 11610988677) (lf 11610988677)) (node (lf 11363464594523139899412) (lf 1130533257969762312) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881943) (lf 1071975468972752984) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018081) (lf 7969741127546529169444) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782210711) (lf 7084306415907579953182) (lf 118209782210711) (lf 118209782210711)) (node (lf 1116998273120780468) (lf 1130534357884059662) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876163) (lf 140746615554056) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 891813892429758502) (lf 3473723) (lf 3473723))) (node (node (lf 125906229469349) (lf 1117015864165466152) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702576) (lf 137999715794980) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1639370194860933164) (lf 76972793921548) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3416479) (lf 107764488405060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 107214061289518) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1117004871196672072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 138001863278660) (lf 13758980235) (lf 13758980235)) (node (lf 9372063017957968232630) (lf 738672805482364950) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9961593105864873598982) (lf 819749700650844204) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 1130493675819008012) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1130534364192292972) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 140748494602276) (lf 3211529) (lf 3211529))) (node (node (lf 153937533632520) (lf 7896026205547059920926) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564827) (lf 882790749048438804) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 972852292208951304) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 9076770953051996094502) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120682653817520134) (lf 9371846803936382615596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 137999849750566) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 7305649321597894688782) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 100066498150454) (lf 1108015263054217324) (lf 100066498150454) (lf 100066498150454))))) (node (node (node (node (lf 548869) (lf 774708756708950046) (lf 108858631127110) (lf 548869)) (node (lf 57727112241161) (lf 9150485876150976970798) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 1130538757541249062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007157) (lf 891790796914212878) (lf 2007157) (lf 2007157))) (node (node (lf 4899282953) (lf 963875884313002048) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 9372062999808240975958) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 138001997692998) (lf 1761491) (lf 1761491)) (node (lf 141303956054201) (lf 140747555078166) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 963870386285101110) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1130534357749841932) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 828743704423596040) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 972867685371740196) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 7084333443002902364200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 138001058545686) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 828752500785184780) (lf 7449927719) (lf 7449927719)) (node (lf 3342691) (lf 107759119401008) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 900812289283219496) (lf 1071975465952673872) (lf 1597579)) (node (lf 3154485291) (lf 1144026467618766900) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 138004682096688) (lf 48933703852103) (lf 48933703852103)) (node (lf 69827109511271) (lf 675621311187435540) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 7453250302387237781643) (lf 15034056771) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 138001058430984) (lf 3691421747) (lf 3691421747)) (node (lf 134154513055892) (lf 130852286480464) (lf 134154513055892) (lf 134154513055892)) (node (lf 140204310388959) (lf 140747555340310) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5838659603) (lf 139651668213886) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 1130511268139532302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9002749773083725561864) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 9076870031144286797860) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 7896107275837910876200) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 140754333909014) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757367775272) (lf 1107962482066325516) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277173) (lf 140751984590896) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10000343173) (lf 112163273670700) (lf 1108015258624950376) (lf 10000343173)) (node (lf 33538393350157) (lf 1008916280579260480) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135164195684672269221896) (lf 138004548485228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905775440087) (lf 972878684514615316) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13758734477) (lf 112160790511646) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 1130537656016338952) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1130538760896692312) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 9002758795676143108132) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851410) (lf 6420241643651337650206) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516157) (lf 1130538755930636302) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 101164197412872) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 882796791798988838) (lf 3375425) (lf 3375425))) (node (node (lf 125906229436549) (lf 7379481350381815316524) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744825) (lf 137999715991588) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676941) (lf 8707836057283482812428) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 108864000032838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 1144009973803499566) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 9150548940839411433544) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 138001863475268) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 738672807629848598) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 94568469610540) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 137998104920076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 140753327317100) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 101166076461092) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 1008916278297559070) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 137998642053140) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 140746615816200) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 9076861025044543668262) (lf 3293511) (lf 3293511))) (node (node (lf 127005338443943) (lf 1144026467081895980) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 1130511269750145062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 8781388847497343172622) (lf 16040911023) (lf 16040911023)) (node (lf 109961632350275) (lf 7969885260326791331908) (lf 109961632350275) (lf 109961632350275))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161126072350) (lf 140750776565830) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 123156979892270) (lf 57727649128457) (lf 57727649128457)) (node (lf 118210990497927) (lf 107762541953072) (lf 118210990497927) (lf 118210990497927)) (node (lf 13724918087124272316468) (lf 972855590743834638) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11342520453) (lf 1144019869408149568) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 698136016694919176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1130534361642156102) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315055288) (lf 972878684648833046) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3556941829) (lf 105563585888320) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 1130538755796418572) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021966727823514) (lf 1153002877594271752) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3162407) (lf 1098968476817162276) (lf 3162407) (lf 3162407))) (node (node (lf 1843359) (lf 7895990182247599030312) (lf 1843359) (lf 1843359)) (node (lf 4362592303) (lf 1130512368188047382) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 7969732107153134878732) (lf 16577847527) (lf 16577847527)) (node (lf 3260777) (lf 108858631045168) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1089541) (lf 107213658636328) (lf 135247849914448) (lf 1089541)) (node (lf 11745468587) (lf 1008911881861595190) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 138005219033136) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826975260759) (lf 738671705970737172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1206988890263601156) (lf 139651667968067) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12282388627) (lf 1130512367248523272) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 135250333057104) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099733975230) (lf 140747555536918) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30238650327059) (lf 139648446742606) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719529) (lf 137998239399950) (lf 106115288719529) (lf 106115288719529)) (node (lf 843811) (lf 747672311913824264) (lf 843811) (lf 843811)) (node (lf 3424565) (lf 101166210220070) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044227608610) (lf 963882481718313000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 137999715532836) (lf 12819226783) (lf 12819226783)) (node (lf 15906726091) (lf 7305793435686459179020) (lf 15906726091) (lf 15906726091)) (node (lf 3277175) (lf 1108015258624950320) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11074117765) (lf 1116987276527599660) (lf 1153056760912593012) (lf 11074117765)) (node (lf 95119232770189) (lf 123158187851840) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 138005085356148) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204310421687) (lf 891794095449096212) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046286980775231620) (lf 1144001177240715294) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 140754333794312) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 130852286480488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 891802890870849572) (lf 3227907) (lf 3227907))) (node (node (lf 1543675913) (lf 774706002561171486) (lf 1543675913) (lf 1543675913)) (node (lf 1414164371881738282) (lf 738675560972320788) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925283) (lf 882780300735184904) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 7969885243834116915238) (lf 3522881) (lf 3522881))) (node (node (lf 8412526037914533249156) (lf 810742496161595436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 1130534359360454692) (lf 17248559293) (lf 17248559293)) (node (lf 1067481769849749676) (lf 6051198666989325418510) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3506559) (lf 12348883024) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9597689991) (lf 123157383241780) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 9372062992111659581512) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713499443340) (lf 1130534361507938372) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306077785) (lf 747680004737122326) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 783713206178758790) (lf 1144008873822109740) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 1130511268005314572) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1108016360619688046) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 7305793448880598712356) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 123155906150430) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 1130533258775068692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676901) (lf 1107960283043528712) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 107764488110128) (lf 3211601) (lf 3211601))) (node (node (lf 127005875364007) (lf 1144037462198173740) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 137999850012710) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144045712696983726) (lf 747675608838094862) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 10940022862) (lf 972885277557784644) (lf 10940022862) (lf 10940022862))))) (node (node (node (node (lf 1335429) (lf 1144003926154002462) (lf 1071965570348154950) (lf 1335429)) (node (lf 101716168319113) (lf 1117015864568119342) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 10402529328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712114405) (lf 972855591817641998) (lf 16712114405) (lf 16712114405))) (node (node (lf 900812293645844612) (lf 109964249645128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622125) (lf 1130485978969063432) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161584277) (lf 140750777180230) (lf 14161584277) (lf 14161584277)) (node (lf 2056427) (lf 7305793441184017317910) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 1144019868938387520) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 738675560569667598) (lf 135801968418967) (lf 135801968418967)) (node (lf 14967038111) (lf 675614716265152520) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 8707836070477622345764) (lf 3326247) (lf 3326247))) (node (node (lf 1843393) (lf 1008906383363850280) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 85222218334230) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 747674507178983436) (lf 16577781927) (lf 16577781927)) (node (lf 3244397) (lf 6979977264) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 1144006675268616232) (lf 140753863868496) (lf 4630585349)) (node (lf 15772016811) (lf 123158994010166) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 138001864130628) (lf 44535120437257) (lf 44535120437257)) (node (lf 113039213253971786519593014) (lf 738671709728833556) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 13758472331) (lf 136354475565176) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 1130522262853320712) (lf 1482805) (lf 1482805)) (node (lf 1540295949653041174) (lf 118757658525784) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 141304358969569) (lf 828753601907441700) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 118208171532435) (lf 136354475507832) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 137998239596558) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 74772159791112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 1062940778772693030) (lf 3506487) (lf 3506487))) (node (node (lf 99517413531813) (lf 963862685006020648) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1130511269615927332) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 891789699013197836) (lf 15772246187) (lf 15772246187)) (node (lf 3187075) (lf 140753998102576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 864786796906020910) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 1144037463540351040) (lf 130304812884133) (lf 130304812884133)) (node (lf 972888033719779464) (lf 17181925560) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140204310192311) (lf 1153040261795479572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863667727) (lf 112161461600296) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1130484879725854732) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 135250333057128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 1062939679261065252) (lf 3350935) (lf 3350935))) (node (node (lf 153933104447496) (lf 7895990176750040891422) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548443) (lf 85222083657748) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 891787499989942280) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 1071947978161913894) (lf 3227973) (lf 3227973))) (node (node (lf 30239321546759) (lf 918844286689673260) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 1130538757407031332) (lf 581699) (lf 581699)) (node (lf 69826438291535) (lf 6125057700878335901710) (lf 69826438291535) (lf 69826438291535)) (node (lf 92369916756008) (lf 1108004267937939544) (lf 92369916756008) (lf 92369916756008)))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 136354475901048) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 1130538759554515012) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303956300021) (lf 1153012774138593302) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1155209) (lf 963865988238589998) (lf 1155209) (lf 1155209)) (node (lf 11437260579116744491030) (lf 137998105182220) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885001) (lf 1130538762775740532) (lf 16711885001) (lf 16711885001)) (node (lf 3375385) (lf 891802891542118436) (lf 3375385) (lf 3375385))) (node (node (lf 157234323775510) (lf 1117015863494377502) (lf 157234323775510) (lf 157234323775510)) (node (lf 4094074925) (lf 140754333892628) (lf 4094074925) (lf 4094074925)) (node (lf 1099008066820014244) (lf 1153056753664835592) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359063) (lf 12348882992) (lf 3359063) (lf 3359063))) (node (node (lf 8486322021408760414342) (lf 819750794927980590) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369609413) (lf 137999850209318) (lf 15369609413) (lf 15369609413)) (node (lf 17181819116) (lf 78070694674446) (lf 17181819116) (lf 17181819116)) (node (lf 15033720988) (lf 140750642348100) (lf 15033720988) (lf 15033720988)))))) (node (node (node (node (node (lf 90117) (lf 139648916750462) (lf 9076861041537218084932) (lf 90117)) (node (lf 57727112241189) (lf 918844286823890990) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 1098969578946330662) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 7305793436785970806798) (lf 16577880275) (lf 16577880275))) (node (node (lf 13356032135) (lf 1144014371850010678) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 139653010145358) (lf 131403384971431) (lf 131403384971431)) (node (lf 22549241934) (lf 972886381565771846) (lf 22549241934) (lf 22549241934)) (node (lf 141303956283609) (lf 82470351798294) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 864791194482769974) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1062934733606715404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 6051162634893771505672) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 9002902910864219226148) (lf 3473695) (lf 3473695))) (node (node (lf 14966579351) (lf 774711500119310376) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 85222217875478) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 1153003977374351372) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 17181376560) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 864783498371137576) (lf 1153055658313941062) (lf 1597575)) (node (lf 101166412513416) (lf 1008916279773954100) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933166964805) (lf 16845176880) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 13691805774) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430824) (lf 85221278351368) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134154915823812) (lf 16845176912) (lf 134154915823812) (lf 134154915823812)) (node (lf 1720444884563640382) (lf 891795196571336726) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237015) (lf 1144024266984898632) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 137998239137806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668568) (lf 738665111048454152) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506479) (lf 1107975676206317604) (lf 3506479) (lf 3506479))) (node (node (lf 417827) (lf 9371810772940340330536) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 1107970730551590934) (lf 12953575607) (lf 12953575607)) (node (lf 13282196222757368004648) (lf 972854491231944716) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342703) (lf 1062968266563715120) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 140751984722008) (lf 4630683653)) (node (lf 33538393350181) (lf 9150548930943806783542) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933703852041) (lf 12349300840) (lf 48933703852041) (lf 48933703852041)) (node (lf 140204444672231) (lf 140747420860436) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13758472325) (lf 810734804814692382) (lf 13758472325) (lf 13758472325)) (node (lf 11363716799950764785700) (lf 1071941932593037320) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415303) (lf 1130534362850115672) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018049) (lf 747687705076613156) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145159) (lf 7379454321087469649950) (lf 118209782145159) (lf 118209782145159)) (node (lf 1116994424628740264) (lf 1098963530759962638) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1876131) (lf 891813890416492552) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 101166210678822) (lf 3506491) (lf 3506491))) (node (node (lf 125905424130181) (lf 1144037461929738280) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223028272) (lf 972867689868099620) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906726093) (lf 1062926485121794060) (lf 15906726093) (lf 15906726093)) (node (lf 3441021) (lf 140750643200068) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4764803079) (lf 123156980588590) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 963880277192065096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 972885282054144068) (lf 15772246155) (lf 15772246155)) (node (lf 9150697582724241866934) (lf 828752501456273430) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671480971) (lf 864785696924631084) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 747682759690207244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901719) (lf 1130537662727225452) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 882806693040783396) (lf 3227913) (lf 3227913))) (node (node (lf 1286299) (lf 1008906382692761630) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 1130511268542185492) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 74773770665992) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 1153040263003439142) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 112161729396780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 101166211096614) (lf 1613893) (lf 1613893)) (node (lf 17114718443) (lf 738668409583337486) (lf 17114718443) (lf 17114718443)) (node (lf 105564056289344) (lf 1108019661100728436) (lf 105564056289344) (lf 105564056289344))))) (node (node (node (node (lf 90119) (lf 783715955963707422) (lf 1071965570347958342) (lf 90119)) (node (lf 26940786647049) (lf 9371846805035894243374) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 140754334040102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679221) (lf 7969885230639977381902) (lf 7852679221) (lf 7852679221))) (node (node (lf 9740205152082650513412) (lf 123158188548160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 1144050659827368056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990867) (lf 1062958374113345606) (lf 1990867) (lf 1990867)) (node (lf 1153058410315284696) (lf 882806692101259286) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7748434236364146507923) (lf 123157517402166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1098963530625744908) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728667) (lf 7305577260705321746440) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 90166933454884) (lf 3227941) (lf 3227941))) (node (node (lf 1302685) (lf 7379481348182792060968) (lf 1302685) (lf 1302685)) (node (lf 864795044384964764) (lf 882790749182656534) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986798663) (lf 7231862344203410636812) (lf 7986798663) (lf 7986798663)) (node (lf 3178857) (lf 140750642249776) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 900827139132686376) (lf 140751984590928) (lf 1335443)) (node (lf 3020251147) (lf 123157382545460) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 134150821412912) (lf 57729796874311) (lf 57729796874311)) (node (lf 69827109511255) (lf 828744804740546580) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1155085) (lf 15034056899) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 882790748243132424) (lf 12282405043) (lf 12282405043)) (node (lf 134154915709076) (lf 138004682096720) (lf 134154915709076) (lf 134154915709076)) (node (lf 140204310388927) (lf 972859989864153110) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691241495) (lf 117658213859406) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 891797947900542990) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 747672308155727880) (lf 876647) (lf 876647)) (node (lf 3309873) (lf 1153052357497307172) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 1008916278968647720) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 747687708499165220) (lf 12819292335) (lf 12819292335)) (node (lf 13282196222757233557544) (lf 140746883989516) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309941) (lf 129749620686896) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11074084997) (lf 963864889196724268) (lf 9076870070726705397868) (lf 11074084997)) (node (lf 59926672416781) (lf 9371846814931498893376) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 130854233006190) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905775440055) (lf 7305793440084505690132) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 95118293049477) (lf 963857192145567774) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 1107970729612066824) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 140754334449752) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1153012775078117412) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 6641602572536254922782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 140747891392526) (lf 499763) (lf 499763)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 882796793409601574) (lf 3408193) (lf 3408193))) (node (node (lf 6641602578041397330052) (lf 783720898397323308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559295) (lf 1062939682415673380) (lf 17248559295) (lf 17248559295)) (node (lf 15906676909) (lf 1153040261258608652) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 1107994372333289542) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349391) (lf 9371909869724328706120) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 1062957274601717828) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528440393833) (lf 738672809240461334) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745353871) (lf 963864888726962220) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 101165472776204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 140754334613612) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 1062950678135930916) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 112160789872670) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 85222084116500) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 972852293282758664) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 1153052357631524902) (lf 3342663) (lf 3342663))) (node (node (lf 100616656707719) (lf 963864884029276204) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 891803996086911014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718383) (lf 9002749776382260445198) (lf 17114718383) (lf 17114718383)) (node (lf 109964250284104) (lf 891820485338775620) (lf 109964250284104) (lf 109964250284104))))) (node (node (node (node (lf 1106053) (lf 123156242350110) (lf 972886378143219782) (lf 1106053)) (node (lf 101716168335525) (lf 1116988373153202222) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 138001863180336) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114419) (lf 78072305549326) (lf 16712114419) (lf 16712114419))) (node (node (lf 13490004101) (lf 112163609141320) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 1130481580922486792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1130537660177088582) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410180837560) (lf 101165136936982) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516339626131) (lf 963875883843240000) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 140754333827084) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 675614714117668872) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 1107975676206120996) (lf 3211559) (lf 3211559))) (node (node (lf 1581213) (lf 1008901985317273640) (lf 1581213) (lf 1581213)) (node (lf 4362592287) (lf 85222218137622) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 738667311682322444) (lf 16040911047) (lf 16040911047)) (node (lf 3309929) (lf 1062958370958917680) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 123156577935400) (lf 17180721232) (lf 872488965)) (node (lf 11611234443) (lf 7896107283534492270646) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 17181138992) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826975260727) (lf 7231862348601457147924) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1206988890263601156) (lf 15033024579) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16308953267) (lf 85221278613512) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 138005219033168) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099197104318) (lf 9076861016248450646038) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832446984211) (lf 123159664885846) (lf 47832446984211) (lf 47832446984211)) (node (lf 136902151184567) (lf 972862741193359374) (lf 136902151184567) (lf 136902151184567)) (node (lf 876579) (lf 9002758780282980319240) (lf 876579) (lf 876579)) (node (lf 3359031) (lf 91264834207782) (lf 3359031) (lf 3359031))) (node (node (lf 88255274378863047984037892) (lf 123158993895464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 101166076878884) (lf 17114325167) (lf 17114325167)) (node (lf 15906726059) (lf 882782499758440460) (lf 15906726059) (lf 15906726059)) (node (lf 3342711) (lf 140753461166128) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13221601413) (lf 1144008874291871788) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 1144019866924728384) (lf 130303739125925) (lf 130303739125925)) (node (lf 118760746303684) (lf 135252279517302) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805995245751) (lf 891794097059708948) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 783718704608559144) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 698136016963354636) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 138004682096744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 90165322580004) (lf 3293443) (lf 3293443))) (node (node (lf 5972877333) (lf 1008900885134540830) (lf 5972877333) (lf 5972877333)) (node (lf 1564861) (lf 1130493676355878932) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 891803992664358950) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1008906383632285740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559289) (lf 1098968479434702884) (lf 17248559289) (lf 17248559289)) (node (lf 1957999) (lf 6051207674188580175886) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 17181376592) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10134560903) (lf 123157382455348) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 15034056782) (lf 25841409253391) (lf 25841409253391)) (node (lf 129756131049612) (lf 1098986071620747332) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583272) (lf 828753600967917590) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9597722761) (lf 864786796436258862) (lf 9597722761) (lf 9597722761)) (node (lf 65424633258023) (lf 891797947766325260) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903762043081) (lf 1130538762373087342) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 882795692287361060) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1144001175227056158) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 1071941933398343700) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 140746616012808) (lf 16443547845) (lf 16443547845)) (node (lf 3244369) (lf 108863999754288) (lf 3244369) (lf 3244369))) (node (node (lf 6715398561535624495238) (lf 9372062976718496792620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 972868789379727398) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248936173) (lf 7969741115451901263886) (lf 17248936173) (lf 17248936173)) (node (lf 117658684194902) (lf 107759119499332) (lf 117658684194902) (lf 117658684194902))))) (node (node (node (node (lf 1597573) (lf 774711505823563816) (lf 1098987168515031110) (lf 1597573)) (node (lf 828755251310133384) (lf 1144037462332391470) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 16844980272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905641205941) (lf 8781623034677966864398) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1138699) (lf 963880277192015907) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 738675560167014408) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443449541) (lf 140754334302278) (lf 16443449541) (lf 16443449541)) (node (lf 208914994790460) (lf 882787995705966614) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10537312389) (lf 112163609083976) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 1130493675953225742) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587295) (lf 675614717875765256) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 8781623046772594769956) (lf 3391789) (lf 3391789))) (node (node (lf 123158188507292) (lf 9150404808059149271080) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 137998776467478) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 1153012773467504652) (lf 15503777959) (lf 15503777959)) (node (lf 3309933) (lf 129749620490288) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 140753998102608) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 963870381587415094) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 108864000450630) (lf 57730333745221) (lf 57730333745221)) (node (lf 113038991888536552793096246) (lf 747678905225494548) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112710479093899) (lf 136354475212867) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 85221278810120) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713690646) (lf 138003205652568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304358969537) (lf 7231871364596804927524) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118209782145171) (lf 139653010391166) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614280873) (lf 1062934733740933134) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892581) (lf 972852292208689160) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 1098969576328527910) (lf 3359035) (lf 3359035))) (node (node (lf 95119098552453) (lf 123156577239080) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 891802896575283236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1941613) (lf 8707754992490189996044) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 900815593925050414) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 9372062987713613070400) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746303624) (lf 891820488761327684) (lf 118760746303624) (lf 118760746303624)) (node (lf 135805189939383) (lf 140747421319188) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961448981879698046982) (lf 963862689703706664) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 698140415009931276) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 138005219033192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 1071946878650023972) (lf 3449251) (lf 3449251))) (node (node (lf 153937533648916) (lf 1008901984646184990) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056381) (lf 137998641790996) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 9002902895471056437256) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 140748629082150) (lf 3260741) (lf 3260741))) (node (node (lf 88858040197222780681601030) (lf 900814488709169196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 140748495478820) (lf 1614019) (lf 1614019)) (node (lf 69826438094895) (lf 738668407435853838) (lf 69826438094895) (lf 69826438094895)) (node (lf 94568940011564) (lf 134152767570024) (lf 94568940011564) (lf 94568940011564)))) (node (node (node (lf 11208351879) (lf 112162400395318) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 139653010784382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 140750642962500) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775554745) (lf 101165136478230) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9530605704) (lf 123156980531246) (lf 9530605704) (lf 9530605704)) (node (lf 11437512784544503578662) (lf 972862741059141644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 140753864188020) (lf 136904298930377) (lf 136904298930377)) (node (lf 3424537) (lf 7969885242734605287460) (lf 3424537) (lf 3424537))) (node (node (lf 157234323775502) (lf 1144037461258649630) (lf 157234323775502) (lf 157234323775502)) (node (lf 499765) (lf 738675561106538518) (lf 499765) (lf 499765)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 129754720993328) (lf 3424599) (lf 3424599))) (node (node (lf 8486322024707295297670) (lf 7896026214343152943150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 1062940781927301158) (lf 13758931077) (lf 13758931077)) (node (lf 2097390) (lf 972855590743572494) (lf 2097390) (lf 2097390)) (node (lf 15033663555) (lf 972885278631592004) (lf 15033663555) (lf 15033663555)))))) (node (node (node (node (node (lf 155653) (lf 139648446742595) (lf 1153055658179723332) (lf 155653)) (node (lf 26940786663433) (lf 900815588220796974) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768226848834) (lf 1130537658029604902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577880243) (lf 882783599270068238) (lf 16577880243) (lf 16577880243))) (node (node (lf 7305658333200028598407) (lf 112163072270400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 1117015867252473942) (lf 105015105872015) (lf 105015105872015)) (node (lf 184723389923400) (lf 1130522267014070342) (lf 184723389923400) (lf 184723389923400)) (node (lf 141303956283577) (lf 1098960780235505686) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 900819991501799478) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1130533258238197772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 630578717843881992) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 9076689887159191650340) (lf 3490079) (lf 3490079))) (node (node (lf 12819095695) (lf 7895981175048344272936) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 137998776008726) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 6125057699778824273932) (lf 7986864231) (lf 7986864231)) (node (lf 3162467) (lf 891820483057057840) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1204363) (lf 900812289282998307) (lf 1153056757825585222) (lf 1204363)) (node (lf 101166412497032) (lf 9150485879449511854132) (lf 101166412497032) (lf 101166412497032)) (node (lf 57729259987013) (lf 129752774836272) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528440377431) (lf 1153055654555844622) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 13624270987) (lf 117661435084867) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381414440) (lf 137997836484616) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 118761350267028) (lf 129752774836304) (lf 118761350267028) (lf 118761350267028)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563219) (lf 117661435658326) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 138001058480142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 738665112659066888) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 140748495061028) (lf 3178801) (lf 3178801))) (node (node (lf 1351843) (lf 918844286421237800) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1130538756467507222) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 76972793659404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3482023) (lf 1071975465952673840) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 900814494413422636) (lf 9076861052532334362712) (lf 4630814725)) (node (lf 26941055082509) (lf 1117015865104990262) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 16845832296) (lf 57729796874249) (lf 57729796874249)) (node (lf 140204444672215) (lf 891813891221798932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11611119757) (lf 864778000343236638) (lf 11611119757) (lf 11611119757)) (node (lf 11363716799950764785684) (lf 1130534357481406472) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 1130537661385048152) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 8707610890496253411364) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 7895963155152276619294) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116998273120780456) (lf 1130537656418992142) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 101164197216264) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 1107986674543935526) (lf 3522875) (lf 3522875))) (node (node (lf 99517413499013) (lf 9372062974519473537064) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011888) (lf 1130522264732368932) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906726061) (lf 140746884251660) (lf 15906726061) (lf 15906726061)) (node (lf 3539325) (lf 108863999836230) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1543626759) (lf 123156979802158) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 123158724722760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 1130522266879852612) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9372063017957162926262) (lf 7231862349700968775702) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745222795) (lf 900814493943660588) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 1130494775330652172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 1108015261108060268) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 864777995108745246) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 1130512368053829652) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 1098953083654373384) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 1062940778773151782) (lf 3227975) (lf 3227975))) (node (node (lf 100617059377319) (lf 123158993928236) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459221259681833026) (lf 138001058676774) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040943791) (lf 7969732108252646506510) (lf 16040943791) (lf 16040943791)) (node (lf 105563585798208) (lf 140753998643318) (lf 105563585798208) (lf 105563585798208))))) (node (node (node (node (lf 548871) (lf 810737553727979550) (lf 1098987168514834502) (lf 548871)) (node (lf 57727649128485) (lf 123158993944622) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768159698950) (lf 12349300784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121131061) (lf 891790798524825614) (lf 8121131061) (lf 8121131061))) (node (node (lf 11342520455) (lf 123158187761728) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 698134917183275016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 1130533262130511942) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284664) (lf 891813891356016662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 900825489059938368) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1130537656284774412) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 666607517010395144) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 1062939679261327396) (lf 3309861) (lf 3309861))) (node (node (lf 12953313437) (lf 918829992769863720) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 1130511268676403222) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631)) (node (lf 3211625) (lf 108857020432432) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 92364211552291) (lf 130849266532432) (lf 1597587)) (node (lf 7181017131) (lf 1008923976355463220) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 138005084799024) (lf 44535120453641) (lf 44535120453641)) (node (lf 69827109511223) (lf 1153003977911222292) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1206988890263601156) (lf 136353133035587) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12148170899) (lf 1130511267736879112) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 134150821412944) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106334) (lf 1153040261929697302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5838725143) (lf 15033663566) (lf 5838725143) (lf 5838725143)) (node (lf 101717107974313) (lf 1130512367651176462) (lf 101717107974313) (lf 101717107974313)) (node (lf 942183) (lf 828753600028393480) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 9076897052742051069988) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 9150485872852442087464) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1130494776941264932) (lf 12819292319) (lf 12819292319)) (node (lf 7449976939) (lf 1062950676525318156) (lf 7449976939) (lf 7449976939)) (node (lf 3162487) (lf 134148204068912) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13221568645) (lf 123156846370860) (lf 9076897092324469669996) (lf 13221568645)) (node (lf 59926403915789) (lf 123158994092096) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 138004682702958) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905775308983) (lf 882786897804951572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112711552835717) (lf 123155906789406) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 1130538755527983112) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 129752774836328) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 101166076002340) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851398) (lf 7084324430306089467934) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 140754333843470) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 882780299124572168) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1153029267886997542) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113757855906) (lf 1008901985585709100) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 1130533259848810532) (lf 12953559225) (lf 12953559225)) (node (lf 15906480301) (lf 140746884448268) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 140750777417798) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764917767) (lf 864790095440904244) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 1117015866312949832) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1130533261996294212) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440393817) (lf 8707601875600417259542) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 96217938911371) (lf 123156846313516) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 138001058463756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 1099009161364930670) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 1107986674409717796) (lf 3244301) (lf 3244301))) (node (node (lf 12684861589) (lf 123158993813534) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 137998642249748) (lf 2056363) (lf 2056363)) (node (lf 16443613413) (lf 1153040260990173192) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 9076897053841562697766) (lf 3457353) (lf 3457353))) (node (node (lf 127005875314855) (lf 123156845674540) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459221259480481796) (lf 1130512369261789222) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140203773485231) (lf 9076536752677232869390) (lf 140203773485231) (lf 140203773485231)) (node (lf 13691543708) (lf 9002902928456405270596) (lf 13691543708) (lf 13691543708))))) (node (node (node (node (lf 1138821) (lf 123155906060318) (lf 8781623065464292442182) (lf 1138821)) (node (lf 92919941079177) (lf 1008923975952810030) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 108862053597232) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905641320629) (lf 1071934784022380558) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 110512261111941) (lf 112163609403464) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 698139315229851656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1107994370387132486) (lf 14564352197) (lf 14564352197)) (node (lf 2089211) (lf 1107986673470193686) (lf 2089211) (lf 2089211))) (node (node (lf 10537312403) (lf 123158188490816) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 698140415144149006) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603743) (lf 828744803935240200) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 140748494864420) (lf 3227943) (lf 3227943))) (node (node (lf 1843357) (lf 9371729708147047514152) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 137998776270870) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 9002749775282748817420) (lf 16040911015) (lf 16040911015)) (node (lf 3342697) (lf 140750776483888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 1116985077504344104) (lf 1108015258624950352) (lf 1409359877)) (node (lf 15772000427) (lf 1008916279908171830) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 17181925424) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826975162423) (lf 7305649324896429572116) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10537246859) (lf 136350381572174) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 137997836746760) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 17181139024) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 1153055655092715542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47832447049751) (lf 1117010365802020950) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297257) (lf 1130522263255973902) (lf 136901614297257) (lf 136901614297257)) (node (lf 942147) (lf 1153012773199069192) (lf 942147) (lf 942147)) (node (lf 3408183) (lf 972868784883105830) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414891845003001860) (lf 1117004869049188392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 138001058660388) (lf 17114325151) (lf 17114325151)) (node (lf 16040943819) (lf 1153029266142167052) (lf 16040943819) (lf 16040943819)) (node (lf 3424633) (lf 1108019656671526960) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 810743601377476654) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1008923977160769600) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 138005219573878) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140204310323415) (lf 81370840432660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25840603750411) (lf 810740302372831272) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 1130481581190922252) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 134150821412968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 972867685371478052) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 7084333437505344225310) (lf 5972877321) (lf 5972877321)) (node (lf 1548467) (lf 747682760227078164) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 891787498379329544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1153030367398641702) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 864785691690139692) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 1130537657895387172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69826438324303) (lf 7305586271203111387150) (lf 69826438324303) (lf 69826438324303)) (node (lf 89620802142238) (lf 118759604682840) (lf 89620802142238) (lf 89620802142238)))) (node (node (node (lf 11208302727) (lf 1116991674574110772) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 139651667968078) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 1130537660042870852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 7969741119849947774998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1171597) (lf 900815593455288366) (lf 1171597) (lf 1171597)) (node (lf 65425170161703) (lf 1130512367516958732) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 140754334629998) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 7969876235535350530084) (lf 3244303) (lf 3244303))) (node (node (lf 1288063580368977934) (lf 1008923974879068190) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575917) (lf 1130534358286712852) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 9076861008551869251592) (lf 16443547813) (lf 16443547813)) (node (lf 3293521) (lf 12348686384) (lf 3293521) (lf 3293521))) (node (node (lf 8486322024707362447522) (lf 1008905284254859310) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369576645) (lf 1130522264866586662) (lf 15369576645) (lf 15369576645)) (node (lf 17181819116) (lf 1153012773601722382) (lf 17181819116) (lf 17181819116)) (node (lf 117658213859395) (lf 1098986069003206724) (lf 117658213859395) (lf 117658213859395))))) (node (node (node (node (lf 1138823) (lf 783718705078321192) (lf 1107994367903989830) (lf 1138823)) (node (lf 101166412513444) (lf 9372062977818008420398) (lf 101166412513444) (lf 101166412513444)) (node (lf 1035945575395639430) (lf 118757658394672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712114357) (lf 1153040261392826382) (lf 16712114357) (lf 16712114357))) (node (node (lf 1006739467) (lf 123158724673603) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605737) (lf 1130493675550572552) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564237461) (lf 118757658394704) (lf 14564237461) (lf 14564237461)) (node (lf 2089087) (lf 882787997316579350) (lf 2089087) (lf 2089087))) (node (node (lf 12147990677) (lf 109961632399432) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 747682759824424974) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321433) (lf 1153003977105915912) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 1062939679261524004) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 864783492666884136) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1062934734277804054) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720617126) (lf 101164465389580) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162479) (lf 130849266335792) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 878297596391964716) (lf 1071975465952804952) (lf 2483134469)) (node (lf 1417261) (lf 123157516763190) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 138001998348358) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204444672243) (lf 101165002260500) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 112711552835723) (lf 139653010145347) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 137997836943368) (lf 33538661720085) (lf 33538661720085)) (node (lf 1540295949585793046) (lf 1062968269717995608) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17249067233) (lf 7305658340891777351716) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615985488007) (lf 6346436652957855711262) (lf 100615985488007) (lf 100615985488007)) (node (lf 136902151184553) (lf 1130533258372415502) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 74773770403848) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 1107976775717486630) (lf 3391803) (lf 3391803))) (node (node (lf 125905692598437) (lf 1008923975550156840) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 1130512369127571492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315742765) (lf 1153030365653811212) (lf 7315742765) (lf 7315742765)) (node (lf 3375485) (lf 107764488208452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006706695) (lf 112163273687086) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 112163608445000) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 118760746287240) (lf 1130512371275055172) (lf 118760746287240) (lf 118760746287240)) (node (lf 9372063017957968363734) (lf 9076861015148939018260) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961593097067773902854) (lf 123156577878056) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996881045) (lf 1130485979237498892) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 17181925480) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 1098968476816900132) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275651919880) (lf 1008905283181117470) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564851) (lf 101165472841748) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 9076689871766028861448) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 972868785957175334) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120685952419553314) (lf 7896107278036934131756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 140754334023716) (lf 1630403) (lf 1630403)) (node (lf 13503584176538450182222) (lf 828752500919402510) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 95668451639342) (lf 135252279214184) (lf 95668451639342) (lf 95668451639342)))) (node (node (node (lf 13355835527) (lf 123157517459510) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 123159664312398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 140754334285892) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303956299993) (lf 891795194289455126) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1204243) (lf 1144009973333737518) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1130522263121756172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570696) (lf 140754334679156) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3359007) (lf 891802893152731172) (lf 3359007) (lf 3359007))) (node (node (lf 1288063580368977934) (lf 6420241649148895789096) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499757) (lf 1130493676490096662) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 1152999579327774732) (lf 7449944167) (lf 7449944167)) (node (lf 3490135) (lf 130854232637488) (lf 3490135) (lf 3490135))) (node (node (lf 1384489) (lf 1008906383766503470) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 1130533259983028262) (lf 15369543813) (lf 15369543813)) (node (lf 2097388) (lf 140747018207246) (lf 2097388) (lf 2097388)) (node (lf 15033983132) (lf 1153040265016705092) (lf 15033983132) (lf 15033983132)))))) (node (node (node (node (node (lf 286725) (lf 756694358199435294) (lf 972886377069412422) (lf 286725)) (node (lf 57727649128487) (lf 1008916279371300910) (lf 57727649128487) (lf 57727649128487)) (node (lf 98530627489893313900199942) (lf 1107976778201088038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224480056519836713138) (lf 1153029266276384782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1122313) (lf 112163071483968) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 1144037465016746070) (lf 131404458746023) (lf 131404458746023)) (node (lf 22549241928) (lf 108862053875782) (lf 22549241928) (lf 22549241928)) (node (lf 136905641107641) (lf 1107967979624464406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 112162401124406) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1071941932861472780) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728715) (lf 666607514862911496) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 1153030367264423972) (lf 3178789) (lf 3178789))) (node (node (lf 122608365592727) (lf 1008900885805629480) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685058205) (lf 101165472858134) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 738667307924226060) (lf 7449927751) (lf 7449927751)) (node (lf 3195235) (lf 107757508788272) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335435) (lf 900812295390167080) (lf 118754235842640) (lf 1335435)) (node (lf 1400875) (lf 123158993993780) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 138004547862576) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528440377399) (lf 1153056754067488782) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 13624500363) (lf 15034056867) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 101165472743432) (lf 1466419) (lf 1466419)) (node (lf 134154915823764) (lf 138004547862608) (lf 134154915823764) (lf 134154915823764)) (node (lf 141304358953151) (lf 82470352060438) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3691175955) (lf 15034056860) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 8707601867903835865096) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 9076861023945032040484) (lf 3211569) (lf 3211569))) (node (node (lf 1368227) (lf 900812289685913640) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 140747891458070) (lf 12953575583) (lf 12953575583)) (node (lf 108807751456828358694338600) (lf 1098955282677366796) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195253) (lf 1108004263508508720) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9463472261) (lf 112161730093100) (lf 1153056759033544792) (lf 9463472261)) (node (lf 59926672416805) (lf 1144037462869262390) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 129754721378412) (lf 57730333745161) (lf 57730333745161)) (node (lf 140204444672183) (lf 101165002522644) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 13758603405) (lf 900806797362266142) (lf 13758603405) (lf 13758603405)) (node (lf 11363716799950764670996) (lf 1098963530357309448) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415255) (lf 1108004265991782488) (lf 135804250415255) (lf 135804250415255)) (node (lf 1157564758855778496) (lf 8781397866791225835556) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 963857191810515078) (lf 1008898686111252510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116998273120764072) (lf 1107970730014720014) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1990887) (lf 972878683709308936) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 140749837746214) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 6641611587432091074604) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 90170356203556) (lf 12953575609) (lf 12953575609)) (node (lf 130307900154029) (lf 972854492306014220) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359103) (lf 972886383511928902) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617368583) (lf 1116988376039227438) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1008923977697640520) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 107762542248004) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372058511608756486326) (lf 7305649325995941199894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671480967) (lf 112161730035756) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 85221546786828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486510664) (lf 1130538762238869612) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 101166076264484) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 1008911880250982430) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 85222083919892) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 1107960283043332104) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 140748629278758) (lf 3260743) (lf 3260743))) (node (node (lf 96218610196615) (lf 1117004869317623852) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459205866317692932) (lf 882796796832153638) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 17114718439) (lf 738668411193950222) (lf 17114718439) (lf 17114718439)) (node (lf 109962102800456) (lf 891820483728162884) (lf 109962102800456) (lf 109962102800456))))) (node (node (node (node (lf 155659) (lf 864780749256523806) (lf 1107994367903793222) (lf 155659)) (node (lf 57727112224777) (lf 963865983540903982) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 16845832240) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564533) (lf 1153030365788028942) (lf 7852564533) (lf 7852564533))) (node (node (lf 13490004103) (lf 1116998271643877440) (lf 13490004103) (lf 13490004103)) (node (lf 1071952929991475342) (lf 1130480481410842632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1071965573368102982) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521802424) (lf 101165136740374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3556941843) (lf 112163072213056) (lf 3556941843) (lf 3556941843)) (node (lf 101717107859607) (lf 1107970729880502284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 666607518621007880) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 1071946878650286116) (lf 3326245) (lf 3326245))) (node (node (lf 1581215) (lf 783718699374067752) (lf 1581215) (lf 1581215)) (node (lf 4362592311) (lf 891797948437413910) (lf 4362592311) (lf 4362592311)) (node (lf 6912794663) (lf 738667310071709708) (lf 6912794663) (lf 6912794663)) (node (lf 3228009) (lf 972886377069330480) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7158066364012550996100) (lf 92369916117032) (lf 134148204068944) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 1144037462735044660) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 135250333057072) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528440148023) (lf 6125057704176870785044) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 147335430619140) (lf 139651668271230) (lf 147335430619140) (lf 147335430619140)) (node (lf 16308936883) (lf 891797947497889800) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 138005084799056) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099734106302) (lf 1107967979624923158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5838921751) (lf 136349911810126) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 85221681266702) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 747672310303211528) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 1153055656032239652) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 9371846801737359360040) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 90170355744804) (lf 17114325175) (lf 17114325175)) (node (lf 16040960235) (lf 140749837533196) (lf 16040960235) (lf 16040960235)) (node (lf 3252619) (lf 17180721200) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 123158389948460) (lf 1153056760375722092) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 963875879145553984) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502125705) (lf 134152767889524) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310421719) (lf 1153029266679037972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552966797) (lf 1116979579476443166) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573461) (lf 140747891343368) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 138004547862632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 882795691481890852) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 7379472335485979164702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 698140415546802196) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 891803991053746214) (lf 3473729) (lf 3473729))) (node (node (lf 8412490009117514285188) (lf 918833291573231660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 1071946881670430756) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497500845) (lf 9076861010750892507148) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473791) (lf 118759604551760) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4765048839) (lf 112162266177588) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1144037464077221960) (lf 61026184060967) (lf 61026184060967)) (node (lf 129756131049668) (lf 1071964473856475204) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528440295513) (lf 9076536757075279380502) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 96217938911367) (lf 1116987276057837612) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 882790748511567884) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130537662861443182) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 140749837729828) (lf 3293453) (lf 3293453))) (node (node (lf 12684861581) (lf 963857187447881758) (lf 12684861581) (lf 12684861581)) (node (lf 2056347) (lf 1062934734143586324) (lf 2056347) (lf 2056347)) (node (lf 15906676933) (lf 1098953083654569992) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 1153055656166457382) (lf 3178833) (lf 3178833))) (node (node (lf 100617059360903) (lf 1008923975818592300) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963909) (lf 91269867634726) (lf 13758963909) (lf 13758963909)) (node (lf 140203773452463) (lf 1153011674090078222) (lf 140203773452463) (lf 140203773452463)) (node (lf 13691486275) (lf 1153030369411907652) (lf 13691486275) (lf 13691486275))))) (node (node (node (node (lf 1204357) (lf 1116982328389730334) (lf 1153040265150922822) (lf 1204357)) (node (lf 101716168335497) (lf 9150548926545760272430) (lf 101716168335497) (lf 101716168335497)) (node (lf 963880284776317062) (lf 138001997414448) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443662517) (lf 140747018469390) (lf 16443662517) (lf 16443662517))) (node (node (lf 13490266249) (lf 109962102161480) (lf 13490266249) (lf 13490266249)) (node (lf 26941189365801) (lf 698140414741495816) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443400389) (lf 1130538759688732742) (lf 16443400389) (lf 16443400389)) (node (lf 2056435) (lf 140749837615126) (lf 2056435) (lf 2056435))) (node (node (lf 12147925139) (lf 1116998271174115392) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 1130485979371716622) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 7305586267904576503816) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 972867686445547556) (lf 3309863) (lf 3309863))) (node (node (lf 15101075613) (lf 7379517376979811090472) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 1130522263792844822) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 1153011673955860492) (lf 16577781959) (lf 16577781959)) (node (lf 3195245) (lf 118753162035248) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 1116999921246863400) (lf 140753326932048) (lf 2483101701)) (node (lf 11745452171) (lf 9150485880549023481910) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 107764488822852) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826975031351) (lf 738671708118220820) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11610988683) (lf 123159664312387) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 972862740790706184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1540279456911376406) (lf 17181925456) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 17249067257) (lf 747687701318516772) (lf 17249067257) (lf 17249067257))) (node (node (lf 100615985488019) (lf 1144031963566293078) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703145) (lf 85221681463310) (lf 106115288703145) (lf 106115288703145)) (node (lf 942115) (lf 101164196954120) (lf 942115) (lf 942115)) (node (lf 3424567) (lf 91266444820518) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414894044026257412) (lf 1144026466813460520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 882795697320525860) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040943787) (lf 7969885229540465754124) (lf 16040943787) (lf 16040943787)) (node (lf 3449251) (lf 140753863868464) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 819750800632234030) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 1117015865776078912) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514207752328) (lf 17181376667) (lf 110514207752328) (lf 110514207752328)) (node (lf 140204310323383) (lf 140747421122580) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863536651) (lf 900812294920405032) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973625493) (lf 698139315498287116) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 138005084799080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 90166933192740) (lf 3326211) (lf 3326211))) (node (node (lf 5972860937) (lf 7379481342685233922078) (lf 5972860937) (lf 5972860937)) (node (lf 1548459) (lf 1130494775867523092) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 91266445082662) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 1008911881190506540) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 1107975678689460260) (lf 565315) (lf 565315)) (node (lf 69826438324271) (lf 1153003977508569102) (lf 69826438324271) (lf 69826438324271)) (node (lf 86871888125982) (lf 1098997068683182168) (lf 86871888125982) (lf 86871888125982)))) (node (node (node (lf 13355786375) (lf 1144013272338382900) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 123159665279062) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756131000460) (lf 1107993270875504708) (lf 129756131000460) (lf 129756131000460)) (node (lf 1693419988130267224) (lf 9076545764274534137878) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1171593) (lf 95667981238318) (lf 1171593) (lf 1171593)) (node (lf 65424633159703) (lf 85221547048972) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 1108019659154571380) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 882795693897973796) (lf 3260687) (lf 3260687))) (node (node (lf 157232243326990) (lf 9150548917749667250206) (lf 157232243326990) (lf 157232243326990)) (node (lf 532541) (lf 1130538756333289492) (lf 532541) (lf 532541)) (node (lf 15369543845) (lf 1153055654153191432) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 118759604551728) (lf 3342673) (lf 3342673))) (node (node (lf 8486285992611741450374) (lf 9150395804158429397038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495621) (lf 91269867831334) (lf 13490495621) (lf 13490495621)) (node (lf 1949932) (lf 101164599607310) (lf 1949932) (lf 1949932)) (node (lf 15033663523) (lf 1107993268392165444) (lf 15033663523) (lf 15033663523))))) (node (node (node (node (lf 1204359) (lf 810740302842593320) (lf 140750776762438) (lf 1204359)) (node (lf 92919873962120) (lf 1008911881727377460) (lf 92919873962120) (lf 92919873962120)) (node (lf 1646665) (lf 138003205521456) (lf 1646665) (lf 1646665)) (node (lf 16443547829) (lf 140747018665998) (lf 16443547829) (lf 16443547829))) (node (node (lf 9597722763) (lf 1144024267454660680) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227842879528) (lf 747682759421771784) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443449493) (lf 138003205521488) (lf 16443449493) (lf 16443449493)) (node (lf 210015244697662) (lf 1153029266813255702) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12147925125) (lf 963880281889751112) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1130494775464869902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821471) (lf 738665108900970504) (lf 17248821471) (lf 17248821471)) (node (lf 3359023) (lf 1071946878650482724) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 7896071247040891846696) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 1071941933532561430) (lf 8523341871) (lf 8523341871)) (node (lf 66527500509225) (lf 891789696731316236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 17180524592) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 1098997064119681112) (lf 4630618117)) (node (lf 26941055131685) (lf 1144014369366589494) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 16845832272) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775538391) (lf 972858889278455828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10537246853) (lf 1144050655733727352) (lf 10537246853) (lf 10537246853)) (node (lf 64324987297813) (lf 1062934733338279944) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 1130533263338471512) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067201) (lf 747687703466000420) (lf 17249067201) (lf 17249067201))) (node (node (lf 118208171532423) (lf 6420223629252828135454) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992488) (lf 1071941932995690510) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990885) (lf 1098953083654111240) (lf 1990885) (lf 1990885)) (node (lf 3440955) (lf 140748628820006) (lf 3440955) (lf 3440955))) (node (node (lf 99517145063557) (lf 9150548923247225389096) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 90170356006948) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693613) (lf 972854491232206860) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 972885284000301124) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1543577607) (lf 95668451000366) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 123158994157640) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 107762542051396) (lf 15772262603) (lf 15772262603)) (node (lf 9372063017957968363702) (lf 6125057705276382412822) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961593105863866925062) (lf 1144006674798854184) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460757) (lf 738675560435449868) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882121) (lf 1071986464089030764) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 1107975676205858852) (lf 3178761) (lf 3178761))) (node (node (lf 153937533648904) (lf 819741998834958366) (lf 153937533648904) (lf 153937533648904)) (node (lf 1564843) (lf 138001058529300) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 1153030365385375752) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 8781623047872106397734) (lf 3342661) (lf 3342661))) (node (node (lf 88859811084653856798556166) (lf 1008916279237083180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 91269867372582) (lf 1663171) (lf 1663171)) (node (lf 13503584176538450182190) (lf 7231862345302922264590) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 98966986522676) (lf 17181376616) (lf 98966986522676) (lf 98966986522676)))) (node (node (node (lf 11208417415) (lf 123157516673078) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1117010363385823310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 108862053679174) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303956299961) (lf 82468741185558) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1543675923) (lf 963869286773473332) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 85221547245580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 140753998405750) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 8707755005684329529380) (lf 3408159) (lf 3408159))) (node (node (lf 10671546511) (lf 7379472340983537303592) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 747682760361295894) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 6051207673089068548108) (lf 7986815079) (lf 7986815079)) (node (lf 3277145) (lf 134152767569968) (lf 3277145) (lf 3277145))) (node (node (lf 26940786663461) (lf 9371765740242601426990) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 1071947981182058534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986913395) (lf 891813890819145742) (lf 7986913395) (lf 7986913395)) (node (lf 136350381867128) (lf 1098986069003403332) (lf 136350381867128) (lf 136350381867128)))))))
set_option maxRecDepth 524288 in
private def p36234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c328ddd1bb22ad47be20491ed81be1bd43b251eb8a0e140426851e986ca0a2a8f3c0f71bc547960ef82a32207440c38851e38a7e19728e8c3db00a647428e4c49d093e472477951e185a60d1a8efc4c7062605228eec2db068d476e1898344a3b316b42e051d7895a19828eac5490a9600ba8e9c3d905ee45a48d6918fa31e1da28e8c46d07fd473e2348510a39b0f6438991cb8f761d5c1f551c98ace3c428e3c63d0aa90c6e031919e862f0c5c18d8370a38b022c0aa8157006245ac7738e691c6e05ac16d914ea3871d1c3d947878f761e1c29c475d834e07e236ac6d50eb947063dc87aca37f1da42f087810f4146f618881f8a377063c1a251b9895a0bbc0a551b7898e42d28dac3d700720faa8d9c23906e1442e8858756a36300e48be51af833e163417b81e0a35b067c2c781e089b3136478751ab893a0fac77951a9893a3bca8d3c26d03bd469613380f0a34703f40a551a182aa39a28cfc3d90b1612bc205519d8bfe18ea8cdc52109f945be8b78718a33319a4263918ba31613f28cbc1571c6d4656097840aa3270fac8c8d0870ec5463e3c08716a31b1a2478a51838ed2460c2d0518b8a423c528c4c5910cce461e2a685f0897f130425f8510a30b46042d351838f021e4a8c0d0e90f1545fe13781dea2fb0f5c2b383eaa2f7378c8bcc17f029113663528f1489af135c27f84d8a2ef020c84f5175891213528b9c6010ae615528b8c2f722c145be3a387950b4545b620f844b0b4e1574779516b806e00cc6c751698b1612d420542cb809e009405082cb06e1459e3c086e4a2cb01cc04c43278b2e01dc20d4325864a0d74193516380ca02740085161833e454a8afc5f10d6e1ac28aec19f04da077c8adc0db22b31c5437ac7af0de9455e00b8013028945560098146a2a7160c03581e08f07180433d8662882b0f7420a42ed80fa1062174c2ed06aa0ba20a6c0830f0505260a6801f0291431632390c48c7315fc2ad85ff0b421e2c3dc87ad0c7145460d280510395453e08181208e3b1e9438e514d8b02169a8a5c22904f945262bb81d2a28f0c74189821c8933126428851458c0218828a1c601228315cc310430d8be217da183c30d060e0dc289fc3ad076207ea89ec3ab063d44ee0818146a2731d1c3ca41b3833a00f412681b2a26f047417351358b5e1742899c103013e00ba332c6950d8d198633085470cc944c60d3912f8b3207ea896c3a521251d4e3e9874586a21d4c3a2512b85fa44a63e687378f6e1cda893c5910d4a197a892c65f0cba0c7426951238916181a890c78d223f1eec3d342cb8596048288ec1a9046600ba87fc06321fd446e0108554a233163c204c3d90811445e7f186711fb144561ec806f08151ea63cf87a8a2270aac1b8466d8cda3f52888c1a70b2a1552887c7510dbd43ee21690faa21b085c2ca807503ed1c26045870922171eec37051098f1e1ca63d78728a20f16940ef91058ea21e2a3bac7810ee9440e3dc8724a1f743cc87d808aa20343a43b750ff87b2102487ec08b0ec243ee3dc86dea1f330b43358c30a1ef11142158ab0a1eb08c414546038aaa1a5c3018510a1e70f640cf87110ec20784317840aa1e30d443a487c90e751ed61c883bc8db71b6c3da50ef86ee1a6a1f4c3d707d143b61ec8404a1d71c1c874c7b90ec1439e0ce81b2a1cb0dec34d50e387ae157421b83e8a1c31bb438550df8aba10ec2d350dd8a360ed435950db87de11c286cc6950a2e196435850d7873204ac0bc50d5873a03640bd50bd872242f2007c77b0e0100160078005015d434e0d2804b0aea0b6410c81d0a1a30044367c6cf0d99433e2da8464a19b020486646fb8f6e1bea866c3dd099e165c20e50cb87661ad2864c57d0b51431e2af81b2a18b0ebc3574497892e1442854c63b0a52169a006c00d000242a2861c2b306e1430630e868ea17f0aac19050bd86ee0f0285dc4c5083942e60128146a16f1ee43c5477d82c61df285ac10302951ad634a86b4a1670f6c0d28059005d1eae24485108f3b1ee43ce46d58daa1eaa59fcb41167e1442858d0ab0f1942be2bb805907fd42b63c0875ca1571eec384470f85720d0236cc6d90e1d02a60b480a8a15315742d3908107d51dfe3cf877e8efb14441ad81708dfb1df437e50a787ba105a852c3dd0831427e1ee909ea147174c14850a18d2a07ec2ca85990d69427e2cd8418a13b16640fc509b834e07ea84cc1070289425e0818144a12b046c08a802ea12708c4148509187ba1072847c3dd211b166c20e508b834e166c0fd50898eb21bb63d786ec8f331ebc3cc50878f761d5a3c1c59b03f11de63e487788e371f0438d477d8f921ef23bdc6db0ef51ce63be87830e7142163ae87810e19420e1c090768d5f1a5435750818eae1eec3c6507f84620a3283ec5910cbd41ee3e387bca0f306a40d58370a0ef08c413150758e221ee43aa507388c21442838c357051941be1c78784a0db06e4835c38504b941a63a5872f8f821cba833c3df07c21442832c2ab20c708c41c28370a0c318341de905f8d361efc3a5478585520bf23a8c7b90e211b7636e87508d971b2c3c285388e431e94390471f8f921c7a82ec103005d416e24484a68f7f1f043df50598e92415e3e486fca0ab1f44382c7830e091f1e3e487c6a0a70e1412f43c587820f0e3e387c90e910d261e283490785) (ReplayFast.packedGroup 6 0x1692917c04d08a245928bdc7110ec207840ef840b05de09b4256917aa3f30c3c8fc520f87a60d12906c267029205cc0758de323f611fc3b286f501c1480e28b90caa39b010c8e65201a20a169a84ec1a7063a42728e2d1810b49468622e90a4a33718ec29485a0a31b069c188859903e912fe0d384bea2db1a248cd43eb87ae15741f5516b87b245b2897c59906221e0a0b7c16f1da5348e0cf81e08de31a9432e441d8d3a1982165c07f034e0c74897416f9a463c2c108816f088e1074256918d1df23b9c16592030de23afc2c181551cd202042678f130cde45ac0ab8e3721520bbc84b817302fe378c8ae8003011542a62c1819f03c21c643a387950f6642a28b5cf0b0b06084437387470f2a16a2378c6e523410b2e7738d2302de1074256918d1df20f74785844704222f045df821f034e020c0aa8e69099e0c3c789908b0afe19bc13381571c6e040c84b8173030205fc6f1805d0de2022c018916b005e05ac16582d3229d1bc678586e70dbe1d1c3dc87950de2437c06d8ef30136015c01751979e1619a43388f111e2a1804893865f1e1e1a742be85df0a4e16928c6cf0b088e08441ec858100c6102c3b487610f021ee43c986df211a4714788517f82d60482846c55b0ce2453220ecf0b1a4605bc223821122fe3b9c846920302aa39a404086e51d7e160c20e87190e8e1e540ab8e37216a0c4c789866f21be169c77990bb8ab6128478846e5834e480220ecf0b0b060f7410886e521761072846d17f07ba087c041908ca2ff348c0b784dd1df2116c773917f043e3c2c1088447135212bc78984b11cd20c4c26e814909c626b44d581830cfe148a8bfd19702aa39a403f830f216945b6258840a82df3c240b7918d1dcd42ee2cd85931d7e3c3c0fdc19f22fd05be0b78f091a463c2c0fd843f1de642ec262920ea1773c240fd841f23151b96785808300fa3afc8de8de283f705bc7848d230dca38dc0fd84c5241907ee6918f0903f605bc3728e371dce480c01a8f0b04220544734918b22da3c4c85d808aa407018490181a71d7d42ee85d86e6a2db02042cb91db06260f341a1814b0f06041c17550bb8e8e1e5491746e582de3c240fd8d231e16084477386e5098613147898e690afe017c91c89ad217645b291ccf0b0cd63c4478a923785b60f4c1a346e59e123b9c0b781fb1a463c2c10886e51cd20204081814b05de0c3c1898ebf1e26067c2c1806103c21c643a38795245e26b424f92358cd63c42917cf0b042248ba372cf0b0422017c91d8ebf0dca165c2c9849f1e263c3c788866b22e2441486446e59e16084491a86e5011542ee921844b1de51b9678585830dca1e0438b91ab217548ce22590a4a407018402f8ebf1cd24806187814ca37b160c8d351ab80fa4242395c55d098315f42d2416f9e12348c78582111df210cc0b78ee70d021a1c7898f1124021e4c3c086e5098219a439550bba34e378a395c0631e1610cc108849d23923bcc921914c82df348c77c80631e1610cc2c083d903f608440b78ebf1dce1cac256840b0ed21e0438b920323591cae7738ef91e16348c21981fb042246ac73490bb1c6e00d48c584570e563c4c8de920109363c42900c55b0cd645328dec0631e1610cc920472ba402476a0b7cef91a46018c78584330b020f640fd8211034e3b9c0b784ad08161da43c0872b237a39a403f830f068a07cc1dc8267054546f677c8d2300c605bc0a88e3709d648ca25fc599237905be7738ef91a4646ac73484bf02de115a8d5cd2302a238dc85dd237231507ee112918d03f513069258e3683f7087c91c8e6900fe07ec1ee859b217507ee11292391cd2087c6918ef9097e115c275816f897e018c7858433061e01fc0d38bc1177e052c0a48025002e040c08381731c6e492c37386df030205fc3a387b91bc61dac37891fb1e1e16540fd82670506036c1b8809d079a363c1a0816f20c60fbc06844bf80c63c2c219858107b20c3c03f81a7248e12b420587610f721b7c9258e37020613040318bc1177e12fc83391ab006245ac051802ea497018c78584330422492601a808aa48f13f4922c191029146668cc8f12a4733c2c10f8d230422017c91c80830b36429420f844b1de6157491d84c31e2615fc2d2924380723c2c920c211247f1e4c91ec7810dca022a91dc083211d48e669181511c6e017c9199237893a115a919d18b246648d601c91a8a4673c2c77c858107b210cc256840b0ec21ee436f92318422022a8d5cf0b0b020f64219918b095a46ac205522f9e16112c779855d245b107c2bf85a4a2731b9c89c85a4a45744e437352298dca0a7c3c0872aa44f1c6429c87470f11488e1ee9222a44b0f7404084cf0835488e20f84189e1b3c346c747978f761e5a910c18b229d487e2b38610a43b013404c521b8f721bc290cc24b0ac6476290bd103053d4856133829ea427067c8d681df05de099c0a29211804a03c2907c49d1c6e48360a88e68a3cb067c8f2520b80920262904c7190e8e1e8a903c17f028d1cee3e4873b06a1481620f8098a4070bbc1a2920187a63c528d3c19f040a469a8ffc08b0b1e0f6437386e50e8e1e043b58717081604bc8d651fd8c0219728d5c7630f761d5c8e491aaa3f7161c23f8408a3f3054c73451f7834e05328fad15901bd470e31d91c30e3147ce1c0825ca3e3193426b4f0d8496)) (q (ReplayFast.packedGroup 6 0x1c9220bc1a7029203ac0f944058b020f648c28404859f1224268414d82de053416786690a523c242278718859f05bc0a682cf0a6a3b9a167cebf1e164944785816f082e1134779844f1e12107c75f8583033e437c3c6878b0f761ee43ab8711059e000401f81df1b1e3b4c13680f31bc5105e75f83dd02de05340398f0b082e106426284c9099614ec2c98f091e1e49443668725a48e378a38cc4c523151b360b78f0b0b06067c1ee8bbf1782019c13c81df0e321c443a387b90f2a1c9486f8ef3009a0ffc2888ed308d2119c786829e8a6b085c3724529829a3c2c33786711dce3c4c788849f899e165c1898782859f0fac78541e18b06067c90081e084cb0b3c1b8414d829a3b9a130c26106ae09920a6c16f093e01d40a68f090a6a14a40fc453582de0534784849f00ea39a40368ef90a53166c22790a4829b05bc734814d00ca479a0a6c16f093e085c03a8e6903f2054c71b920b083e11340a644d9889a429224fce6902de3c2c75f819f0b0601ac0fc8077093e3c2476982070a6a454c38c87470f2a1ecc36684d90a511b36785820703f2160c0b7841f089a3bcc29bc55d0b4914d6785816f00d607e403b8ed3040e127c7848583033e0bbc17b8f130b2e491c6f1826d03be1c643a387950f4642942cb816f1e16107c226919721be3bca294d0a51e16165c789866f0c7614a42d1449f82de479c0b78f0b00d607e420e8f130b060bdc769820722c21c643a387950f6614dc883866b1e2214d438987bb0d9a1eb424f8e36a20f49742d18f0a8f5b05bc0cf80ff01f247e46c745359e160f5c29a8ef30c76126c91a453782de113c03b83dd095a105a26cc3dd220e05ba0a6cf0b1de615741eb81f9034e05bc7738217029a0bbc26c8f091cd2496c78984b30cde15fc07c8d8f01ee00fc6f1809d22c604942d0878d0f161eec3dc86cd0f5a004429b863aa2c705bc0fc80771dce085c07c8d8f01ee378c04e803f1e1615741eb81a70b3607dc13380db23961bca883c4ad09660c9c78950f380ee429278ac04307d513660b781f91e16497420e8f130afe3c5478784d91d7e3b4c85dc207220d3c5622786cf80ee14ce2c990a489b3113c03b909e883b113c1ee84c3064d07e67858ef90d9e14cc0fc841f085e10947848ef309363c44335919883f314cc36786691df205bc7858ee703f23c2433786711e263c4478a925b0626180420e8ebe83f33b4c367925d1e163be42c084d91e2607e475f820721e61ee43c585a483f314cc3678ee7236e38dc785866b1e22126c779804324ba3be41ec919303f1136692e8ee70a661b3c3348f0b1df216040b7925b098e0c4c75f8661040e441c26c45338d9e19a47858ef90b020f640b78e69217638dc07f81531dce3c2429984250b3e3bcc24d8f110cd63c4c78a925b1d7e067c07b80f91bc6363c01d91630da63b4c3c08717249514ce2998ed28f43464420445339cd242ec71b81531e12497477380ff0d9e19a47858ef90b020f640b78bc1177e45ec75f81f924b6085c3b187691e261eec3c0866b0d9a1e8478a8f1107a6126c1a38ef305aa010c8938f0f01ee03e46f18d8f22c611fc13885330bc142ee7698ef91e1642ec217842523523c2285dce691e1642ec75f919522f73be478582070b020f6492187470e3246b4097840b0ed21e043c99254a1771b3c773866902de085c92d92391e2542de2c091b9216e4532367cf0b1df21b3c784842f21761604769820722f61ee43c585a8a2f71b3c78490bb1e163b4c10391c91cd23be4217819f0b020f648bd51c99e163be43678f09085e42ec0a987611c6e46562ad855d1e22128477946cf9da647243678e368f4f15bc8e846cfa32a05bc7858ef9084a3bcc36790bb040e126c7888ee724ba067c2c083d901f203dc6c78de300760274136915d03be05cc38991df0f763c4c36685ff0022043c3d346cfa1763c2c103819f1df216041ec816f1cd203fc07b80f91bc6363c136803b03be458c3678712a3f300ec8b151c99e163be48ca842523514656769816f24ba42ec0cf8f0b1df21604103914d0f161ee438881df04da479a3b0c19f0b020f648a6878b0f721c443b0919503c141961d59064a1773c2c77c816f1d7e01d485d841f084a3bcc0268099042e3b9a3d3c7a70c2142ee75f91f91c6e3b9c0fc87690f021e4c8e4816f00ea085c9058f0b08a63be42c090bb0b4147260fc87690f021e4c7858ef90b0247242d05127842e01d40d3910d0b2a0a0c1439126a3c30f3c8f0520d8206494a8fcc16f1d7e3c2c77c85811dce085c0fc87690f021e4c9068f0923f23c541e983450d0a3c442ad85a0a41b3c2c92e85a083f305bc92d8f13042e01d40d38f0b1df216041ec840b22d212b4734830f03f207cc2ca920d1e1d4976785855b0aba3c4424d8ef2a4973c2c8b082ef2495496e03a8217097d4956785858124a949663a38718a4af1a943305255840e16928dbc16f1e1601cc24f8f110cd63c4c18991b6a373067c1ec87110ec207848dc840aa4a70c740a55251840e3b4a927c5210bf949362308472a24f07e42efc30506e1107678591271e1e3b4c0cf858107b2081c137910703be149c38c87470ed61e8c20585df095a1072925c19f03be099c1378f0f0b221a948c39126a48f03dc0b746f18b221bc2921cf0b0b021e542d25107833e09bc8835241a20a) (q (ReplayFast.packedGroup 6 0x44fe032913f22934494761513fa23204d406e50fb9dfa3af47688d8d0b06423604e920c9cbf399c23d8e5e9e433b540a98e309dcf26a40968942864f09b40ef4011829a00441938dd900ea3b4c8ac4327800a00446e98ee7029a45646f3913f00ee0c9c2c1804d093637b404c8deb05ee19ac0fe855b22de4582008c01100ea3b4c0a6908d009a026410b915d02993c262c7826d1e113bce1a98328826747d406f4011a3523b9c002814d211a46640329235033e48e479080f9244a45248cb809d04da0f6423d80df0dea1d9438a840d03c604cc008803b093a3bca790d239029a3b9c846849b1e4200148cc806501f248948a4809d04da48340ef847b0ea23bf43c5855b0b4619a487d84fca473160c2c78efca46b3af42158ec29e433c842158f02a44b364c2158d8ca41b09b47874ee7829a46a47735201a30216aa72fce5f00ce399c7358e61040e42ea8fdcee91d72081c76651f98a4a0fa28fac6f50021464601f858121c6464420551e7894a399628384708f4300fc87185810f4135fe6bf8e6b1cce39942c0847b00d200fc3d090e2a3a711ec2588a62a3a312c42598f04a3971d043ac51c987fe15cc25351bd8f1616ae2d585250b5146e607f803b013a43428dbc78b0b4146b623e847b1e0146a603b90a6a34f146c0c451a388c202a25ddcbbb177a14428ccce6b0856399a8cac365065142a63698716923b421c1f3418187d2149420440058302005c039814d232a052c177891d000a0c3c6ee847b1dc90016023804d006205340028de71bc2377c6ec90e30eaa1d446c782071bb5001623d8efd1b1a3bc475e809d07ae438c0cf80670eaa1d6436486ed000924760398181002e051c0a6804d2152062c48e40dd80d239a43b286f501ba038404e826d1b0d465e77e8ebd040e3b42854c0732151465603990a6a28f420429b50c7a20a14da854d0a7211b431c77e84371de10606039809900e6429c0a6908d01f2060410b8ddd1dd23b94717c0690493160423d9122830307f4091821d1c5e092423d90a91bca06042908dee830313f453383350d021a2451a81491bda18dc0c081830d6229ba854cdd91bce106410e81fd228e06440a482ef062637b433784af2151451e53384af1bda451c0a4919383162482124cefd1bc23af47688d8d0b06019c1369169013a479438a87c107261ca40bc829f20ae09248c7c749077d462e05184690f29461629b855d008645ee3c690d9a10e0fa2846c1fd00e6429c0a68ee722b245748a4821701f2436423d8efd1d7a363421b91690b06027477887510f82126c3c581731e06477c2ad91531e0938be0fe908d22f63adc8c291191c5e0bbc85a518588320f646ed8eb71b0e067c3d19119013a00ec3b582ef23461b5a86cd1592292423421584191d8643646c9517ba2f637846ec91210f4545ee242876f0ea243a48bd8efd0f463b0a8bdd1691d7a10648b9c581081145a6033826d0b06077a3bac7750f25458e2c9841aa2bb3ba42158ee4a2b3379c2158de0a2a719ac2d151499da210ac76b513f9bce10dc6ef51258b02448e2049121a202121288cc7a3221b463c6c751078a423b8287dc5211e0d437623d90d984da02742c78f0ea11b37846c6809d1d7a3b441368067211a037c08186f502961c5417781daa19f1a4c3008690a18f10ac2108ef6a177163c1368f0d9e1a1e8a857c78f0e821202850c56f07fd427601d90d0a11b3b446f08ebd1c6a36340cf826d00ce00ec04e80df0de61bd438a81db03be0bbc297814b01fa4342845d1210c213c5605a802e9c5f10647188dd11c5e3c4e734858f04da3c32788c2ef0ccd37a623d84791bd13c3e06f915903bd3b9e7738efb08563c5a786c76b24b2077a785c59503ed3c268fa81e29df30bbc0a44ef39c7210ac71a4ee7888210a477e4ed38b36106a75fc58d21f51f262cc9124882f01fc20b47c180ce45723ddc583217518e633586388f73069c85047b780fe48323d8c42f21191ebe02e91bc8f4b01848d3479f87b645ca3c4c06f23a51e061ec91688cdb19ac3364773833a431a0d8c19d036106de0ce81b6836b06740da43e587ae0f921f3c3d707cd0fb61eb83ec83c7067c0f141db833e076a205c3d90815077e0cf81de83bb067c0ee440787b2101a206c3d908191d1e21d8f148daf1d1c36b46e78e8e1b9a369c7810da51da63c087688ddf1e04377476d8f4a1db2398c7b70e611b463e086d08e671f2439947438f3e1ec23a0c7af0ee51bae3dd86ea8d931ee436445398f1214e21a8c74306a11cfe39f83508e7b1d041a846d18e7a0d42008c6d100211b2636480108da71b4c00846d78dae0042734c58f00de11ec2044e378b2610526f1c06923f5363e03791ac864f0f74193431b88620c6a176c3dd05d92f060d3913e977f06948a447b3834e44323d6c697224506ce2b281b28f4701bc88c479587be433a085c1670215181e34b8606847706a411d46ad8d2a1ab2358c6950d611ace34a86b283ef069c0fb41f5834e07d2232c3df08c905c60b1817083a706940e941d1834a07420e6c1a50399073e0d281ce83e7069c0f9441b87ba106a15bc1ab056d072e0d281ca831305940c443ff87b60ffa3abc07f21391c962cb92248e330ebc86c47118d2a4372366c083211514a61ed90ae883301a40378dd883f30d941af8320829b053477c81f900d2) (ReplayFast.packedGroup 6 0x449c0a98dd105a60f341a3866909cd209637b8ddc81bb053400280110dee397c6f082551ba601b420f84511bce377c6ee925b1bda12d48c880dc84ab1bdc008916d0eae37b472f8de1029a001412a8de5095e162c03a841f1bce19bc4128de921da29fc87485fb0f1637742d086850ab637aa12ac075083e11446f38ddf04aa37a4412c5950eba0c3c6ee425581f242246bd40a184aa16cc05046f7829a001420f86f7104a11447178ef700d211ec71a80f91b25399e1d183d49c6b00fc0c0c4810ee21dbc84390e90301209637b8069029a11ec0088075000a107c4128f171dae025c07c8d93013a376478f859503ee1d7413380df0dea1d94203919f09623c8c18e8e6a9bb301a46f1827123d9209637b814d08f601a4002841f22491ece15582e28e8716640fb46f7802201d4002841f029a1bdc26e844f1de2209407c8d8d22de1d643a08ed11dea120477f8ec30be63c1a37bc01100ea001420f814d211e085c92d8e5f1dfa3bec2298f050afe19bc37b8ec30b2a1d74177830f1cce47440a98e3509423c0c2ad85ff0b4218ec3a187908def004407c8d8d013a496c782866f1da20534002841f0dee3c041388dd909011bde92d8f050cde15fc10b80750b2a1ecc3ae826705de0c3c733806523a2037c37b921b0e861e2c8cd509d85661eb2847ce5f1dc93c8611c85549df342042d54ec3a11e46b275ec78d0b413aee18781489cd343a486345e184e2178272fc01100ea423a6ecc57d0ede1d043ce878f0bc2149c2d04d8585aa0f3c1a3489b8b6e0286050823a904b3bf42278f168f431d1c2d4d0810b4100460088dd9029a001444d8de10b1e376c20f85a91bca11446f387a11bbd16a60088dd9029a00148b6889b1bc210646ed8de7083e081c6c28de9104a081c2c785a90f1637bc2c7875121d2348c0ef919f05de099c6f686a5231136163d1911921d20bbc3c58def0b563774334920e904b19a43378671104a37b244dcddb083e11346f38ddf0b061e8610385370f1a421c8b780dd81f235ea008c005083e0534008847b00d203748a440e18c3a128a06ec005083e00440a68e690ed649643b286f50b1e01a423d840101ba09b407081e30f4204ac72f40dd800a107c008814d00d211ec06e8ed508a203e444d40dd800a107c008814d1dae100406e8e5f09ba114c6c286711dba12847904d85883e39a4034858f08f63b8420f90e90f1648d476c87650dea03e46c3809d01be09e42f98eda81bb39a43b1819f00d211ec1ec807301f203746c38173013a44ec0a38e3101fa42723d0cef901c10046002841f029a004475e8077089a1e8476180f91d763614844c4811e53472c8b74f1ba10e0f9277ac563013a00fc1258d8b816242241f44011829a00148b680111b153b1e1368067227d362e768826d00ce107c77e919724723ca48b491e50cd21d441dc878b0b4a14dc2ad8ef11e063b943378347068a3b1c16d83131c6a054c72f401180ce107c227844d01f200446c88f171daa3c6c04e8583040e4832008c07700ce491c00885831c66081c77a9169241a1d4404e878b0a6e362a008c26d00ce00446c9913f813a44fa923ced71d9e361c2c1916f0eb21d049238ef50901491e76b9243a2de421c3c6855d0b413be60b98ef903c53ca68cb8f289c67081c7194f299da238cc77e4f1b9df601dc78d4ef580ee3ca2778cef5089e3bc277acefb089a3bd2794c47d0022424433785970b263ca251dc3af06e125be4b7812b1475460e2ac9182a46b15642d0522580e644ea8fac59321213c6e23e90910b263c6a8cec2db094545b604b80049e27019c7894ef188a23bc28aec67f24ad431e3c585369d8f019c7828f131dbd38e686391689c6745a43a891bc9aff180433c86f0904b37ac8ae8dee8f4311f484885931d8d03562d7879e802311f484885931e3d00160a680050022035403a8ed30f42374c6f08825013201340238ddf1af6379c0369191096a37b425f8ddc904b085c6ee47a181aa01d47698011000a05346bf8065233a0264018804d008e0124412847b0f4238cc8b691251e4938ce71991f51e2e054c71c51f58b0210243b18ee3a10e0faa719ce3302a63bd23d0cee91b121e84771489b9dae3b3c3d08d86904b019477e8ef11b1a38d41eb916f013a03fc3aa875924361b24376889b104a02c409680db052e3b428cec14d000a004406a8d7f00ca01d476982171dca11ec8928ee8a333045c085516f807e438a8aec6010de135fe03a8ed322ba026402680471afd457610b8e62a2b3049406d513f81be486c3b7848081ab004400280d51ba637646f3806b0b06376c10391a91bc244fc4d48ee7025e12c40c88d231bca13f43a88669237944fe06a8dd9043a00146e980111bce376c103814d235237842c1806b01f235ec89f84b102a6102c8c88dd121d2377c250878b0f6237aa89fcde522da37ba87dc12f081503560088005029a46a487d8e5f01f2035423d8efd1d7a3b446c691970b0602744d4812d0f81035672f8065134e465c8fd914907b201940cf92391cd203743b187670ed604ac092812d0e8649640f1826d01aa3b5c6c390d1232200ec7678e3109423b7489f8671093a3b5289fca691dc219fc8ce8edea1f746a40088005029a07f487d847b1dfa3af476891690e2a44863a08486a1f7397c03281fd01f243ec89f9121080d)))) (q (q (ReplayFast.packedGroup 6 0x397404e83d7087e157407f808b0dc2459c86887930a621692371c03113ba35d4108855f215e4084852841f0dc5095e7f089dd1aea084402e904b2042429420f82571e4e00dc2af86e381161b84371916721561ca43c981b5054616ac15c83b90cd20d1a12bc9dd1aea095c1688dcf0396499411e9228a4d71ca414f504b93ba35d402e90af1e4e095c8258dcea15f160421990ae84770c141848de70b2a27746ba805d03ee00740098083204210cc2c0823b1e4e42be01b82518abe44e211dcce719ca08ec8258dcf04ae0942825c58113ba35d4219803321fe11ec81a423b8396073c168853d04760dc26f3d04b1d8641248578dcf24be379c7938fb124d3157c2be8d8b1e3d4996019805d0115379e6f386df0ea2412c76189dd1aea49947b4806103f63ec2932cde722ce1e4c92f904b209215f476185370b4a400c2ab855b00b241347f082d904260742931c2130dc9379e6f38eb324be42bc6e7904b209215f476189dd1aea498c02d806100ba018c7b48e21204240d406e900324ce41140bf9264a4cf13142258ed2a4cb27746ba81571cba3f841879096a4c7497c4ee8d75215e373c0198ec30115379e92f89dd1aea42bc6e780331d86017c04589dd1aea47948b3879324be412c824857d1d86169429b8de6a4c300cc2be9139a272022a92fd04924bb277492e8d74a15f41244ee8d75215e49762229034a4af3b0c4ee808b1ae947960aa9044a15f42bc76189dd1aea03d4710805d011603d4710904b209215f476186df22ce1e743c98fb10b4a149c8f285e0a32f27746ba8151232d49561098fe0a4a709e46e8425184a20dc2919d233208942be8259035215e11f407a8e20a15f41244ee8d750072400c01a8e5d094241342ad904b0afa3b0c85785a4a4a305ac081924b85ae0482923c4a1208a1ec4826523982ae3972863c57d08f2431a907c5691e3d37964ee8d75088610e46f2904483f716240fd520586520d028f2c47d206947464ee8d75087240d28e5c2d703a147162b583e8a28f161c0199146a35b0aac191519b87d21d7c373808aa32f05fc759516d811645ae88781dea293161c8a3c47921fd44fe0ab9044a24b0544759512393ba35d40a88fe105ae3972884c59b03ed437621690349e0708147d84ec393ba35d47d882112091095e168825693bb03e44ee809713ba07f47f082171ed23ec47818eb300d641242c182191e4e373c01e82450ee61c1c3a883271c4201c40ef826f209642ac3c68ec30a66408481a8ec7885616924eed0351b9e277476390dd2212026420f844f08a2408480190490b020372884cec71b9e3ec4026804b1e4e098489150dd9f62016c03b807500e240847b490dd1c413b1e7d889dd1d8e0134228809900ea3da410390489d8f3ec46e78f031d66400c1eb803f221203dc710809d00ca449403b807520423da4210847b1d8d44967818eb31b9e3ec490580991cba012c07f8f27033a091436486e9016144264ee8fb1083e113c810904900da081c0c08f6908f211ec03a904b04aa3882781cdcf1fc227747d88073221248bc8018f03083e113c8109035209216048b7875901ba1d0410384811ed211e423d830f20961bdc7104f039b9e2774884922f1f6245940258f2704c23c0c891c24508ee2602884cfe113ba3ec40fe8219042e3c9c8248f690abe09142c18f1f0e1642ac394878d206a169414f841f085609bc810904b098a38da863d1c508114236033908c9e3f00f412290e69e1b13148d44ec393ba15746f3c55b2006126c8264dd385560eac19149dd9fc2379c82289dd1e4e3c346e98f6905ae14d47614de1853e44242d54dd39bce431c22690491e3e37846e94f0d9bce01dc4ee8f271e1a012c0e8853b2122431c22685750912128a88cc53b2149431e6f380771e1a2774793908f80960262844c38520ed3c8e06484769e3f379c03b8f0d13ba3c9c02592049e1b277479382191fc138e603a80989bcf408482280f71c4240d403484291c71362e855878d0b49277607b90351f6227747598f031c42362c0398de700ce01a47b490210b3613626f3c0731e1a3c7c23d847d1bce408278fd049208a3ec42209125090a40843b7875122d23da429a8fe093bb03e44ee4f0d883e11348108e39849241224eece211b1606b48228fb11b9e09841228f0d1c7240d44ee8077009a41147d88fe10942413404c821720923da422086711c65277609190452042135c258842913b93c367d88dcf048a06b413081231b16411422680972042135c82484b1041a26126c5d003008a15ac8228fb101ee03e471090351b9e10d4122809d1b153c16037858f03f53c0e10690489e03019c136858323c9095e12b81ca9bc3107c7d8844d2006412481a82071bc13bee258842908153bc602582609d8738e47594e6b8eba07dc0e89065039d397e2bb81d09c73054c72e4ded86be098a6f5c577039d37a602581ca9bcf14cc8254de5893a400a6f0c58301e603746e74dd3a006374c7108ddd1f61377e02283e89bbb160c71c4dd3840e3ec26e8c5830412077a6c9c58f00de09bc23c8f0c9af717342fb48258b0210ac89146f78512165484d425585123c2a06ed14722dd0046036916a800b1bdc0088005083e053472f8de104aa374c036809701ba3794258882524b637b43c087650ece1d043bf8d7b1bd212126bdcb1b1632) (ReplayFast.packedGroup 6 0xa2a93ac62b0d3d49ce06c817ca4e30974937c57103a11e0e2c88782a4bf1224269525d80f600ba92bc219211d49562e680c904c549461d0869f248f41540bd523d8b2e1052911c5db0d41479633a86db0f99465e20184baa24b18dc34f505d873618b434f504d81d60a42824c59721e541162ba81cca06b1194288502180ae42827f0c05503953ec6091862306453da60f2828a9e4f07340e5853b002607da761c081214d3ace2b58f1e9cbb012c0e74de780f241726e7c103216535d62c781de93bb1c2478f479584ce0bbc39cc4ad240d035e4ee8d75208a3c9c06b805f00c2018c7598f692042498c7f040d7a32e40843ca8e5d1bce164c06b807d13ba35d484890350f2a1ce472e479593ba35d48cb90210f2a3ec46e780332092379c2c980d700fa488c761808b2007459c3c985aa9f63411479380551bce035c03e8e2107ba06944ee8d75013e00bc0818eb31f62400c22591e49f6341147938055034a0f7406b807d013e00bc0818eb31bce41242c9922313ba35d401c855d224a459c3c9923c8f2b19a47f090451e4e015482491972042379c2c980d700fa488c3ca8ec313ba35d410982d71ed23ec42c1904d0f161e3c3c987510e52459c69182ef06820ee492b8039248d41368248795208a3c9c1098f690b06465c81090491bce164c06b807d24463b0c29b85a52006156c250904ca48f400c5df823d0549041608282b6a47b411479390491bce164c06b807d24461e5476185a70b0649547b4519793ba35d491e8039006a400c72e9247209216044ee8d75086648f401c9003006a3974928840b0f161d448cb5247a48e4122928d0490ed21e4c923cec3093a491a91ec9dd1aea4124219858124ae1b7c3a890e9232e102a909c6690b55484603d86f6a40f05fc03c9211029d474603c9206a32f12b48228f270f2a47449098eb324aa3b0c06b8f691b1e0bbc0a490b5232d484e3ca8ec3025e3f846c782131ed1474676180d700f601e47b48eb3025e363a8e6c55f006e1b8436f90ab0ea21dcc0da8dd106f208a439e5197a32e3972827c0370e12339a822c9dd1aea413c8108063208a4122827c0d7209e03d46e751259d8627746ba805f0115413e8248de70b26035c03e922313ba35d401b81ad0f2a3b0c7d88ce7044a087c38686f722ce0c3c045805f1d651cf62c180611ba21cf469147958f2a3ec239ec2a9072e09f4390873c8f2b497c4ee8d751bce035c11d8f6900c23b0c3ca8f27006e022c37090ab209e373c6739048a247160c86ec55f0b49413e07a80d6a08b3b0c8574e2180fa14ca3cacde713ba35d47108795083e14cc86e90208f2b38846f387952042164c299909109d6413c72e8287209a27746ba8de701ae08ec7b490490ab6160c02a8ec3208a19c42d3878d210e46c4801857703a20b5c7f0504f9c421e548108de70b2642444ee8d7502ae411481ac4c522491e563ca90489e0705fc0a747959fc2379c06b823b1ed2163c71089dd1aea0184761879522460b5c7598e5d232e484c4ee8d75006a379c06b823b1ed201847618de5a47a1c5a3cacde701ae08ec7b4858f13ba35d40308ec31bca3acc3ca8e5d232e055c8228f03209a15d434381d10686016417790031a4615748e64f039d66379c06b823b1ed2163c4ee8d7500c23b0c2ad8f0303a201648ab900305de47346914f038b1e3b0c2bb918520051e5671081a501ae0154081879503a2072c2a0802f223a027c1314de593ba35d46f380d704763da40308ec302a2397402a8de49c4327746ba8de701ae08ec7b480611d86004c03e807920423acc82484331fc2448c6f2c1d10aae1d84334834707a6413a12ac03907d508ee03d825481af3c0c6f289dd1aea388402e80d7200600e404586df0ea208ec7b490351bca27746ba8e2100ba035c801803901161b8484391f8a06b0c9c7d84de581ae474480140d781ae3c0c6f2849d20893c0e11d8f6913ba3c0c6ba4de581ae40d46f2926f24ba373c06b805713ba35d4710805d0116055401b8eb31fc24944793526f84763da44ee8d751c421b7c3a890490f5e3ec292ec0d704763da471089dd1aea41241048583094241342ad925d208a111c33892652456169a92ec49d01ad44fe02881ce81af035c72e4739a08a27740ab8d7481af27746ba80d7227d09de38781b481af27746ba81511c4241244ee8d75006a017411d8f690412497404586df0ea237440cf858309ba348c13b80d72042379c2c98eb301020406262909081af00d402e808b0dbe43a437083d921fe102c06b90d101fe040417e8739097149b61dc8340a47315ac6ef523380a203ea86cc57700b239aa825c07f061e1d723cac05505ba072c1c4914e850f01542ba82e103a108ee4ee8d751c42017411d81fd20921e5481090af050d1e563ca8de70b2a020c91987951bce1654041922303fa27746ba904b22ce1e4c2d58671209a128491c504b83fa27746ba808b006e0a1a673c55f1e3d1e560fe89dd1aea400c21f80390aba466a371d0d90dc10a1e92a8f2684af028c3ca423b9c423ec482489dd1aea08446f3859500ba339c6728fe1047607d48fb875d050e0a0c810801f002642bc793904b06e20b2415b853f03a108ee7f089dd1aea08446f3859500ba339c672830f06120c14759823b04ce0a0c0f7837104ae00c43718f2700a2016402a8dcf2006)) (q (ReplayFast.packedGroup 6 0x126c61582eb057e273a982c15117054b960268aa300ae4c145ac41cd85422b9c61281c306b20dac131850f07c6158c23a92e5049a2ebc025805515462d640e6930582ae30720e6c05500962a8c1f180310a164c1498c83e90eaa1d4498d81cd263b15d4254531b80aa2d640258aa302ce05940fe8151170630348ab814704260bbc2628bdf1b1e3052982c04b15464c1498cc43f18414c160b1891b00aa2d640258aa302ce058c0b28151170630348ab8147065613bc0cd52e58a1e0f8c23a835906d6098c47342a18542070c9828abf00962f2c9728c6b160600c498c9315199a10dc6525319841a333298aceb326231c3485691c4a60b0a840e192e518d62c0c0189305179601545b78ccd042210fc98a9311262e337a988d2e905124c445fd53178afa461298ac2a103864b9463580311606333421f82110aba2cec3719264a60b33341058eb30e1a459c21f9265011649a459d806119be4ba41448bfaa5cb00c402c804d00ae4b945e58abf16de082c0ab8cbd02a22e7466687730e0e1d440b3816522ae051c62382ef098a0c3c6458d8f17f50a860e182a1260a142c989c04d00921292982c2a1038617dc989930526294c3e04e80b0a60b2adc125835906d6098c2878473156603ec982930f07c61172987c3f715554c164ec8e2108522aba150c35906d6098c0e185f726264c5412580310a1e4c3c2398ab301f60a849828aab262e27647108aaf08562aea98bc56508962aec557820d0b023b1c85881b28543092c0b2816302d2158c98b841f07d21d6439480f104ce0a841dc84f503354c5e4ec8e2108422aba987d3150a1e013423a930ea62b00c4546804d00962bbc9728adf15fe08343b9870d215a438c57b53138bee4c4c98c8af30b26070c0b38169262a42cc02a90a52596424298ad313010e070c01892e515be15941059315262d4c6698981c3006244e457f5317a5ca439c56f513980c6156410884330b0244e298ac70b0e520a7c13392e901f54c4e287847306b20dac131930ea62301842c1916ca61f092c473530d883e11147108c8691cf058c473530b8a1612a2984c16902ca0a2407852f1810e03ea3cdd2f10f354c1e07b8290a60b4c1402c804d15354c16555804b176d49ae935870aa6072d840a88b8b186e4c061879156a5ff0c3c0a252fd84e20a7a881c26f0b12018414f910303bd4bee045922b0a6d4b9697d92e516054bee122824b17954be61378b3ea5d305a40b280f083870d641b582630a1e070c6128ae725d211cc5d7824d10914ba65738c2506b20dac131850f02ce05a40d290b3234a00bc23a8c1103fa0f742b1803f182a4be444a83e9012e1d7c55186e725d14be62128c20a5e72f9c1368b26a34b059c0b492f2838746941ac836b04c6143c0b381690386091c1258adf034a42cc017847515de0f742a08af3039e2bdc2108895012e115a8b6c16902ca03c4133916ca5e7073c0d28541005d070e1ac836b04c6070c287847510914b9e1c983be9093059c0b48847109200ba0e1c35906d6098c973816702d20f6c859802f25e64bd440d8097103615442a5855302ce05a40e152f7a5ee07fc1058a9ea5ef2eac1028a9aa5eb4bd4106820717554bd65e381ff17ed4bce0b4816707b600bc2a1850f25ed46961ac836b04c64b9c287816702d22c0c5fd91a5005e06942a18bcb048a07fc40d92f318d64bd497bc47307fd4bd62a8854b0aa6059c0b4809703854bce1ac836b04c606945e58b03048a143c1f18475108d4bb604b821ea34b0d641b5826325ce2fec581816902ca0f6c1ee8c6b191600fc2c7806f25da2f2c122856b03fe439c8d28706a5db15040e792ed199946963a8832703be469459d52ed83fa2fec1ee8c8b07b631ac01f84250aba4bb4978d0ad07d14bb62c787931d8e3292973c50f02ce05a40d3802f07b6150423a92e716064bb45e581cf25df084c62352ed848a2122974c06301154b9e28783db08ea4ba497352eb841a362c3b952e98a1e0f6c23a824710914b9e2a092e704962122973cadf039e084c575483d82ce05a441e883b005d4b961238ade82ef04b40bb52e383d6088a970c2d90399070e10f81a5005e070c2aa52df8bd2429296ec5c30b92155296dc56f0ada128a96cc1e90b394b5e1c782f9077e4b5639b874ca5a71a642da8510a5a306a40d3828aa59f04e409f802ea59b122426d52cb891213ac25252c9846e0a42963c171094211da962c5070a021352961cff31ac6109c80452c183ca0a3a95fc53b0a8a17442fb52bd893a11c295dc57503a54ae632282938a2e1ac2147c29306be0a3a95bc1e506494ad635e92b38bd64ab2958c1e5255f07e414652ad87661aca7bfcf7f208a3b320fac59903e94aae248810aa55301ec0f952a787421a82952c379035e0b1a951c571039d4a8616d86208ea718b415487530d3d08fe11f82c0a53f1a8c93ed05502f9428e06c927c8e47034c851427d8e4609f294ec07f03e54a6e2b881cca5331b4439a82f88e471c14391529783ca0a3294ac2a905854a4e1a7823f05854a4635b85eb21894a3e0f7913ca51b172c2e28554a5170e5434f5289818202dc01752878372086a942c50108e54a0e311928182460c9293fc50708e544a6894869e85f7075417d527d873204d4317817d05fa49ee39b8700a4f312340854f3784023cda93bc1ef01d2) (q (ReplayFast.packedGroup 6 0x84421f84450866317c64e8af71952053463f83db048a339c3858729053e09bc5f781a724ce00bc5c9805702a22d9a5bdccc10e56318a5a7c26725d11bde71080fa84ab02545a7821104aa05a40b28ba700662dec5c586f70b02018c85790ff029a11e423d8bcf163245b4078828917551bde108850f0a0a142c5dd904f24d2018402e805f191e2fac5958b8f04761bdc187822497b7316c8578bb69717143c0b38169216611c422b816312352dee5a7809504aa2e9c0b3850b02d20f745c58bdb178606948598b7a97b70844827926900c201746608bf326122cca5c5c1c3012a09545a78ba702c605948ce8bdb0bf62e2c290819b07a62eca5c5c1c3012a2d3c12a8ba717b60f740b38169034a42cc017805518562d8446c8151171532b62a685d098570f741088c2b0f1a421c97d916f02a223645c94c2b8e5614dc2bd857f185633c25edd19d07ba00cc108816702d216bc2f9859324ca1b848b390870f262f6c0d285712166155463d916f0a6e45f42bf8cad0c0232c297dc16702d20694859802f00aa2d9c8b78b60a4cb00cc932808b00c2017c46c8b7f26122c528cec211048a339c827870b00ba017c394829f04ce23649748b14974f084457d919d25fe2b7c2af803725f61b848b390870f264c142d28aef0afa15fc2258b07174e130c8b1530595be00dc2af83e8a5f7022c02f92faa5ff08448ce83dd02ce05a40d2802f00aa2b5c0a892fb91b22b6a8cec16702d22bcc8ce858100c642cc57792a180724bea8cecadf15e642be03190ae969f2d3c5558a8d156644868b791210eb144be03787ba9bb3027423f8dd8a00701a48f74c2b898642425ebc20d19cd2d3e54680950386059c0b48b4e8b53130c8974255812a070c0b3816904aa16a45468aab169f42cc54d820d24d22b0c5a1c5f3159d16a604a82110b522d0c5778b4f0b552dee017805509492d3e01982110f1a1e4c855916719ce022c5db815500c6018461b8b8b18b6498c5f34b43812a08440b3816302d242cc5a18adf0abe00dc2d5878d215606d415c815502ae2b6c56b8057229d2d0e5a1816902ce42cc10890030066059c0b2808b02aa01845d98b7b25fe2eaa5a1c21119ce42ac61545a9812a084426e81c302ce05a433486710cde16a48598ba7169e2c2c6278bd3209e49a4030805d19da300c5a183110ded2e9e1088b0f17ae413c934806100ba33c46039309168d2d3e250860102d2059c859856f06b20d9c31082e302ce05940aa8157169e0c4c0a245a98a1630dc6398ba718ed095626e809503860f8c2d486690ce219bc8ce821104a946762858aa7158e2b2c5d3c56d0c024a84252425584aa421c3c68ba70a6d33fe67f85950b22301a67fccf10b322ffa5d3c095038616a412a90870f1a1cac337866907c6137428585810b06128c96d84a519fe2e9c6788c4b0c024a8267fc5050a16323c64a8c9917d61a9430087c8974f13742f9845d19fe1c945d34c2f80c6102a2d4c5a904223be412a4c2b8f1a16aa5d3c155174d16a62ae8a8d154e00fc61581fd041a081c54d8a9f0b521d1c8be8a95050e2b1a2d4c4bf159615fc2d44c2b985615ec2bf858315962a7c18884bf2136084c1338a9b048a3782615c03f0aba45ec2d349cf8b5e444204ac09518191d861018bae812b0254610816702ca1d840a3814505de0c3c1898bdf185e30ac9929323264219bc0f0931b00c21e345519087139d30ae28584dd0a0a13441ee8c2f0cde059c0b49327005e06945d7855f040607840308067154603dc5904761812a059c0b48b83260a30ac1ed8761005e069c5ef4c2b89ba4c7c0b381630a1646740904761970601ac6108095260a4c9c0b3816907b642cc0178baf0abe080c994815502a62a8c5ac844d0942305461586710ec14ca60b187e6a64f110460c5305a60a0252992c44708762a8c0268c10a647080c1048baf00962a8a982cb83260a012498fc15316b14c169828b82a63715fc33785a6a60b055455149cf809a0124608874716b102566108ae702ca273c04a931b182a16049828aa3009a012c6088baf084a080c6068bdf1832496c8b79301185e1d545c190e900da12d42055305841e08245d78c0d17be01545ac816526024c1298dc095139e308498f8aa3041e4c6c5d7805516b14c7e04a89cf183a3084025844f175e080c84f8bdea637083c1048baf181a2f7c9319304812b30844e7809526362a8c2228c18a63701346088437183123660b38165098a051a04ac9cf0a1e058c98d804d08e2236404a891aa63730844e7932100623074551931b263e022a990c55d0abe304402c8baea63f1b84855908700620fa46088059263e2eba98dc16702ca018c030805f182a2f7c5c184c5029e0c3c60649cf939e3072972c1fd041e30348e58bae939f3084573816702d230644e7802f034a069c5d78bdf007a157c2c1820325ca4c6c2d2878d21564c7e0da849d09362d6415f8c2aa63706945d782a106b20d9c20f844508562a8c60a849d0936107420d8b5905d630ac61784ed057e19ac43a53198a420f4c0cd52e598322b9c60891d5886e03724e7cc1918422b9c28783db07ba30442388c15086e225422b916f0eb21d0421b80f7090211ec59042a182ce05a48ea41cd8a8a17420e1c1c30542073460892e500b2015c5738c25175e09345ac835906d6098c287836708e6) (ReplayFast.packedGroup 6 0x2174473c42b086e316a42ec84910621064150859503ee099c2a785d304aa069c42f81d510ba316c4ee858100d2027423d91ee90bb20c4890854e9093106412a81a7054216540b3816907ba247401748318832143c12a81a710be11c4150823b012a153c1b5816706b205a441883dd005e012c12e8bc7048a239a418cb3710be319c0b38169190e108423d88a3169e29722a7caff012a1064150854f04762b4c12a81a710be2bbc0b38169086e20c4025802f07ba38bc5794831834e217c577843715a6059c0b48adf041a212401783dd15e611ec418484995be08340d3885f15de012456b8aeb097e2c3c2bf91848a9f095420c821715d50a8628782550832069c42f847105420d641b5821504ba070c048854e8543095420c81a7012a059c0b4884905422bdc650885d07ba442401782670096053410688a1a4d62f5a42ec2a1194232a412a8419034e217c62f8af7012a31fc2128dd926210a8612a841906d60d8442e804b0542228242ec09504aa1064424850f034e217c23881c306d60d6412e854f10ba166c48ec09321492176287847113c6217404989d9084210dc643485d98b611e4637454f82ce05a401785410a9e1742424c23d123a212442e491d80964692424c1a710be212448e843715fe09145e3491d834e217c42481670a0a142c0b4891d107a0f742cd802f009232c41228bb30dca12fc84890a5089e1352658cadf15fe2c1c56b820d262d247642f884902ce05a4200891d15be2bfc658820d1062269c5a7c093005d24761228bc7179e3ca448e48a1a60e07da42ecaf7048a0532424d32315dd106698f8418907b143c282850b15e609145dd441988324c9c41e8255012a212442e88a1007a09144e58bd70e161c3437690ad169e45bc9794b4fa61e2cac02682a109b1272e59b826d17ed22865d5826d163121761b0836b0516058c3ee883d012a21241b0836b051610641ac932704ba0954287816702d2217c238885d169e00bc97a88a1048a2edc21b8bc6914302444be485f82ce05a41ed804d005d217604a836106d60a2c20c932704aa143c0b3816908e22d3c01792f5012602444c5484986c20dac1458419264e095404a8af315c62b4c56f81ff04da0f740b3816910920a8401790a5012e2072424c50f009a11c4048898c88334c9c41e8255012a0dac0b3836102d2217498f828b08322b8c5698adf03fe11ec136898f10be20be048802e88330d841b5931f0516143c42e8359264e097441e8255012a272c417847110921064122809313b110665d584191632163c23d809d04da47ba424c16702d200bc4249325114120be1b0836b0516272c0b38169009a00bc97a882f012e21149928896905f206c4179325848a11ec58c49cb82ce05a421089cb009a4c9401749cb976e2c9c5f3824508f609b44e5532b8842319a992c35906ce10ac2148bc71972126c24e824519aa2dac17582bf107d46761b583612339217698f885ca64709145db485d86d64c9c28783db08e220f404a836105164c8c42e92f5264a2fdc5f393298b0210ac06e5327907a095404a850f06d6059c1b08169034a42cc0258471005e2d3c98f828b264621749928bf7163a2f9c215847b00d238d2992c58f04da2c9c2108b37040e0372991cae315a6218623d826d10c14c7e07b8254969f095404a80f707ba2fac1b5836105162cac136885c907b09540b38169169e31fc1ee883d241b0694025802e907b2fbc57b8255012a0dac1ac836104ba053412281ff01ee0a2c597826d12fa024441e4b4f97de095404a8b4f241a081c650531181ee2cba906caf7012a070c2c7806f02d205940788b2f013a483423f8ca9261b17cc65a4b4f86d60d8448dc0f70515095604a8255169e246a658ccb115e54bee210803f090238d43b8800b24cf1bac0584cb188f22c1a4eecc6f164e08ec5f3491d88f2120248dc50f02ce05a40b28aff157632846438033085a018c48d8245178e0694859847108ae319c44a802f00aa2dac48e86e1011608140a88bf724ca310a48dcaff15763284643842d0a1e059c0b1816913ba2f1c859847108ae246a4eec063085a00cc0b481650416451c04589dd19a21b8429286eb261e2cdc8b680f105122fda5a7c255169e2aec658816902ce0f740d3802f00ae2dac0a88b9924ce4bea658c09504aa328455d8aff02d2059c1ee8b4f034e00bc0188c6719622f1c02a8b6b260a05a40b383dd034e00bc0188aff194232c45e3926318854c160a88b98996310e49888cb0a5ff055c5f9510f8116443c0fd4b4f8802095404a816702d22bfc55d8ca117ee00cc102806125fe33445a78c6721662f1c07d930d13ba14948b64b4f80c20814019843901161b8436f90870ea20fa429287a503be2d3c59b52ff80c20814019816702d209bc0fd87150e2e1ca48b3829f0116091421c8bc72166319a97dc157197149969808b98a33b0a3497450fd806600e457750e1a1c202c2759c32f05cd339e01b803315bd32c61058eb298571d443d28b369717018c87e831a8def2abc2128aaa84ab2e2c12a841f18562acc21586f7155d30ae12a8b8b083e111421986f718fd2e2e12a816702d22e2c8598ba7974e10fc2228c5e974f2acc21b8aaa9717095404a816302ca2e2c5468a9b156609141068ce708821c2c55b8729054a0ee40cd8521159d2e2e0b38169088e))))) (q (q (q (ReplayFast.packedGroup 6 0x459c87487930b56169429b855b15d62dfc5c98ebf17452bae2bd87810022331c63b849b19ed2b6e57f8adb15c62c3c21987888a8302540098c47006615045754c478b12025402d8b5925e201ec03c80850be632646238c2517ee47fc5cc4c8b8ea243a487d8d8e988f151c04285f30b5e025402d85890a0a0d8421985810116459c3c985f10b4a1ac42ad860119f52d2e2f98b4a81ab035466a4c0d981a10cc612c42d19413036643844518fd2d6604a808716b12dae5fb8bff0e562f9a5acc07d01f527765f7826d165d162604281fd0b1230342b88b6f012a004c5fd81d105ae277403f8b5904224c145b54b598b1227740fe8c0d16de025403f8b58981b3034610820f175d3036108820b178d16262c481fd01ba2a8c55d8b6f041a2a6a5acc1fd170630841078baf0ae22dbc04a801325ca05445ac4bfb988608446064b6f80a22dba5efd2f717be2ebc1008aa2979711b406846d58daa487a55fcabf19412dbe2b8825b039d2cee04788608b132cec2c48c429677162459d8c0d040e2f8a59dc07510c12c0e0798094957f4cac64345898b121d860098047012909560b3816904a916262c4876110c303e404a476180ea4bd4610876117bd16260fe857103a2073c12d8589012a023c2e690a08b130b5c869930a810b021465241c3883e1b8a042c085038603e45814085957e162462381c3160621840298085179630941058f0f1676017401b83db01161b7c3a88b6f191631ac5fd9169199931ae0b38169034e020c0174b6f810a2f2c01b8c2504163c3c59d805d01161b7c874847b217643fc6f1840717f6162c66f84ad19ca33a4188915c90c302145e58c6b0ad60114287846f1e1e2cec0e18b0316de2afc21c805d10c2466a5cec16302ca4c625b7c36b06b2058c0b4804704be0342430c0851796083c66647098e12439a042c1c31606059c0b481a500a23ca45fd904f010a42cc0178c6b07ba322c037858f184a21840798abf007208148b6486183862c0c0b4805102ce021461281a5005e0f746458f2917f60dac1b08b3b05162182042c085173a32f4612408596de322c8278f2917f6048c7878b3b010a309265ecb6f1916413c7948bfb00f201cc59d8abf040a3c4a042c36b06c2034c23d826d010a0a2c0478a0496df016c8278f2917f6070c58180510a1e058c0b4807700fa2afc59d8b6f18d611bc01c80d1047a309413682052452022a5b7c081173a01f459d8077157e016c8278f2917f60dac1b08b6f184a0a2c13682051316112c0aa8cbc96df2cec8278f2917f6070c581805103fa33346238c2504da1ebc38a87170e52459c14f808b047a00d45df82d716dd413e884904f00ee322c2158ccca09f070c5818051034a059c0b490b3234a00ba794c16702d23ca48278abf00ea421485991a587ba31ac2108c8aa09f3ca40b38169085a10e46458c6b010642ca794cf2900f601d40418b3b25de309455f8ccd0422322c6668581157e11ec4d390ff08ae116c01a849d16dd3ca60e18b0300a206940b38169005e0f746458f0f167611ec44c816902ce06940e18b0300a200bc1ee90b301f2115a787c1c301ea2c0a0e1c0ab1e1e2cec8d291ef1e522afc0e182051849070e6668f29157e00cc030808b0dbe43a43a886e1210e070c7878b3b02ce05a42c1916f1a4631ac859807d00f2322c87d8b9c83873ca455f80331e1e2f2c6668445041e157c0e18bfb00c24984045904f2399070e7878b3b015601ec0e151ef97f601ec04a51a59e5244262c48abe9e533c3c59d80ab1e5142160b3816924193c3e0558f0f157e421423d8c8b00ee070a842d08517f6034c1b5816306c23094145826d11ed42167878abf015601d40e14f0f81a602ac9784589888a33320edc2790b1211f47874131833e486c3a881df03b6036c29781310d91094610084450b060942794c0710385362e03e92e899cf01548d24cc18ab208242d24cb1973e05546604b4f89ea148a577cc1908f2305256fd0d515a741641df4acf934e262c06c8942958f2cdc2158b2a951b020c884471d8e3a1d3a52ec47b131d0926215824893c71c642f849dd93ba2f7c1088bf693bb08141048c20923b417442ed05521ad2126136897c906310b48a3454f84de485c0fd40dd812a153c548807d155e01ec54f858f00f22a5c5468aa300b6008455d8207106209bc5618ab308561e2406e8acb1556164442485af0f3e2b1c2ad8ec70f161d448748d8f08162a9c17784ad22ba2b3a424c0950a9e2a4403e8aaf15762acc2158aa300f62a7c1038a8d0a1e0dac1ac816302ca098c55f8473049626044ec822308b64c642fe4831952201ec54f8aa31576081c03e8aaf0b1e01e402d802103be1c4c38a8751210e1ca43c5882f157e03a441888491566081c2c78ec71b2645bc2ad8ac315562b1c2d785910f3d2126557842b156520c654b8a9f155e14141b083670a162b2c19484db096a0bdc4fd482f84960a7a2a7c0d301f515060b38163006a339c9258ad68833011498a42a189aa46a212ac5410a8600ba04ac09505424c340e1409584aa10640d3885f012a059c0b4854f106207f410a884907ba20ba424c84918ce2f1c643803f048a15ac8738421210a0fa2424c50f0a0a142c473884922de03743af85810db22f5c5dd484998b62edc2c08bd70abe362a418c2550832069c42f88311092) (ReplayFast.packedGroup 6 0x10942158c5f17de2e4c3d3819f22d2127457b871323722d9a46cc36100ea0dac038828b02ca305460c8b2108561ebe0468ace8f4b321c06a8abb184216241b583611942218403a80710f4a2b1c14589cb08f602344c745a9967616a23d2c07500e22fdc7898b368b53107c06a858901ba2a8c5578ab30b522a7c789870f81ea2a42373c9dd183116a655d8aaf0b02069c20f8589010a059c0b1816908ae2acc1ed805308da00bc068805b00f6127411e825b15222a5454d847b00822baa2a0c0f501b90a8e07c821a84a3008c88d416f81ea025206ac087010a150406a841f0f4e2e9c06a8541010a107c3d38c670872328206ac5410b1205bc61080d518ce00e41288bf70b52321c151858f00c2022c56b8c2b0dbd0a8e0b7825117ee01842a08c2101aa319c01c80870b120214151808b178e1b842b88b6f04b6074c843822305b245f466a45a982de09445fb80610a82308406a8c67007216242d4807d166e022c37086df210e1d448fc83268b530f740b7854102ce05a42d48bc70dc70694028802e8b531504128816f17ee30842c4806101aa319c01c808b0dc2421c8e2425182de150461081650b520f7463582511886017c932425182de150461080d518ce16a41ee8c6b00a209445e345a981aa319c01c8589190e018c0458ca10dc2421c1f480f50a4a2cdc1f5c47b21fd0a8e06a8c6704a315ac01c8589233503562c4808502ce058c0b483db00a611b43d380d1047a096c5e3803704a22fdc0d38c6b005e321c02d807b00fe022c59b8b990dc21b7c85590e921ce378c3c0856919a2336467f80d484a300dc043806101161b8436f90ab0ea2439c29285690f4a077c66a8b3704ce126c6c5845a82df1504043808502c605a412882a3006200e401b8ae702dd0a8e1288af30a820a8c1f585a907ba31ac0298c5e87d7162402d808307d50a8e1288af30b120a8c371805b07d701f460c83eb17dd1b8e15182510b532fbc0308c190b12160c8b683eb965e37943d742a38b122bcc2ae82510dc615748bd808301160a8c984872b19510a8e02e8b2e84a32bcc2a0858915c62b6c0098053009e014412888d907d64c24373855d22f61cac29b85ab179e2dcc2bf866919e2312c188913104ce16a43ac875f0e521b6415181b507721c3a2d4c72b22fa1d1c67685a916f51b9e0b2930287d7014c028804f07ba162404283eb176e2d84593855f00ba022c370916721561e4c0da85a5057e15fc2be8c7318ee2c1c63743eb8b120fac0b2875f210e1b9c3c6808b0a6e017402f857f162a2d1c18e9156960f16bc300856d222123662a08ae315b6014c2c48c11264203d4590805d233509462a08adb009e004c5718af30b120944045806100be2d545bf88d925fd09462a08adb00a2014c00c8ae315e616248b38793160e2c2c03082509617459c3c986e1210e0f742c4808517ce2dac2d7859322fa14dc601857f0ada301c3008554960f2edc5d58aff8aba2bbe2c185a495b72b8c57983dd0a821624042816702d231ac57f846d160e2c2c04586e10dbe421c3a88aef21c62edc5f381a50f5e00bc03e8ada9617059c0b4805b00c200bc0d28baa960f15045718aff15e60f746358589160e021423685890dc2459c843879321c6448c5f34aff95e60f746358ae30a8216240b1816901a208f457f87730e1a459c583c08b00c2017407a8b1c95ff02140b4816301a2096c1ee8c6b0b122ebc5d580610b06022c36f91670ea21e4c3d78dd10a6e2c1a571caf307ba15040438589010a058c0b48031007200dc01a8ae318d62bfc23687a701a2112c11e825b17862d445d584a117a619c47198de1160f2b6c1338d8a95ff2edc5b0857116de096c0e982d704452bce2a080870b1202145798031007200dc01a8aff08da2f6c5b0857104b6074c16b8c3695ff058c0b480d104b62edc5a887a7093a116a0b7c0d104b605ba579caff15e616240428c7f00c6022c3709087160e0fac5734b078b12018c04586e1215602140b1816901a208f412d877302992bfe579858915fe1b84045806300ba03d45954affa10e42ac58383eb15fd2c1e0438589010a143c0b185050a1605a423687a701a2116c24d823d04b61dcc5dd8bd300c616042ad808b24563b1a57fc589010a2f6c62d81ad0b0243fc07a847b15b52bce02880530b12059457986e10116018c030805f17d62e3c9808c3a95e716247718bda95df11b460c90e318212b8e0b1816915c52bae3b990eb08112b9e2368c5e95b7058c0b48b2715b62c62571c031007200dc6088baf15b711b412d80d095af0184009803122d915062c4809516b24bc403d8541181a2b5c5718beb17fe451c5f74ad78b120254978807b0a822d646068adb15d643f4019803515ce2bcc5838ad7225e156c2508b0a95d7160c04a805b0b12022c36f87511ba22bac1378c1515de43fa575c09500b616242c1808b0dbe1d4469182ef21d20d8403c8505191e2e7c6588789081633c42568c4b0d0219845ce86b295b7025402d8c2115fe2fdc6688033221d150604285af012a4bc403c807b16b2016c56d8aeb01d21502575c09525e201ec5ac80210046021c2c4808502c615542b7857108ae303410f88d695b716242c88adb190e2bcc5f58b8f18fe325401984451bca45c256dc58915b600cc5758c2517ee2e643c48cd895d715ec219808b0dbe)) (q (ReplayFast.packedGroup 6 0x3b9e039814a9dc71cdc17f4e6984620a2c83f80d30ba639a40bd4ed380ea1d0a763c0750eb93ace20f85a69cd341549534e358c8e2b0a5d3c5cb174d1b2e09582fc8c6b18cc31a86cb236d07d60fa86cd03e601fc26b4e33871e0efa658c51b076a32c26f5c6590d6937762c88666997b17bc8654a958b9a0982388c7110bc62a52658ccbd196230326e8c1e506412fce5f987d29b1741540bc4d8596063ec40bc4d75835631fa635c231076617ac54d8c6b0b3241fa391d2a70e4605ea67fc699046a0dc230dc385038e186c1724cfb8ba617da67bc0cf02e133c635b90c499db10cc7e84ce982ce0ab48314c9581de3252672c3ef2595337e2ff866b0da9336603f81f68233044c08c802e99ab0e4c5698ace99a30fbc23b4ccd870e44da663c3910726256a660c38506ca0b3412e4cbd85961ee403d8a5c996348443dc807f031132a61f88c1c994b0d941ab836b18e53256076802e991f29040968962990f0abc30346d58daa2cea427c84d109e1552641c645240531fe156802e979f0fbc5e784a284fb43541ce827c97ff195c5ff4c6b851a31ac1484c7780a61172639d0791e420dc2637c393071e258a62dc39118b531ae03d875c98cf2c9c1754c63a4f60bfa62fc3450372087a62dc38f13f9312e1578370988f14fc29d866298870dc483c82350aa930ee03f87b8986f2b4c86b4c2ba0b20eea612c025029530862b78c1d88ba114c03b9090983301d40f94c1587de11ba608c2c906e1303628d83b50d69301e0918158980704740b84bff8ca215525fbc4f9176d2fce36e83be97df0e4c0bd4beb8712033c1314be78bd617d25edc3ad06e12f4e09a8178979f141c2374bc789f204745db4bc3838208925dfc23120a52ede1f784aa975719043258554974f0e140e3823104bd2e8e2f285e90aa92e7e2108e34973b01bc7844acb874a2b2a44bc215112d1626215858883b7019c0ed4b998b0633025c5c43117152e4e1bc9292971f08348914b838856431a5bfc2071e012dee2c08ec696e710dc6ee4b6b88564642583c61d160d2afe2be92348e1f156c38745a98ad216a23b0c761157d2d9e106926896c301b477d4b59841e42ba5aac06124a52d463428d84864f019c1934b4b873644925a3c06f1ae92d0e2ba92e0967f10f48d84b3b808645f259bc20722d11e06036878096670ddc8304b2fa22e19ac3378fd693bb15c44ee4b2b87ba31aa593c0591bd52c860418ed2963b01645df4b198742415c3e38b0302f2188c09184d4962b0ecc2f781e920fd2c3e29487a704b92c2e08d8170960f0aac08e8eb296070e8434f4afd83ca44f257dc515075e1ac257bcf9702aa39fa579c61d094d2bae1c28ae7818a05c2571c5eb0d6e1c4256dcafd15f6144256bc35f06a6097a567c12d02f12b2e83883d4958f0eac7b44ac38a360ed43584aaf851a0a4404f925c95570d7c1a98aa38b9a098a54fc5bb0bf12a6e1d985eb0d5d2a5e32191c6952b0ed428d87110d62179c8e34a91818a0e240dc833b20da08941b2808d01220b8c089911c94bb0ed48d349dd80a2096c0e949cb88ce14424c7c56d139d0c0601c917a85ff0c041a682fe91cf01846e848d9a10e48e244cc0732169225e03a859921b120f627284e314cd1b8e0b381690dc51ebe26186608e1f15fc33585a68b530afc0da458980de431a2a0c6310f0d143e1f7845c81bb49040ef40d580f203c2042c5a901aa2acc2a08a910a1e2adc06e8589010a2aec220870f155e116c23d80690b021e9c2048e6915551c3e28780d50b522adc5598abb08822a8c2a08a9101ba1624042816302d20f743878c6b153e09b46ee916915561c54236872901a21e9611e829e8e1f2adc5598abb08822a8c06e801300a62aac22e8ddd213e2a7a373c55d08761eea2a0c0d50a8216a62d48071160516a61b0836b0a1e218403a828b011a01dc2c485a9190630745998bf304da297464e45a98b52218403a808d00e601dc282850b0a1e134c1b0836b051616243878c7f0dce2e4c25889908e1f10a42208c868def1bdc6418c7f086a316a37bc6f718c610a462f46f78846108464e45a98a1e1624430836b0a0a0d84285816500ee023c03a8073011a0a2c269898b1dce2e0c5bf826d1629143e2d4850f00ee21822d4c0d50b1216a420f850f08962aac55d83dd0dee31ac06e804f152a1c3c98b8ac28e1f03545a180848def112c5558abb1546107c54f85831bba14dc548878b00fa1d4437b85931b16424413384c503be01ac54b46f780fa46722d4c0d51576035406e80850f4e2e9c06a8abb01aa021406e87a715562a8c28783dd0b1216a46358a9f01ea377454845a98aba004c3d7878d0e561694561857f22c6130c565450f8a1e03542d487a5010a03743d386f71556157455785810b122acc763878d0f1643a438787afa10e157401883e88e1f035406e87af00b61c3c20447af8f5e1c3e23d870e8a1f143c43047af82ce05a444b8899005d1d864738c7f084a317a287c7610f4a16a42c4808506d60d641b0836702ca01d4038828b11b2143c5f58c7f165645a413687150f5e1ca4473829f0ade126c3d3823d107a12740e781d304320b9a287c5890b521e9446c807500e2141428780850a16263c5978b1d0856364c5a58b3e931f16242d487a511b20d8403a836b00e20a2c039805b02ca1ebc1ec8589010a) (q (ReplayFast.packedGroup 6 0x353c21b8d6a9b470b9425082e292ab25546f98e1b04de37ea4aacda312aa3cd29c9cc0303354e461a98322a71f007400980d0a71b126c173538b87262b3a9c4c08108354e1e2cd8554a70b014c1ff53838eae13429bad3731a9e4dd46b55377834a4dda9c0c4f908b54dfe69582d118462a949bec20917c14de69bc8c0e98070e1c6015365888a2d9a156c48d0559053e246814e855f0abc9b2537b887e3fc25edc16517b54de6554821118893e9634182e69a5b34b47d25373a6e63fec2139012a6ef06a412f5375884a355a9b9c433087e3fa2863c377218d4dc62b885d0a6df16ec042536d8b364b726e1c247048a370a894c33b066e1b1a181d129060544c682c91309b170e8c1d286cc9a5b362c9b682071a594db66c58d48995b14fc656421b834a086a331c663188e17428ccc0c3005d0ab61569198a6d715c472e41cd8a7607329b4c04d07fd310e2948c42a6cf187c17253658c2e1eb2621c4a505c2128a608c3851885086e0d3821a929b401c81384331ac124f649e894c85a30b446084a3b8d2a0aac51d5363a6c64d94101820f1a594d9669082091d714d8e7748f43040235227d2cf311a6e08247bc4f5f80f201ec7eb4e3f870e058c63fd07918fe0dc26d1c27104da3d7a4aac2791f4925364a08955052e25324a4cda3049a3b5249fc207168d24f64a4893f053224f24a4c29b053a252269dce811a76054471f4af795ee34e29b0cf771a6e055c71e4c25803a3092391c7c720ae08c41d58722a6b30e749ac52e98c264ba29afc395072625ea9aec39d159d0c660b2831903114d6e271815b825a056c5675359a0ae1ccc39d817504e60be290bc4891631323e90b8c8ea6af0e6436553558aea18829a9c33503ca07e456353518ae2074a18cc371056f0c6415b52f5871e4bd215bc1070c0a0ada09ac39902694d3e0d789a0a62b0f145a54cf7871233da585c12b2629032e1c480cb161546961cd91a4a69b03e469550458a3245d26c2c3ab1b0911d6822929b22a22c747f08474a1fb0e6c09590fd02f14d2e3268146a61b0e8c986534984f23cfa162c37305891c6e158871aa68f09a417c46038b2e180a365c7010e6e1b2a9a2c3990742291a9a1c22906f21b425f5c5cd17d51b2e15486caa30f021c0af50eb8a7615c487550cb8a8e461a38dc33515f90aee1d090cb24e9093e38d86d10576093a9a0c335064106f60de8260a67f06f410e533d84e61cea052c0a508c94c8e322932288d3144423484a8a67706b42dd8260a673043425445cf837a173c1305337874230da99ac2b306414cce0f283ab1cd147e61ca91f88927124c30352d785524b5a998cd691cae0544754532fa0ae1f1c391532d89f2143a995c37326414c9e0d281a704394c3619983d483770d3c153930c819b06ec0668260a62f1b0c98b5325825e44aa991c4ed22e94c861ca83bea63f1d243e3927485f718b417d506f8c5e41ba854c3d921510bee1cd82a9160649443a987cd01a6089c39b82fb05154c66300865ea62f0cf41ea4deb875e37aa842c3ad210942a603790a9168d4c469888ac6a62b0e64399905705f205d40ea80d305154c461b28afc9c6b1adc71a530d8642075413d512b873618dc8958b4aa6170e4c1dd530984ba4c062b89300a60f07bc1454315862a0a2a982c2b32607184c3d65301809607426c2d0570f8e36141b28722a5ff16ec2fe52f7a406141c86d52f5a0de4b541dd472387421c8a5e9c39917a54bce29d8620a5e3016472f4135826a0bf493d81789ddf06bc77752ef874a0f52974c6190aa94b96106820b1a914b86028804f05c529069708a41148d4b869708a8b0c5e2a1a970c62d0c6e2a12965c375049d4a4e09e8a5ca4d304ac74452658cc23f92930c3a102f149761d0817a88eb11d428384a8a37b1d4420f91bca4a7013423b524ba362012c1715247981a0c4c52e5241881e116a05dc2370176468a120c2410d3548a623d8f94a43f0e541df83c320b9485e097812b12e948362e980d3051d198e2a685450cc5480e1f784a48393072417451ff8b32198a8fccbf30d4147be0d481a7051947360f7928f00f20a3a8e3c5170d6947167bd8ecd049a3672891c11d224546e693d82f8a36f4a9c1d09246a367083c69b51b185c6446c0e751a783d20a3a8d2c6370d45467634c91b2a3230a0489e517b891213ac8b6c3ef094545a609e8137005d45768a3807f0515312e34b8c4aa28f0a44145913f8b2a1d7289bc4910a2144c61ba83c082b71c0437d815a9157229c455802ea24b187466651098c3a4422891d11b227e0b8a6c2c3a120ae1f1c6c2511b85c615d417351178102052a5edc2ab17b5442608e90baa1ff1e342d143518e0a0d4287ec7010df6056287dc7d10d4543ae10e822500ea426a865c7d10e0a2b3a863c395078142ee276905aa15f14640c4509f8c8e0c8a842c51902820622838c5970cbd3cde1d486bf07a934f628484a49a5734ac76b8f371a7934ae6958209041e3ada830c07100ea0a2a695cd1f040634aa6c5c211040a3d0a31fc48f0c7e18546434bfb8742362c9534a41948a18ac5204aa797f62a9a827c4251aa939a61d08e689faf0aac18f4fb189ca057a149c62305253da672181511d113ca682b90d69a23054c6884f2180e60512787c36504b93c261d08b4b026a362a780c2cd06e13bee15586470641) (ReplayFast.packedGroup 6 0x481c56a82a516692e5e5cb8add054b27742fe82a50d1249b25bbc06124320bbc5a48b11011600d45bb82d713ba035c5cc878b21d24454256812f1e062e929fdc5830d2e1b7c8b390e90f2644542d585a50cd218bc2ad913319f1373e9e485910b262cdc34b8b2d192e45c45c88dcf22ce1e4c38785ab192619a4899c2d926a9373e03c80612432022c57a8035013e373c5b2510fa22a12b42c1801102ae0c6c5d28b771e062d22370c0392751152688793e103b62af45fc8061184607f42a48cd303f61c5c2a79167047a022c01c803518d22db416b8b1c8a934f840ed8ca3221e1b845fc81fd0d321a5c0d293fb0a920f7403e85931c42155484893c908ba15c427785fd0f2b0f4c33245499846076c0fe8c890a924f249f793fd19b51526644858f1846076c55e806103fa06942a4859119b61e245cd93fd00b244cc9d487950dbd45e61779178a26701e40198035160244cc5b653fd9912163c55e8ca300c21a54634845700724ea475f86df14e21d448748d230c6e44529fdcbf918461a641b683630d2a0a2c59c85f11e264fe62c98c88a21f076c55e910f278a31a28c4c69906da0d8c34a85931c420a2c2f8510f883e076c55e910f27ea4f845fc81db157a07f428493f1163a0b6416b93e9094d443e9f08bf903b62af40fe8b9b231232249f88b1d05ae443a8c4c1db157a10c465d849d221f05445b646e1a7c22fe40ed8abd03fa0cec8878b9b0dc246246348b1d27e24fd6644842d194546268c48abc8dc30cec0ed8abd00c2308c0fe86990d2e06949fa8c690072022c37086df210e1d440fd8cd327f232241ee93faa7f31e240aa8cdb0d0232ea9facb1d27e232243c493f919b5443e9f0833506762fe40ed8abd184607f49fa8c690072443c9e293a907ba076c55e806103fa1a6434b81a50dc21b7c843875103f6334c9fdc5930aaa155c8da53c58872328a8c4c43d19ba1a2465d510f957a31a401c8bf9184632249e2858f221e462459c83270e2e459c9d451898b1e00e4030869500f24ea437086df210e1d4487481df222a099c2569189216a336c5b6831b167632ec3438cd6a21f2fe40308c23221e334a9facb1d27ea4fe633f8cdca7eb2fe49f88c8900c2308c66d93f51602328c21692191e261b7c59c93f7a1d244542569178a7eb4fc4644805907b6069412d8c23194610b47898b3900f2027c017810316da00d45c58cbb27e71a242fe53f1a792164c669823d00c2153c6114f0380f2040c78153ef8d2e1a5432e865f095a0bbc886d10d22294fb6019803515b11e563a890e91b1e077c3ca840aa7d70204262844b214d4f9e33593cf093631429f0c1db04454f766428c651986164c9e453d98cd2437c55c53c78986199a150c63718a9076e10c93c7083e4f640ed904905414f6e9f38c65086e327a150c2a1083a4f720edd3e127b24f1c20f8219042a076c15093db187a109461c53db8a06142426d804b06b60da42bb83ff0936127417381d319ee31541b48363063e2f945c48c3d05ee12d448442a1a7b630f20edd3e1278e107c281850903b60a829f3c43b088231820edd3e127b24f1c10c821503fa01dc1ee804b0d320db428683630d2a0da428481a501f203dc14580a9005e042c24e93e727a2076a9f3c437187d076e5f48af118c22ca4638809d03b54f869e3841f27c24f9c9f4c4c51d854f9e10c8c41278e08649ec93e5888230fa9f1c66f18a94f869ec93c704324f729efd3df085610dc62e53df9902109463053dd987a10ac61f53db885e31029ecc21918894f5e34c869527a14f1e10c93c718894f5607b8b2ca7a703dc5a453c781ee085410c93c7181e1d445f28b3716494f462c985f0a79f19bc6204f0d889e3c329e3c219181e1e2c10c821503fa4f1c62253cb8b2217c29e4c6990d2e06941ed85770aa915862b083e4a78f1a64286836f0a0606949e383dd15fe15dc30193c895ff2f9457f8c38a78f4f1c9e593cd0a6e30e29e6c5810b062fb29e5c6990d2e06941ed85770aaa16449e4d3c918aa19bc2d553c99882315424d870f18a14f1e61e8c4d17ca364c61f4b3597ea307c59b8b34a78b3224634842715794f0e2ae855b18e94f06103806f01b94efe033820704da03726c8c2471b214ef62b9905aa7771b0c19c92eea773165410f53b78b06169a9dac4210ac6102400083e89ccb399425440dd8b0603729acc39306e60aa41dd93590e9143ee1cf90d50bb61c1487d431586ca0c529d9c34706454ec6039920aa75f0bbc6c753a7a74e4ebc80b842d20554ebe218844320214e9e6b68d690852357a904d3a720223fbc21a90168bc348242f053a7a74e3ff4210902aa74f100421493a6a75b031c23b53ab85de1d446c75219806648629d4c0612433081404551158b1e44523cdc03f0f3648629d3cff9084640425f9cbf325154e960d78ecca747141c25153a18a26497a9cfc4a3273b13fc291505b89d2416a992c2a926494e6e1d986aea73313e4229539786e60efa911c3a102f93bee1978efa978f18745e3424980d209225b9c20716e52c1e1cf92228b530e1c5834493808216a215ac2b5092547be1b580850b760d64131473d84121cf285bc06f216d2abe8f78aae82630194098475387361d4a0c0c42103013afe0378ebea72b0e1c08c8d7505d54db610681ff1ead37ee26293889be70f740d3936c9a9f)))) (q (q (ReplayFast.packedGroup 6 0x1a045ba46eb87ba10fc34c850d06de140c0d286eb1812180c2ba8c05167e19c477c46eb887e157498d831b8f1a421c88742a583b6003455093e10a9207f41528bed17e202b628183db034a15dc34c850d06de180c6048445015a2fd4370844b093a30145ab870f006a1e4c8b3815101162e0402d8a08815b11149e485931802140c1ed81a50aee1a64286836f0c06302402c866f21921e34375815502ae2e045ab810301020b5c09090b3163a05ac04d823d15ca00cc05642a5a792076c0068aa127c215240fe80630866077c5fa8bf1104a11e46008591181219bc900831a83bf2fc43708c050ab610cc0318b7b0f26459c0458035093a2d5a006c54903b60a940068cf9054a076c2a481fd0e261e2c3a88aa5001a2ac403781fb158a2d1c13381df0b222b348b88a990b062cdc5498dcf05de43a439c911483bf1a6434a85f0801b277415281db0a921c4c3c587510b0607f450e87a50b264f5c9e48267155a00340ef47a5854a076c5628ad103b64f841528aa503fa1c4c3c5875103f6000413787af067628743c787290f1a421c3428ac922fa2ab43d28b1c943b0a940ed8aa50a921c4c3c58751166e2a4c03e81fd083e388456281fb00d62a6450e8ab91413131485347af83fa076c2a48583054a4f8455287130f161d446e782ef13ba43a44f987af15723c0c5588a09143b110455a4a098a1228249e484a294130bbc7828acd154a0db41b18593051a2b1450e826f081e2822782c6970d2a41c2781c69500de10bc8cf911523ae2b323d7c54903b60a949f081fd0b062a94389878b0ea22cdc5498dcf13ba43a43d78acd22e22a647818ab100de45e42568cf908153c0e03c84c523ea2876552836d06c61a541468ac504de287431b8a169b9f07746c7826704de2ac49eb8ac493bb1c4c3c5875103b64f841528aa50a9207f433489f3159219ac3388acd15721ebe3d782ef0626458454c47af8d2e1a543d7907d15623c14562471383b64f8415285490b0607f434c850d06de140c0d28713155a0f6c2bb89dd0cd227cc564855b0cd61694566860319f343dc55a49f38d2e44ca4eec54903fa16ac15281db27c215242c181fd0b46156c56486e1156a110455c471383b60a942a4858303fa15743898ac90b4607f44ee8ab90d2e1a54334866b159a27cc2128ab116eb165c261865c93e707f429b49dd8ce2437a389c2a50a92160c9f081db03fa1a5c16c93550dc24f62152c54927c20a94389908713ba484c2a482a50ea21e2c6e7843303fa27742c193c30b4927762a48dcf08660a943a8878b0b064f840fe8cf913ba2dd461649dda7c21524152871722ce1d443c58dcf086633e43b49115095a018490c8b990a9207f478189dd0cd215249f081fd0d2a0cb44f986610ab619ac5bd8cb293bb49245bd855b161a27746715249994e277457c4f038a9207f42d54cf98d2e0b649aa86e109421a1467c8cca9b9f0a943a8878b0e26421c2a4858327c207f434b8f031b9e0f8c66282d926aa1284334868519f2327c9ee8445219133e60ab8b78998b15dc1ed86990a1a0dbc28181a52102156c5aa8c93198a111430185ab0cde33e26e7d213278649246e78c750ce23192924c5830b45484e34b82d926aa1a1463e910f8aba373a781c2a50ea21e2c38b91670a92160c9f081fd034a1b8478183db0aee443c8405207992619ac64b510f80c215642ad8b55185a324c67184452432112c3d38b0ca103420422285a4a1031a64286836f0a063204657860322a632ca781d3e10dc20a943a8878b0a9207f49e18aef088a10fc6304dcf887e46d2152c54903fa0a9420f844508662e960308ba198362cdc0fd8b97995632047108b3096ab156c65746e18d2e0b643439354854b15249f081fd0d2e0a9437082d926aa1a1463e803916a91b860fe93e10a920a945cb8ba10f26459c370806103fa4f842a482a5172e1e4c8b3878b21d207ec59b85831a460bbc473826718e22ca45d29171171a01e49eb8c5d222a12b485a808b006a2d8a5d2cc710d321a549e58c7897434f0c0fe8aee972f160c0308c1300722d546168b75007248fa5aac55d0d2e0b649aa866907d242049db42a58a9207f41528a5b94b6160c5ba8b5518592dd62ad85a496ab128424d8b5b02ae307a52dd3c90b06018469182ef0f1643a452d8c290b26164460b8c3122e645c45c293f7164611ec60d4a5b96aa2c8c3c9916700c2022c01980f515d10a9603085490b064f840fe81fb054a296c16c82d719de2dd42ad8035166b169491593a894b701840fd8b37168215dc1ed85831a460bbc34c850d06de140c34a81a5166a33cc3018c9116ee486458489dd19c22e643c590e9222a04bc5d0807914b52dde36f916721d21e4c88a85ab095a19a43304b3580c207ec59b8b4127921a5c31191710b3a2e8403e8a5b161248648b387930e1e16ac677866926a9296e03089dd013e33848598b9902061e4c5ba916724910a962a48b37279207f42c180611a464f8434b85911b9e4fec90c8b77054a2e6438789f3166a277452d8b0c966b1a5c6718a5ba4264d524f9c5770d320b640dc8ce3161a11b42e842a58a9207f49f0858300c2348c59b93c90b22373c473826727f62ddc8b8921905de1a543c5878f21d21ca488a910f095a18bc31b82a5067606e419b89f30532296a152c54927c207f458e823d172e) (ReplayFast.packedGroup 6 0x15243cec5f318f915262a48c608a8304341528aa303b6003434c86970d2a06942dd8c690b0215642d2878b0a8220ac2fb879d168e444463c85dd17d11e76284931c8a830a9463485590b02076c2d2878b0ea2043420086970d2a114c22b85410a761e7463c882d17d24fbc6c784f31e2120b6086925b16ad1e76152853b18d215642c081db0b4a1e2c874810d1546003434a87810bba2e345f4904b16ad150620084570096114c1528c690ab216040ed85a50f1643a42dd8aa3001a1a6434b835b0d2a0da40e889b118f227ec3c08b8d0a8217745f491110b2a20dc8258fa50bf9177687487511b1e445431b89b68a8315642c08c610b4a1e2c3ce878d07b231c423c85ad0bba101441685409363100422985bb0d2e17f42fb867d09d61bc22a4cc7108f2269a1f2cd3d0dc230fa152c3e503b60a942a48ca2854b0f940868d3d07ca2a8c0ed800d0a9226c415289a509f226d2632c4f909ea27024d8c4eb13490a96334800d0d2a0a944db862b13610a960ed8cdb0d2e1a54152865d18462fe42c885679b26334a2a4c58123090f9655181db001a1a542848c65050e128c6e783e5007e26944db83e709f213ac3aa89b513621d4431593290d2a336c1528661275e2fe21f2cdcf001a3194143850909462a8c0ed86970d2a159c63a85bb134a26dc1f284f909d6421c4da89b10f1a18ac2a48cdd19b61bc42fb4c75801a0a1c2b381db0d321a5463a8b8105ae14ec2b88fe1199e08f46138b7b0f1a1e3c843872907d200045c18ce1242a17c263acc751892076c0068b6f151e3c0c5804cd7801a338c5b78b0c8acf15742b38cd69b9f328c6328581001a0a1c657856703b616943c69087236a33e46e78ab49e070c6c2a44ef981f2098a6e7c0f915f133e601f83e8990b364c6704c7581f22bb2632c509095234f43708b5e968f43a43a886990d2e1a5441589af0aaa16642c88be918e21e8c2ed8b468f2b1a243ca4c058a124ce25e1c6970d2a1664188865e974308146114b9b8cd630b25c0c05523952dd666e866b19f92d563448c44800f001c1f44b3f967e14242514b3f801a0a1c69e4aa3801a2a8c5b7850d08dd2a8e006850d15462c9c2384aa386da0d6c5514a99a7ea2af2504d0f7156a10cc64041db83b62a649ef8c8903b62a649ef8a089533107c514c00d164e14a41b6835b24a928766448a0998d2108465149f3833e42a2176c4410852322214ac29505da32142108c9e85db10d42118c80852b3174630842918c9076e20f829503b60bb2308c00d06da0d6c0e581d10ae2098a0edc00d03b50a5614a861118d218c60d28577112a2fe40068b27184608149f84611852a107c22284470c2227cc3188211041228248bb8be8941306942bb89ff912a2f824f9c66913fe282433593e713e632ba504c50307ba069434c850d06de15dc3018cb293ff19a434b869518ca27ec5ba8c7893f719a43358c3913e631d24fcc3dd0d3214341b78503034a31c42bb860309361e96679866b19dd18c60d28c610aee22545f893c90af6168c030878b0ea210045d04611852a318400692f116aa0b6424d8c4085db0a5420f800d157a2ab4593852905da15642e68ac085db069414a8aad0aee2254550850307ba1a64286836f0c062b3455e8ab5279215ec00692f10572110455c849b159219ac2ff8611223e1e342d1820715490a561ee869906da143434b836f0a060d8c34a8369034a0f5c3d2855d087e0bb444a86030aaa15ec2c98a0900b6020403e807708262a64194829515262a845668ac505ee09e40cf89fb13f227fc0f185d50c62489a504c7a5087e107c21b8ab5001a423a3d4c20700ce153a176c7a5087610fc20f85750ae214ec2ae83d706c60da4176911900b60204041807715322a8455c8ac115922a4c2c19189158a16b413c87a9159a1c4c18f81008f53067c2ff82f70a7249640f147a5801a4f1455e841f03b701dc84741018d2e1a542cb93c6801b0034080841f22ee28a2080c00d0202084c61f41018f4a003410981a5020215d450e41019412003410981db03fa06943d48a290b3622549e4855702022cfc2d2878d210e288461c4b3f98d22e6c01c805f23350406041859b02022cfa5abcc45187246145af4b3f8b36020c8d04a298f4a00341098c3c944300e48714a1d987a225634c869707ba4e1a3d4ca090f4a003410981db0d321a5c0d2857b27921ea444a8c89199e0f742b88554912b003410987a5141215ec9e481db034a1ea434c86970afa31242b8855507ba32442f98c9a8f5314342dd846f0af607f434c869718721ea45e1855507ba115c44a47a98a1a16ec237852500720fa43ad90870f521e3462285ab18a2183429685250d2a14243088a29144219a431484a309d60a9462a4a09801a084c0ed8aa88f4b003410981db0f4a2aa239cc4c70e7127762ca86990d2a11ec2f8828915251ebe24e938c8f4b00343d2821318891e9600687a52792166434c86970aee0f6c88884330b02018c10981fd189a31549f385ab0f1643a42048479187d1e96219858100c6003410981fd254230e239cc6970d2a166418e8666854b1a5c34a82a48a93160429b42a58b321972006c1db03fa4f842a4800d15420a945f4843f0dd64f3429b878d210e00342a481db15420a948878be88dd710fc3758bf50dc230143898c0906361c3a389c6970d2a)) (q (ReplayFast.packedGroup 6 0x4046678571082e4a3444a8c230af6164c5fc8cd3098309bc0554101830200e40438003000e18ec22e8aa303b6003434a855d21c61d5484387510f1a15044db810109821dba080c55d0a82000c0c081db0dc22ff42c18061276e348c177862d0202035a370c5410006076c0d288950aea338c38780d70e26312231dcaa303b600342a089a48b4345dc5fe45418a82000c0c081a51846309c104857113fd150600183dd03022a8c34b81a5042208146678bf9082e166c9464003800632240c0808708ae2a8c0ed800d134a084460b4181800615045588003001a076c0038c5d191206046468c170b42180e07c8af48b4315743cd8ef50c06324411d8b2c8303000c62e855d000e2a8c0ed800d16de105c57a8c17047a00fc8b78759210e1bb43c6930f165a180c11d8c910afa168461e818124b6481a301cbed279a1b822a0c007001a06942a0863b0c062b045568b6f0ae21dbc5478895154a15f43708aa08c07180c59f476f87ba001c00686990d2e06945b78571112a15542bd8593161230a460086e1840e475236ac3dd0d321a5c0d28c6d18e215c42c985548c0701dc025800d0c0518ee2a083dd1546076c34c836d0d2e0d8c28481a5199e2af42b888950aaa308c5fc859319a60a341378a03089e31140c084a28a8315042dd83dd001a1a6434b8509034a17dc2c985550aea128c03b8509089e482c25445618ac219c4843878d2469180e22780988a8315042dd83dd1546076c00686990d2e069455e8ac5155a15642c985550aea2b242e08603246a184678d878c8c072af42c1857f15422b3404184bf26f226944da845d0cfa17f22e0c66b0ce22b3455c8713155115062dd8cfa8a570824295452d84224df2295c06101b91206620867118a10606006828703010f96133826f151a2a82152c9a70ba6176c8bb828d1315077688593a881570814030916b2751001e00181db001a1a641b6850d0d2e0dbc28183630d2a06946408c6107ba328c0558007194e15c494688950c06306c2bd859317e20a346598cab040e09bc395899513161e2c2078751132218dc0ee4007987e000c6408ca3054a32bc0218c610aba076c00683e517e247dc041926305de0c445ca8cb30bfe15fc0038cab0476306c59880650b421e2c3c991c122ce18ec25684b322c6327c2278ab5007248c2003c57f0bfe15741eb85ad157e1e3484380070f0d0f960018c8119460a94657804318c2328c2ae81db07ca1e348438cf915f2306c9df80f516610f962c185a0854b003414383e483031b8469e40ab800632046518aa303022be420b8ca7054a02ac65742a5854a30fa20bc69926e10a9602186090a1232dc152868909450a964f3824b183506060018c81194631840ed800d00a245440e782b90aea32bc0218c3f05ae2da42ae8b3b0daa421c2968ebc808719ac3388cb3187e1c4c64f4003854a105c0018ca3008632bc0c081db001a2dbc2b88c1b0422081c55a8c3f17e2012c92d8b810c2232cc2a08b68830317dc00182a5082e328c0218caf0aba16040ed800d183608441038ab5187e2fc492d85951966412c3358b950b4246043c040438086306a055c00d168630fa021c211156a434c61f40038086076c00680ab00062dbc5808e2f0f4a2b52001c0ab0086105c15281db001a20ac6678c231602000c59c823b17f208140798abc8007158c034847b090206043b8876f00061e5c84390e924364ed406f852b052e1702415c04301560a940ed87a51c5e16040ed800d167a20ac591859504222a4c592925b21a6412c5a48b45162e19ac8c187808f4b0a94006823b0f4a20b45f0821101e62a82416c2a50412081c0798aa48f4b2ba41038ae48157010c20b82a50f4a02ac41685fc906f16542f8482d905a076c0068697184e308c591856319f220dc11d87550cd22f848748209222a2a9460784ad21a61bc487c40ab8f4a105c41680431546076c00685fd1146448433480ab06da0d6c13186970d2a333c59c856319f2092c11d875513d22fe48749115095a18ac3788cda914702ac1b6835b04c6100441b8ccf0496279c4ec8b5508a51e9602185f30f4920de2c092428f4b2a8c2b88043054a00343d28c0b106e08245d0483798160a9461a8207157a0a940068207188a434c5c08c0516d920b6034847b173d20ae59c8b23040e2c7a3d2c6970476273c451847b1699010e20b82a503b60034021882b19c22dbc5848c29105a2b1466985810aba45bc1039087189a30043c690d324b61e942d0482d8422334a415c5bb0bed010e02185f68a830ae466f4043882e11e40068b6f15461a642b885d1047a20ac2ae81db00860fa4843854090574bec58040438ae200345b78043007e2b642a4cb8115d9150623c81db0ee2120220bcc6918c20a940ed8581082e2ca43ce87690f26304c0ed800d0422081c61c8aad17d2434c03a84bf278631e44fd85a0882f15042c082a503b600346098211040e30e45568be900e2434c25f93c318f227ec2d0878b21d243b43c084ad171a0c3c20b454198c20a94006847908f631c4594823b17d2081c60942a583b600341528c610a822d8c1438c690b024f0c2a48af10b4a1e2c874879d01ea2ca23cec06908f645ca2a4c0ab054a15045b180550c220b5c61c4541854a10040ed800d0a8231b45b78af11826152422b879d18e2376407b8b288a93) (q (ReplayFast.packedGroup 6 0x148a375c3db0dd60f741ed8fe9200e10dc8094771848a3722375c7710dd63fc23b8c42b08423fea37bd3730862111c21e8fea8dab145c28845e188461b522eec37f1e6d0f8621d8d58852b1dc41ee83df07c20a542f085210a3a108464c8c9b0a210a561ee83db052a1bdc2ee429587ba0f6c14a45dd87ba0f6c2ee92088ee30f741ef83db07c21dc4904851f052a1bdc288477187b6148428e8c7d18f6419a3b7c3dd07b63f9c21d90088e130bbc32f46eb884a409a370c43f209d1b7e6a586d58852353231dcfcd1f8610947ef463186fe4eea2f0c5210a3a32d465b90668bbf14847fc45dd8a3e419a2e0c04718ed16b67d384b51d01159e07c852b9b7e05341228f968a4f15fc21d855d0cde1e82184c3090bbd077e2be93bf166e11f429385e083b701d4905405d80ba1114045410180c600dc38440ad8ad209149358f1e801b472425240078abe08345bd4003800e30fc056800d00064bc42bb85090bb902b6006800325e20d6c1b487af082e32dc003c003001a2c9c1b6835b015a001c22892550a51001e08080032792077c003859907ca000c9e480070b3216442cb81df03b6303c5f28c3d1b263132003c1df0202000c9e4800d25e2076c28185092182001c2958541137e26b420784d08a834f3c9f18cc88a57001c006800325e204040ef90c1015a4f2429585030a1231049f183e50b36134453f80f70a8230f2295c1df0202000c9e4859507cb0f94607400783be040400193c90b8218c400385c103be04040018577034a14aa003c5ad095a159c003452b8a5630a444a83e48c63164c2ca83e50981170608081df0b5a4f8c006800325e243040ed89ad07de26d22d6cc4103bf02b40018577001a14240ef4567815a000c2a4c44d2351001e2e98101015a001c00193c9001a4bc40ed859d0a92159c5b784c10b5a325c33784b3172203dc2e9836d06c60a445968c1904e20c3c8608a128b5b12bc5888dd927a5159e64684af01ad1526056847908fa4f52295cc9119e612bc66144c1982e30c42578c1e87cb081c5f24101815a000c00685770a1204042288c4503bf434c0c041019452000a056c00303be0f940568631191102b61f2800d000615dc2608b8125e20b640ef93c90af62c9c11e83db03b61a6434b81a5015a324c5b2855b006a305c108820921022fb43c791110e52324414f92fd02a2099c5968b91061e4aa2056c1a5000615dc44a83e5098200349788101015a000c9e48593001a4bc41f281a50aee225408084c105b2077c003857b164e08f41f181db00c216b404591670f2633142d285ab0ab627e42a78c2c87cb003400192f109820b640ef8b27047a4f242bb81db034a2ac456488950b262a9455e8aa1158a170410383e51bc1130655481df00064f24260859b187913060ef8007001a31245b78c3d00064f242bd81db0b2614ac6078c4d09822f920efc401000615dc1ed86990d2e077c888854908b6159a2eec2d90301159e0068003164e35ec29445498a92000c0ef869907b61a5c2bb91110bba4de4626863b0006126c2b3463b800e00346678cd316de20c458045dd8a921a6400183db0d2e15dc0ef9111001a4bc416c8417186a33741088cf50acf018c00388311706156c66b454988021a6400183db0d2e15dc0ef9111000e00349788b2706b61a541b48ac10b9a17ec294845b270213d424d849d0d8e0f4c17344178a421e520efc1df1846076c00193c903be2af40318401000e00345938695082e16446678bf919b62dbc102852b01163afc36f875121d2363c88a85cd0c6e14a49c089c4882f2fe40ed82050acd077e0ed81df082e2a945508ac5040e364a20bc40100064f242ce8007001a4bc40ed869500c6040420b85dd011600cc2a48b6f190a309a2eec6df27562dda2a4cae91b262c2220bc007001a2ff46008b6f10622b920efc00700064f2400692f10b22105c080854917fa30245b7852b17162fd40ef8be48a93003400192f10202018c00381db0b5a15246f28a5a8a93076c2a493a88b5b000c2bb800d006a14ac5b78b71170231222a4c003279216440ed86df22ce1d4487487931b1e44542d5862f27f63152295c0030aee0034019854927d9105e00193c90b22003497882b903b62a945508acd040e2aa416c8ac90bfe19ac387855b2115001e00193c90b76001c2d68417156200340018b270b760db41ad826303b64f2400385ad157a1564552857b0d2a100431d8aa10a56081c2c885a5159a1e2c06485dc8c77000c2dd857707b61a6434b91110bed16b60068003164e16ec1b6835b1df107760ee8b268a8311ec23c8b408a572ac45528ac5154216b423c826f237e1e8a1b7c4d30cc1001e2dd800700064f241b784178b2617da1b7c00d00062c9c1b6835b04c6021c22d81dd819214a20c0cb81094d0406043836d06de0d8c9bc821126fd001e2dd924f000616ec00692f106b60da424d849d05ce1e542fe40038006001c041859b0302021c8bb909109d61172003c101000606040ed81dd0ab2001c6098be900c214ac3dd826727ae31c2003c0070202076c0c0800303ba2884843878d17322f8410886eb15fd07766348c2317f200e42b181dd07d108261048583166904060018aa3001a0db41b181a5020231b436a85710ba622546098541051a2fa4137898c8203000c1ee81811546076c34b81a50072) (ReplayFast.packedGroup 6 0x27644a1c435082e32ea308c5630a1a11bc001836d06b6097c3088425086e10fc0a68b3f156a011410687730e0e1c2c3a88799167e26048ec8217172e0c9c5f846118ac6000c29b89d904962b84308821101f22a72308c6110b4914de2b18045048e4baa06bc003194e2f34667856b041a10dc4a186850a6e15fc2c180d717862ff24a1c01b199e000c34c86970af2250c2bd85830aaa069c5fe494380062f343c4c56b0a6f14dc392ccc50f191c3e8bb8c5c8c6b092c5704589928626bc4c58b95134d1016284850309a2307c2608c1b185210a423c8a6283c3000c5e8824719c106364c1897f08062612020c04119b9017e0ff8c348083017c64d83d918b2000c5ee819d0a061a54284855f0082332c21781e119ea162468084d1095e19bc5358a69031a26a420283350baa18d4519458998b2000c5ee85890406083c605925b15a116260f08cf500be326c0208ccb18b216245e18c0b00be326c0f08cf50082332c217800317ba157c3874589885e16040018bdd0abe19a433d85a719fa1e343c590ab21d2124c0088de316f22ea45a68103062601e485b814b181612b492d8c2f15a1078602f8c9b0082332c217858118b2000c5ee86970a061a5428481e1181616542c487c90622496c33d866715a233f4256820f185e46043d8458980361a6402f8c9b0082332c0f08c0b0b2a069c21785030a12340426884af0cde29a4974868a83c310bc0018bdd0abe080c03781e11a024c6c8c0919e83c301bc0018bdd040610bc2c0855f0b224fbc33493b703c21e2c17790e91925010602f8c9b196a316402086811786302c0c6800317ba157c02f858919351c3e8978c348b134fbc2c88cf50b1232da020c05f19360104568843300062f740c6858121ba10cc0018bdd00c600dc91f40419a02063462c836d06c61c940398041042e0c3c8b28c191546455a020c05f1936302c62c818d186a1e240208c9f18f90106039800317ba157c24d8cfd16ea1c3c85b878d020642ac0208b788f13017c65a8c9a8e4b340402f8c9b0a0614245d484db096a1c946058789196b10ac65b472580be326c62c821700ea26a404c8425009a31f20c6c00317ba083461a405f80062f7402f8cdd040632d202fccdd18b20634665805f00062f742af8cd716f20104855878d0e4a34042bf800317ba157c24d8b750b4501060018bdd00821a5c0da8493057233f4343914099af017c0c6849d199533168438dde80bf337466b8ad1186a33140018bdd18fa15ac022818d19961c94680857f041214dc60587931642459c262808b00be2ea266bccc518fa30d464fc00317ba106464f4cc598fa337421b8cb6968309bc450418d831a1c946808cdd00062f7463e857f0cde10ec86f88d991b21e320c6c4dd0e4a34040018bdd0a06142466e855f198a4c6c3c58751031a2ea426a91711642302a0c6c7251a0233740018bdd0abe331498d878b0ea21e34855808119ae2b4401b8773031a302c0d388950ade2d020c6c00317ba340466e855f26361e348558037036a0ae43c587510afe137462c806102ae348c5bc82ef0942015c8a790970d1606341a04cd798b2000c5ee8535181630d459b8bd7169a03cc5894cc599ba110465b47258b2e1c948798ad08e4b1c945d48c590e2605546654cb5a2ee302a64fc0f91625324e2c886970d2a199c256840b085e3372642c48909d2128a63dc01b075608c4155906519d205a48f792e1005e3d7c9834c798d52197263bc36506ae0b8a63ac059164e422472f48a1841a09144504c2b803602e48cc4c09803602fc78a4c059a8635242158d449743006c2b889ce973f006c37180949733005c8aa4b95960e415486a4b9181d60ec48494b8d86ee4b9a5c5c3b120992dde28a86ac96e30ebc359430385520c0a5aac3a316a92db619590be96d337f49a48fb296cb0e9483f4b63818a09725abc47f20212d5619591ac959f0e845674b4987a63de259ad1fb166a08340ff8f42968f1b0c3484b4587521aba5a1c24d048a3e6a184c28106112d06675824718692cfe001814d048e306a52dc36d14b50a5621584451a95006e00d8195052a006a1eec20b03fe08346984295852a0f7259dceb91d9a08146904b359e62080c7bc4b1798564e2a57fcda5040636624d2c37f13492b361238d9695933b8455fcf25040e3b2a55cc0d3236d2a8e075914694b7000c12f4a2986e638ca510c335256d1ff61bf87fc80530e240144a03886635324f3c3b313cd27fe1da92b893f7173479147fd86720f522eec32b0bb90f6e27684a2805b000c7354029818a41da011c1af053a3b3200dc7fd003600b4014802307b622aa0b0c1610df61d341df43df853209f611480d904f90f6e1ef83db018e11c24fcc0c7180527a683d92a693cf17ac14849b7818e05c24dac37319a926c61d9907e934b0cac733499586ee33524c8c0c51805263615583af213d228e98f9320826b0aa43178134905b18b40eb8f4490573b7476482051a511fae1bb8e328f770aac19587af87460c7a14ac29509ea1faa3d2c2170eb91e8e1d78efa8dd7141429143dd87ba0f6c22986eb032a1faa3d0c51309a11e6e10681ff1eb916b62d68f8e8f2f144c26947959f263b441268d9e8edf0e9487a46eb8ede1e54375476f8dd6108c21a876e8f2b0f741ed87951fd611047f34795885e10a47f947818a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23429382a509a625f40c6826d1659149e046836d00ea0d8c038828b00e6000c34c835b0d2a0da4344849b0bee17c42c88329093a0bac1a142ed808a0bb400043dd966210ac596430197f22fb42158bf085db487410b804d0d320db428683630d2a03e407b847305160ffc29d830c854b0a9412382ed197d0786403880b052e2022080c5330bed027e5f88441082e2fd2029c50d0a06142413692f88087013406b80030a1a140c284814d17922f342ac8043177601dc0298441178a1c4c24d809917b22f540fe82170afe19ac5d685a30f161d448b88f0d16f9014e284850d0006140c5e48043177601dc5e685590132085c18040438006010c0fe82071c722eb2021c003029a10ac5e6855916f61e2c874879d1636010c07981da80871434079847313b1000602280d70082000c0218053013e00040a68bc9179a2a745de84450ab208445bd897f0bee1e2c10f90e90f3a042c58d400180061a540808a09041a157c4f0897f043e07843c6878b215643a43b98001006e2ad45588b8322e6277456241e1841a0784640858121b9078610680070b56437433486291786325a080cca3199e2af46448565041610b4080409f80a6035c34c856f0f4e17442f9809f03c2328c55e8b011912334c105883083c3006c04f80030d2e1a54504820d108a27844bf89db25ba087c2bd81e921ba27243c685db21562f5c584409f80060782029c00300a61e9c2f9809f03c305345e48a9d177a2b845e882111061027e1228b01151e2d6457a405380060a942938053179a333c5ac8c8c80a7006c29381db00a6000c1238bc9177a1114108855916f6160403191390f162e0c412803503c211ec5a98b1b013e042c10f8bad104e322c6f38b7c82171a6434a8595051217c2021c0450082000c08580430a4e0f745e48247199d149e0018a9d048e2b021eec041008a042c02182a5000611141ee8bcd0abe00dc10485a08833105c26a43dd854a11140018559048e45dc180cbad277e17dc7108b1a854b2cfc65340438802000c18083dd029a2ad4106855f006e1dcc38390ab0ea21e345d28bf1034e22542b98caf0086168c2bf82a487bb042c1ee8e210bed0f76180800301ae0f7454e820d22ee2a4c001836d06c6087c145884915410f760018445042225fc8bb821e8603042c00186990d2a2f246678abd0aca082c01b90e70e161e64394829f04ce47649e88cd283b7000c0ed86351799076e12382451609042e06b80030d321a5c2b787a70ba217cc6f9821f0216076c0a68af919562d045f841db86da0d8c1468301040e076a180c00315422eb4600936515c9076e001858303b60c0454e8bd115c21114137803301550c062af82450c222a3a0edc97f12fa11141378ac48217000c5e48abd1602334c5fc83dd048a440a06bc00306da0d6c12e87a714b501160858c69194601044a1810b0082011420b80031792082c55e81fd03fe2fe40ed8d3c808b042c6348003179215ac02280d700821a5c2848417060248e43af86d9036a0ae425186850c410c0628492da8217035c020800302160534630856b041a17cc6558563000605341068c610ad601141b1836927be4f6c21f87130d122ad403b830117ae06d457c82b9008e0264079821716622fc48d48b7f098a0ee49024301800605342b580450e1a42b41f642a5996619fc4c2410b81ae010408582a50be610dc001841917a2083407c83008833000c20c856103fa081c5d681db24b62d4c5ec85270e1f105c5e245618afa10dc2848561082e128a2b0c0030d2e1a142b6862105b646145a944198afa10dc10687888603000c5e8841916110a9602080d7021610dc15283010be62b12180c003153a08342ae8562854b010406b810b086e15740018211054a17cc5e883010e550a9602082a516b2084421b855d0be615842b1c7250e5515868bb8c90854b10dc001836d06c61a5410f8561175a2a8410689af16b217cc5f682a51801158621b855d00060db41b182070be60a344c5826f17a22b1402282088217000c5dc855f02160914578856117d2158c5568611888a00dc104456397d2000c5dc855f0ac64efc0798b288ac72fa49ef93db0d1203cc5948b7f0772199427491a88ac3000c5dc810b048a2bc42b080f9155915860018bb916b21c3a085c0031772157c0858aad088a00dc1048b590e1e2fa2085c36d06b6000c2b0825d0be631c40858be901e61ea4594410b8036011c1b48509034e085c0ed807522ca042c944456180062ee41068561155a158c1b6836312fe17cc10b8c7117d20a3413789c88ac3000c5dc8445006e1dcc2f990ab18e21e342be90dc81af010406b8c690ac2158e20b93da8ac3000c5dc8c6d048e1434237836d06b6097c4ec40d78a1a11bc020800301ae158c30885791302211c2b0814d195e2cfc022820d0a6e1dcc9ef90ab008643fa2b0c01b108e000c34c8697086e14dc44985f717aa15542b08591178a2f64344866b14c1211e00d800306da0d6c12f86990d2e2f24651824713b2211c21085f727f215524c0c01b0a1a11bc001836d06b6097c34c86970af615544c08bc9048e211a4c0c57f1306224a308c04101ae1434237800306da0d6c12f8685130218442bf8583130627641238bd917862eb24c2ccb317862fc24c1c43727be4f6c3898cb293030104001836d06b6097c5e48ca3048e) (ReplayFast.packedGroup 6 0x8bc512822f00821b0451142ed8002310214fc22f04ea0374000829f04ee30e41508c3d05da0bd61068c0e85db157c46c914c85431a5c28186950a1219a43e48540853f45dc13ac0dd000209d414f8c41088e2aa214fc00101ba0f94001827504420a7c4d680410d8226aa14fc0dd0002000c13a804106b60da4334854109020a7c25082e322850a7e0018c41176a303c5548be51872160c03086e70a6e31342f98c4884eb000400180dd043a0f9428685030a1209d403993b101f202643be804d27b6235a13ac0010006037410e83e5008209d436089ab045f000411780dc84ef000c5da427586c60da418f8003043a0f9428186950a1209dc2a084d504ea27144cd89bf0c6e33242208cb284ef140c34a85091e0a0dba13ac695135e0d8c1b4831f132e140c28484d5054226a2128c67922861292117d3e5188107ee0018bb518a20afc5af41db8006076c5d88ae9049a309a085c02b028903760008c448167000c10682071759010e0018bb08003000c00082510086157c5d8404385da0104000804303f60944296840517c20bbc00180b315de1e343c590ab0ea243a4473839707a603745ec8037036a1dcc15c82a926861cd41a082fd02aa1a2466440dd80061a5433f829f0cc212b488a8bbd006e09da059c2510002010c0fd82ed0a5a10145f080dd00061a54059878d276e18b411740b384ea042c128800100862f842c1819f215602cc3c34275808607ec12882ed0a5a0374001821f1051042e02080010086042c0fd825105da14b42028be105e60bd42c186950bfe189c31985a714e226bc3c58685067a1d446778a4b11ce09d41bb90f1077902ce02080010086042c0fd825105da14b42028be101ba000c34a80b3045f087c4d740b38b06000c31685a70f161e4c3a8916711ce175c1178cab17a200dc0da877300ba02ca202c0410002010c0858c2905da09440fd800100061014021800117c110160308bb10afa348c3a8878b21b90bb606e800115490a7e33f8f0481bb09440fd80410002010c08580f700062f845d88c291646157c101827900ce0372128c001184507ee0008c23000207ec1288c1b0882307a128cc1b001610dc3898c131862126c5cd41fb808600040018be118362ec42c18203088210dc2af85a3183e304c3c6849b215630b4249849d16b5042e6118c1b0216110414f410b9846000c5d88be10406306c34b810b03f6094460b82ed221a12b4378841709810bb66118c1b021607ec34b869505de41f4618866f053f105c60f425180062ec45f082030b061a5c34a8e210b262c8c033841721ba307c3c5866f0ea230c43848d2283f7042c61180031762157c5f082030b061a544d68a710b4e087c3c5875121d207ec3678c1683f71a5c037840b1b1e12b431b86f11861042e61180031762157c5f082030b06174c33486850cfe169c6168c310f1a1e2c8558751092645c45ad8b850206042c02493b100e60cec19a92210289042e3c991670f161d443c690ab1846000c5d8855f17c2080c552803711ce01743b981b5045202ce1be873c813f000c2af855b17a9010e00080410086308c20b801b0d2e1a6488885570b2a042c60d8c1f0882140c2848b230166027c8258c17170a134c8e940b38882000c5d881fd042e2a9401b805d22ce1e4c2d5931b0cd22f0c61840438082000402180031846306c5d88c290166305c23c81fb134e083c552925b082e10120fdc0031762157c0fe82171706018c55240b39852308c2be8043034e225404f81fd042e2a940598c130ade17da059c00317620c6c86e409f81062c8428185090dca12fc20c4053a7be2872022ca091531010e8bb800b9846306c2158c16800301040228001009a010c3d385f300a60634001836d0a1a0d6c281836306d21424146800b16022b845728af91612077c137844115b61a24389849b093a2c441758b0d15b219ac15f89f68017000c128800b029a2f24220870e80170c0401e8245013e2fe4137854f053e002c9338726813f027c5eb870b0dda1c1c3a88245007a07ec00580b284a3000c6698cab17a23004106855f088210ac5eb858319863244855871309361e34679915319dd077e5808af908562bd2029c04300821a6402280d70ade17cc3d38001009a0db434b850306c61a540c6828d05da149c03b807300e209442ce818903be014c31189571392282c5029251048a11f457c45278036011402187a7008217cc000804d031a0bb41b68363051a1434281850901ee02a4029885b005e23d408a877c80a709c40298b1e83bf000c0a68bc9175a077c58d43dda12e0cb48a742ed8006334c5e88b0918022f5c8588b8e831b085c71c4043808a0004026818d07ba0bb4021821701310bb606b80f90316076c4724043831a0114000804301ae0db41b1869505da099c146828b0ba6034c7108527048e333c6468bfd0abe4f02293c9e1236e253a176c0450002010c18083dd031a035c07b852705da04042ac826d1e2627241238c8c8ab32fe41248bec8a4f0404180869516722c7c59e8b2d0abe091c03780dd13c2253c5ca89da87bb0634022800100860db428183630d2a01d4039807103120a2c180808d0b110c0610681ff17f10bb66518bf10abe4efa0c6c041008a00040c682ec854b0f7459c418d808601dc03a830103fe0db41b180710516140c03980d70a12)) (q (ReplayFast.packedGroup 6 0x840d58c5906e2061440183b5076605143ea87dd025639cc0eb93270fb106161b993370faa0dcc15481a7076206143ee838f0fd63d1c700933d0e91061e01580190a4e048418f81a9035618d41b88221030e200a110c3a90c65061e99287f3217613b4244854b0cf208840c3800b0949061e010802b09ae13440c381448443069c0d2936304421f6231ac5090d2a140c5af81fb000219e43418803188234f499281570fe62aa422684d08c670ed435c819a8ae7145c991431f80320084015816502c6149c090831f028a15cc319880d02562e1a319c02b0042059418f8145034e06945f18bb3170e2d7417b82bf18a6313c33c8c568ae70c7c0b187e0863f0d840b281a7004200ac0d5831e8a4f06ac0d2861d05c91436428860d107d0d9e28a92b2863f0c7c181d34b06410bd62f586b485c3079485f42cd82ce05a4017816f25a1096e1d2837f04620b3412d836723de0b8c0dc82f520c22a9c0cc80c91365096e28683a506fe41e4118825b20a6071c62582e119d2014413b83028a173a3c72381511a89096e17083a504620dfc62582cd04b60ba42b680f505db0a44176828a85c3143483283a520c608c41bf906d04ba0714170852701ca451a170c37f04620e9462582e101d215ca170d12d00f62d92166c2310a1a0dfc1d282cd198247bc1b842cd81920e94118863320a60dfc28682cd06e20bd483081b905c2142c9bb8c7b02d603d40cc828b23ee18d425186ad09d61d8455388d68d5b47dc318845709f918d68fb849d08b614a2319c231074a0dfc286804f19d20c0c2f983d48c5318a45a491b31d9918a69728ee904223482286c37f06d2000c17182e5074a0f5434c836d0d2e18a408f84a1022e18cc286863503b617dc00186990d2e035c13b8665843a2cd440d463581ea0c0c06b828a8a1b1a641b6850d0ba217cc18184708c67000c1b68a5b04ba17cc181462986d2000c9b346278c9a4d4a308cad302f1180e155928e8baf085476345aba0b243522d3c2990f69168632a864f013d16262e98b448ae708c41459077174209722b2c5170d59158e29a845284b30c3c60c425384a609641b84561885e19bc900919e8163092c0584559964e4dac23b455780fa429a2aac5af0b26027a2a7c477163a05322a2c4fb0d15150636085fa814716c405184648037006c6f3453780364e52296c01b1821149e00d8d7489b3006c63f44c1803638fa08cc01b023112fe00d92e88903006c8b444198036325220bc01b18e5101600d8ca487cb006c388436380362ffa181c01b155d0bf600d8a9685eb006c37142ed8036273a152c01b131d0a8600d8a90853f006c946427780362e8a13ac01b175507ce00d92ce83bf006c96e41b3803642520d8c01b2511037600d911c81af006c888409f80361552017c01b005d014e852854508c9010628b86450d5900460088e1b08f64052008c47908fa382a005c07709b1001e2bf855b22a50006003800b0002037407b8aa9088a30fa003c00101ba001c1f280110082000c1b68363043a0a2c5f28b25181e148413689928017001c0008003043a000406e800707ca004414f8040800f03740008003000e089413b805319b21654005869526f226bc4c59177134e176c6488bd116b22b12029c0010006001c1129379001609dc28183630d2a0da40d9807b03121622003c075001609dc00080dd002245dc1b1836900a606cc0fe809f01f2000c0038bb11852305c60d81df1709001e00181b119222f445848cab01ae001a0d8c003036205345b38af88363000c28685030a1206c45dd8ae11bb203dc58d41b18abe2d9c57a81b115b9077e2af81b180da2e0a04fc27705d9014e176873922ee014c0fe80f703e6303c04f8c4c81af1e348558bd6813f000c06b878d013e42ac5de8bd70c05035e00190dd1769027e001878d0f1642ac8748de316362f5c07c8ad480a701d40fb9165245e011c1b6835b000609742868471257d002e13b80410002037400882a1013e45dc001850d06b6140c1b485090016014c24d80d705ca148407c849d0cca077c0fd818f01ee0a940d8824504e906c64e389d101b2252a04fc001002201043419177013e07ec24e8052813f0a8403a82770082000406e801122ee0d8c1b48053013e07f491781b2813f45dc341867d0016027c334800301f203dc0ef82ed03e6168c276878d000a42ac12281b085db1a6434a8836854303748bb8a0884ef03748bb8277141201040008011000609dc1129379053f14844d5427780820374008827700060db41ad83630a4203e412e80f7052217cc0ed89de84ef099c8bb80030a1a140c284800b01f2077c4508275977610ac0a6422f88f6400a0f9c57f0afa33ca008c01101ba000400182f5176906ce3a1832303e5004613a9177000209dc00d80dd0abe000413a82a1045e1a5c34c81a7053e00442b985550af6169c3c8877f0b320bb462a8c3d095e139a008c01b01ba157c000827505420bb414f822f034e075400186990d2e0d6c281869506d2142417281b30ade15542bd85990b4e1344347878b14d226b45388a2521d207b461e8011146e12bc1cd830283670004624800306d20d6c00082e501ba157c13a82a105da0a7c11782fd187a07ec2c0914d00ae1e343c590ab21d206cc0088aed17120dbe081917e85fb000c1b4835b00020b9406e82750542) (q (ReplayFast.packedGroup 6 0x214a286c811254e22ba1c1cd6d1d5a054472c4185830a062c134c1910ff106160c287d5032a204a10dc4e90f0106161348665032a14340c2821b25ce1d2c3df81a510e2213431a90e50706031c453466584d20f2e1c383ca84d34c9c134832d0a1a197e1bb92e70e92415c86b87e084d314340c2802b0032048402f819b20b609a2286c05f111606543f143cb8356069408e82ea860709e41388f3284374c9c02f833b0442086c4454243834e06a41d8870e84374c9c19d8335044205740be41e1834e06a41d985eb051906161b98375107d05f6438887d18de204c1b98c3682bb062c993833b04421fe2085c3ef2746436a02fc05f074605f4085835306720c0c0c9818482170c0c0be805f074a0e8c1d483a7071a0d4c2a580210056154c32f81e110a6206443488bf021605140d38509066e1ae441c410b903208a40d381ab034a0a5c41c83370436025c17180870216227c086812b09ca39cc7318e9502ba0bcc12186fb0e7d07862a9805f07520e8c2a5865f060605f41d283a7071a069c010802b07960cdc0a2850d03c2199440e88350c5a04ac73b826d04de4a7a332c1a7034a1994316812b1cde07fc73b466590a20a5c433450d834e1434332862d102e219c35cc1d7025639c2332c1a71e7a3a1c0eb812b1015143640388350c5a04ac74343cb8aa6017c1d483a30a96197c18183a7034e0f2c08585099f0239ec17b8f308217008408543cb834a017c1a9817d03560b8c2a983a90746152c32f8303074a069c1e5850d0a122144416881a8a1b069c0d28867103a18b47a281ff1dd9142614b86b8879719940be430382fa017c1d1835303560694420830310420cdc171811d0fc10c0e1d183a510ae0a5c18181a51dc20f24766430387460e9442b82970606080c1e58fae8607069c79f83c91e6105f602f83a50746150c2a981a50a1205f4286862106062104435885710420a5c0d78edc860705f402f83a507520c0c43b86cb10a50c0e2a185530a1a188402f83a90746152c32f817d0a120e940d2830310762154433881d035e18b479643038a86154c3108711103620d440f837d06051c460d381d71e763db414b862d10a11b2e43486cb107105f6393805f07460e940be88570752220c42087110a12150c2a986210e720df40d381a51f6e3dbc392826f13d21a6a0bec50900be0e941d183a90a96150c2a987270cbe1884395817d10ce18b47f183c920a105f6388872b0a86154c39386210e26142402f838d0e7a21d442882a926861bfc39a812b05f209b40be473d8aa60ea41d1854b0e4e197c31690510e730f24993472b80be0ea40c988028e27142402f83a307520e9c393854b0a86154c32f86210e263ed2393c33d264d1c4e0d38f3b004200ac17b81451d091c4602f83a703261f52365c1a7034a0a5c0eb81af1d6d18ce2e98b6904e209bc6fa45098a121436110805f074a0e8c1d3838d109a204c43e886310e20aa49a186ff21ad142602f850d07520e8c1d285090c1a1f7c0cb86348a1318cc1be88750a1222fa319c8810c1a21aa284c86704520e3430682a90e8a1f4c58388b4860708a43a9405f860618cc02f8199032600ac00c81210d961c442a185530c42142400c81a5004e2f7461a8245048e2c4c6758bcb09511c460158019032604842a185530c420f4c0fd88708d9718cc2a185530606017c310850d19fa1b14426405f86061c4431982210d960cf441981a7034a302c02f8bdc8e230f4c365c30306b61b0c1ea46b9823a1f62319c6650c660c0a332c337264d18ce059830183261f62059c1a7034a02cc6118bb104062f82059c1a7034a02cc1808bc8860718cc18181a9004206ac1e686b88c6718cc0d381a50cc918ce1818633035200840d586b990c20dc2319c3d106061b2c07c81a50c662b346d58633834a09341258ee087070e0c126824b1db90e0e6ca82471b4d0c0e36587110e260f3410d86b906fe0f3410d83030c66069c0d4872b0e4e03d41c1828b10aa0a5c7c146338a86154c31081a7034a206c286863286070f3410d837f0606206c1c1883e86070dfc10d81a70352008401586b90e561c9c07a818f07060a2c181886b101a21540a2812b03ae39ca395c1a7034a093459d4727834e0694393824716751c9e0d381a51b3234141008d868e4b3edc1238f2e8e27069c0d481ab034a0dc40b18bdf043e1f62388c1a903560f441b883d3034a069c5ef816304361f62365c0850d9641e2319c82b0c663cec1008d3e8e1f03ac145470b9d82081c78b4709834e069456446e7834e069478e8f6503fe3eaa371ceeb1ef609146d646cb834e069436583cd16690e0e1e68383034e069459d81af0fb51b2e35c83cd264d1ae61c187d88d5b06a40d5838126ee4dbc1b84635917218344384633841607fc6994527960e0f0c3da4303834e008401581ab07460c0c0d381ab0f5d0566043815887370e6c36590d6875b480c0b590da863f0e4c1ca8818857b069c0d583ad028219341944221832a06640c887df0fc61f5427b837304421e04134ccd50fe508861b984f70d72147c9738cd510061d2490b87f2830f13dc29141858a4e1f7c01580190a4e048418f8187030a1f8c1108c5920f1088615481a7004200ac0d2838d074e0e940a287d50fba04ac86b8e2b1ce6398c37f82bd0da209a473d4185830e00ac18f81a70352) (ReplayFast.packedGroup 6 0x27a013c019005d008603591ae8033078441083c902ba017c0fe81a7003200840d28d2b013200ac085834701662d441c391e1004e197c44240b38056057435e882100be07f41e4810b068e06940f081a71a5602cc0d581a900422f6c11080271122223c407852101f2147c15d8095111241e4183830b22e908860ca802a821706ac410832f044100ae41083c902ba042c12181e10d0a1ab40d5832f00be06940d38d2b003206a401580f7049a1cac30781210336207415e82bf0009090e410805f03fa0f241a381a503c2069c69580f9048609362a885430aa6152c427424383520694835410b80be07f40d281e1034e34ac41083c902160d1c07b80f92726017c0d281e1034e34ac010882103fa02cc1e4834701f2006404c841f03560bbc0ae81a917b642145a880050d5a1b1c408869d0d4a17cc373824d1b4a18e46d4410b80be06940f081a71a56008441081fd01f2057435b86850d1208f41218019013215442a1880d021617da121c05f034a07840d38d2b035606a41d5891a83c306ac41083c910321c241d581e10486224418f880e8357017c0fe882107920d140ae86c10d0a0cfc0d5870904860f2a0d5c8210792017c0fe834502ba1adc19f85510a96069c0d481a51a5603dc07c81ab06a60b4c145830d10420f2402f81fd068a05740d281a71a56008400c80990c6a1a242a8854325ee17420d5c1ab0691042e08585d0869320841e487e28357008402f81a502ba20840fe83c9068a069c69580f9012a02cc83c80f70032026431a86b70cfe1a24015818b028a208c1db8349051e06ac3a485d30be61f1c373850d08e611bc8f58005049a2bfa286c05f03fa20841e4834502ba1adc286463580be07f441083c9067e069c0d481a5047a0e1431a934d04b90f2e1e5819a8dcf017c0d381a50dce3b641018f38904720841e4887900be069c010802b034a0514407812b1cc239c41018e829043017c0d381a516691c2640c87088793017c05983c88d5b017c0d381a51dba3cec1018fac879305741e486ac903f3054283920284fb176c13e481d80be069c0d28e311c76080c720481980be0a7431a470980be216414b8634878f12bc7ca430182a639ea151c15302ae344a0aec70900bf0c040d381a502ba017c1e9821c80bf0574180805f1032069c0d28c350d5a0f1c151415d8fc60c040ae81a9034a1caa40dc51321212066180815d047a18d2180c301032a20ca40bccd101310c0618080271045017e0d481a523e6017a2d5c5ab2179204e1b085050d651c9604e87248fc7009c3f148118d8e491c1a2446f8a960084848844d089e4b14237480d8aa2152c2f8480b85521b42404d0570f8e49849418b02900f122427484d4900712fc3f947ff8d862b2a3fcc377266d1fce0d990ba8f0347dc9c1471b8bf616bc2fe40ef8d821e02076c0ef01da00bc240871a8fe3088c025821c8fdb03fc03286c88267019404e81328fcf0ac495547e18aee2e023efc04d08a238e21f5c42d07d51f7600b801302950606869821903011f6e3a493968fb309843ead2f108ed1e661d5869721261a64118828b01ae172c3cc47c99c9205446a347b587560d9415982ec8f5f2d0c6d045458d821512129c00304a5178621885e08dc310dc370431586ba0c523d4c003112d1e761c092ee85eb0ecc17a436f87462db2027c04f06dd11ae197898c880b0d7c20240a388d6028a3ccc35b14b51e260018a9c849f0de412741bb869a06ea3bec38722451dce1b992f48ec30dcc96b4753a7924362168c00305a110161b6840487cb1adc1f247458a2e168435847438566181a39fcd850e911cf61188bea8e73032454a46358c6a1cf439c46338c66388c1368f6a8e7b0e040d481a504ba03140d481a50702097406487ec8e7318d439c86350e7a03143f1473d8c6a06a40d2825d07121f8a39cc1a9034a1cac013473587660dc2395c38916c518d602f884302ba206c14d883b048606aa0c2c18525cd0c7e0d381a90e5506ae02f884303c20c7c4298809034e06a40d588510c6a0eac395c28d0516174c55c41ab932a212c0d381ab06ee4cdc3088841024619343884727a4ba09c495346fd8dfa4982392c03d21c2439a384c1a70e121c4c79f82031f5d1c4e0ff820d1ecd1ab6356805e858b0aa4162471187560ca2307c02710d9182e307860b0a711b2e16a905a8d730bac34382e28cbf13d45db42e1865a0b82310c191028d09a682a9260804f0ddc01387ff04d2200c1ca862111461fca310c26910060e543fc83770a2613a424483bf0e921f1c58c87d50c42050482286230d3d1886013826910061ffc1bb8395077e1d243e3905d0fc109a613487f30ff2106e274817d8a2a05f2134c37704d233543ea43678a2a4ad2013c7f90a96069c010802b004e088436081910faa188440187a30a2a0d9c3f081450a461f7409584f109f61fcc3f3841b0fe203c406c84031ba918860c887d50c421f745ca87f08c43069c5c681858e92415c3e3866482fb1af4291415da64e05740c58195030a0cec19a805f02fa222a0c2c1850a86154c3109327030a0b540ae82db136e065400c80210056009c455415da64e197c0ae833b0ffd057602f81850a86154c310822102ba066a32fc185264e017c2a185530cd2188419686b90cbe1f8a35cc2690fa9199692e920d254d18d64208809123a)))) (q (q (ReplayFast.packedGroup 6 0xc780480da5861b845018fe6900f04fc05980dd0151014e0298510900b03748d14803891e181a400c025092240d23fdc1d705f11fd603b84d68823104422a471183e21c42083c10705151fce15880268a8712342a147ef962a17ac1d986b717ce1abc31e81a68fdb0eac94b4605862e18148ff47e99dc61f321e2c3c520b91f9635f92b28fc71a5c861465f8726197a3edc6c90e0d002600487ec82670024099460b8012182a36bc0090dad1b2600486c88f0f00243c34539801214e2369c0090da51f5e00490d08f5f07943cfcac70f0b03dc111477389f61a4a231c38108c51db62e685fc8e9f173406792848e8b114c2cb8c1c8e4f13e45e7470b8b9a033c66847098b9a3342127c7bf049e43ba373c3970f091ace0678a948d5b1b0c3fe465f871e2582028c1a700a1190e37f87010da21cdc9a3463983ae0a6c79845a1a6ae435a083c1070b4118d61ca8375160e0a641e245a180fe052a2a8c393053244c486a4543822a480a231c6c3261905062cb8462809f19640a0804e8a5f1adc4ff40ab815600aa278c51706a60d6435992d304ed136e350846f8ba617ea231d091219a0f6603e8a5c87af0784346425b846e077a0bdc32b04b502ae2478c86809f3034244851b14ba136c26a400f8cb20bd2004c04f02f622ec0078543009e11bc45e85170ff6058c34a84890a22003c26e84f1102a002432c92c502461684446801b87260ddc30840098b42013c0bd88bb001e139444e800919ca1542004c04f09e22054446817b117621fc095800f09ca227423788bd0a2e1fec0b186950912144426e83d7001214bc1ec811b023a21cc1a0846300d61044268925f0c4601cc03f801b0ee6350c7a08dff04da02aa231c517003a118c84b91751d160fd4126454389c622da237c04f0a86013c0bd88bb0b42223400784e3116e1224272889d074211bc3fd84dd07ae0ddc2a8861124060fbc0aa811d1f86354c04b834688df013c0bd869d08de1b1a2d0c04f08df064c3fd417b809e1fec237804f02f622ca1d6c38915cd05ee02788a9075a013c3fd800f09ba064c4db80c7111a0d4c1ab838710e605ec06c88650c6a22f42d088b709c24bdc44e463587264e5c997874882f7013c3fd83ad136e0e1c4398193111a0e4c0bd90570fb50eb602787fb02d6013c3fd83ad009e1fec31a839308dd18d602787fb0c6a11ba2f7c519016606222d0c48902c61a5432285730a2e320c26880810a2217b42f785a08c6b013c3fd88a9023a21cc1bd800f09ba4e5c4da8749116e415c31a88650c22435c0bd812310fe034c8f880bb01f601dc0354635809e435445944f1809e13c2307c235046640d22a9d3a308e1112606380fa801f183c2a9800f009e22dc027818b102a064c4468b8d06ee1d243a791f91152415c3b6925d1166034c2e9804f07ae0f6486a847d10ca031c05d828f01f6021c03a844900d6339444e460f8aa6003c30744db89b613ac710460f8c1e013c45b460f809e22f4237804f03261544459888d06ee145c1c980c7180621cc9cb86110e9204ac82b887f21aa196417a88648b430784230829e8aab179c0204553809e1fea2a8c04f1151152e07380e3004d003e02787fb009e11bc027800f0759150e40a84f183161fea25ec1d705fd11be0c58814875b064c446404f809e066427840efa54e11f492e40e188be00aa027c04f01c206543f440e18322038407784e508de13a410d86bd097a0eb2237c19508dd12fe2898806897b144c2a140ef81de065440040ef897e12f40ca80ef08dd12fe0c880e0897b0654077804f0fea13843f444b7882a429c29d801307fd12061ff8c8488331af420a923d083111be00787f48833179c5bb43ad832a2012007c46f001e4e2a027c191009e03860ca87d6809f152c27a804f0a4613fc28085150831013e2a8804f025a1202027c3a10aa2152c27a92610e0a1f4429184ff0a02013c25e927501c21fbc25b8801182a186430982750bf503862a584f524c21c043bd85510742148c27f8501097a038438287d124ea065c1d684bf110d12f63fa83ad114903861ec86370979013e2a583d91d4a152c27a83a10a46140427f92610e0a1f442a881730292154c3fa87ef24ea0fbc90190db1002038402745538a960bbc93087050fa215440cb83a107ae0f647f783ef114a221c93a84bf936a22b425f886e8aa3086c2a5c1990d7a13c40ca880506ee13d428f8cd50fea150e2448b190a6f1d245c6450d812e4cb2278c1950fc912fe2d48bc710f512de8b687ee890306543fa446f87b204b425b441991620eb440243e586fe444a005c59700150f2e3cd870a80a308c41aa82b104be41dc028802681df13c407743c9a0ae1f1c39343b78462279c35b8a9b01ea190c31e81a704c50d8e6e187ae86930eac19892b0863f1f748b2430d896612bc746430b846e02a2183c0eb051d0bf67468e95095e3a420dac20d03690af62af820d0b45006600c8802853f00643f940ed803203b213bc0190e8909d600c8554849b00642d0424380323022110c0191855006e00c801a83e7006429b4119803204620f0c019097d077e00c84808367006420c41b180320f920d5c01906c506a600c82fc834f006414f41a5803209da0aec01904e9042e00c885e816700640f9409f8032077a035c0190365017e00c81b0805f00643cf402b8032) (ReplayFast.packedGroup 6 0x11ec815497d81f601342384961810205024abc2372345253e29f853b0ccd028644d80a10bed252e2d4819a92870e1c4db470981921c2247ac37f11e91f3e36682ca85e70bcc13f42f1960e1f2c3e787d10e421c1417841b78e0e06da48dc0c7258d23d619b8f368a8f151c97948d9843a1fc49a84141828247d460648bd917a088446c44b9825e18bc25c43a7874e1ab2473c0e7252523663288ac3181a179c2f980e10c2e427246bc09f0bf922fe04f85f6917b04dc15641b183621adc45dc5c90bf922e6320930484d7043467b41758256190c0ba826d04d64a623ecc0c90b9a1f6245bc393162d195e35f85eb1595194632b8651116b027c07048af873a036458385db0f9e1f44390870504fe22bc39ac39d24e5090615483790e96090439792948c8f1adc323873519e11e1e35b85d8817742ec43380bb053d17662f585fa84831d243a5873b0f7e09022eac5d50bb21e1a2fad29b0be922ce7668de91e4e34b22a7c14d2536153a458c5bb250922be0ea928081c311dc23983f901c122b6127874a914f20d445348ab86aa3bca41ac8ab106a10f2455c4350882110c6a8407980f242e406a48a99ac625342178d54914f353c6b048a580ae0ffa443c953110e2572078c01501e12226049808f004d20f6444883d15090a8e69d82a31c52055468348a38b2200aa090c0130241227e31584e323ca49d2178c3a10452176c06c86d105e209fa448c89114b1227607292c8847f0de4397823f0da1225e0a48e96912b0a7414c8992912708844424891972a2942447cb1d08ed137e26f91968dab122436a488d90fa00aa445c12d17f5222627084e314d9221e0d78946910b11dc23983fb08c2009a441c37105060ca238ec2290b4e1c74965486187562182440d1e906511cfe39f83be83470e5498a41a18342068c39d42f185e2488a43fc1491d110d461a890d490fb0eac0f2833502ba4cd2373c6e717a506ae0d58afa9043208420a41c58fca071243dc2ab05d509f614c827c887b3fcc813843d1ac520862ab880a8dbf4dd437b86de9017164c8bb828e81e3004c078458986f6202a1a7c34f0c46162413f4813861e0ab23d1c237004d11ae86287a3109a11aa3fdc2a9076d046608c81708fdf078427c868a8e6b178c2f383d68dcf1c143e891a48d5f146c07585eb05ea297414792c10ead18162f3802a8a971adc2f587ef19e231aa296c12f0c5e1b9a1dbc3970ff5071e35b830303610716118838107521a542f586bf1362204c35783b70c0a1cd208bc1170372071208bc695070a2f6c11983af0556059467f811705d6185c30f852d0356179c6064117823e045c0ef854b14b9071634a838517b608cc1d782ab02ca33fc0e381c50356077c606882114b921e611b886a83d7031419681b920da31dc1198119011a07ac943425b86ca0d5c17340ed866a07943f880ed158e096c98848778ba60c1a43acc4b0349199611b835702e21994074806a90e70e4c61b4871a30e03ea437c1bf0449219604b80fa8237046c432866490db17a48d3486b8756444a434c5e90bf520de1c48231018a20da3f9c2310e55094e1d58163071208c4062872b20ee00a43f9825290cf046c432c11510c70394074802690c307948ca8ac690bf0cd40f2809704451fce06582ed81ca03a43f9405180060142014c3ab02c60e2411880c500521f8c41b82ec8ccb0eac14792c903de01aa16ecaeb05ba1caa121c3ab20ae1f1c997866506ae08dc0f7806b048605c242dc32f1ba51f9628b87e490b31b5c3af46498b2a17ea181c5cb0bf909be32483031bf209bc6f845b98b721192426c59519b1072630f811f0391203e04880fa8fcf047c01342cb859613422dcc5b906e119267ce8f5904da385213bc0b704ed104e32484128c530f4c31441f5909a07d216ec2dd101d1dce3608772836b157c0da43e587460f923efc59118f119161188ac68c23085c3ef4259842e0962170c3ab05c10d861c98610859b0d841664209888a08222aac42d229114de29b90d484871f9c12140418d6e01042aa85e30c89215e04b845a90ab03ec429c0c50335030670b8f5b04da3e7a05bc3b5018202dc07a85ee8b4f0dd42d3427784ee0982028c23100a121462759174909b2a348c6830f09ad080e101814c881f103c426484f83c21a3a426c6490b39212e2948b0f04bd18ce3198b689093037412e4203a6da080a206c58f0819080e79982031f3101460f78051173e0dc2423c0792131014615981f100a11b5634a86d4908b145c6f5423584c617dc11a93ca89a701cc03b925e891f123c42242cb8596134a3f3c13b0fcd211632987429087087c9dc909a84a3094425343cb87963b5479a82031f4121060f0868a80f73cfc7d782031dc101c603d8071044520fe118838124e2420a41dc5fb0e3617c241ccd391a5e081c6b14413882601d42ce483784c615c412e4835888e10ec6a6464583c21912419c453009a116a418c0d703f120b608b920290571224268808122e9191627686450d6e1a2a007c517001d20a69d3804d241114de82b8536904f0134850480582ce44da05ec805017a009a39ac69504621cd2412c079212d02962da80a49047050c09d8026904308ec40c4277876a17142e5824d04ee20762f98c0c90330aac1944805900a009a40ac46100d5204624c84708d071a0c34482e6901f)) (q (ReplayFast.packedGroup 6 0x2dc08f80b98b22196c8e6913a816f063c195837f02f60eac1f280b70b22166414780f70e2502de1bf82ab07ca0cac1738601223602dc1d58417080a238405c93068e270aac32d85991fae088c38943e586fe0cac3d980b706de2d540f781f1173e0f94141811f85560cac8e6837f07562304155832b239a063c1d5889d2276047c41147bb85560cac8e6837f075622743dd81f111c20ab43f348e185560eac460c0b70f660b9c88d8b9f0c2e105a456c0f90dc64e92454c5f51e5637bc23e814c91030eac440489b8b8a17cc4f1448191361202180cf77060238f244dcc8500ae416a1cfc89b14020e7c52c489b872a0e4450d462d94da29bc3168a34910b22147de8fbf08823f02442c8851f9e10dc7ea4885887610d47e8487b831623ea40ec391045222b42d3480d91924e2c49248079d6235cc0a88e5a8fd71ee42158d6a8f7310c4370844108523562370c4450886265a336ca0112b627f431cc37710e510c6454894d088e10c4804462b81b223ca307c44f235117864a08989133a2e544d14575868e0e161c2887a8a5f0bac155834489bf459414a420f980a137c772820f1f91137e2168cec895f3d447b084b51ce90c361868fca88ab12bc2588eae88372e648b2429588362034370829485c70b8c35c83448837203420d84390842356220dcd51085a3faa1b5c36b0c1d0da631582d1872a2fca164c17505a109de3a4848909d22c620e0c1c11182064447641c191da07040cc88e2838309dc47782c911e20aec47588ed09d20702164c8ed0d7a23b40e0827709d223bc47482c911d50b46095935885930e4c476812d27161c04382877b0fa249d447884f511ca137c311862f15f6238213bc1c109ee23b20e0c0e311c60e4c476837719aa0efc47587490a26122458c841b11e1038e0cc88ec81bb1a5c28840bd9a2a3a440ab8e2a816f0da400182e281570ed428c818b031e059429780e30312048c09f813908aa303440e82f50bce178c65880b7015602f410f808701f2025c44282c90e9a1bec53c8fb114bd02f61a280bd166a03e44d08987112a4712055c0ab068a18e405e808701f239742ac85750f7219b205ec0fb1a5a08844d940ab815603ec111889b05a20d02055c0f9009602f40558b1d08ee249a055c1c1015502f695d8575130502de28c8455103a0ed40718189027204fc091818f031609dc05b80fb010e012c06e80bd100e098c2838385229e17840e880970a5212943dcc4dd02be1bec3a682c88bc315dc98e4455876a14640718189027e04e40c586550c9e249c110809f11090f8604f85e0859328e43f58a4c81cf115407341bf8ade17f2073c3e1044634b44d540e3876a146407580e70f7203dc297818b01c605fe1118d2d11b9038e0758cb102fe063c07b80e301ce0d041a2821f05920b5c0df92ab004d18e652b8a45143218e44e04a3398de0efa512ca0103ae28c250ec3551e1d282e5ca892c9413280486a8a50940b27d450089b512b5172e0fe823d057206bc1a38f7e86970e4c095933721ae0d2c8dc41bd8b9606f2028c5bb0b96021402847ab8cb21eaa501c65519791a660d2840505211a5e34b86990055229e1a98dec819b173406646e38dc6091c1258d88841300e42ae82088eef1b5c3bb402391ba008c47648359e6247dc7b9466d8cda2cbc7ed466d8c1219b45978fdc887b229c41a8a03087a10e47fd4a03888a4dea4ffc9d7269e287a448ca011122259a3a1c6410e8527de5188a57026a259a4f4c64d1ba1097e1e98ee080a308c41d587e3034a08c41d587e320fe07c402881a704bd153e0fe854e93cf182414f4411818e10423d5c82309a9154646588f91256154447545438f5613b422f91eb0b26457a275d1cf0949104686d846119ca13ac1f785431112104403549e1a5aa38ca4efc073028d277607b80048a57004429549db86aa4e424ecc3f5183927462f385fa902b031c99683ef09f2436c4d38077102a479a4e7c6c30bf91ce699987e88c8b1a2477045d781d60ec45c8823101921ce43f486450bd2175c14547e98b9a1ce44a480c9211118de31b87e88e3b0a6438e44b989c612e24e4c3ab255d271e1b99294808f011c929483589ba20d24a4c7d908e921f629f887c846b41dc11a4643872e190a400c1671001201e09c880686c70d8c0a647718ee225241258d908ee33c643b88fa286f30de40d792a50586043415392aa938b0de40d79294841708341058d62937f415c3e380ee9363048c1b049af875e0ca22a7c1af0a9d207640e8ac2935b0aa489549a9821a129a1e1cb4b078628a2372c6e508b11fa63f48b4a8cc7198c2fc497d8bd61adc2fc4879892a272a416c16910f10b7e28d82f484cb0b7c13242dd875608c40b182dc8bb31afc2ec416f891a20b205cc0e902dd02a611b80e508c202e4054486ba0c20262389cb9923611786110847680f701ec2f08abe81871404061897c8def0aac435800305c91b7e27c916c8bc31c4c03d43e1a6ea1b7c37b85e107c1269e1f784528baf175c07d499ba0563aa42589010932f10b480945ef81d60ec4857813f027217bc110895690df02444374875876205941188ba7070a21d45c8498f9f3e48a46fe498d855e235e43488d69317012c91947a38f46451a4c2c2390521260e157802a878f3ea41e38fb8820f0d940834981a2b6078a4bfce1d202e) (q (ReplayFast.packedGroup 6 0x5c61878343099e132c03f875d2136426484b814503e620140b8845f079a0e1c01583411006219434292110bf107ce0f98864868705948ab8b2a856f11942da898481af0d9c12c816708b6132c22e830f00fe035c0c58145056e03ec402918b05ab028c2fb42b7a422201440085b10bed035e12c816708b60b3c187807f2136035c07d80eb108e07ce14081f281af0d9c12c816708b6133c22e82cf061e01fc84d81d50246170415b8bc1031e03ac05992c90bca0fd406b82af120229343b0890a856f0c3c03f9099028a0094068823103e7066c1e68d8b06e1059e12c82b702cd065e9de83fe82cf45dc187807f059e1d74109816706ce0754091831922ae051416a80250c4613341a58197118e0d0c4824197832e148c33f8341263207ca1a5c969146a0d0e63190d6863306448c942cf84b2059c1b3830f00fe0754920859b0b32038c16a8519059d0b56091814502121344289896914de28d49a290d70e021cdc17f82f90c5a0aa451183390696292212cc367061e01fc10b8259227e412c16a87810a0614647909157212e45942b1831906862bcc1a24343874a33a419bc3ef257d0c661a184a70d0a21a216ac48906cd059e1b3830f00fe145c16a8a030f4a059a16ac51700fe32c43e781090289059e1b3830f04aa059a15bd17701c509560c880aa82cf0954187807f06ce0ecc15b869522ae425c0a2802502ce042418c828109b2130416a905b03350c6634a83b319d2059c01285170632066c4a184c10472200218cc5170d2a03ec0ca84eb01a10ade28b830f07520cdc61d8a03209509561b383790a2e0c3c1d48c3b0d2a01fc1e983cd255a1ac490882830bda0adc18c824d06e2455c12a4379861e0f541a04367a4760de41e883d507a20de422d836f061e075409183e50bd60d9c2fd8a67146a29b435f862f14920bfc1bb89e087cb0f441878cb102910f56187807f0d6e0f5410985fb0f0e210a1eac07f227e1d5c9cd929c87a30de422d836f061e075409183d1061e49121e8ca67146a18dc5374379861e01fc10b8ee71d8e09640a4913f063e059c0848b9108a62e2c2fb836d039a060c4e5436f861e107c0718217063d0b1607a8c0284d7256c663824114320dec4da88fb142a4b9c326874909da415c0bc81230ae645d48f88a1b141a031c50889bf057220548bb874f101227342a783351325090615c837906de280447d887b12b6281400d8a150482048c28b88450cb221449668a0d0bce43cc710844884830dbc5008c5b13fa23ec306837b1c6628343a5872f04820b1413589cc86f323ec0c98a1b0cd218341bd8a010d8e4cac3a591f90f7e174c54f869a86df064c47d41359202242c466813512710d2686a8a3c866325c44ad8b0712f50cae03e91f485cb2454485893b12720ddc1e241d79216075c47d42e186ee0df44eb42cd92020dcc48a4289938e41a451440a7814e0dc2143c3990e76089c585426586ca46420fdd3251461074e40590f281c710c43dc86e10fd6355a05bc04d10d50146096812f12bd000e0cc80b70326240407180030326063c2ec8051016e1b0c19984630c9a188c49d88cd0382237449983a1035e04b456787050fa21a8c2e987ff0bea0c7473140e3832602dc480818f032623340c985d9127602dc02881d30fb225241bd81930006188c58187cb0f9a1cbc3df86db01c6237449c81af0c1a0b1c0a6869b0cea19cc08684410b76137440f892083a7064c49341cfa1ca183453c40518662074c0e7805083a70cc40f283a507aa0d5c3cf405186620e9400187af06ca2bf411b83d103ca014405b931703a61e1496041d38b2208743f881d31046478a0e7c1e50cad01461c0876f01ea03940289082823f03e4023881680070664001811f03262a6c49d80b70326240419888dd066624e40e781c10c1a063c466892d124e06bc4a4814d137e1ef40edd2ff21c9073e0c987e9124d047e1e980038332063c00189c903de0d240c9811f0d861afc0e788dd119a24ec49c8d850c1a0aec39687bd21ca24cc49385bb0e72224c0e0813b06f1073e0cc8193016e240208fc19900060d240c980b70f3a17d40e089011dde2372001c0b70756064c001879d03320f541aa832103ca0a2446e81c1023e3bbc480417b8dc6471208fc11f0395039e7bc8f73049237da001c0e702f60f44001417b875649da001c1990326000c493411fa2a2012c07d40e7850607e2001c003002e02e62f988928007064c05b800306ca0ac4013886301522b1c05c805f107d02e60cc81cb120217cc05c81c1115a237205cc6291365000e1668199031e174c1d58193016e0c8419181e505120a0c091914f06e21f8c34a80030f32039c0fd80b901f218a446e40e792ba2fec51740b9854a073a05bc3ab02f60dfc155832b032626940cc80b701720dbc17081ef023e0a0c073828711ba18a407c8095233a1f8c30f80d6823f02e41b781f1023e2d5205cc0b9063a1eec05c81e503de02dc0cc89a503260cac1bf817b07560a0c07382870c0223741528629034a03e4024825504ca073e0ed81c081cf07940f782ab05ca339c37b40b9816e06640c789a506560aac1bf817b07563f5c05c83e501ce35fc9128b9905ca1a94361865d044614fc0e740e787563f5c1558653099e131c0d280e701ee012414582371045039e07385771b450f96155832b031e) (ReplayFast.packedGroup 6 0x8c84290af015604fc09c80450bae08842f780fb00fe203c4c581d32762013402380a30b92030c36391bb0c75030e8ae835706ca03ec061863f24960b8c34c81a5059e0a3a061c33f09da221205bc52904f501fe43280fb01261e8a011c191031e062c06182cd01d6008c52e807f0d8e02da061c19101d6008c52e818f00fe1b1c0c580d0816f030c2fd407f80fe0ec4075802314ba062c0c7819101ba038c166892d127624cc48080b707860b442e9890b0c464d4c84988a911ba06bc0e040e38322063c0c589148113022405140dd80fe03ac0118a5d0316063c0c880d190ea17ec17080c38ba602da03fc3b101d6008c0c4850103160344344807f01f2026c91d8821060e1c3c2f991f5046230549c7407f81a2064403f83b101d6008c0c48a5d0316063c07d80e310ea0b8406e83070ba617cc06140e3832203ac52e818b031e0cfc071821710ed026e22d809a81c70b3405b40d180fe037406840b7816e245206ec19103aa03ac0118a5d0316242c499812f05d503460c883b101d6008c0c48a5d0316063c183870f0ba617cc11882e102fe03e4061d285149a02de8fc893a80ff008c07583b100fe1c3c44083650cfe44f203fc0ed076203ac011818903de07c491d807f0c4619fc32086790cfa1a6405b80c31952028c04c80e2816f064407683b101d6062427f8a5d0316063c0688231016d034606880e71ee9034646e8a4d053a0ddc16889f080ff008c42d83b101d607c491d81ef01da062428184ff0316063c0b2807f0716011405480c3004e0ac49818883117d01fe84982310bca17cc0f087430d3201fc1918689016f128c1fa80b70137038c051407f86aa0ac402f9076808b06440c589268047062c0c7819101d60ec4022813d026e0c5403f8ec30136077c4c580d101da035c06e8107061e0c74981869903920ff430c83e10af2069c52680231201041e0c88137027a062c18385f31126249a06ec19101ae03b4075809b03be262c0c583b101ba01ec46e40dd862a0c3c18e930307ae14f434c40d1808a01fc761809b03be028c0c886af031e13f436388288137028c0c8818b01d60ec400a8237158e0a2c8b2830f01f623740ee820e80ff011409e86af01d60ec420f807f0136227411b85e50bd247d4145830f063a034427c884e81a3063c0c880eb04ce1b1c117407f808a04dc09e81910d5e063c0ef888907ee117427c86c710d2424413d4045984a060c07583b101a201fc91d814b0212011406e915d0eba44fc1188107066e4e62083c18f03220a041a282c881bb03ac1d8816510da025c13d83ef07ea0adc06e404581a248ec0c880a3008a13f441e836f1f9e3f1c2158fd4808b034403f814b021248ec3ee818301d60ec40b2804505220db408385f7042b272c85041078472028c03f814b0212040c3ee84a903c221b426f40458146034403f814b0212040c91d80eb030605942f285e9050644fc0f08045042a085c174807f029604241d880eb020e30940c180010316063c07583b102ca0dc4288838b0bae0ada022c0fb008a0a548c5851081a31f741d8819101d630940c1818b02ca0c1c38785eb0bca17a41b68231050a028c761831903c2096c8b280fb01a2038c14a849d092a11a212dc5e90bca07842f58123063e088c44c825b05bd0c7e2f5812306760b7a18cc18f03221b1c520866109fa20f4823428583220ec43878231060e17ac3ee8c250316063c0758285012e219411180d1265a1b1c330898d06810a160c883b10e1e0d5c0758107031e0c641a2833f050a040c44c911727010c660c883b10e1e08c418385e90bd6062c0c782c909f230745938b3511b90bae49d890b0c6e24ca0fdca1f14aa07ec52c42df920224ec48589ad12650b263638a4124c908be7e98fe51c023f342c5822e850b062c43a80eb0fba46c414280eb076245741ab81071d860c7c05180fb03ba1ae407141dd83ba09ea142c927050a03ec2ac82eb0d0a185446b428581f20a1443485fd08da2dbc35c8c1c850b1a0c3428c6708b90a0607585eb05be29743ab828e84f7115c14a80a282330aa41c983730591019e114860d09c614b433b86750afe188c3128539181a49642e9827b2296019c69140b3870e0462051c0a3016509de3288afa814706540518193149105c62e285e30bf1028e0b880a284b30ddc1b440a386ee0c644b48277063225a41c980a304b229bc1bb800f140e2b7c53240a38166028c1bb818b10e625a212cc31906ee25a412c827799aa299a12cc37712d24cdc0518395077e02cc3a48243140e2e5453241f386aa0d4c9d941b382922e640398335013105c60ca80b282cf16dc41840d78c9617a40f8859c816724840598199121902ce05989210322231c28980d712460ddc13b92e6828b20ac29940b39242247c4ca80b281af248435e80d7118e265410d891e81af064449040b38322231a051ca35032a2412012c25902ce1174167802507ea1a5a012c30f04b2059c22d834306ce1324265845d00fe0b3c3ae8213213602cc06b9157212e05140128195033205c41a080a301f60a1414086cb09b1028e8e780d101462efa0b8c025042605c407d91cf01a2028c56b82b71009028e051849720b505c6908854081af0644059c30f04b2059c22d834306ce1324265845d00fe0b3c84d80d707e60fc48e789cb02e204e405981b312ad))))) (q (q (q (ReplayFast.packedGroup 6 0x286202ece3704f500d601a8ed500ba347c03183190299018e0e1805d1a3e00d476a81571c62018c76b828908b1070e01a8ed500ba347c0aa8e6102ae38c40818ecd03863b7c2678313222d070e01a8ed500c619bc76b406380ba347c0318e61006a055476a406380c63b5a040c2dd06ad018e02e8d1f006a3b540318ecf0102070c18d90de8387017468f80351daa0a540fe8d2b0dca3b32040c05d006a347c76a829508b215fc8668ede80c7017468f80351daa018c25081571c61018e76e855b1d9a018c768808100ba347c01a8ed5052a009475b8d2b00c2160c759878b0f221d443bf8d2302ae0bbc71890b5095a0daa031c05d006a100404d405d806a3b5402e806303d6113476b8ed10b023b3412f81c304f239820e1c25f00ba07ac2268ed11dae1604031814d006a070c76a425f84be3b340f58ed7006a3b54338866f1dba3b7c25083131c62054c730425f80ba07ac2268ed11dae160403180351daa097c3b3877f06d6017476686691dc20f4c04b8344851319c414441c383862d82144c4a11db909e60128eb700de0d9c0e1c1c30ecd07ae02e8097006a3b540f582791dae19c476e8ee10cde3b7c766849f1cc2054c7188669246d09e676882790b16163c76f8eb724b63b3213cced101f23b3c6c3803f00ba097c3b1908706e1097e031814d00ba0d4c23d80f71bb507ae031814d00ba00d476a80f701f2376c6c380f31da207ac3ad81c38efe0daa079c06908f60b741a54063895a277202ec14d006a3b541458ed6808700d476a84b11cc23b6c256815709c638c43db81031d6e47446ed828f08fe09e45094039a73a1e5a01ad107007200d47678ed7029a010c3c6908722de03d46c340438072010c0318ed11dae00d4767855d0512017476f84c306563b6c2be83b080bb3b5c01a8ecf0aba010c91682888073010c01a8ecf0512018c768844f1a3e00e476b855d029a376c0e1805c80870a240318ed1089e347c01a8043175e07f469580ed151a47dc766904b1cc203cc07d80030046066c0b582c681e747dc546808304760c242fd8689079e1b1c007909080c700d4200827b13ba00d4200827b0512025c01a840104f612b4767814d1dae018c6ed806916d603e46c34063851212b476b858101e6361c8b78b6b0eaa01bc8748eb706a608ec23c8eda806b3b34322828908a2347c2258ed1029a3b5c24e849b1c623b7401a81510ab63984031825f05ed018e68f80631dae16040fe821f07d62e0c1878ddb24223b6a17bc2891dae476c1a28edf061e19ac6958c6485133b5c17b8d1f060e3b441c68ed705ee347c051828885ef3b3476b814d063a0b8c7678ed109360134308841d00ee3b7404c8eb71dbe19ac2ff81fd0c1e3b5c2c184ad098a398401082f723850e369f48e6085bb44041b942c782a238c2144c1511d9e127471841eb889a3b3c8b78ed6839f0e340e78a3903d6264449341eb871e0ddc513860d05520efc1448749124e06b439d82270e55073e1c68927080e0e9c0e782dd03d6283414d89b2839f101c513860d018a0ddc33493970e961cbc3df83ad039e0434163440787260e444b68403804628321d3c0c506ee0f043a5872f18060eb4513810d16661834163d33b058d0e364f2819503810c366b7902f05d2406a17ec2fd061a3f1c25a8fd8861b12c4186438186720d541b282b3143a098c9808ba104320c9219cc3af135e0c8c10b8346817b03ac02b80bc82b70ce436187fd02b6273c2e2835d0c360b9e349869107c217ea0adc4dd0d860e043fe819903260e341ae8339074e187427682e7021a23340ad893287fb1b0c2a084fb0ee617f42d783e1168d0fd652b8a5524ea29621f9c09b093609ea1bec37d03810fc649d83e9960e24b21f3c9a1137a22dc4a343e592b622dc50a43d7894a0f5c25343e18c02228a1ebc591005d0f567cc82df1f210f461af9309114d065e026819686c70b8c1668ff4808b0d8c3b882df00890c2e431830a83ff3e447a981ff1df90f361e58203051608bc1e1cf4b1f1207fc77b408b883e022a1d8c41f0b490de620f848686e7107c2424371883e0f9a1b7c41f07d10dae20f84e686cf107c2054357883e10221a9c41f21d90d2e20f8406814710fc05143438876028a19bc4e501450c7e21c80a2863b10dc05143198886028a18ac4e101450c1e21980a285d710bc05142e9885a028a171c42b01450b7e21480a2859f109c05142cd884a028a164c42301450ade21080a2852b111c0514291888a028a145c441014506262cf80a2830706240c1428586da0daa141c3ab13d10a0628b87aa84d710dc890425b8a9a21f2123c517140508de1d0873e82eb0e5c0ba423183fa22ca077cbef23f203bc5ab4121a35203aa00fc01f024108be21a80a2841f050c07481ef11010776504896683a709ac4fa41c9912a273414d898682f708f4447817a8313115475584b52081060e7519013096640720bfc5b90a21059662f83408297132426589ca827f166c041881a827b428413d413981220234013413790c60a3a083c05f109102f605e87c902a6055468440ed8b3609ea075c43d08ba028a00bc013002e1882073c149191e3a0a071cc8f1cfd037620180a281a347d404d40c3a3ea17da03fcd431d1a054472240478bd24b62022c795008a36341238dba808b09141258efe80470ec40758191031e) (ReplayFast.packedGroup 6 0x1f1c1da897112f6258c184833105a22d2c2e984790c4625d41478f730a1203dc262882526c10ed61bb818b05b221cc4df8a4685f70e4419f8991067e0e444fc818b05f50ea60df9368874f062c4a3899913421fe44e143a581ee03aa1ccc21f0d9a026a1cbc18b0727323c43f43918316066a149c18b05250de6111886f06f10e3e7d082e31f2d0e3614d8172870f49bc2fe40cf8b9a1acc06787d4867b0e041c98391071e0cf4571929112c50e060c5935e84831014120437f88ea00d20b3c16704c50de60f3802686333f541718fc6852b17dc44085f0837306e418c8ca1052a2aca18cc31905162aea0dcc1b9156d089e16f8db88283050411343758afa0de43ba83b086d73a94259902485cf1c6c173433d8316256a195c39115bd0bfe3e286dd0f7a415c71990d712cd0bee1708a4d05f325b44398a3885e7064c02142e5853a29ec539896d02e6100a16cca8314a228f499b8970859f29ec50689e5149a29cc13e896c85830a7452642978336300c1a04293a68a4d7c4b3428794b229442ed8a0084ef04ac4b3406380c627d2061c0c304f5062e0c5804284ab43542d389ec849f1adc3c385fb0e3643ac302423194760e1c021422d82e218142fd417f998e003c63740a7814e05fa0d7c9f1138606bc517422b966e081c8de4227859e3fe2100c06f0819077e19b895483b30f0c15b81fe839f17ec195827a8393244431588c4838f126408bc53b022e007485241c58a5e0d1a0dccc9d052232e20d8cff91ad2028c819418f9a1e0b8c68541758d7a09da0b9c3770a4d056e29d89d88283050415b82e91aa505066af831f1fdd04d671b923d0d69029e0538510822f14f41fc846482230dd40e040cd9d0639fc1458e808193415c3e38bef066102ae53989e512da0f7c5064067839228044eb82971341013e5068299039d010e088892d004623ec027893b0bb6010c48a805986ee47e2027c04f0382071c12a89390a360ed4021804f038224cc0a080591216045c49380c90fb21c242e680cd0ca213f492681df0d6a0e0404d40598046010c48a837705de38cc65887490e661de4097862f0086245401188fb125a013c0e0906f097a240446e81b925da037418a84ba809f010c48a804f1276044401188fb0c6a24b2027c0591216010c48a804f11f6003c0118933132a2332027c04f119a010c48a82990b5624b2027c04f1202016448588e7117a249a027c13500b2242c02788fb001e008c05588cc809f04d402c890b008624544968067108a013c2e983df1199019e0218915072208a42d3874b0532093c2de85bf0e9a1b6c3a487330e3e04d402c890b0fee24cc05588cd1c6a24e430685cb00cd04d6021891512760e549cb87490f8e044401183e911f50446021819a8157010c48a89b512650166021891506ea016443988cc80b3010c48a802311f60a641c782ef06ea01641de87490ef20b940558933097224e202cc043122a008c47d8299071e0dd41de89270e9206c43e383f0808708c4485815b02e623ec01188cd07320444480837f025604d449c891d127605d437c90d70e021c1439b877b0fa217ac79b87e50d7e23d49cd893302922374311935b09c60bfc086815f0976075415682050402010c147886305b2016407a8e65071905d61cc905702f104d60b988fb022218c44804111822208c448582b902e623ec01188cd074a056c1be8939026a24cc17d87e512750446118890b055205cc47d8023119a0e641d2815b06fa07043fb812b0b42435c14386ff0e021c1439686d10e6e1f44113822d04560be40ea858d051a04442e988dd254e0cf449d86bb0082225a088c2a9035e27140ec82c10c16044408786d682e708c4485817312020aa40ad81c1072e063c46693430dfe0a4a0b9c17312721ab40c788cd02b60704114823112160e5c1be83a91276435c37f87030da21c8449680d90bb60bcc87d41738cd2063c0b9415b831e08c4485815b1272233448e893b02ea071447d417582b605ce11881731199056e0ad8231031e0dac466890b12020aa41bd83a711f60e5c1db817521ae237437f8701067a1b4439b82f903aa09cc3c28df6876f242c466836b21ae49ec3fd43a7874e152c49d43a78462242c01188cd07320dac1d289010552435c380873705f2075473443a39fa20d3e7de82cd1f890a4e86a892c846308c41d3893884630e8c36187fd1202118c0e08333031e000c46688fb125a08c40eb88dc84630e7406c90d50e061c842fe81c1045223640ea827f0c8e176c49d41d7835e0a5c1184173873a05cc49c890b06d6247449d83a90d7e24b406c90d50e061c04390873703ae237447a8901026a1684149893283af242c13381d7097a0d3c1db43a7831e233400188fb141624ec35f85dd125a240486a860d0dfe1efc0ed438d9272000c485905d12761afc3f28a9b0bd6198a1a4c34913f90dae485812b119905064b083d902810b3e6b482cf20210956027825486970a5c1a543539d1212c47ca41cf949a073c53c434b835e00d218dc6c71f050c268fc897a85ef161c23c808085bb06fc9c242c7a20a2cda144c46d01d509e613c82891c260b7c706428985160bac70442799c22382c1718e1884bf097c70183431c19097e16482eb1c09053e82d814f094d09060d287ec83d72a2c3068a2e835706ac2f18b70838727dc50f40638482)) (q (ReplayFast.packedGroup 6 0xbd432780a7018e22d2053c18b0239007608283b900e200a40738377031605fc1df87490e3e122428b869500860ebc422800f0cb2058c2e985e30bce17cc28881371806018c05380e1023211940528347003a37dc0dd81f70e7609cc79840a7908a010c28b81630d2a122428881370ba60ebc0c5848f0566051405383890155051624493ad249a0fec24d82808233062c070802b037a02aa082c3b90316066c0c583b900e200a408285eb0cda179c24485170d2a058c288813718060d047ba8d9d1ef209ac7b8811907de0a441718d3721e63dca08cc18b147225b408c8a26826f031c12b410587720ddc0388029031605fc1df874920ae044c08280c7023b28e486b896c820b0ee40388029031605fc08981050a2e058c1bb83bf0e961efc244869518060d047ba8f811b3a17dc2dd90ef1ef209ac3358f71139629e2089c3b9072104161dc80710052039c35386550c9e122428b869502c6044c08e810502d605b445a80a682270ee4038802901ce12240c5811318060a5c7be8f7504a2131c2618e7b1ee611e417d4113877201c4014851702c61a5424482d50a21039e24485170d2a062c7c1871918660a5c0cd80f902d6031c6a08e430a22055c7b482571f52477c2b240b386ee062c031829913da0cac4a9407187721a740384029950602cc50d818b12f60ddc1c08037077e1d2482b8bef01a6039c014839081cf039c4e189f114f60a741c889f9035e0dfa073c037150602cc50d83ab031625ec1bb81e501ce0cb44d88fd681cf0ddc0c5897b07020efc1b08cd50e921d340918a870086415c36d8bef14f6034c208862710c22a2c0f58623066e19d2059c18b0a6e25ea00cc37703160064059897112b6176c18440b386ee47e40388019072200dc2e980b31af617dc2dd85a90316074c5ca89ed14560a6440e40e58b52074a059ca0d172a29ca038c3770d8e11bc8fc401987220ddc01b807123f2174c00c86c70bf500661d5838106ee0efc3a4932f06ee47e42e980b306ee08e41d591f90ba622740c281ef03e2335400c8a768167031c3324071806e0e441bb818b00e2174c18440718052062c4a983ab25820a3c44e894703de0a7417280c701f6156405988870069015e4c38993138609f44dd4037831602d45188a5912ce00dc7848a54806f02d452c818b12ce28c401b829301ca015c1d38089123a435c87e8a570dfe0434021872f2212287c1d690bb0b12275c3048b9280af015c0c580b512ce2964518891d14ad015e05a8a590106062c4b386fd008602d402b8a4d275a27ec06385bb05c211c434d85070c120f6a02bc04301ca00040c580b512ce29645188071149a031c08982e113ae0bc433680e709da287c58e839b0c4604dc2dd869b0c1202ec0f38056826f17dc94281450089044e06381630712173439e8d7b0e9e2aac11a854281cb02d40c5819b0822293205ac0b501ca0ddc077ccfb23f103960c580e50335039e05480c7128602cc19d8113011a0de2072c0e70b760ddc01b818b01ca170c09b80ef053219b2077c037053a0e9c03880b506ee062c054817312c62e341b081850e92323c0f481e720ae1f1c20890a500321b1c077417393f200dc05a83770526062c439895d03164c944ba848905520ddc514921f05fe1d2c4bc869b047e13b430489a8826f062c4a9887313a5039e2e680e586ee062c17c40e38316254c86b89d2806f00dc038c2d914a100de01b8f8301c61b1c038837706f60b8450f82a1008501c636380b5006e0a4c0c580711462259c07287bd10ba1a8434f8b4b0ba6188c52a85f70b761a6c30480e681cb062c4b38f29146101c636380e3016a00dc149818b026e258c0d1897500863dd41de81730e921d2c33687c70f7e1a842e9847d0bee37dc2dd807101ca279c34d413785260f043a483b51ee9039e276868e816b062c52c897b0c72291a01bc0e303fa0a4c0c5803703a21b1c3429129016a015c1bb83b706ee0ef43a587bf0e921f1c0c581730d4219b42e9828f0bee039407485bb0d36010c14f818b191e052407380cd1cfe156c1ba40578526062c52c8967122a020c0fd8489094642ec02b811504d2062c58386a10cda174c09b41d18526062c0e88a5912ce020c13484da83a33e7c149818b06ee0ef40e8874912f61f1c26d4083831609dc518403781c607f40c58213042e00d40418149004a131405a8f9f1a82263c7ca8037242215547d940b58d121b1a041c0e30426085c18d86c70d121a1404d8399247645dc04180e305462bdc1dd81d1122a219c14f80b510c90eee0c5850d12d90c6e7cf829303160c6c4b3897b12c60ddc1e28faf072e3a246a0897902aa0a442798fa8863707449348a3083a30ddc98583b50e91038e1d381d123ee0a4c0c580e31462294452c8967063604ac1a283c3077611e423d927d254d0eee7cf8e7f0d120092071c3a703a247dc149818b06ee0b6418d8345077a1d243e383c307763e7c344867f004a135c07143c383163e54344867f004a135c6478e7c8777062c23c86a1076f25ec4398a46863707547ba831b10690b661bb818b05b10c6e23c847b1efa08ec6fb42fb831628f4095897083a3062c1c882fb1eea0c6c79883b71462259c512812b1cf6455c1e183bb0fe620dc0e843c38316259c518812b1cf644240a443bb839627fc01a43b786ee0a4c0c583bb0e92) (q (ReplayFast.packedGroup 6 0xefc0218749016a02841e480e4816b01541dc804f001e00a403c85bb067a0ddc1df874b0f7e43bc16885ff00b216143a481a1003a0cd40fe86691eea3de42ad85a30f1a1e3c2ea8741090502860c589530532256a041c18b218e1d2482b87c724c20cc2027c00f003a0cd4323401d80aa0ee403c800f031602d435b80410f0e27442fd871b191e078404180bf034e00ac0df80a10d021aa435580eb02b604d4043801d01ee0c5412f804f12e902860078055077202d435b871b13a202fc01581bf00f2069c0f0818b0082323c2fd87870d161fbc26e8e3704f6021c00ec15f0df21bec82b874d01c602842d3801c817f003c03c8055077202d435b871b13a2078404180410bf61e1c34a863d0d161fbc98182b51c6e0d541ae836522be140405f876d109609ec04680910432041a05fc3b9031632b40cd80c7257a26da041c6b7049e18f4346405580f2003c02a808306760bcc01b824f0c7a0aba041c2f300aa003c0c58967143e00dc518808306f61adc02087870552280452887350c860e5a02ac055008502e645c800e80ab003c05c800f03260cd403c80550c8e02ac14381e504a6236202ac193001e0384007804100a901e6007818b0bfa17dc36186b7006e0cd403c864d01c202fc500896714b2010c45c8a51019a275c11488ae817f003c2fe86c30d6e00dc03c80e10316035405f88cc81c3193419a828303ca4d4c15887f110c502fe00785fd0d6e1b0c01485f701aa062c4b88037066a256c86580cd017d035600785fd0d6e1b0c2fb85d301a300a455c8018817f18d44a940798bfa01e4021800f0d861adc01b80b985560cd489240ab8316259c52c888b14a901e600785fd0d86062c03c81230156259c0968a548157003c2fe86c30d6e00dc19a85f7031602ac33c8a2113b6010c86580cd12360b3a055c00f067a17f435b86c3005217dc2e986a10fa61b743e88705006e0cd40c580ab0cfa288486580be8157003c19e85fd0d6e1b0c01485f70ba61a843e986dd0fa21c1401b8335031602ac34780910c8202e405fc1d3017e033402140bf84aa02fa05ccafd05da4c4203cc00f0bfa1b0c35b8037066a17dc0c580b9173201e41d585e50bd20794446821d044615dc99f92bb13be489415893410cfa12aa03cc0b9001e17f436186b7031601e4067c18b1122006600c8028819b03141c481bd046a059a05cc00f0bfa1b0c35b8037066a17dc2e9818b017219f451089db064a16542f885b7019a214c13140cd831622441cf8037031600a40e986a10fa61b745fd80bf8316169c4a940b9801e17f436186b7006e0cd42fb80ab012e02ce7478e9305163a42055d2e301a1029e69382051d89003e00780428143062c1a48962803b062c86b895a801f00740c9800f13f22932007c0a10326003c00e80830316259c5188a5702c6287c1a0837b0552293452880a714020364851873514aa190c36a8e7b1bee118406a40a7803a064c50f800f1462062c4b383b30bd6070c2d08a550c46471a050c00f00c70bcc01b400f8086064c007801d14ae1b1c1c880630f7a29344fc8a1f0c1a076a031c391003a062c4b3800f14b20e843e383f50486224202ac18b1121003e1798055003a0b844eb804314ae062c4b3800f14020e741148063143e183405085d314a2077406c83510e061c0415387210df609fc52681d5018e19444d780a714aa1c640a1813b0171029e091818b095a138c03c88708143010c0c58967075e211452a935d0dfe1efc52680c70ca2029c35a40638086058c60180a10461003e02183af0bd622740078a1f05560b1460192c1051e02fc3be81ef1026009a007c00f14aa17ac021860d00c62934063865105ea029e45890e480c70ae40c58967025a0b843de87c320ae1cc40bc8177069a034c16192c113fd01561798055003a062c4b38a570086094c4c880c500c60eb41ce810d26b6295428b88450912179c44d80ab028a123c07040719322010a02ac2f3003a062c02182531121007600e837700aa01ae0c5896d19aa29da02ac04300d600741bb83b900e200a40c580c713f21cf405380b30ca228cc0a48341019e311c3a48d81228a415c071817b048a398c9a88b1d00aa3992059c3b900e200a400e806b014e1cf44fc80c70bd60ddc0c582f50a0211c486d8361163a13f441e882112e2254c04d80f70a55029e4fc80c70bd6062c0918c8f0ca2046c33289b70fda07ca035c01d06ee0ee403880290316331c1df874b0f7e01ac02180c713f2029c05980cf019a048c07384ff0a024a1486d85bb09fa20f48778f970c12129c7d0810d05220582073c651075e1ad435885e70be6038466882b309fa04d419c809a819b0ee40388029003a010c06389f9019e19441d780e70d6a1ac42f385f3019a33449c484fd107a0e3c7c7410585c63e82073c37703164a141b085bb12f22ccc4ae40cd818e19442f385f301c24eb466880cd09364272067c18b191e05241a08e7a814f27e40638beb0e1633dc2e680cf0e9e229c11984fd026a045409c809a80d70ddc0c5896d0316331c1df874920ae33545f7804f94fa036450a401d86ee0ee40388029031605fc1df874920ae007408980a700d6013a055c0c507120a14131406b877201c4014851702c61a54244851108c2031c4fc845f01660eb406789fb0b9e01ac24e824d1055029e28b800f048e) (ReplayFast.packedGroup 6 0xdc20d4053a08e40ec16f9024802b014c145801480a7014c16f822f1fd5014e7f982c92011005608482eb06863f9a006c00d03720054029411982d241ca08ac56d05cd03c624484a4801703c400580cc8227044c08a902905d6402a08ac28b05c64052089d03d20320b7c816410982123fc47f482e31ff504260849007059a409a084c2b7063a404a001c1750005041e0cb800281e34e8400140398072000a077c1ab000503a61fe800281cf1e5c00140e5829e000a071c13f0005005e00b800281c34e7400140d78902000a06ac1870005034e2ef800281a31dcc00140cf8832000a066c4bf0005032e5a780028193150400140c782fa000a062c21b0005030e2a28002817f1bac00140bba73e000a05cc513000502d62748002815713dc00140a789ea000a050c4ef0005020e35e800280f3145400140718d82000a035c6c50005019e291800280bf147c00140578a3a000a02ac00110f1013e0cc800280871e84001404185c60c1c6b340378322000a01ac195000500ae1c1802b1a223472015c15702aa38b2014c5210005007674d8ea1059a3a9a00ccddd0be6433a007c0030a42026a001c02901ea0bcc0c5819b0032000c00e800f01e200d435b80550c7a2644309802b0f5900d61798003073e00d41bb918f0052034c001818b019100d6179818b00062242014c02900320bcc0c5885480530bcc007801900ae00a42fd85d300aa000c0c5889101a20ddc184402b870e2872014c0290032003c02b8055006a007400c80410fb200a41bb806a805300dc00c8003003a003c32680290be6018c01586890086013c0a187f4809f00dc007864d0032013c1b2835f04660ca409d882300be3bc2027c01905e6013a021c0190712010a015c32503f2050c09d805f04c6229c015406380ea3c2a014c01d008200dc007864d003200a42fb930100860e24062872b07a2287411983230196208a014c01d0032000c007805700aa0bcc0c586890bee07d40d38413081e00a202bc0b9006f010400c82f3003a003c01b86b702e20c0c0d480550c260cfc34640558d6e0c0c116404f84c603141c8404180e2006201ac2f300060a1c0554029813203c406740198032003c1798029006e062c4a5402980320074179800300ce003c0c586b7008211ac1c94019803a0bcc0018067001e062c02a80190d6e0104014837707ca00d458e81cb1bd2073c4c5403586ee062c01a8887116e013a00cc019005301541798003003a003c50089d7143e0d2c0eb8b1d253637a49f980ea80330bcc00e82e100060e7c01b805500ce062c01483bd03a61d241c6905712e22fbc069801880ab00741798003031626844a38057001e007417982e10006019c02082f3003a062c1f3404f93de0d2c516402b86aa276c42683208007013c007802b12fa00dc001818b0bee174c2f285e90086094c170805501a20c2202ac0370c9a083c52681e10175013e01589cf001d000e007802b12fa000c4e780368007000c02185a9001d000e015801d0006010c1298055009d000e007802b12fa000c0c5833d00520ddc1df80630e92094c39188cc80c7003c015897d05c203bc0144055963a072c6f480130185013e0c5800312ce2954096800f0056094c00e89ff13ae2684027803513ba0154160824b018e1c9c0448d0280ab3bac736830f014d013e01585f70bca013c007402b801e00ac3c38062809f17a40f0402b8056013c0f88003001e4a440c5805500520ddc45c809f046e25b202ac003001e013c0f888b9013e2932015c3ab005617cc44e800f0d0a1a24027830f060a07bc0f88055095649e4013804d07ee429404d40558236010a015c00f065e013c0f89291000600742fd871b0476015491d88b9034e00ac5d081bf04f6001400c89fe80ab013c2fd871b001e0c440f88841003a013c11d800f03e24a440018687091e027c00c8a4c809f003c9488003009e01542e985f30b5e020c050820f016a4b7c276800f065e00740c591f101364c048b2804d00f102d6001800f2522013c02a85d30be616bc04185e90fdd0286001800f2522013c02a85d30be616bc04185e90fde000c0079291009e01542e985f30b5e020c2f4818b104222e401581bf04f606cc07b88808107003c00e818b0c9a1a040ae81bf0ae21d1403cc3cd134203444a34055809e003c02a867f0bf5015602a828f07560a341b2800f009e0ca403c85fb0d121a1424784050ade0e9203cc28f01d20a340c591ab028e04241b2800f031617ec34486850136181c0d98c210809015614780e907560a341b6836520fe003c027818b0c96035c0e687110bf61a1402a855722762fda02ac00f0bf61a242dd808502960e92027c00f009e192c2f489c8809f003c1d5807900aa013c32689c8809f003c1d5807900aa17ec14689c9009e101433e8c2080f3190499a4055803a027c0d28571166a26ca027c82107560074007818b0bf60a3414789c904ca19f420d809a803b003c03c801d066a013c42f825b03ca0384410821d01ae15c4120404f80aa0ee4027800f0052007419a80790b7602d432581ed064a048c05f88d90556020c40487bd21de1824666804281070ee401480a1010502fe007801d066a02d432581ed064a048c02a80790316173400d896c816b003c00e8079016a22e40d340b580aa0ee40278377001e00a400e833d0316)))) (q (q (ReplayFast.packedGroup 6 0xc74725402f9ca60adc7264027831e3432011c0411aba0a44807401f813a037a00cc0f11f31004618382e31a19003e80f82911abd0036011800d002200d400788270a5246a407c8042802300dc0068023001e013407c804509fe01e4942856f003206040c68011004e00bc059801e805f009c01a8023062a0cdc49a402780220034007804d01ee008c07c8045250a15bc27f8019030200140c6805f235209e401b81b30cf6007c013802f044e3702017c00d004646a41ea809d007a091498786e90dde1c3401782df1ea607fc751826d026100be101920f205d009e175828b2021007e00680f7004600148d4827901f20f2c063801f0e4a09142b381051f1d007e2af8569207d0046006800f009a03dc01180f9008a4a142b784ff00320604002818d235209e401b80110cd206cc00f83150b5a060c2578583058e0af200fc00f001a013407c8045250a004402f868b0c12008c2b784ff003206040c685bb006a013c01b807b11b60cd4489865f06ee417c1df4011801a003c02680f7004603e402292850ade13fc00c8181000a063402f8079006a013c8d4802702360d1401788ab00220d7c2e9825d00a601ec00f8047133d014e006802323520c542d6879b00a5009e006800f009a03dc07c80450032063402f81fd004e014e18a800d004646a402980a90afe410a013c04500be17ec2e9800d01f24a142e6807901ee00d402780232352007c0238912803f2a04544833712fd0046006800f009a00640c680108033003407c8045250a017c03c84ff006e006400f802703da0252013c04500be01f4348801f006e13fc03c800d01f24a1400c81fd0b76008c8d480f704f2013c10e81f9035a1ebc04f85af0be217342bd80a901ba25fc19b802701b225da06ec9eb141e1c7452740a9801a008c8d48279062a0f1c4bf8dcb211a3d8a04fc04500be01f43488011806e004203ec01f006e011427f807900be003407c92850032003c2b785050a0600d4027802300fa027c05480b3a3fa164400840a9813e013c01a80450a06141402f800d01f24a14007856f006e13fc03c8019003e01f407b8023094e4894988801121961f7a04fc04500be003407c9285006e13fc03c8019003e166404ac1e5107501f6349815d0c3a171c2d9838b062e236200fc04500be008c0068037029246a400f8ea51d520b8c758401f8046003401b804500be03dc8d4801f062a25fc028401f804600d401b807c8033003c006804d006a008c8d480870132046c03a85fb003e006434880a901660bf419b815312ee2a2487e8a4280330064330401f864a16bc2c883d70be2180c00f4047822247e2022c00d01f2003c01b802300ce000402285f700e216ec233808510221444246848b13be027c00680232352044c007804d01ee09e401a801100ea166404c8047042e025413883008023003407b8011051e003401191a9022609e4072847d01ba09bc4ac40e5851e29fc0ef8a0e81bb036423e847f004e401a008c00d01ee0a3c01a80232352004418a895511ed031e06e8dbe808b0114033800d01f217cc01a80232352031c92b804384c2010a063c00d006a008c8d4810301530c647e7404580ce003401a804f006e008c8d4808d00e601d40638071008a0d1433082fd016601f609b8908808b003407c85f308e6117c93f8071018e03dc01a804f004646a40228295064a14ec01788a70302010a022c0710be6031c00680f9006a008c8d4800f0de2432c3f48c75008701140e0402f868e20641a24027862a0cdc50b40238172003c0068023020e00042698489021614444e5845f0bee04041eb80428047008c05c8035001e0034026848909a600dc04c8001004e14a410e83dd01ce0034007804d0172122426980370002009c1ff810b038d009e05c84d3009a04640058823212d008e244800f001a013403a809900fa07940118027212e07a487980e6804f003c006804d00ea026403e81e503d2008c05c81070152009c0008491100a117c879804301ce00bc072407d801a003c0268075013202e424487cf059607b4879400d801a003c03e80fb0f4e026c71b85f6812b23e400888f6801b003c03e80fb01721224000809b0372473c006407d801e03d404d8e2100fa02540068557017200040924103866e0c5408141258bee12244e540db81b60494093898081b7067c36987d70e2e1bcc0f1812b01b5037e23d806904da2e7406f812f0dea1d941004121a4364564364410380e224d2007c0eb002a01dc08181010a66003c2fd4103802a03ac03b80f908e2048482485070a02118426a84a52626040c013413b966e09b410387150e5220ba09bc12f0256232a09ac1bf07fd047604393310522201a08bc0c5214d035e06b8117063a0adc80d41179fda0b8c7ff41099f0e3e241718f8481e33e341668f8681af40bc1b1900c817b403c81882cd1fed005e7a782cd1e91003e00780bd0052042400b805f0052209c8bb90f3209201c42a3848901e245d462182db043a4ec205ec0292352042200bc029002e14ec2b790f301d5005e014806b00e2035c00b81cd0829005e59091a901d614a481090a1043e005c05e857502c9042600680ea801f00a400a8827001d03766db82e31b8d004618a801101b9003625b8001091202e40dc8511022e0ffc45280130019037618a80dd200d005600a81088237) (ReplayFast.packedGroup 6 0xa02fc1531cad01762c180611d6648ac045405186a63ea2023c36b202d0106027806b00ba00dc0208035018a017a020c07b00ba1db4035866900ba01e403d8077117603bc03e8341018a00dc0a48055019e1a54023805100822e1c73d8495163a473c4e586e280fb0174062807b006e01e403b88bb01de05244e882ad00fa000c03c869501f204e445a848b023101f602e807900f622ec0778055018a033c01b8149001e0146028896e80f700d403d805500ee0174062807c808f01740628037008d01ee035805d018a01ea03ec5fb1c6e00241d4801c80f700dc02f407780ba031401a804f006e003402a805f00d701ac038c0ab0096003202ec07100ba01ae01a892e80bb020c035805d006e00d402fc92b00be294c15d896480bf09644ca897280bb017c014805d0019017e03580351221017602f802900aa0ddc02e803712e61224498836110e629d40918a3f240645d4329865b02d622d202ec037072a01740918377077e1d243e3805f005245d4031c623251501761bb8395077e1d3437d8029003612244b583ef240604340ac80ea80b703e4049830b1111016605387a680ab020c03c80ca809701c4025807901a9012e0258059066a015202cc0710bfa02ac08a80d080ab01c406280710bfa016c2b6804b0192174c01a803700aa02ac45c8275034a269c02c8919126e234446f88fd06ee0a6c45b405980b2243a02dc04b00e21c6c05580c30c9a05740df874480ab01c419985fd01a215b4074404b80e20314038805b129e02ac064871b07c2038436f8035006e0154025405b806e017402d804f006a03242e980631205017602d804f006a246202dc0c300e20ee4064871b01561a4430e87ef067e164c42b405580aa016c06485d3009e017402c806392261b9c462405d80e21db4494405b80e21db4483405580e20312025c0710bfa03240e68cad226a199c2b680c280930c34024830705c63592024cd5b05224032010d011203e0c747f7401f8afe168c8828020801f003c00f4045863e0c746b940439aa60a4480040419d1e3a3415b8e8a803f007c68b400f801e3a8c1488ea0806302d4075402f814e02ea013c0b90142019a00fcd1b05c63462008c0270022394c1748e548023009c00882911ca10076014801d005200c415b831d203d00760698019810a40ca007c2e9060e3a9a004c019001e00241748d72803340cc80883071ad10026171800e8007002402280a70156013c00e802f003e03dc05a811b00120064238845f0a0e11dc014800300ea482c254856d0bf6018c1f082a507561ed41918617068d00c606980139fde0b8c8004003814e02ac027801d005e002400c8003014e02d40278029003a007c0098009003200d401b876d0ab200c4020807b0bc1010649e811119aa1542018c0b5003e002400c80290156029c08d80f7009e007401785fb0eda15644ee801304ce17a444091fd1cca035c905805b0062004c02e807d015a3732018c017008100be1a280430745007e00e802900a9007600c8029016a029c2ab805301f5006605a80a7003200a471b85fa803303e401480a702820114004401380ee0062004c0a70156013c0148009002602d408d80f701f200741d4801f0062012402589dd033a022415b82e30bf6010c0178e9d021236cc70282ef01fe11ec03f81331e96099c0314089816a004c00f804b13ba06740248031014e00a41d4801d01f203dc08d8009005e022418e856b1c1a36e4751809d00ca03fc42c83ec811306740848feb1d32380c6d8806501fe2f5c04e87da803f004c053809900ea00a41d480b5003a03e407b811b003e002203fc47b013a2e7200fc07d203e0adc0848f4b1d3a36cc00f8e0480fb0c741718fee80870d14021407782120adc18e8f9080bb08340ec404793d627544ca8950802700a402780570156029c009849b092a1274294804705ba06fc1a38345038a03ec1c2835906b6144405285f90b621742009c0a700520172004c0290012004c053805d816a017202ac0a70281004e0048029006e02d4053849d00fa04d2004c029014e0ea4055804f0026029c05a811b01ee03e402a920b013200c402589dd033a3e647538e131b823fcc7e88e55013a09142b5834700120ae40db405580263e6400980a7016a046c07b80f90052007402d807500833a9c7098dc11fe640247ab858f013a09b401f80da803b01dc02040138052013c05580a70bfa17ec03f882700260d1c367834e802700a42fd85fd014e02d403f811b104e007402a80ab0026026403b80d3010b0b3480840179b8a03044504013857217ec2fe804f002600c4025804113ba00640da870721560d3c3a8878d068a0bbc8b0801724b602f41578007054a40e203fc0290bfa00dc05a80a700ba1274850807d97324cc202ec05d0bf5015605a80a70112015469c820b1072053459080b680ab01540538189005217f42fd8035006e02ac05a8827003a233c0968934803b029c367801c80ab029c04480290bfa00dc05a811b1732015441c813501d9015605a80a7023637ec5cc813c80a701dc08b4047814e12740148037016a04d40098b99009a142c020849d016a029c01b8029026a2e64026807f05c60ba46a44045814e00a402b85fd0b76021402a404380860adc18e8fc880873f041718fba8083458c2fd403d805217f2017c02f05c6)) (q (ReplayFast.packedGroup 6 0xc07c82888007000405380030a1d001602d8000800700040478097023d00060068001001a00a400181b1008a010a000c0290001000e001800d005200040044003801a4fac01480028003004400080f9001a025c002902b1f3e40cc6e28013001e001c7e9806508a640444cd858106ce1d8c8558bd7029a1f8402f4013800a40cc7cf80012056004401b800d002a395c0098fd3089a14d47fc8f5b0e8e41d459b4013800a40cc80885810002003422980f91b8a00d401b80151cae00ec0918011013a3e7c65b80f7012e03847e980251eb60304103813b211a27cc3e0903708fe03f40878bfb0ade22244ef8f2111a6235446f84f110590016008800101ee03e40068097000a004c7d78dcd013a005c80f806908f63f7c01280191ece0d5c13691ec802f0004006803701ee001400a80131cb603e46e6803b00220274226900106e21d6437680ae80270004006803701ee001400a8011012e0384009844d0949004e00982491f29004e006804f04923f3480b80251eaa08ac334866f23b64092008c00101ee385c0028e1f000203dc6fe8e1701f200dc0068013089a383c7008011004e0522008ce1d004a0c4c6fa8e27040e01bc2b040018022005c0008011206611447fc8093012e03e400f401181f2004200cc57b0b1e412c7b34011803a004400084510142023c01b80f7028e004c07e806908f609248008dcd007e0274011801906e5007607b8011001e00042288093012e03e400e90331ff2385c00fcdc5013a00fc2ae8f9f06de1d643af86ed0db24c3c0588bd7047a40dc951814c803b01b4009847b049240046e6803f013a03cc01183730252006629887768027387c6be826b1c0d0046000844f08a240447f7901f04d60042000c003005600041f18019056e0082000c019000600ac000801300e6042c00f4019803200747fc401980060064015c073022d007601e802b2021005e07b8e16802b03149124005800e00e400e8015001e00147078dfd1c3a37d40368581040e2d842b0876b0ed2389c92c8793127e45843d88e010c660bbc3c18e24800b001c01c8003003a005400b805104923d5480b8583040e2cdc11587510ce21e2c8118fcd0762434c2af8004802f001c01c8003003a005401a80171f2a3d54103809711b50076003801c802b001c00a801d9c3e407c00bc47b00810056003800308a601d40858039001e005c00e8e0f1bfa0054036858105ee0d9c7118763012e1654855875317ae277200ec017000e000c2298075021620cc01c8097006e00d400e80330492011c78385770c9200b2023c20d114226e406c89448067263c495401d8006025c03a810b000e00e40288249008e1ea476989dd04ce228200bc01701f235f200bc0070492004607c8dbc800f000c22680f901ee001c6e28db51b9a36ac6be8b73003a366a003c003089a003c07b800720023ebc70f803f013a004400e8f66802301940cf826d01b614941b781210ea9001e001844d01f2001c007801102a603dc05f804f012e012c2fd8347002e09ac63e8f8b1c0e393c8ee82d3200a449c338822b1e99005e65b8f9f1cae0b5c169814d224e005a008cfdf1b5e3f4c1358fc2800f40ac7fe904304d6372a001c00300a60042001c007018a004401e8003006500f606285488067000464c801f801a013424a8057042a17f200ace1d0962383a008c0110012031420a4011802a0034007801f01460a440088ff8803f00242cb859b1ad234d46bc831d1aa6126c6bb855b0cd6018400f40159ae60054819402b818a000a00ac31f00860034008c49d0239003e754803d014e003c04d8ea51d6203dc1248dd6801f3ac401e80151d3e113468e80a71d5a00ac2508011001e3ad46c1855b0ce200cc02e8e7901c6032a01eceb105220b8c68e80531d49008e034847b0101005600a80f91b0609ac75840159a3a0c7c7448023014234741f18eb104f6082400a402387c603aa008c01101d63474754800f003a39e42c18ead1a3a0a4407a84a11bae3ad4338855b1d661e2c3a883271d11007607180668023347475482910142004400ad23b1cf10046754829108963a7c1048e88801f08447444007803a0052001c00d00c6100413d805700ee000c3c4800705c62acc01e814c800f1e2455d803d1a49000e03b840100c6003413d849d00220fcc0248003035a0afc112821f000e0b8c011832d06220c3c6b8800f096a00d447f402384f6003403585fb0bfa484402c80fa800f10040318071001a09ec24e8011000607f41f98049092642ac3c681ad043e089403b8d63000e008c6b483110106198203bc40100c6003413d849d0022000c02b82e9060e328c650803d044a087c0a8800f006e3aea01ec00d0a5221e401e4063801a000c046806302161254048805700ee000410a4077807a0032035c0290019018e00684010039002e027800b006a2312005c03500f601f403c839506ee0efc3a686fb0e961efc3a487c706d2003446580b900ee002c03f806b00c620aa03fc16f119101ae11088c880171224006806b01f6182404384a709460434603800a80fb01e403d8035118618341bb8395001a227c46583bf0e961efc03588c901f200c61f7803080f7003402a803511a101e60388035119d01de01b803506ee03d41ca83bf0e961efc035860922f62322035d0ef0b763344464406183fa) (q (ReplayFast.packedGroup 2 0x4053800a800700d4027800d006e231400185bb0002001c038891700aa173448c837d05761a6c48987bd017202840049057163249742838491000a0722003c609000d00360038609006e0004053800b006a000c2e681110b764b9c3a587bf21dd001e00083ef014e00bc0038552801300c400040078052) (ReplayFast.packedGroup 1 0x200140038003006a00dc1bb8b8d00360b443a481230c46415c066880c8003000c0008055006a24a2003c003009e00d44874005806e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36234 : (runProg 6 (evenMask 217) (s36234,get4 s36234 0) p36234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4179 u14 14),(R (R Z7758 u64 64) u116 116),(R u1 Z3 1)⟩,⟨Z992,(R Z5537 u48 48),Z992,Z992⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,⟨(R u113 Z2921 113),(R (R Z7127 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4502,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,(R Z5827 u103 103),Z1186,Z1186⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),(R Z6572 u104 104),(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z3088,(R Z7336 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5122 u14 14) u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),(R Z6080 u116 116),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R Z6712 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,Z7535,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z756 80),(R Z5318 u38 38),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z6244,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),(R Z6921 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,(R (R Z7641 u28 28) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4266,Z7789,(R u65 Z26 65)⟩,⟨(R Z1039 u116 116),(R Z5608 u38 38),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1819,(R (R Z6470 u88 88) u116 116),Z1819,Z1819⟩,⟨(R Z2994 u126 126),Z7165,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4590 u38 38) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5980,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u106 Z2182 106),(R (R Z6606 u104 104) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7362 u104 104),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5152 u14 14) u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R Z6122 u88 88),Z1408,Z1408⟩,⟨(R u80 Z2480 80),(R Z6795 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3540,(R Z7554 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5368 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z6280,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2649 u56 56),(R (R Z6974 u88 88) u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3824,(R (R Z7667 u88 88) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R Z7821 u116 116),(R u1 Z43 1)⟩,⟨Z1102,(R Z5693 u48 48),Z1102,Z1102⟩,⟨Z1835,(R Z6508 u28 28),Z1835,Z1835⟩,⟨Z3029,(R (R Z7232 u88 88) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z285 72),(R Z5058 u14 14),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1328 u28 28),Z6012,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2222,Z6638,Z2222,Z2222⟩,⟨(R u120 Z3307 120),Z7494,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z557,Z5197,Z557,Z557⟩,⟨(R Z1462 u76 76),Z6156,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2509 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,(R Z7579 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z924,(R Z5409 u48 48),Z924,Z924⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6372 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7010 u104 104) u116 116),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨Z3875,(R (R Z7691 u28 28) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4392 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z5758 u38 38),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6540 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3048,(R Z7308 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R Z325 u8 8),(R Z5090 u14 14),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨(R u12 Z2251 12),Z6676,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3352,(R (R Z7511 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5252,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1491 93),Z6194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),(R Z6856 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z7616,Z3642,Z3642⟩⟩,⟨⟨Z960,Z5472,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6404 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2810 u56 56),Z7086,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨(R Z4142 u14 14),(R Z7725 u28 28),(R Z4142 u14 14),(R Z4142 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4194,(R (R Z7770 u104 104) u116 116),(R u1 Z7 1)⟩,⟨Z999,Z5548,Z999,Z999⟩,⟨Z1788,Z6444,Z1788,Z1788⟩,⟨Z2946,(R Z7137 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z161 12),Z4530,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,Z5861,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6580 u116 116),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3097,(R (R Z7342 u64 64) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z447 65),(R Z5132 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,Z6088,Z1391,Z1391⟩,⟨(R u109 Z2323 109),(R Z6753 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R Z7539 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z776,Z5329,Z776,Z776⟩,⟨(R u93 Z1534 93),(R Z6252 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),(R Z6948 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3774,(R (R Z7646 u88 88) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4275,(R Z7799 u104 104),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z5624 u38 38),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,(R Z6480 u88 88),Z1823,Z1823⟩,⟨Z3004,(R Z7176 u88 88),Z3004,Z3004⟩⟩,⟨⟨Z244,(R (R Z4603 u38 38) u48 48),Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z5988 u28 28),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6614 u104 104),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3254,(R (R Z7376 u64 64) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5164 u14 14) u38 38),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1412,Z6132,Z1412,Z1412⟩,⟨(R u49 Z2492 49),Z6803,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3547,Z7562,Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5376,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z6292 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2653 u56 56),(R Z6980 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3847,(R (R Z7672 u64 64) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4336 u38 38),(R Z7835 u116 116),(R u65 Z63 65)⟩,⟨Z1109,(R Z5712 u48 48),Z1109,Z1109⟩,⟨Z1840,(R Z6516 u28 28),Z1840,Z1840⟩,⟨Z3033,(R Z7241 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5064 u14 14) u38 38),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1335,Z6020,Z1335,Z1335⟩,⟨Z2230,Z6648,Z2230,Z2230⟩,⟨Z3317,Z7498,Z3317,Z3317⟩⟩,⟨⟨(R Z561 u76 76),Z5208,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z6164,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),(R (R Z6833 u28 28) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R Z7589 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z929,Z5421,Z929,Z929⟩,⟨Z1639,(R Z6380 u116 116),Z1639,Z1639⟩,⟨(R u120 Z2772 120),Z7017,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3881,(R (R Z7699 u28 28) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4418,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1149,Z5776,Z1149,Z1149⟩,⟨Z1957,(R Z6548 u116 116),Z1957,Z1957⟩,⟨Z3052,(R Z7312 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5094 u14 14) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1357,(R Z6056 u88 88),Z1357,Z1357⟩,⟨(R u106 Z2269 106),(R Z6686 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3372,(R (R Z7516 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5272 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z6204 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,Z7625,Z3649,Z3649⟩⟩,⟨⟨Z969,(R Z5480 u38 38),Z969,Z969⟩,⟨(R Z1735 u38 38),Z6412,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2820 120),Z7091,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨(R Z4151 u14 14),Z7734,(R Z4151 u14 14),(R Z4151 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4218 u38 38),(R (R Z7775 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z1008,(R (R Z5561 u48 48) u103 103),Z1008,Z1008⟩,⟨Z1800,(R Z6454 u88 88),Z1800,Z1800⟩,⟨(R Z2970 u42 42),(R Z7145 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z179 72),Z4550,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),Z5958,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6588,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3103 u116 116),(R Z7346 u28 28),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z5140 u14 14) u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1395,Z6096,Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6763 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3498,(R Z7543 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5334,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1555 29),Z6260,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),Z6952,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3797,(R (R Z7654 u88 88) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z35,(R Z4284 u103 103),(R (R Z7806 u104 104) u116 116),Z35⟩,⟨(R u93 Z1070 93),(R Z5658 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R Z6488 u88 88),Z1827,Z1827⟩,⟨Z3011,(R Z7203 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4619 u38 38),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1292 93),Z5996,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6622 u104 104),Z2198,Z2198⟩,⟨Z3260,(R (R Z7387 u64 64) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z524,(R (R Z5171 u14 14) u103 103),Z524,Z524⟩,⟨Z1444,(R Z6140 u104 104),Z1444,Z1444⟩,⟨(R u49 Z2498 49),(R Z6812 u116 116),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3566,(R (R Z7567 u28 28) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z905,(R Z5384 u38 38),Z905,Z905⟩,⟨(R u93 Z1593 93),(R Z6356 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2713 113),Z6992,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3855,(R Z7680 u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4358,(R Z7852 u64 64),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z5727 u48 48) u103 103),Z1127,Z1127⟩,⟨Z1859,(R Z6524 u28 28),Z1859,Z1859⟩,⟨Z3038,(R Z7257 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z298,(R Z5072 u14 14),Z298,Z298⟩,⟨Z1344,(R Z6028 u64 64),Z1344,Z1344⟩,⟨Z2236,(R Z6658 u116 116),Z2236,Z2236⟩,⟨Z3321,(R Z7503 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z567 12),(R Z5214 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6178,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2517 113),(R Z6842 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,Z7598,Z3619,Z3619⟩⟩,⟨⟨Z933,(R Z5435 u103 103),Z933,Z933⟩,⟨(R u80 Z1648 80),Z6388,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2785 u126 126),Z7039,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3885,(R (R (R Z7706 u28 28) u104 104) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4450 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z5787,Z1158,Z1158⟩,⟨(R (R Z1972 u104 104) u110 110),Z6556,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3066,(R Z7320 u88 88),Z3066,Z3066⟩⟩,⟨⟨(R Z352 u103 103),(R Z5101 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1374,Z6064,Z1374,Z1374⟩,⟨Z2274,Z6694,Z2274,Z2274⟩,⟨Z3382,Z7522,Z3382,Z3382⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5287 u48 48) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1499 93),Z6216,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2555 113),(R Z6872 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3690,(R (R Z7633 u28 28) u88 88),Z3690,Z3690⟩⟩,⟨⟨Z980,(R Z5502 u48 48),Z980,Z980⟩,⟨Z1750,(R Z6420 u104 104),Z1750,Z1750⟩,⟨(R Z2839 u103 103),(R Z7099 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R (R Z4158 u14 14) u103 103),(R Z7741 u104 104),(R (R Z4158 u14 14) u103 103),(R (R Z4158 u14 14) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R Z7783 u116 116),(R u65 Z22 65)⟩,⟨Z1029,(R Z5578 u48 48),Z1029,Z1029⟩,⟨(R Z1814 u103 103),(R (R Z6462 u88 88) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u106 Z2986 106),(R Z7152 u116 116),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4560 u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1203,Z5968,Z1203,Z1203⟩,⟨(R u106 Z2171 106),(R Z6598 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7353,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z502,(R Z5147 u14 14),Z502,Z502⟩,⟨Z1402,Z6114,Z1402,Z1402⟩,⟨(R u109 Z2421 109),(R Z6771 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5358 u48 48),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1565 29),(R Z6270 u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),(R Z6959 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3813,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,(R (R Z7816 u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5675 u38 38) u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z6496 u28 28),Z1831,Z1831⟩,⟨Z3021,(R Z7209 u116 116),Z3021,Z3021⟩⟩,⟨⟨(R u72 Z277 72),(R Z4698 u48 48),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1307,Z6004,Z1307,Z1307⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6630 u116 116),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3296,(R Z7490 u28 28),Z3296,Z3296⟩⟩,⟨⟨Z551,(R (R Z5184 u14 14) u48 48),Z551,Z551⟩,⟨Z1452,(R Z6148 u116 116),Z1452,Z1452⟩,⟨(R u49 Z2505 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,(R Z7573 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z920,(R Z5391 u103 103),Z920,Z920⟩,⟨Z1606,Z6364,Z1606,Z1606⟩,⟨(R u113 Z2726 113),(R Z7003 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3866,(R (R Z7687 u64 64) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R Z5746 u48 48),Z1139,Z1139⟩,⟨(R Z1868 u116 116),(R (R Z6532 u28 28) u64 64),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3044,(R Z7277 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z320,(R (R Z5079 u14 14) u38 38),Z320,Z320⟩,⟨Z1348,Z6036,Z1348,Z1348⟩,⟨Z2240,(R Z6666 u116 116),Z2240,Z2240⟩,⟨Z3328,(R Z7507 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5229,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),(R Z6186 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),(R Z6850 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R Z7608 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z944,(R Z5464 u38 38),Z944,Z944⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6396,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2804,Z7082,Z2804,Z2804⟩,⟨(R Z4126 u14 14),(R Z7716 u28 28),(R Z4126 u14 14),(R Z4126 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5808 u38 38) u48 48),Z1167,Z1167⟩,⟨Z1983,Z6564,Z1983,Z1983⟩,⟨Z3079,(R Z7331 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5109 u14 14),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),(R Z6072 u104 104),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2282 106),Z6704,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3432,(R Z7531 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5304 u48 48),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1505 29),(R Z6232 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2574 u116 116),(R Z6883 u64 64),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3716,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z986,(R Z5524 u103 103),Z986,Z986⟩,⟨(R u106 Z1755 106),(R Z6428 u116 116),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7110 u88 88) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨(R (R Z4170 u14 14) u48 48),(R (R Z7747 u64 64) u104 104),(R (R Z4170 u14 14) u48 48),(R (R Z4170 u14 14) u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4186 u14 14),Z7761,(R u1 Z4 1)⟩,⟨Z993,(R Z5542 u38 38),Z993,Z993⟩,⟨Z1770,Z6438,Z1770,Z1770⟩,⟨(R u113 Z2933 113),Z7128,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R (R Z5831 u48 48) u103 103),Z1187,Z1187⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z6574,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3090,(R (R Z7337 u88 88) u116 116),Z3090,Z3090⟩⟩,⟨⟨(R u65 Z434 65),(R Z5127 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z6082,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z6717,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,Z7536,Z3464,Z3464⟩⟩,⟨⟨(R u80 Z757 80),(R Z5319 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1529 93),(R Z6246 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),(R Z6931 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3763,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4270,(R Z7795 u64 64),(R u65 Z27 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5612 u48 48),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1820,(R (R Z6472 u88 88) u116 116),Z1820,Z1820⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4592 u38 38) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5982 u88 88),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6608 u104 104) u116 116),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7364 u116 116),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z512,(R Z5156 u14 14),Z512,Z512⟩,⟨Z1409,(R Z6124 u88 88),Z1409,Z1409⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6798 u104 104),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3542,(R Z7555 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5372,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z6286,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2650 u56 56),(R Z6975 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3825,(R Z7668 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R (R Z7822 u64 64) u116 116),(R u1 Z44 1)⟩,⟨Z1106,Z5695,Z1106,Z1106⟩,⟨Z1836,(R (R Z6510 u28 28) u116 116),Z1836,Z1836⟩,⟨Z3030,(R (R Z7237 u64 64) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R u72 Z286 72),(R Z5060 u14 14),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1329 u28 28),Z6014,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2223,Z6640,Z2223,Z2223⟩,⟨(R u120 Z3308 120),(R Z7495 u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z558,Z5198,Z558,Z558⟩,⟨(R Z1463 u76 76),Z6158,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2510 113),(R Z6830 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R (R Z7582 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z925,(R Z5411 u48 48),Z925,Z925⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6374,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2763 120),(R Z7011 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3876,(R (R Z7696 u28 28) u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4402 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R Z5762 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),Z6542,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3049,(R Z7309 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z328 72),(R Z5091 u14 14),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1354,Z6050,Z1354,Z1354⟩,⟨(R u12 Z2252 12),Z6680,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3353,(R Z7512 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5253 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z6196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R (R Z6857 u104 104) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R Z7617 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z962,(R (R Z5473 u38 38) u103 103),Z962,Z962⟩,⟨Z1712,(R Z6406 u28 28),Z1712,Z1712⟩,⟨(R u120 Z2815 120),(R Z7087 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨(R Z4146 u14 14),(R Z7730 u28 28),(R Z4146 u14 14),(R Z4146 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4198,(R Z7772 u104 104),(R u1 Z8 1)⟩,⟨Z1001,Z5550,Z1001,Z1001⟩,⟨Z1789,(R Z6448 u64 64),Z1789,Z1789⟩,⟨(R u62 Z2953 62),Z7138,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4534 u48 48),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1195 u88 88),(R Z5867 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6582,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3099 u116 116),(R Z7343 u28 28),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z455,(R (R Z5133 u14 14) u48 48),Z455,Z455⟩,⟨Z1392,Z6090,Z1392,Z1392⟩,⟨(R u109 Z2324 109),Z6755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,(R (R Z7540 u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5330,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1552 u126 126),Z6254,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2589 49),Z6949,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3793,(R (R Z7651 u64 64) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4276,(R (R Z7802 u64 64) u104 104),(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),(R (R Z5627 u48 48) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,(R Z6482 u88 88),Z1824,Z1824⟩,⟨Z3005,(R Z7177 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z247,(R (R Z4604 u38 38) u48 48),Z247,Z247⟩,⟨(R u93 Z1281 93),Z5990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6616 u104 104),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3255,(R Z7377 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5166 u14 14) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1440,Z6134,Z1440,Z1440⟩,⟨(R u49 Z2495 49),(R Z6806 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3550,(R Z7563 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5377 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z6350,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2654 u56 56),(R (R Z6981 u64 64) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3848,(R (R Z7673 u88 88) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4346,Z7844,(R u65 Z64 65)⟩,⟨Z1111,Z5716,Z1111,Z1111⟩,⟨Z1846,(R Z6518 u28 28),Z1846,Z1846⟩,⟨Z3034,Z7248,Z3034,Z3034⟩⟩,⟨⟨Z290,(R Z5067 u14 14),Z290,Z290⟩,⟨Z1336,Z6022,Z1336,Z1336⟩,⟨Z2233,(R Z6652 u64 64),Z2233,Z2233⟩,⟨Z3318,(R Z7500 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),Z5209,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),(R Z6166 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7591 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z930,(R Z5423 u103 103),Z930,Z930⟩,⟨(R u80 Z1642 80),Z6382,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 Z2773 120),(R Z7021 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3882,(R Z7703 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1151,Z5778,Z1151,Z1151⟩,⟨Z1960,Z6550,Z1960,Z1960⟩,⟨Z3054,(R Z7314 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z334 72),(R Z5096 u14 14),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1358,(R Z6058 u28 28),Z1358,Z1358⟩,⟨(R u106 Z2270 106),(R Z6688 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3373,(R Z7517 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5277 u38 38) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R Z6210 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),(R Z6863 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7629 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z970,(R Z5482 u103 103),Z970,Z970⟩,⟨(R Z1736 u42 42),Z6414,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2822 120),Z7092,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨(R Z4152 u14 14),(R Z7735 u116 116),(R Z4152 u14 14),(R Z4152 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4234 u48 48),(R Z7776 u116 116),(R u65 Z19 65)⟩,⟨Z1017,(R Z5563 u103 103),Z1017,Z1017⟩,⟨Z1811,(R Z6456 u88 88),Z1811,Z1811⟩,⟨(R u106 Z2975 106),(R (R Z7146 u104 104) u116 116),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4554 u38 38),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),Z5960,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6592,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3104 u116 116),(R (R Z7347 u28 28) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z491,(R Z5142 u14 14),Z491,Z491⟩,⟨Z1396,(R Z6100 u64 64),Z1396,Z1396⟩,⟨(R u109 Z2409 109),(R Z6767 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7544 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5335 u48 48),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),(R Z6262 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2613 113),(R Z6953 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3799,(R Z7655 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u48 48),(R (R (R Z7807 u64 64) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R (R Z6490 u64 64) u88 88),Z1828,Z1828⟩,⟨Z3012,Z7205,Z3012,Z3012⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4631 u48 48) u103 103),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u93 Z1293 93),(R Z5998 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R Z6624 u104 104),Z2199,Z2199⟩,⟨Z3261,Z7390,Z3261,Z3261⟩⟩,⟨⟨Z528,(R (R Z5178 u14 14) u48 48),Z528,Z528⟩,⟨Z1446,Z6142,Z1446,Z1446⟩,⟨(R u49 Z2501 49),Z6815,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3572,(R (R Z7570 u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z906,(R (R Z5385 u38 38) u48 48),Z906,Z906⟩,⟨(R u93 Z1594 93),(R Z6358 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2714 113),(R Z6995 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3857,(R (R Z7684 u64 64) u88 88),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4366,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R Z5731 u103 103),Z1128,Z1128⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6526 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3041,(R Z7259 u116 116),Z3041,Z3041⟩⟩,⟨⟨Z300,(R Z5074 u14 14),Z300,Z300⟩,⟨Z1345,Z6030,Z1345,Z1345⟩,⟨Z2237,(R Z6660 u116 116),Z2237,Z2237⟩,⟨Z3325,(R (R Z7504 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z569 12),(R Z5217 u48 48),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),Z6180,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R Z6847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7599 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z934,(R Z5449 u48 48),Z934,Z934⟩,⟨(R u80 Z1651 80),Z6390,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2787,Z7054,Z2787,Z2787⟩,⟨Z3886,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4451 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R (R (R Z5791 u38 38) u48 48) u103 103),Z1160,Z1160⟩,⟨(R (R Z1974 u104 104) u110 110),Z6558,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7321 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z5104 u14 14),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1375,Z6066,Z1375,Z1375⟩,⟨Z2276,Z6696,Z2276,Z2276⟩,⟨Z3384,(R Z7523 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z724,(R Z5291 u103 103),Z724,Z724⟩,⟨(R u29 Z1501 29),Z6218,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),(R (R Z6873 u64 64) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3691,(R (R Z7634 u28 28) u88 88),Z3691,Z3691⟩⟩,⟨⟨Z983,Z5507,Z983,Z983⟩,⟨Z1751,Z6422,Z1751,Z1751⟩,⟨(R u120 Z2868 120),Z7100,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨(R Z4166 u14 14),(R (R Z7742 u104 104) u116 116),(R Z4166 u14 14),(R Z4166 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4254,(R Z7784 u116 116),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R Z5580 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,(R (R Z6464 u88 88) u104 104),Z1815,Z1815⟩,⟨Z2987,Z7154,Z2987,Z2987⟩⟩,⟨⟨Z194,Z4565,Z194,Z194⟩,⟨Z1206,Z5974,Z1206,Z1206⟩,⟨(R u106 Z2176 106),(R Z6600 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7354 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z5148 u14 14) u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,Z6116,Z1404,Z1404⟩,⟨(R u109 Z2424 109),(R Z6773 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3528,Z7548,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5360,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z6272 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),(R Z6970 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3816,(R (R Z7662 u88 88) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R (R Z7817 u64 64) u104 104),(R u1 Z40 1)⟩,⟨Z1091,(R Z5681 u103 103),Z1091,Z1091⟩,⟨Z1832,(R Z6498 u28 28),Z1832,Z1832⟩,⟨Z3023,(R Z7215 u88 88),Z3023,Z3023⟩⟩,⟨⟨Z282,(R Z4699 u48 48),Z282,Z282⟩,⟨Z1316,(R Z6006 u116 116),Z1316,Z1316⟩,⟨(R Z2214 u47 47),(R Z6632 u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3297,Z7491,Z3297,Z3297⟩⟩,⟨⟨Z554,(R (R Z5186 u14 14) u48 48),Z554,Z554⟩,⟨Z1454,Z6150,Z1454,Z1454⟩,⟨(R u113 Z2506 113),(R Z6822 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7575 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z921,(R (R Z5392 u48 48) u103 103),Z921,Z921⟩,⟨(R (R Z1627 u16 16) u28 28),Z6366,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2734,Z7004,Z2734,Z2734⟩,⟨Z3868,(R Z7688 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4382,Z88,Z88⟩,⟨Z1140,Z5751,Z1140,Z1140⟩,⟨(R (R Z1869 u104 104) u116 116),Z6534,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3045,(R (R Z7282 u64 64) u116 116),Z3045,Z3045⟩⟩,⟨⟨(R Z321 u8 8),(R Z5082 u14 14),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1349,Z6038,Z1349,Z1349⟩,⟨Z2241,(R Z6668 u116 116),Z2241,Z2241⟩,⟨Z3333,(R Z7508 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5230 u48 48),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),(R Z6188 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),Z6853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,(R (R Z7611 u64 64) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z957,(R Z5465 u103 103),Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2807,(R Z7083 u88 88),Z2807,Z2807⟩,⟨(R Z4130 u14 14),(R (R Z7720 u28 28) u116 116),(R Z4130 u14 14),(R Z4130 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4479 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,(R (R Z5810 u38 38) u48 48),Z1170,Z1170⟩,⟨Z1984,(R Z6566 u64 64),Z1984,Z1984⟩,⟨Z3082,(R (R Z7332 u28 28) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5110 u14 14) u48 48),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1382 u28 28),Z6074,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2285,(R Z6706 u64 64),Z2285,Z2285⟩,⟨Z3434,Z7532,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5306 u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6238,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2575,Z6887,Z2575,Z2575⟩,⟨Z3719,(R (R Z7638 u28 28) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z988,Z5526,Z988,Z988⟩,⟨(R u106 Z1756 106),Z6430,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R Z7111 u88 88),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩,⟨(R (R Z4171 u14 14) u48 48),(R Z7748 u116 116),(R (R Z4171 u14 14) u48 48),(R (R Z4171 u14 14) u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4187 u14 14),(R Z7767 u64 64),(R u1 Z5 1)⟩,⟨Z995,(R Z5543 u103 103),Z995,Z995⟩,⟨Z1786,Z6440,Z1786,Z1786⟩,⟨(R u113 Z2934 113),(R Z7131 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z139,(R Z4518 u38 38),Z139,Z139⟩,⟨Z1191,(R Z5854 u48 48),Z1191,Z1191⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z6576,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨Z3091,(R Z7340 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z5128 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6084,Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R Z6719 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,Z7537,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z758 80),Z5321,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R Z6248 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),Z6946,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3765,(R Z7643 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4273,(R Z7796 u64 64),(R u65 Z28 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5614,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1821,(R Z6474 u88 88),Z1821,Z1821⟩,⟨Z3002,(R Z7171 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z233 65),(R Z4599 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5984 u88 88),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6610 u104 104),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3242,(R Z7369 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5159 u14 14) u38 38),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1410,(R Z6128 u28 28),Z1410,Z1410⟩,⟨(R u49 Z2490 49),(R Z6800 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R (R Z7556 u64 64) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5373 u38 38),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z6288,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2651 u56 56),(R (R Z6976 u88 88) u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3830,(R Z7669 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4330,Z7825,(R u1 Z45 1)⟩,⟨Z1107,(R Z5699 u48 48),Z1107,Z1107⟩,⟨Z1837,(R (R Z6512 u28 28) u116 116),Z1837,Z1837⟩,⟨Z3031,(R Z7239 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z287 72),(R Z5062 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1330 u28 28),Z6016,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2224,Z6644,Z2224,Z2224⟩,⟨(R u120 Z3310 120),Z7496,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z559 u76 76),Z5202,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1464 u76 76),Z6160,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2511 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,(R Z7586 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z926,Z5416,Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6376,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2764 120),(R (R Z7015 u64 64) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3879,(R (R Z7697 u28 28) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4403 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R (R Z5763 u48 48) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),Z6544,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3050,Z7310,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z329 72),(R Z5092 u14 14),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1355,Z6052,Z1355,Z1355⟩,⟨(R u12 Z2262 12),Z6682,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3357,(R Z7513 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5260 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),(R Z6860 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R Z7618 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z967,(R (R Z5476 u38 38) u48 48),Z967,Z967⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6408 u28 28),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u120 Z2817 120),Z7088,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨(R Z4147 u14 14),(R (R Z7732 u28 28) u64 64),(R Z4147 u14 14),(R Z4147 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4202,(R Z7773 u104 104),(R u1 Z11 1)⟩,⟨Z1002,(R (R Z5554 u38 38) u48 48),Z1002,Z1002⟩,⟨Z1791,(R (R Z6450 u28 28) u88 88),Z1791,Z1791⟩,⟨(R u62 Z2959 62),(R Z7139 u116 116),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4535 u48 48),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),Z5954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6584,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3100 u116 116),(R Z7344 u28 28),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z459,(R Z5138 u14 14),Z459,Z459⟩,⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u109 Z2325 109),(R Z6756 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R Z7541 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z806 80),(R Z5331 u38 38),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1553,Z6256,Z1553,Z1553⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3794,(R (R Z7652 u88 88) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4281 u103 103),(R (R Z7804 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R u29 Z1051 29),(R Z5638 u48 48),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,(R Z6484 u88 88),Z1825,Z1825⟩,⟨Z3006,(R Z7187 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4611 u38 38),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1286 93),Z5992,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R Z6618 u104 104),Z2189,Z2189⟩,⟨Z3258,(R Z7382 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5167 u14 14) u48 48) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1441,Z6136,Z1441,Z1441⟩,⟨(R u49 Z2496 49),(R Z6807 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3563,Z7564,Z3563,Z3563⟩⟩,⟨⟨Z883,Z5379,Z883,Z883⟩,⟨(R u93 Z1591 93),Z6352,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2682 49),(R Z6987 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3850,(R (R Z7675 u88 88) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4350 u48 48),Z7846,(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5720 u38 38) u48 48),Z1114,Z1114⟩,⟨Z1848,(R Z6520 u28 28),Z1848,Z1848⟩,⟨Z3035,(R Z7251 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z292,(R (R Z5068 u14 14) u48 48),Z292,Z292⟩,⟨Z1341,Z6024,Z1341,Z1341⟩,⟨Z2234,(R Z6654 u116 116),Z2234,Z2234⟩,⟨Z3319,(R (R Z7501 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z563 u76 76),Z5211,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),(R Z6168 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R Z6840 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z7596 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z931,(R Z5426 u48 48),Z931,Z931⟩,⟨(R u80 Z1644 80),Z6384,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 Z2776 120),(R (R Z7026 u64 64) u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3883,(R (R Z7704 u28 28) u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4426,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R Z5780 u48 48),Z1154,Z1154⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨Z3055,Z7315,Z3055,Z3055⟩⟩,⟨⟨Z340,(R (R Z5097 u14 14) u48 48),Z340,Z340⟩,⟨Z1359,(R Z6060 u28 28),Z1359,Z1359⟩,⟨(R u106 Z2271 106),Z6690,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3375,(R Z7520 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z5280 u38 38) u48 48),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),(R Z6212 u116 116),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2553 113),(R Z6868 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3656,Z7630,Z3656,Z3656⟩⟩,⟨⟨Z971,(R (R Z5483 u48 48) u103 103),Z971,Z971⟩,⟨(R (R Z1737 u38 38) u42 42),Z6416,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2828,Z7093,Z2828,Z2828⟩,⟨(R (R Z4154 u14 14) u38 38),Z7738,(R (R Z4154 u14 14) u38 38),(R (R Z4154 u14 14) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4235 u48 48),Z7778,(R u65 Z20 65)⟩,⟨Z1018,(R Z5572 u48 48),Z1018,Z1018⟩,⟨(R Z1812 u103 103),(R Z6458 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2976,(R Z7148 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z183,(R Z4556 u38 38),Z183,Z183⟩,⟨Z1200,Z5962,Z1200,Z1200⟩,⟨(R u106 Z2164 106),Z6594,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5143 u14 14) u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1400,Z6106,Z1400,Z1400⟩,⟨(R u109 Z2411 109),(R Z6768 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3501,(R (R Z7545 u64 64) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5339,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1557 29),(R Z6264 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),Z6956,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3800,(R (R Z7659 u64 64) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4302,(R Z7810 u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z5667 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,(R (R Z6492 u64 64) u88 88),Z1829,Z1829⟩,⟨Z3017,Z7206,Z3017,Z3017⟩⟩,⟨⟨(R u72 Z275 72),(R Z4638 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),(R Z6000 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R (R Z6626 u64 64) u104 104),Z2209,Z2209⟩,⟨Z3263,(R Z7396 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z531,(R Z5180 u14 14),Z531,Z531⟩,⟨Z1448,Z6144,Z1448,Z1448⟩,⟨(R u49 Z2502 49),(R Z6817 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3574,(R Z7571 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z907,(R Z5387 u38 38),Z907,Z907⟩,⟨(R u93 Z1595 93),(R Z6360 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2719 113),(R Z7000 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3860,(R Z7685 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4370,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,(R Z5738 u48 48),Z1131,Z1131⟩,⟨(R Z1866 u104 104),(R Z6528 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3042,(R (R Z7266 u104 104) u116 116),Z3042,Z3042⟩⟩,⟨⟨Z314,(R Z5075 u14 14),Z314,Z314⟩,⟨Z1346,Z6032,Z1346,Z1346⟩,⟨Z2238,(R Z6662 u116 116),Z2238,Z2238⟩,⟨Z3326,(R Z7505 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z574 12),Z5224,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),Z6182,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),(R Z6848 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7604 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z936,(R Z5456 u103 103),Z936,Z936⟩,⟨(R Z1654 u88 88),Z6392,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2801,Z7059,Z2801,Z2801⟩,⟨(R Z4122 u14 14),(R (R Z7712 u28 28) u116 116),(R Z4122 u14 14),(R Z4122 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R (R Z5795 u38 38) u103 103),Z1161,Z1161⟩,⟨(R Z1975 u110 110),Z6560,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7325,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5105 u14 14),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1378,Z6068,Z1378,Z1378⟩,⟨(R u106 Z2279 106),(R Z6700 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3385,Z7524,Z3385,Z3385⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5298 u48 48),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z6220,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3694,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3694,Z3694⟩⟩,⟨⟨Z984,(R Z5516 u48 48),Z984,Z984⟩,⟨(R u106 Z1752 106),Z6424,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z7106 u64 64),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,⟨(R Z4167 u14 14),(R Z7745 u104 104),(R Z4167 u14 14),(R Z4167 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4258,(R Z7785 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5585,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1817 u103 103),(R Z6466 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u106 Z2988 106),(R Z7157 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4571 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1212,Z5976,Z1212,Z1212⟩,⟨(R u106 Z2177 106),(R Z6602 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3211,(R Z7356 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z5149 u14 14) u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1406,Z6118,Z1406,Z1406⟩,⟨(R u80 Z2468 80),(R Z6778 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3531,(R Z7552 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5365 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6274,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2626 u116 116),(R (R Z6971 u28 28) u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3818,(R (R Z7663 u88 88) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R Z7819 u116 116),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5682 u48 48) u103 103),Z1095,Z1095⟩,⟨Z1833,(R Z6500 u28 28),Z1833,Z1833⟩,⟨Z3026,(R (R Z7227 u28 28) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z283,(R Z4707 u48 48),Z283,Z283⟩,⟨Z1324,(R Z6008 u116 116),Z1324,Z1324⟩,⟨(R (R Z2215 u41 41) u47 47),Z6634,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u120 Z3298 120),Z7492,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z555,Z5193,Z555,Z555⟩,⟨Z1457,Z6152,Z1457,Z1457⟩,⟨(R u113 Z2507 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z7576 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z922,(R Z5403 u48 48),Z922,Z922⟩,⟨(R (R Z1628 u28 28) u64 64),Z6368,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2743 62),(R Z7008 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3873,(R (R Z7689 u28 28) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4388 u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z5753 u38 38) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6536,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3046,Z7285,Z3046,Z3046⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5083 u14 14) u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1350,Z6040,Z1350,Z1350⟩,⟨Z2242,(R (R Z6672 u64 64) u116 116),Z2242,Z2242⟩,⟨Z3339,(R Z7509 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z5242 u48 48),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1489 93),(R Z6190 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),Z6854,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R Z7612 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z958,Z5467,Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2808 u56 56),(R Z7084 u28 28),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨(R Z4134 u14 14),(R (R Z7721 u28 28) u116 116),(R Z4134 u14 14),(R Z4134 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4494 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R (R Z5823 u48 48) u103 103),Z1172,Z1172⟩,⟨Z1987,(R Z6568 u64 64),Z1987,Z1987⟩,⟨Z3084,(R Z7334 u88 88),Z3084,Z3084⟩⟩,⟨⟨Z406,(R Z5114 u14 14),Z406,Z406⟩,⟨(R Z1383 u28 28),Z6076,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2293 u76 76),(R Z6708 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3460,(R Z7533 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5313,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6240,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2576 49),(R Z6900 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3722,(R (R Z7639 u28 28) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z989,(R Z5527 u48 48),Z989,Z989⟩,⟨(R u106 Z1758 106),Z6432,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R (R Z7117 u64 64) u88 88),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩,⟨(R (R Z4172 u14 14) u48 48),(R Z7753 u64 64),(R (R Z4172 u14 14) u48 48),(R (R Z4172 u14 14) u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4190,(R Z7769 u104 104),(R u1 Z6 1)⟩,⟨Z996,(R Z5546 u48 48),Z996,Z996⟩,⟨Z1787,Z6442,Z1787,Z1787⟩,⟨Z2942,(R Z7136 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z141,(R Z4519 u38 38),Z141,Z141⟩,⟨Z1192,(R Z5856 u48 48),Z1192,Z1192⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R Z6578 u116 116),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3094,(R Z7341 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5129 u14 14) u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z6086,Z1390,Z1390⟩,⟨(R u109 Z2322 109),(R Z6752 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7538 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z769,(R Z5322 u48 48),Z769,Z769⟩,⟨(R u93 Z1532 93),(R Z6250 u28 28),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),(R Z6947 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3767,(R (R Z7644 u88 88) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4274,(R (R Z7797 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5620 u38 38) u48 48),Z1042,Z1042⟩,⟨Z1822,(R Z6476 u88 88),Z1822,Z1822⟩,⟨Z3003,(R Z7172 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4602 u38 38) u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R Z5986 u28 28),Z1254,Z1254⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6612 u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3244,(R (R Z7371 u104 104) u116 116),Z3244,Z3244⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z5160 u14 14) u38 38) u48 48),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u49 Z2491 49),Z6801,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5374 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6290 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2652,(R Z6979 u88 88),Z2652,Z2652⟩,⟨Z3843,(R Z7671 u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u38 38),(R Z7832 u64 64),(R u65 Z62 65)⟩,⟨Z1108,(R Z5701 u48 48),Z1108,Z1108⟩,⟨Z1838,(R Z6514 u28 28),Z1838,Z1838⟩,⟨Z3032,(R (R Z7240 u28 28) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z288 72),(R Z5063 u14 14),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1333 u28 28),Z6018,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨(R Z3313 u126 126),Z7497,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5203 u48 48),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1465 u76 76),Z6162,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2512 113),(R Z6832 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,(R (R Z7587 u28 28) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z927,Z5418,Z927,Z927⟩,⟨(R u80 Z1638 80),(R Z6378 u116 116),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2770,(R Z7016 u116 116),Z2770,Z2770⟩,⟨Z3880,(R Z7698 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4410,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z5774 u48 48),Z1148,Z1148⟩,⟨Z1956,(R Z6546 u116 116),Z1956,Z1956⟩,⟨Z3051,Z7311,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5093 u14 14) u38 38),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1356,(R Z6054 u88 88),Z1356,Z1356⟩,⟨(R (R Z2263 u42 42) u48 48),Z6684,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3359,(R (R Z7514 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5263 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z6202 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),(R Z6861 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,(R (R Z7622 u64 64) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z968,(R Z5478 u38 38),Z968,Z968⟩,⟨(R (R Z1734 u38 38) u42 42),Z6410,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2818 120),(R Z7089 u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨(R Z4150 u14 14),(R Z7733 u104 104),(R Z4150 u14 14),(R Z4150 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4210,(R Z7774 u104 104),(R u1 Z12 1)⟩,⟨Z1005,(R Z5560 u103 103),Z1005,Z1005⟩,⟨Z1799,(R (R Z6452 u28 28) u88 88),Z1799,Z1799⟩,⟨(R u62 Z2964 62),(R Z7144 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u72 Z174 72),Z4542,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1197 u88 88),Z5956,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z6586,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3102 u116 116),(R (R Z7345 u28 28) u104 104),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5139 u14 14) u38 38),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R Z6758 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R Z7542 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5332 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1554 29),Z6258,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2591 49),(R Z6951 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3795,(R Z7653 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u103 103),(R (R Z7805 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R Z5646 u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,(R Z6486 u88 88),Z1826,Z1826⟩,⟨Z3009,Z7202,Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4618 u38 38),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u93 Z1287 93),Z5994,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R Z6620 u104 104),Z2197,Z2197⟩,⟨Z3259,(R Z7386 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5169 u14 14) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,(R Z6138 u104 104),Z1443,Z1443⟩,⟨(R u49 Z2497 49),(R Z6810 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R Z7565 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z894,Z5381,Z894,Z894⟩,⟨(R u93 Z1592 93),(R Z6354 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2708 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3854,(R (R (R Z7677 u64 64) u88 88) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4352 u48 48),(R Z7848 u64 64),(R u65 Z66 65)⟩,⟨Z1117,(R Z5726 u103 103),Z1117,Z1117⟩,⟨Z1853,(R Z6522 u28 28),Z1853,Z1853⟩,⟨Z3037,(R Z7256 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z293,(R Z5070 u14 14),Z293,Z293⟩,⟨Z1343,(R Z6026 u64 64),Z1343,Z1343⟩,⟨Z2235,(R Z6656 u116 116),Z2235,Z2235⟩,⟨Z3320,(R Z7502 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z564,Z5212,Z564,Z564⟩,⟨(R u29 Z1477 29),Z6170,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7597 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z932,(R Z5434 u38 38),Z932,Z932⟩,⟨Z1645,Z6386,Z1645,Z1645⟩,⟨Z2779,Z7029,Z2779,Z2779⟩,⟨Z3884,(R (R Z7705 u28 28) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4435 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5782 u48 48),Z1155,Z1155⟩,⟨(R (R Z1971 u104 104) u110 110),Z6554,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3060,Z7318,Z3060,Z3060⟩⟩,⟨⟨Z343,(R Z5099 u14 14),Z343,Z343⟩,⟨Z1360,Z6062,Z1360,Z1360⟩,⟨Z2273,Z6692,Z2273,Z2273⟩,⟨Z3378,(R (R Z7521 u28 28) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z711 80),(R Z5286 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2554 113),(R Z6871 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3689,(R Z7631 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z979,(R Z5494 u48 48),Z979,Z979⟩,⟨(R u106 Z1749 106),(R Z6418 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2831,(R Z7094 u64 64),Z2831,Z2831⟩,⟨(R (R Z4155 u14 14) u38 38),(R Z7740 u64 64),(R (R Z4155 u14 14) u38 38),(R (R Z4155 u14 14) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4242,(R Z7781 u64 64),(R u65 Z21 65)⟩,⟨Z1023,Z5574,Z1023,Z1023⟩,⟨(R Z1813 u103 103),(R Z6460 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u106 Z2982 106),(R (R Z7151 u64 64) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4558 u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1202,Z5966,Z1202,Z1202⟩,⟨(R u106 Z2170 106),Z6596,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7352 u28 28) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 Z495 106),(R Z5145 u14 14),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1401,Z6108,Z1401,Z1401⟩,⟨(R u109 Z2420 109),Z6770,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3505,(R Z7546 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z819 80),Z5353,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z6268,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R Z6958 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3811,(R (R Z7660 u88 88) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4304,(R (R Z7811 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5669,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z6494 u28 28),Z1830,Z1830⟩,⟨Z3018,(R Z7207 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z276 72),(R Z4675 u48 48),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1304,Z6002,Z1304,Z1304⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z6628 u64 64) u104 104),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u120 Z3295 120),(R Z7489 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z550,(R Z5182 u14 14),Z550,Z550⟩,⟨Z1450,(R Z6146 u116 116),Z1450,Z1450⟩,⟨(R u49 Z2503 49),(R (R Z6818 u28 28) u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3575,(R (R Z7572 u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z908,(R Z5389 u38 38),Z908,Z908⟩,⟨Z1604,Z6362,Z1604,Z1604⟩,⟨(R u113 Z2720 113),Z7002,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3861,(R (R Z7686 u64 64) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4374,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R Z5744 u48 48),Z1138,Z1138⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6530 u28 28) u64 64),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3043,(R (R Z7271 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨Z316,(R Z5078 u14 14),Z316,Z316⟩,⟨Z1347,Z6034,Z1347,Z1347⟩,⟨Z2239,(R Z6664 u116 116),Z2239,Z2239⟩,⟨Z3327,(R (R Z7506 u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z580 12),Z5225,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z6184,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,Z6849,Z2522,Z2522⟩,⟨Z3633,(R (R Z7606 u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z941,(R Z5459 u48 48),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6394,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2802,(R Z7067 u64 64),Z2802,Z2802⟩,⟨(R Z4123 u14 14),(R Z7715 u28 28),(R Z4123 u14 14),(R Z4123 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,(R (R Z5802 u38 38) u48 48),Z1165,Z1165⟩,⟨(R (R Z1976 u104 104) u110 110),Z6562,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7330,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5107 u14 14) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1380,(R Z6070 u104 104),Z1380,Z1380⟩,⟨(R u106 Z2280 106),Z6702,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3386,(R Z7525 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5300,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6228,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2558 113),(R Z6882 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3696,(R (R Z7636 u28 28) u88 88),Z3696,Z3696⟩⟩,⟨⟨Z985,Z5518,Z985,Z985⟩,⟨(R u106 Z1753 106),(R Z6426 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R (R Z7107 u28 28) u88 88),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩,⟨(R (R Z4169 u14 14) u48 48),(R Z7746 u104 104),(R (R Z4169 u14 14) u48 48),(R (R Z4169 u14 14) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4262,(R (R Z7786 u64 64) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5603 u48 48),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1818,(R Z6468 u88 88),Z1818,Z1818⟩,⟨(R u106 Z2992 106),(R (R Z7162 u64 64) u116 116),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4586,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5978,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2178 106),(R Z6604 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7361 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),(R Z5151 u14 14),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,Z6120,Z1407,Z1407⟩,⟨(R u80 Z2471 80),(R Z6794 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3536,(R Z7553 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5367,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z6278,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2648,(R Z6973 u88 88),Z2648,Z2648⟩,⟨Z3823,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R Z7820 u116 116),(R u1 Z42 1)⟩,⟨Z1096,(R Z5686 u103 103),Z1096,Z1096⟩,⟨Z1834,(R (R Z6504 u28 28) u104 104),Z1834,Z1834⟩,⟨Z3028,(R Z7231 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z284 72),Z4726,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1327,Z6010,Z1327,Z1327⟩,⟨Z2219,Z6636,Z2219,Z2219⟩,⟨(R u120 Z3299 120),(R Z7493 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z556,Z5194,Z556,Z556⟩,⟨(R Z1460 u76 76),Z6154,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2508 113),(R Z6826 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3593,(R (R Z7577 u64 64) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z923,Z5405,Z923,Z923⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6370 u104 104),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2752 62),(R Z7009 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3874,(R Z7690 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4390 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R (R Z5756 u38 38) u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6538 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3047,Z7307,Z3047,Z3047⟩⟩,⟨⟨(R Z323 u8 8),(R Z5087 u14 14),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1352,Z6046,Z1352,Z1352⟩,⟨Z2250,Z6674,Z2250,Z2250⟩,⟨Z3351,(R Z7510 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5250 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R Z6192 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),(R Z6855 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,Z7614,Z3641,Z3641⟩⟩,⟨⟨Z959,(R Z5468 u48 48),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6402 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2809 u56 56),Z7085,(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨(R Z4138 u14 14),(R (R (R Z7722 u28 28) u64 64) u116 116),(R Z4138 u14 14),(R Z4138 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4495 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z5825 u103 103),Z1174,Z1174⟩,⟨Z1996,(R Z6570 u104 104),Z1996,Z1996⟩,⟨Z3085,(R (R Z7335 u88 88) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),(R Z5121 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),(R Z6078 u116 116),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R Z6710 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,Z7534,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z755 80),Z5317,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z6242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z6918,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3729,(R (R Z7640 u28 28) u88 88),Z3729,Z3729⟩⟩,⟨⟨Z990,Z5531,Z990,Z990⟩,⟨Z1761,Z6434,Z1761,Z1761⟩,⟨(R u49 Z2895 49),(R Z7119 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4178 u14 14),(R Z7756 u116 116),(R Z4178 u14 14),(R Z4178 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36234 ok36234)
