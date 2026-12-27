import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s18893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963880277192065096) (lf 57349) (lf 57349)) (node (lf 31339638464533) (lf 140746615881736) (lf 31339638464533) (lf 31339638464533)) (node (lf 1040463) (lf 9076861061328427384936) (lf 1040463) (lf 1040463)) (lf 3514795)) (node (node (lf 900799099506311300) (lf 140754333827084) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362592303) (lf 747678907909849108) (lf 4362592303) (lf 4362592303)) (lf 15638257865) (lf 918841537910636588)) (node (node (lf 10256632915856606773254) (lf 882796796832153638) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120437257) (lf 90165859516452) (lf 44535120437257) (lf 44535120437257)) (lf 16980549861) (lf 864785696119324716)) (node (node (lf 8486322024707295297670) (lf 1130531063778312272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 1107993268392067128) (lf 14430150867) (lf 14430150867)) (lf 3162371) (lf 9371720695450234617886))) (node (node (node (lf 7158066364012550996100) (lf 698136016694919176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 882782497342423052) (lf 31339772698647) (lf 31339772698647)) (lf 1892581) (lf 3195253)) (node (node (lf 112711552835717) (lf 1071941932995690510) (lf 112711552835717) (lf 112711552835717)) (node (lf 565315) (lf 1044916484390453268) (lf 565315) (lf 565315)) (lf 15906726093) (lf 918833290969448500)) (node (node (lf 1220745) (lf 140754334040102) (lf 1220745) (lf 1220745)) (node (lf 128106595131529) (lf 9002902910864219226148) (lf 128106595131529) (lf 128106595131529)) (lf 16577781943) (lf 954862086713409588)) (node (node (lf 7046733833) (lf 1130538761970434152) (lf 7046733833) (lf 7046733833)) (node (lf 1098999269653364932) (lf 135247849783352) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162383) (lf 1144001175227056158))) (node (node (node (lf 11074183301) (lf 137997836812296) (lf 11074183301) (lf 11074183301)) (node (lf 1564861) (lf 738668407972724750) (lf 1564861) (lf 1564861)) (lf 15906709733) (lf 100066498052150)) (node (node (lf 96217938911367) (lf 1130493676490096662) (lf 96217938911367) (lf 96217938911367)) (node (lf 8412670172896167502018) (lf 747680007421476886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114718443) (lf 963880284506996808)) (node (node (lf 1581215) (lf 138005219033144) (lf 1581215) (lf 1581215)) (node (lf 1495239061920055308) (lf 882796790993584166) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2072827) (lf 963880281084444744)) (node (node (lf 130303739076749) (lf 8707538817509052563464) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360244374) (lf 8707800059272789360708) (lf 135254360244374) (lf 135254360244374)) (lf 3227943) (lf 9371864818334892130348))) (node (node (node (lf 10134610055) (lf 1130494775330652172) (lf 10134610055) (lf 10134610055)) (node (lf 4362575901) (lf 8560172033800502018062) (lf 4362575901) (lf 4362575901)) (lf 7449927719) (lf 878296495940796446)) (node (node (lf 1204243) (lf 891802896575283236) (lf 1204243) (lf 1204243)) (node (lf 1035937878814244998) (lf 140747555405846) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140753462198504) (lf 1135030262339436640)) (node (node (lf 3557138469) (lf 140750642962500) (lf 3557138469) (lf 3557138469)) (node (lf 44535523106831) (lf 1153035864956862502) (lf 44535523106831) (lf 44535523106831)) (lf 1153061709118619838) (lf 1144030863249358932)) (node (node (lf 1071952929991475342) (lf 7674728314962298044424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056395) (lf 1044943972181147718) (lf 2056395) (lf 2056395)) (lf 3227975) (lf 7379562419573154644020)))) (node (node (node (node (lf 155655) (lf 9298167929425630068808) (lf 155655) (lf 155655)) (node (lf 93091568025198314593337364) (lf 1153051256106614792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510288977) (lf 3260777)) (node (node (lf 13624254603) (lf 1130494775464869902) (lf 13624254603) (lf 13624254603)) (node (lf 12953575599) (lf 936830091722686484) (lf 12953575599) (lf 12953575599)) (lf 1908937) (lf 1008913530458210348)) (node (node (lf 14429642899) (lf 936839992360697894) (lf 14429642899) (lf 14429642899)) (node (lf 57730333810761) (lf 1107975676205924388) (lf 57730333810761) (lf 57730333810761)) (lf 16443547829) (lf 963864887921655852)) (node (node (lf 7046750245) (lf 140754334384208) (lf 7046750245) (lf 7046750245)) (node (lf 14430134419) (lf 1044943972181000248) (lf 14430134419) (lf 14430134419)) (lf 3260675) (lf 8264952079822667284510))) (node (node (node (lf 1409392645) (lf 1130493675550572552) (lf 1409392645) (lf 1409392645)) (node (lf 135802505322663) (lf 7305793435686459179020) (lf 135802505322663) (lf 135802505322663)) (lf 1925351) (lf 3187075)) (node (node (lf 7527046286980976582794) (lf 1130493676355878932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1663171) (lf 1153049057888632852) (lf 1663171) (lf 1663171)) (lf 16980484325) (lf 1135006073083625524)) (node (node (lf 1269907) (lf 138001997414456) (lf 1269907) (lf 1269907)) (node (lf 1044945627757707400) (lf 8560226089090658467876) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204310323415) (lf 100065222443062)) (node (node (lf 7046897673) (lf 1099008061853302892) (lf 7046897673) (lf 7046897673)) (node (lf 1098999269653250196) (lf 1108015258624950328) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195157) (lf 7527055302971760164908))) (node (node (node (lf 1543577607) (lf 1130533257969762312) (lf 1543577607) (lf 1543577607)) (node (lf 2056381) (lf 738668410120208398) (lf 2056381) (lf 2056381)) (lf 16443613413) (lf 10939924558)) (node (node (lf 783713206245908618) (lf 137998776074262) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8412670172895966150788) (lf 82469278122006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114718383) (lf 954875284275494988)) (node (node (lf 1843357) (lf 1130512371275055172) (lf 1843357) (lf 1843357)) (node (lf 130306155323589) (lf 1062940778772758566) (lf 130306155323589) (lf 130306155323589)) (lf 2072701) (lf 112159850348620)) (node (node (lf 1062952877763674252) (lf 8707601867903835865096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12691792317210438565960) (lf 1062957271447437380) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506485) (lf 9371954890327439704108))) (node (node (node (lf 13355901063) (lf 1130511268005314572) (lf 13355901063) (lf 13355901063)) (node (lf 4094009373) (lf 6124994653782087483412) (lf 4094009373) (lf 4094009373)) (lf 16577798375) (lf 86866653634590)) (node (node (lf 1220629) (lf 137999715860516) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 7231871364596804927524) (lf 44535120453701) (lf 44535120453701)) (lf 140753327947984) (lf 85771571281948)) (node (node (lf 125905692565637) (lf 108862053744710) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535523156041) (lf 140748629147686) (lf 44535523156041) (lf 44535523156041)) (lf 17249067261) (lf 1144052853481914492)) (node (node (lf 385069) (lf 1153029265873731592) (lf 385069) (lf 385069)) (node (lf 15101305037) (lf 9076861042636729712710) (lf 15101305037) (lf 15101305037)) (lf 3457357) (lf 7896107283534492270646)))) (node (node (node (node (lf 1204357) (lf 1008923970718318670) (lf 1204357) (lf 1204357)) (node (lf 134702322458773) (lf 6051207673089068548108) (lf 134702322458773) (lf 134702322458773)) (lf 17248821457) (lf 3244397)) (node (node (lf 42334217805837) (lf 1130511268139532302) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325175) (lf 1098959680723943444) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 918829992434565166)) (node (node (lf 14429642887) (lf 1044926383417786406) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614661) (lf 882795692824231972) (lf 114912455614661) (lf 114912455614661)) (lf 9298262528114529304756) (lf 900815592649981998)) (node (node (lf 3825524745) (lf 138004547862616) (lf 3825524745) (lf 3825524745)) (node (lf 64327403610133) (lf 114355115524152) (lf 64327403610133) (lf 64327403610133)) (lf 3514795) (lf 8265006123018195828766))) (node (node (node (lf 4630814725) (lf 137997836550152) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161174) (lf 7674737324360576057356) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 43432789794827) (lf 1130511268542185492) (lf 43432789794827) (lf 43432789794827)) (node (lf 97926681115943860034904130) (lf 7231862349700968775702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16980484269) (lf 1008911880586788928)) (node (node (lf 156134677913612) (lf 16845045816) (lf 156134677913612) (lf 156134677913612)) (node (lf 13758980235) (lf 1098968476817227812) (lf 13758980235) (lf 13758980235)) (lf 16577896681) (lf 1144014370574942262)) (node (node (lf 11745452171) (lf 140754334613612) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254295) (lf 7674737355146901635140) (lf 65426915254295) (lf 65426915254295)) (lf 3277079) (lf 7527082324569524437036))) (node (node (node (lf 4764852231) (lf 140754333794312) (lf 4764852231) (lf 4764852231)) (node (lf 2056383) (lf 747675609374965774) (lf 2056383) (lf 2056383)) (lf 16443547813) (lf 123154966773827)) (node (node (lf 9731956873) (lf 137998776336406) (lf 9731956873) (lf 9731956873)) (node (lf 98531217785703672605851654) (lf 882787996242837526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960209) (lf 138551552344142)) (node (node (lf 1008911880251736208) (lf 138001863344196) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 130305886822541) (lf 8560172046994641551398) (lf 130305886822541) (lf 130305886822541)) (lf 9445872513900345131228) (lf 1144026465202847820)) (node (node (lf 3154436111) (lf 8560036922513145774088) (lf 3154436111) (lf 3154436111)) (node (lf 1549291054346960968) (lf 8707908145663846449220) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3178821) (lf 7527172397661583638574))) (node (node (node (lf 1188989884648439812) (lf 137998105247756) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953559213) (lf 738671706507608084) (lf 12953559213) (lf 12953559213)) (lf 16040911047) (lf 1134996726899245086)) (node (node (lf 14295408787) (lf 1130533259848810532) (lf 14295408787) (lf 14295408787)) (node (lf 48933703852103) (lf 8560036937906308562980) (lf 48933703852103) (lf 48933703852103)) (lf 9224480056519836713138) (lf 819742003264143390)) (node (node (lf 1026919682161262724) (lf 1062958374113345606) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1513254010252525640) (lf 9076861025044543668262) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 17249067233) (lf 1008892084881047580)) (node (node (lf 3691421747) (lf 8707754990291166740488) (lf 3691421747) (lf 3691421747)) (node (lf 16980353229) (lf 1044949469739286608) (lf 16980353229) (lf 16980353229)) (lf 3490133) (lf 9371954895824997842998)))) (node (node (node (node (lf 1204359) (lf 9371954912317672259668) (lf 1204359) (lf 1204359)) (node (lf 1098977826827436180) (lf 7674584201973245181964) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 942183) (lf 3285391)) (node (node (lf 112711552835723) (lf 1044920335231418382) (lf 112711552835723) (lf 112711552835723)) (node (lf 9371810785588483047582) (lf 7674737328758622568468) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 68726792478797) (lf 1008901984982138926)) (node (node (lf 7896026205551422750854) (lf 1071947981182058534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 114912455614601) (lf 7674737337554715590692) (lf 114912455614601) (lf 114912455614601)) (lf 17114783975) (lf 1008901983707070510)) (node (node (lf 303113) (lf 1130533264412213352) (lf 303113) (lf 303113)) (node (lf 117112149942421) (lf 140751447654456) (lf 117112149942421) (lf 117112149942421)) (lf 3260681) (lf 8265060166213724373022))) (node (node (node (lf 13221568645) (lf 1130512367248523272) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558581) (lf 9076861010750892507148) (lf 35737953558581) (lf 35737953558581)) (lf 7852630117) (lf 94568939913260)) (node (node (lf 9961593105864873598982) (lf 1130531059751780372) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97926681115943859833552900) (lf 8560027923010472411158) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298226494919463764140) (lf 109956397858851)) (node (node (lf 12819095695) (lf 138004547862584) (lf 12819095695) (lf 12819095695)) (node (lf 59928820162629) (lf 8781695104366632828964) (lf 59928820162629) (lf 59928820162629)) (lf 17181884660) (lf 954868683783176256)) (node (node (lf 3020201997) (lf 7231754255613330292744) (lf 3020201997) (lf 3020201997)) (node (lf 135804116066455) (lf 8781541999571487998020) (lf 135804116066455) (lf 135804116066455)) (lf 3440925) (lf 7896107278036934131756))) (node (node (node (lf 9597689991) (lf 1130484879725854732) (lf 9597689991) (lf 9597689991)) (node (lf 1400987) (lf 140747018272782) (lf 1400987) (lf 1400987)) (lf 7986815079) (lf 783715955829489692)) (node (node (lf 114908697043081) (lf 1130494776941264932) (lf 114908697043081) (lf 114908697043081)) (node (lf 118210990497927) (lf 8560181045397803286550) (lf 118210990497927) (lf 118210990497927)) (lf 17248919785) (lf 963886881576763476)) (node (node (lf 1368227) (lf 1130533261996294212) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132620) (lf 1153030367398641702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9335178535360133824700) (lf 138548129792078)) (node (node (lf 96218744414351) (lf 1044909887320424456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810587) (lf 936857580050448454) (lf 1810587) (lf 1810587)) (lf 3293509) (lf 963865983540903982))) (node (node (node (lf 9731907717) (lf 1130533258238197772) (lf 9731907717) (lf 9731907717)) (node (lf 16980091061) (lf 738671708655091732) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 810742501865848876)) (node (node (lf 14295670933) (lf 140748495478820) (lf 14295670933) (lf 14295670933)) (node (lf 48933166964745) (lf 1153012775078117412) (lf 48933166964745) (lf 48933166964745)) (lf 16980549875) (lf 963857191340261406)) (node (node (lf 819750800901554310) (lf 140754334302278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206729) (lf 107758045659192) (lf 15101206729) (lf 15101206729)) (lf 17249050817) (lf 7527046288075924013086)) (node (node (lf 12282388627) (lf 8707800026287440527368) (lf 12282388627) (lf 12282388627)) (node (lf 1040481) (lf 1062977062656868440) (lf 1040481) (lf 1040481)) (lf 3293529) (lf 9298167925027583557696))))) (node (node (node (node (node (lf 90117) (lf 7896161336625625464904) (lf 90117) (lf 90117)) (node (lf 64325255864357) (lf 8707908112678497615880) (lf 64325255864357) (lf 64325255864357)) (node (lf 647199) (lf 9076870070726705397868) (lf 647199) (lf 647199)) (lf 3539297)) (node (node (lf 1138699) (lf 1130485979371716622) (lf 1138699) (lf 1138699)) (node (lf 4362592287) (lf 8560036929110215540756) (lf 4362592287) (lf 4362592287)) (lf 15638257865) (lf 94568939372588)) (node (node (lf 10256777044238822162438) (lf 1130511269750145062) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57730333745221) (lf 1044925280483213348) (lf 57730333745221) (lf 57730333745221)) (lf 16980549845) (lf 900814493138354220)) (node (node (lf 319525) (lf 1062963871671484496) (lf 319525) (lf 319525)) (node (lf 16309199059) (lf 140750642249784) (lf 16309199059) (lf 16309199059)) (lf 3187075) (lf 6715398556030482104350))) (node (node (node (lf 1089541) (lf 698139315229851656) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 936825693676175372) (lf 65424767508519) (lf 65424767508519)) (lf 1925349) (lf 3277173)) (node (node (lf 6346382602072256233604) (lf 1130534357884059662) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 581699) (lf 140747421188116) (lf 581699) (lf 581699)) (lf 15906726061) (lf 98966985883700)) (node (node (lf 10067542152) (lf 107762541953080) (lf 10067542152) (lf 10067542152)) (node (lf 128107132035209) (lf 9076689887159191650340) (lf 128107132035209) (lf 128107132035209)) (lf 16577650871) (lf 1008905282241953844)) (node (node (lf 466953) (lf 140754334580840) (lf 466953) (lf 466953)) (node (lf 990909030104334484) (lf 17180590136) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211535) (lf 8265105202209998159902))) (node (node (node (lf 13221666949) (lf 1044920334828765192) (lf 13221666949) (lf 13221666949)) (node (lf 1548467) (lf 7231862345302922264590) (lf 1548467) (lf 1548467)) (lf 16443580645) (lf 105564056191040)) (node (node (lf 6420178585566483398790) (lf 747682760361295894) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7822338331541218279556) (lf 8560036930209727168534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943791) (lf 1008916280780783688)) (node (node (lf 1843359) (lf 17181139000) (lf 1843359) (lf 1843359)) (node (lf 114912724082885) (lf 891803990382542886) (lf 114912724082885) (lf 114912724082885)) (lf 2089211) (lf 1008916277358231624)) (node (node (lf 846771849111306380) (lf 6125057697579801018376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1108003719927611542) (lf 8781587035567761784900) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309863) (lf 963864884029276204))) (node (node (node (lf 11208351879) (lf 85221546852364) (lf 11208351879) (lf 11208351879)) (node (lf 8389140541) (lf 1044913185855569934) (lf 8389140541) (lf 8389140541)) (lf 7986798663) (lf 810737553727979550)) (node (node (lf 1543675923) (lf 1130512369127571492) (lf 1543675923) (lf 1543675923)) (node (lf 8486466154191170060422) (lf 8707908120375079010326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857723298000) (lf 1144052854756982908)) (node (node (lf 88255274414894044026257412) (lf 140754334285892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028331806735) (lf 1044926379995103270) (lf 61028331806735) (lf 61028331806735)) (lf 1153061709118554302) (lf 1008923973939626070)) (node (node (lf 1071961176664260750) (lf 882780299661443080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663131) (lf 1062958370959065158) (lf 1663131) (lf 1663131)) (lf 3260743) (lf 8265042163909842763828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954905720602493000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 1153052355618258952) (lf 99517816152213) (lf 99517816152213)) (lf 193520556769360) (lf 3309929)) (node (node (lf 13624270987) (lf 85221681070094) (lf 13624270987) (lf 13624270987)) (node (lf 17114341567) (lf 81369766494228) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 1144008874291871788)) (node (node (lf 10671546503) (lf 1130517866820010022) (lf 10671546503) (lf 10671546503)) (node (lf 48933703852041) (lf 140748494667812) (lf 48933703852041) (lf 48933703852041)) (lf 16443416757) (lf 1008900884195442732)) (node (node (lf 466983) (lf 127553751547992) (lf 466983) (lf 466983)) (node (lf 1744981) (lf 1062958370958917688) (lf 1744981) (lf 1744981)) (lf 3285391) (lf 9297969747952281223198))) (node (node (node (lf 4630618117) (lf 747682759421771784) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 7674728317161321299980) (lf 135801968320663) (lf 135801968320663)) (lf 1892547) (lf 3219847)) (node (node (lf 7527046286980976582788) (lf 747682760227078164) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1728707) (lf 9076861015148939018260) (lf 1728707) (lf 1728707)) (lf 15906676941) (lf 1144013272338382900)) (node (node (lf 1269899) (lf 114359611818040) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747592) (lf 1044925280483475492) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140204310192311) (lf 954863186225037366)) (node (node (lf 11745468587) (lf 1130537662727225452) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 140753326932024) (lf 1761367) (lf 1761367)) (lf 3277077) (lf 783720898397323308))) (node (node (node (lf 4764803079) (lf 1071941932593037320) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 8560027918612425900046) (lf 1564851) (lf 1564851)) (lf 15906676933) (lf 9664315459)) (node (node (lf 783713206245908614) (lf 1130511268676403222) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1630279) (lf 1044917583901818902) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 117653516173379)) (node (node (lf 1581201) (lf 936856485035114564) (lf 1581201) (lf 1581201)) (node (lf 114912724033677) (lf 1098969576328593446) (lf 114912724033677) (lf 114912724033677)) (lf 208915598835772) (lf 963882480107700300)) (node (node (lf 8707709974640019669132) (lf 1153011673687425032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691792317210438565960) (lf 1071964470836396100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3350935) (lf 819750794927980590))) (node (node (node (lf 13356032135) (lf 891797947766325260) (lf 13356032135) (lf 13356032135)) (node (lf 8389107757) (lf 675621311724306452) (lf 8389107757) (lf 8389107757)) (lf 15638257863) (lf 954852741804097566)) (node (node (lf 46732801187861) (lf 1044925283906158628) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933166964805) (lf 7305658340891777351716) (lf 48933166964805) (lf 48933166964805)) (lf 1990771) (lf 954848892573876252)) (node (node (lf 810742502000967812) (lf 138001997561926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53331750412365) (lf 8707908129171172032550) (lf 53331750412365) (lf 53331750412365)) (lf 2105599) (lf 7084261378811794538524)) (node (node (lf 4362461229) (lf 7674737322161552801800) (lf 4362461229) (lf 4362461229)) (node (lf 16980386013) (lf 1153051260267364422) (lf 16980386013) (lf 16980386013)) (lf 3178833) (lf 8265042165009354391606)))) (node (node (node (node (lf 1335429) (lf 1135030259721961550) (lf 1335429) (lf 1335429)) (node (lf 846776247694688404) (lf 6125057699778824273932) (lf 846776247694688404) (lf 846776247694688404)) (lf 140752589652176) (lf 3260781)) (node (node (lf 9887797121270128132100) (lf 891797947900542990) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819226783) (lf 140747420925972) (lf 12819226783) (lf 12819226783)) (lf 15772246187) (lf 918841538044854318)) (node (node (lf 14429905047) (lf 1130531060959739942) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147973) (lf 8560172045895129923620) (lf 128106595147973) (lf 128106595147973)) (lf 17114783987) (lf 918829991159496750)) (node (node (lf 7046897703) (lf 17181139032) (lf 7046897703) (lf 7046897703)) (node (lf 64327135043605) (lf 1044949469739221048) (lf 64327135043605) (lf 64327135043605)) (lf 3547567) (lf 900806792127774750))) (node (node (node (lf 9463472261) (lf 882790748243132424) (lf 9463472261) (lf 9463472261)) (node (lf 1107986125593821334) (lf 1153030365653811212) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876069) (lf 89620667826204)) (node (node (lf 43433863667727) (lf 891797948303196180) (lf 43433863667727) (lf 43433863667727)) (node (lf 97926090784102505085681668) (lf 7305649325995941199894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 1144019869408149568)) (node (node (lf 8117414155484147122316) (lf 127553751547960) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772246155) (lf 1107975676206186532) (lf 15772246155) (lf 15772246155)) (lf 17249001705) (lf 900825488254632000)) (node (node (lf 15772016811) (lf 1099009161364930670) (lf 15772016811) (lf 15772016811)) (node (lf 65426780905495) (lf 891820484265033796) (lf 65426780905495) (lf 65426780905495)) (lf 3293463) (lf 7822230229749414133804))) (node (node (node (lf 2617434119) (lf 698136016963354636) (lf 2617434119) (lf 2617434119)) (node (lf 1466539) (lf 1153012773601722382) (lf 1466539) (lf 1466539)) (lf 15369543845) (lf 123158389719136)) (node (node (lf 114908697059465) (lf 1130531059885998102) (lf 114908697059465) (lf 114908697059465)) (node (lf 98531217821732469624815622) (lf 8560172038198548529174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248936169) (lf 139646433083459)) (node (node (lf 303139) (lf 1044942876092203076) (lf 303139) (lf 303139)) (node (lf 8707854109071898132676) (lf 1153029267886997542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445872513900345131196) (lf 116557896908878)) (node (node (lf 7449468967) (lf 8707610875103090622472) (lf 7449468967) (lf 7449468967)) (node (lf 1810643) (lf 1153049061109858372) (lf 1810643) (lf 1810643)) (lf 3195205) (lf 900815588220796974))) (node (node (node (lf 9731907719) (lf 1044920335097200652) (lf 9731907719) (lf 9731907719)) (node (lf 12953559197) (lf 7231862348601457147924) (lf 12953559197) (lf 12953559197)) (lf 16040911015) (lf 1144003926154002462)) (node (node (lf 10537312389) (lf 1071946881670430756) (lf 10537312389) (lf 10537312389)) (node (lf 57729796874311) (lf 8707610890496253411364) (lf 57729796874311) (lf 57729796874311)) (lf 2007157) (lf 900806796556959774)) (node (node (lf 8412526040113556504708) (lf 1130533262130511942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027432137) (lf 1153052357631524902) (lf 14027432137) (lf 14027432137)) (lf 2105597) (lf 1144000075715428380)) (node (node (lf 12282405043) (lf 1153030365385375752) (lf 12282405043) (lf 12282405043)) (node (lf 9298167940976408625308) (lf 1062963868517204048) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178841) (lf 8265042170506912530496)))) (node (node (node (node (lf 1335431) (lf 9298167937122211463254) (lf 1335431) (lf 1335431)) (node (lf 9002857884217955877012) (lf 738667310608580620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 843811) (lf 3309935)) (node (node (lf 95118293082253) (lf 1130531059349127182) (lf 95118293082253) (lf 95118293082253)) (node (lf 1441187619047702584) (lf 8560181044298291658772) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792233005) (lf 1135002774548742190)) (node (node (lf 1237141) (lf 1130534359494672422) (lf 1237141) (lf 1237141)) (node (lf 128106595147913) (lf 891802892078989348) (lf 128106595147913) (lf 128106595147913)) (lf 17114783959) (lf 819754097892048948)) (node (node (lf 860197) (lf 1071984265065775208) (lf 860197) (lf 860197)) (node (lf 134705007206597) (lf 127550328864824) (lf 134705007206597) (lf 134705007206597)) (lf 3326217) (lf 954849988058923038))) (node (node (node (lf 10000375941) (lf 936833943771676680) (lf 10000375941) (lf 10000375941)) (node (lf 3825655861) (lf 6051198666989325418510) (lf 3825655861) (lf 3825655861)) (lf 7315693637) (lf 107213927612460)) (node (node (lf 96216999387275) (lf 1062934734143586324) (lf 96216999387275) (lf 96216999387275)) (node (lf 125907840344261) (lf 9076536757075279380502) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 109956397858883)) (node (node (lf 855771350710796430) (lf 130852286480440) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535388872717) (lf 9003056033251550101540) (lf 44535388872717) (lf 44535388872717)) (lf 16510779624) (lf 1008911879311720512)) (node (node (lf 7315234853) (lf 7305541231908302716936) (lf 7315234853) (lf 7315234853)) (node (lf 135254360342726) (lf 1153030369411907652) (lf 135254360342726) (lf 135254360342726)) (lf 3473693) (lf 918828887218683948))) (node (node (node (lf 10134560903) (lf 738675560435449868) (lf 10134560903) (lf 10134560903)) (node (lf 2056363) (lf 7305793436785970806798) (lf 2056363) (lf 2056363)) (lf 7047274567) (lf 1008895937198424092)) (node (node (lf 14026940557) (lf 90170355810340) (lf 14026940557) (lf 14026940557)) (node (lf 127008023044231) (lf 1153035863883120662) (lf 127008023044231) (lf 127008023044231)) (lf 15906709713) (lf 1008922875703066708)) (node (node (lf 1400995) (lf 1071964473856475204) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 936839987864404006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304358953199) (lf 139647641436238)) (node (node (lf 131403384938639) (lf 1062924286098341896) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 8560226107782356140102) (lf 1728715) (lf 1728715)) (lf 3342661) (lf 9298167915131978907694))) (node (node (node (lf 110510650499205) (lf 1071941932861472780) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992669) (lf 8560027921910960783380) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 864785697394393132)) (node (node (lf 7822230220957683957892) (lf 140754334023716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 57729259986953) (lf 882795691481956388) (lf 57729259986953) (lf 57729259986953)) (lf 16443662549) (lf 1008893187614048286)) (node (node (lf 1035927981531652258) (lf 114359611883600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399313) (lf 1044942872669356088) (lf 14027399313) (lf 14027399313)) (lf 141304224555201) (lf 774706002561171486)) (node (node (lf 16308953267) (lf 1153035862943596552) (lf 16308953267) (lf 16308953267)) (node (lf 794655) (lf 140753058463832) (lf 794655) (lf 794655)) (lf 3342681) (lf 9371954901322555981888))))) (node (node (node (node (node (lf 155653) (lf 8265096218100487585864) (lf 155653) (lf 155653)) (node (lf 64325255864341) (lf 1153049057083326472) (lf 64325255864341) (lf 64325255864341)) (lf 1040415) (lf 3162467)) (node (node (lf 1006739467) (lf 738675560569667598) (lf 1006739467) (lf 1006739467)) (node (lf 8523358271) (lf 882786895388934164) (lf 8523358271) (lf 8523358271)) (lf 1908965) (lf 107213927071788)) (node (node (lf 84023517546408279781031942) (lf 891803996086911014) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933166948361) (lf 1062939679261130788) (lf 48933166948361) (lf 48933166948361)) (lf 16980549813) (lf 918828891647868972)) (node (node (lf 3825524773) (lf 1071971070926241872) (lf 3825524773) (lf 3825524773)) (node (lf 14295916691) (lf 936857579513495608) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 783713201815928862))) (node (node (node (lf 872488965) (lf 698140414741495816) (lf 872488965) (lf 872488965)) (node (lf 65424767508503) (lf 1062926485121597452) (lf 65424767508503) (lf 65424767508503)) (lf 1876163) (lf 3252619)) (node (node (lf 7526974222789667537028) (lf 1130538755930636302) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1614019) (lf 8707908119275567382548) (lf 1614019) (lf 1614019)) (lf 139104127639725) (lf 963869287243235380)) (node (node (lf 1286299) (lf 138001863180344) (lf 1286299) (lf 1286299)) (node (lf 1044949476249747652) (lf 1153030367264423972) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 140204310421719) (lf 864791193677463606)) (node (node (lf 860217) (lf 1071986464089030764) (lf 860217) (lf 860217)) (node (lf 1098999269653364884) (lf 1099005860212703288) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303) (lf 9371909846634584522782))) (node (node (node (lf 13221798021) (lf 1130531058946473992) (lf 13221798021) (lf 13221798021)) (node (lf 1548459) (lf 7305649321597894688782) (lf 1548459) (lf 1548459)) (lf 15638241477) (lf 109964250185800)) (node (node (lf 711647915559436422) (lf 1130494776001740822) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8412634141899923931268) (lf 8707610882799672016918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718439) (lf 112161125417036)) (node (node (lf 1286289) (lf 17181925432) (lf 1286289) (lf 1286289)) (node (lf 130305886871749) (lf 91265371144230) (lf 130305886871749) (lf 130305886871749)) (lf 2056435) (lf 1135017066924834888)) (node (node (lf 1062952877763674276) (lf 738665109437841416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106603593) (lf 1153035866970128452) (lf 48934106603593) (lf 48934106603593)) (lf 3326247) (lf 1008900880974069804))) (node (node (node (lf 13355835527) (lf 137998104985612) (lf 13355835527) (lf 13355835527)) (node (lf 4094074909) (lf 1071934784022446094) (lf 4094074909) (lf 4094074909)) (lf 6912794663) (lf 864780749256523806)) (node (node (lf 12013707411) (lf 936838892849070116) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575395639430) (lf 9076861016248450646038) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753462198480) (lf 819740903752515612)) (node (node (lf 99517413499013) (lf 936857584546742342) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197523471) (lf 1062940778773020710) (lf 61028197523471) (lf 61028197523471)) (lf 1148555360443678910) (lf 1135030261064368224)) (node (node (lf 1071961176664227982) (lf 8560172030501967134728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1126020867216195738) (lf 140750776631366) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3293511) (lf 9298167918430513791028)))) (node (node (node (node (lf 1106053) (lf 9298167931624653324364) (lf 1106053) (lf 1106053)) (node (lf 134702322573477) (lf 1153055654153191432) (lf 134702322573477) (lf 134702322573477)) (lf 15101305041) (lf 3178861)) (node (node (lf 7453250302387237781643) (lf 137998239203342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819292335) (lf 1044916484390191124) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 819750800632234030)) (node (node (lf 12282224791) (lf 91269867700262) (lf 12282224791) (lf 12282224791)) (node (lf 57729796874249) (lf 7305793448880598712356) (lf 57729796874249) (lf 57729796874249)) (lf 139104664461493) (lf 819750799357165614)) (node (node (lf 319497) (lf 138004279394392) (lf 319497) (lf 319497)) (node (lf 64327403610181) (lf 1098987168514752568) (lf 64327403610181) (lf 64327403610181)) (lf 3293443) (lf 9297978755151535980574))) (node (node (node (lf 2483200005) (lf 1130494775062216712) (lf 2483200005) (lf 2483200005)) (node (lf 855784546461073558) (lf 882782498684698636) (lf 855784546461073558) (lf 855784546461073558)) (lf 1892515) (lf 3391869)) (node (node (lf 1171471) (lf 85222083723284) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 6125057705276382412822) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 1135007172595253302)) (node (node (lf 1286173) (lf 138002668585016) (lf 1286173) (lf 1286173)) (node (lf 1044949476249731208) (lf 1062939679261392932) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9372058511608756486326) (lf 963870385479794742)) (node (node (lf 11611234443) (lf 1108015261108060268) (lf 11611234443) (lf 11611234443)) (node (lf 65426915254343) (lf 140753461166136) (lf 65426915254343) (lf 65426915254343)) (lf 3162391) (lf 8264925065921484406828))) (node (node (node (lf 1543626759) (lf 1130534357481406472) (lf 1543626759) (lf 1543626759)) (node (lf 1564843) (lf 8781388847497343172622) (lf 1564843) (lf 1564843)) (lf 15906676901) (lf 13087408206)) (node (node (lf 783713206178758790) (lf 1130512368188047382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 47834058006599) (lf 1098960780235571222) (lf 47834058006599) (lf 47834058006599)) (lf 16040960233) (lf 117660831105102)) (node (node (lf 1843345) (lf 1130517868833275972) (lf 1843345) (lf 1843345)) (node (lf 130306155323533) (lf 140748628885542) (lf 130306155323533) (lf 130306155323533)) (lf 208915598770236) (lf 1008918476381487180)) (node (node (lf 1062952877763625100) (lf 747672308692598792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549287205854937160) (lf 1107993268392230980) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3408193) (lf 7896026214343152943150))) (node (node (node (lf 7305658333200028598407) (lf 936833944040112140) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8389107741) (lf 8559964871516177481748) (lf 8389107741) (lf 8389107741)) (lf 15638257831) (lf 1008895937332641822)) (node (node (lf 10182981059645083369476) (lf 1130531060825522212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259987013) (lf 7674593222366639472676) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691) (lf 1008892088102420508)) (node (node (lf 1026919682631049378) (lf 1044943975603830854) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53331750412361) (lf 9003056034351061729318) (lf 53331750412361) (lf 53331750412361)) (lf 17249067233) (lf 7527046286976412385308)) (node (node (lf 532527) (lf 891787498916200456) (lf 532527) (lf 532527)) (node (lf 14832804045) (lf 1153052359779008582) (lf 14832804045) (lf 14832804045)) (lf 3211601) (lf 1008906378532208694)))) (node (node (node (node (lf 1597573) (lf 1144037459110920270) (lf 1597573) (lf 1597573)) (node (lf 1098981675319574692) (lf 7231862344203410636812) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 843877) (lf 3309933)) (node (node (lf 112709673787531) (lf 1130512367651176462) (lf 112709673787531) (lf 112709673787531)) (node (lf 17114325167) (lf 882786896731209748) (lf 17114325167) (lf 17114325167)) (lf 9224444023324234301610) (lf 95668451000366)) (node (node (lf 118209782145171) (lf 1062940781927301158) (lf 118209782145171) (lf 118209782145171)) (node (lf 110514274869385) (lf 8781532974780047196196) (lf 110514274869385) (lf 110514274869385)) (lf 16577880279) (lf 95667175931950)) (node (node (lf 7046750217) (lf 17181925464) (lf 7046750217) (lf 7046750217)) (node (lf 1531287650685190164) (lf 1062963868517138488) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3178761) (lf 8265042151815214858270))) (node (node (node (lf 10000343173) (lf 1130511267736879112) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220062870) (lf 936825694213242892) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7315726437) (lf 89620802043934)) (node (node (lf 9961448981879698046982) (lf 85222083985428) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97926681079912863791333380) (lf 7674584207470803320854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590573) (lf 918844280247222307)) (node (node (lf 1302559) (lf 138004279394360) (lf 1302559) (lf 1302559)) (node (lf 1053954476615417994) (lf 140748494929956) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17248985321) (lf 918839886764146752)) (node (node (lf 15771984011) (lf 1108016360619688046) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164807) (lf 8560181070686570725444) (lf 135804116164807) (lf 135804116164807)) (lf 3326231) (lf 7527172396562072010796))) (node (node (node (lf 4764917767) (lf 1130481581190922252) (lf 4764917767) (lf 4764917767)) (node (lf 1466523) (lf 882783596854050830) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 139648916652158)) (node (node (lf 14026940559) (lf 1062934734277804054) (lf 14026940559) (lf 14026940559)) (node (lf 98531217821735768159698950) (lf 1153029266813255702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040927441) (lf 139651063988302)) (node (node (lf 319523) (lf 1130531062973005892) (lf 319523) (lf 319523)) (node (lf 8117504253868195217548) (lf 891803991590617126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445872513900345000124) (lf 117657408553038)) (node (node (lf 7449468943) (lf 1153012773199069192) (lf 7449468943) (lf 7449468943)) (node (lf 1810635) (lf 9076861041537218084932) (lf 1810635) (lf 1810635)) (lf 3227973) (lf 7896107279136445759534))) (node (node (node (lf 110510650499207) (lf 1130531059214909452) (lf 110510650499207) (lf 110510650499207)) (node (lf 16980123837) (lf 7305649324896429572116) (lf 16980123837) (lf 16980123837)) (lf 16577781959) (lf 783720904101576748)) (node (node (lf 12147990677) (lf 1130537657895387172) (lf 12147990677) (lf 12147990677)) (node (lf 44535120453641) (lf 9002758795676143108132) (lf 44535120453641) (lf 44535120453641)) (lf 68727329169461) (lf 918821195066474526)) (node (node (lf 1368103) (lf 1130534361642156102) (lf 1368103) (lf 1368103)) (node (lf 15101206733) (lf 891820483057057848) (lf 15101206733) (lf 15101206733)) (lf 17249050849) (lf 9298167905236374257692)) (node (node (lf 12148170899) (lf 936823495189987336) (lf 12148170899) (lf 12148170899)) (node (lf 794711) (lf 140751447720016) (lf 794711) (lf 794711)) (lf 3211609) (lf 7822338327135587500096)))) (node (node (node (node (lf 1597575) (lf 9372081019704308629600) (lf 1597575) (lf 1597575)) (node (lf 1098981675319459988) (lf 8560027917512914272268) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 942187) (lf 3342703)) (node (node (lf 112711552868493) (lf 1062934733740933134) (lf 112711552868493) (lf 112711552868493)) (node (lf 17248559293) (lf 1153030366190682132) (lf 17248559293) (lf 17248559293)) (lf 13429720636300764741676) (lf 819754099167117364)) (node (node (lf 10134659209) (lf 1130537658029604902) (lf 10134659209) (lf 10134659209)) (node (lf 128107132035269) (lf 8560181053094384680996) (lf 128107132035269) (lf 128107132035269)) (lf 17114783927) (lf 864790094165835828)) (node (node (lf 3825508361) (lf 1130534363923857512) (lf 3825508361) (lf 3825508361)) (node (lf 121510330671253) (lf 129749620555832) (lf 121510330671253) (lf 121510330671253)) (lf 3195149) (lf 963857187447881758))) (node (node (node (lf 11074117765) (lf 1130517864806744072) (lf 11074117765) (lf 11074117765)) (node (lf 4362543159) (lf 6051207674188580175886) (lf 4362543159) (lf 4362543159)) (lf 7852564549) (lf 95668451541038)) (node (node (lf 96217938927759) (lf 1130533258775068692) (lf 96217938927759) (lf 96217938927759)) (node (lf 117111478853765) (lf 1153011674626949142) (lf 117111478853765) (lf 117111478853765)) (lf 69826438094895) (lf 109964249645128)) (node (node (lf 1302685) (lf 138004682096696) (lf 1302685) (lf 1302685)) (node (lf 59928820162573) (lf 9076843009546522525732) (lf 59928820162573) (lf 59928820162573)) (lf 17181884648) (lf 918844284810657864)) (node (node (lf 7315234829) (lf 630578720528236552) (lf 7315234829) (lf 7315234829)) (node (lf 118211594469526) (lf 936856480538820676) (lf 118211594469526) (lf 118211594469526)) (lf 3490077) (lf 7822338316140471222316))) (node (node (node (lf 11208302727) (lf 1130493675819008012) (lf 11208302727) (lf 11208302727)) (node (lf 9224227824150015983770) (lf 7674728318260832927758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047274535) (lf 1144003926019784732)) (node (node (lf 14026940553) (lf 137999715598372) (lf 14026940553) (lf 14026940553)) (node (lf 1035945575462789314) (lf 1044917583902081046) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248919761) (lf 1135023665269669972)) (node (node (lf 1466531) (lf 1130534361507938372) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898083468) (lf 8560226090190170095654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153061709118619886) (lf 1008922874427998292)) (node (node (lf 855780147877691534) (lf 140746615619592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056403) (lf 8707800060372300988486) (lf 2056403) (lf 2056403)) (lf 3162439) (lf 7822239241346715402292))) (node (node (node (lf 13490004101) (lf 1130534357749841932) (lf 13490004101) (lf 13490004101)) (node (lf 16980091053) (lf 747678905762365460) (lf 16980091053) (lf 16980091053)) (lf 1621353597059760200) (lf 918828887084204067)) (node (node (lf 1237015) (lf 91269867438118) (lf 1237015) (lf 1237015)) (node (lf 48933703852101) (lf 891802890870915108) (lf 48933703852101) (lf 48933703852101)) (lf 16443662517) (lf 1144001176435408926)) (node (node (lf 1035923583015338118) (lf 138002668650576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 1062957271447273528) (lf 15101206673) (lf 15101206673)) (lf 2105569) (lf 7895981169550786134046)) (node (node (lf 8929043885775664726162) (lf 1044909887320686600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 712783) (lf 1108015258624950360) (lf 712783) (lf 712783)) (lf 3318163) (lf 918844280381472840))))) (node (node (node (node (node (lf 90119) (lf 8265105225299742343240) (lf 90119) (lf 90119)) (node (lf 64324987297813) (lf 9076861008551869251592) (lf 64324987297813) (lf 64324987297813)) (lf 1843297) (lf 3211625)) (node (node (lf 9597722763) (lf 747682759824424974) (lf 9597722763) (lf 9597722763)) (node (lf 12953575607) (lf 891794094777892884) (lf 12953575607) (lf 12953575607)) (lf 15638241481) (lf 963877534184423468)) (node (node (lf 10671546515) (lf 1130512369261789222) (lf 10671546515) (lf 10671546515)) (node (lf 57729259970569) (lf 1098968476816965668) (lf 57729259970569) (lf 57729259970569)) (lf 16443547861) (lf 94567664304172)) (node (node (lf 2617548809) (lf 140751448268880) (lf 2617548809) (lf 2617548809)) (node (lf 16309215443) (lf 108857557303352) (lf 16309215443) (lf 16309215443)) (lf 3219847) (lf 6715425577628246376478))) (node (node (node (lf 4630585349) (lf 738675560167014408) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 140746884055052) (lf 65424633159703) (lf 65424633159703)) (lf 1876131) (lf 3449251)) (node (node (lf 7527046280383705464964) (lf 140754333843470) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1630403) (lf 9003056024455457079316) (lf 1630403) (lf 1630403)) (lf 130307900154029) (lf 1008905283517022260)) (node (node (lf 1302683) (lf 108862053597240) (lf 1302683) (lf 1302683)) (node (lf 936859236700815496) (lf 936838888352776228) (lf 936859236700815496) (lf 936859236700815496)) (lf 135805995245751) (lf 900819990696493110)) (node (node (lf 860169) (lf 1130534364192292972) (lf 860169) (lf 860169)) (node (lf 1098995421161226388) (lf 140753058463800) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223) (lf 9371954882630858309662))) (node (node (node (lf 1105927) (lf 1062934733338279944) (lf 1105927) (lf 1105927)) (node (lf 1548443) (lf 7674584203072756809742) (lf 1548443) (lf 1548443)) (lf 15638241445) (lf 112163273441356)) (node (node (lf 783705509597364358) (lf 85222217941014) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8412670170696942895236) (lf 882787994900561942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911023) (lf 112163272900684)) (node (node (lf 1581213) (lf 891820488761327684) (lf 1581213) (lf 1581213)) (node (lf 112713566560397) (lf 1044926379994841126) (lf 112713566560397) (lf 112713566560397)) (lf 2056427) (lf 1144024266179592264)) (node (node (lf 1062944631225090188) (lf 7674584199774221926408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332425) (lf 1044942872669519940) (lf 53332287332425) (lf 53332287332425)) (lf 3424565) (lf 9298167914032467279916))) (node (node (node (lf 11208417415) (lf 882790748511567884) (lf 11208417415) (lf 11208417415)) (node (lf 8389107765) (lf 9076861011850404134926) (lf 8389107765) (lf 8389107765)) (lf 16040927463) (lf 900827138461597726)) (node (node (lf 7748434236364146507923) (lf 90170356072484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 747687701855387684) (lf 1646665) (lf 1646665)) (lf 140753462165712) (lf 900805697045331996)) (node (node (lf 125906229502117) (lf 1130517868967493702) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 1071947978161979430) (lf 1712209) (lf 1712209)) (lf 17249067261) (lf 1144037460319125600)) (node (node (lf 8781505959233624260750) (lf 8707745983091911983112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101305045) (lf 1153049061244076102) (lf 15101305045) (lf 15101305045)) (lf 3342663) (lf 9371954894725486215220)))) (node (node (node (node (lf 1138821) (lf 9371954907919625748556) (lf 1138821) (lf 1138821)) (node (lf 103915996881045) (lf 6051171644292049518604) (lf 103915996881045) (lf 103915996881045)) (lf 17248821469) (lf 3195245)) (node (node (lf 1155085) (lf 882790748645785614) (lf 1155085) (lf 1155085)) (node (lf 12819292319) (lf 1062930883168108564) (lf 12819292319) (lf 12819292319)) (lf 15906726091) (lf 900815593925050414)) (node (node (lf 14429708439) (lf 137999850078246) (lf 14429708439) (lf 14429708439)) (node (lf 57730333745161) (lf 7674728330355460833316) (lf 57730333745161) (lf 57730333745161)) (lf 139104664330421) (lf 864786795630952494)) (node (node (lf 860199) (lf 129752774836312) (lf 860199) (lf 860199)) (node (lf 48933972254741) (lf 140750776483896) (lf 48933972254741) (lf 48933972254741)) (lf 3326211) (lf 864777995108745246))) (node (node (node (lf 4630683653) (lf 85221278416904) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974220161190) (lf 1153029266142167052) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925315) (lf 3416479)) (node (node (lf 25840603750411) (lf 137998641856532) (lf 25840603750411) (lf 25840603750411)) (node (lf 46734412161093) (lf 738672806019235862) (lf 46734412161093) (lf 46734412161093)) (lf 16980484301) (lf 1144014371850010678)) (node (node (lf 156134677913620) (lf 10402594872) (lf 156134677913620) (lf 156134677913620)) (node (lf 15772262603) (lf 1071946878650351652) (lf 15772262603) (lf 15772262603)) (lf 17249001717) (lf 1008906381753581622)) (node (node (lf 15772000427) (lf 1130538762238869612) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 140753863868472) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 7379508371979579588652))) (node (node (node (lf 2617368583) (lf 140747891343368) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 9076536752677232869390) (lf 1564827) (lf 1564827)) (lf 16443547845) (lf 116559172468820)) (node (node (lf 79724190736521) (lf 85222218203158) (lf 79724190736521) (lf 79724190736521)) (node (lf 98530627489893313900199942) (lf 140747555143702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248936173) (lf 123151745400899)) (node (node (lf 1843393) (lf 107762542116932) (lf 1843393) (lf 1843393)) (node (lf 130306960629957) (lf 882796792335859750) (lf 130306960629957) (lf 130306960629957)) (lf 139104664527037) (lf 1135019265948090444)) (node (node (lf 1433647) (lf 7231871349203642138632) (lf 1433647) (lf 1433647)) (node (lf 1549291054346977352) (lf 140750642413636) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3522881) (lf 9371765740242601426990))) (node (node (node (lf 1122313) (lf 85221547114508) (lf 1122313) (lf 1122313)) (node (lf 12953559221) (lf 6125057704176870785044) (lf 12953559221) (lf 12953559221)) (lf 16577847527) (lf 1008893184392585246)) (node (node (lf 12147925139) (lf 1062939682415673380) (lf 12147925139) (lf 12147925139)) (node (lf 40136939708425) (lf 747687704002871332) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 1144000076923781148)) (node (node (lf 1026915284114751620) (lf 1130531063107223622) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 1153049059096592422) (lf 53331750395977) (lf 53331750395977)) (lf 17249067201) (lf 783712102304301084)) (node (node (lf 532525) (lf 8560181037701221892104) (lf 532525) (lf 532525)) (node (lf 16980353237) (lf 1153055658313941062) (lf 16980353237) (lf 16980353237)) (lf 3244369) (lf 9298167919530025418806)))) (node (node (node (node (lf 1138823) (lf 9298167936022699835476) (lf 1138823) (lf 1138823)) (node (lf 1098981675319574676) (lf 7305649320498383061004) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 876647) (lf 3244399)) (node (node (lf 95118293049483) (lf 936833944174329870) (lf 95118293049483) (lf 95118293049483)) (node (lf 17114325151) (lf 8560172037099036901396) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 107214061289518)) (node (node (lf 118209782210711) (lf 1130533259983028262) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107132035271) (lf 1153029267752779812) (lf 128107132035271) (lf 128107132035271)) (lf 16577880247) (lf 963865987433283630)) (node (node (lf 466981) (lf 1062977065811017832) (lf 466981) (lf 466981)) (node (lf 134704470319301) (lf 1098992666072973368) (lf 134704470319301) (lf 134704470319301)) (lf 3211529) (lf 918821190637289502))) (node (node (node (lf 11074084997) (lf 891797947497889800) (lf 11074084997) (lf 11074084997)) (node (lf 9076653868811560468630) (lf 1062926485121859596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047258181) (lf 86871082819614)) (node (node (lf 9961593105863866925062) (lf 1044920335634071572) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97926681115941660810297348) (lf 738672808166719510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127393965) (lf 918844288233209928)) (node (node (lf 10671546511) (lf 129752774836280) (lf 10671546511) (lf 10671546511)) (node (lf 1679437) (lf 8707908128071660404772) (lf 1679437) (lf 1679437)) (lf 140753999134952) (lf 105562780581952)) (node (node (lf 1417261) (lf 140754334629998) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 8707755023276515573828) (lf 118211661586583) (lf 118211661586583)) (lf 3391773) (lf 900814488709169196))) (node (node (node (lf 4765048839) (lf 698139315498287116) (lf 4765048839) (lf 4765048839)) (node (lf 2056371) (lf 78071231610894) (lf 2056371) (lf 2056371)) (lf 7449944167) (lf 734173611149213724)) (node (node (lf 9731940489) (lf 747687708499165220) (lf 9731940489) (lf 9731940489)) (node (lf 127008023060679) (lf 891795195497594902) (lf 127008023060679) (lf 127008023060679)) (lf 17248936145) (lf 963886879429279828)) (node (node (lf 1351843) (lf 1062957274601717828) (lf 1351843) (lf 1351843)) (node (lf 8707800064226900869260) (lf 8560181054193896308774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445872513899808129212) (lf 123154966773838)) (node (node (lf 61026049777679) (lf 882780298319167496) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056413) (lf 1153051260133146692) (lf 2056413) (lf 2056413)) (lf 3260741) (lf 918829986730311726))) (node (node (node (lf 13490004103) (lf 1062934733606715404) (lf 13490004103) (lf 13490004103)) (node (lf 12685058221) (lf 7674584206371291693076) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 878297596391964716)) (node (node (lf 12147925125) (lf 1130538757407031332) (lf 12147925125) (lf 12147925125)) (node (lf 57730333745223) (lf 9076545771971115532324) (lf 57730333745223) (lf 57730333745223)) (lf 13724904574675183108148) (lf 86871082909726)) (node (node (lf 88859811120685952352403462) (lf 1130538759688732742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432081) (lf 936856480001851448) (lf 14027432081) (lf 14027432081)) (lf 17249050849) (lf 9371954881531346681884)) (node (node (lf 16308936883) (lf 8560226073697495678984) (lf 16308936883) (lf 16308936883)) (node (lf 794703) (lf 9076861048134287851600) (lf 794703) (lf 794703)) (lf 3277145) (lf 1008911876090347584)))) (node (node (node (node (lf 1335435) (lf 698134917183275016) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 7674593209172499939340) (lf 1499191) (lf 1499191)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 95118293049477) (lf 1130533258372415502) (lf 95118293049477) (lf 95118293049477)) (node (lf 140750441922748) (lf 8560226080294565445652) (lf 140750441922748) (lf 140750441922748)) (lf 16980484331) (lf 864790095440904244)) (node (node (lf 1237129) (lf 1130538757541249062) (lf 1237129) (lf 1237129)) (node (lf 114912455598217) (lf 8781541981979301953572) (lf 114912455598217) (lf 114912455598217)) (lf 16577781975) (lf 98965710815284)) (node (node (lf 7046897701) (lf 1130537662458789992) (lf 7046897701) (lf 7046897701)) (node (lf 134704470204565) (lf 130849266401336) (lf 134704470204565) (lf 134704470204565)) (lf 3244301) (lf 1008893184392675358))) (node (node (node (lf 13221601413) (lf 85221278679048) (lf 13221601413) (lf 13221601413)) (node (lf 4362543157) (lf 6125057700878335901710) (lf 4362543157) (lf 4362543157)) (lf 6778560549) (lf 98966986424372)) (node (node (lf 96217938911371) (lf 1130537656821645332) (lf 96217938911371) (lf 96217938911371)) (node (lf 125908377247941) (lf 747680005273993238) (lf 125908377247941) (lf 125908377247941)) (lf 13503516619794991923246) (lf 954873077803057187)) (node (node (lf 1302673) (lf 138005084799032) (lf 1302673) (lf 1302673)) (node (lf 59928551661581) (lf 9076861023945032040484) (lf 59928551661581) (lf 59928551661581)) (lf 17181868264) (lf 109960827093064)) (node (node (lf 59926403915789) (lf 1152998479547695112) (lf 59926403915789) (lf 59926403915789)) (node (lf 135254360342678) (lf 8560226106682844512324) (lf 135254360342678) (lf 135254360342678)) (lf 3309861) (lf 9298077842039919706156))) (node (node (node (lf 13355786375) (lf 747682759690207244) (lf 13355786375) (lf 13355786375)) (node (lf 4362575925) (lf 882783598196326414) (lf 4362575925) (lf 4362575925)) (lf 7449927751) (lf 774708756708950046)) (node (node (lf 936828446616682632) (lf 882795697320525860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 963880284776317062) (lf 1107967979624792086) (lf 963880284776317062) (lf 963880284776317062)) (lf 17248886993) (lf 1135024764781297750)) (node (node (lf 1351717) (lf 1130537660042870852) (lf 1351717) (lf 1351717)) (node (lf 61028331806791) (lf 8707800042780114944038) (lf 61028331806791) (lf 61028331806791)) (lf 9445881521099734106302) (lf 1135023663994601556)) (node (node (lf 1071961176664260774) (lf 7305793433487435923464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728667) (lf 1153035867104346182) (lf 1728667) (lf 1728667)) (lf 3211591) (lf 7896026217641687826484))) (node (node (node (lf 13490069641) (lf 1130537656284774412) (lf 13490069641) (lf 13490069641)) (node (lf 4362592311) (lf 7231871355800711905300) (lf 4362592311) (lf 4362592311)) (lf 1908967) (lf 918828892922937388)) (node (node (lf 47832447049751) (lf 137999849816102) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874309) (lf 936838887815708708) (lf 57729796874309) (lf 57729796874309)) (lf 139104664576181) (lf 783720902826508332)) (node (node (lf 1035927981061849222) (lf 1044949473161969744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229187940496) (lf 1071964470836232248) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105537) (lf 8264916051025648255006)) (node (node (lf 1482805) (lf 1062924286098604040) (lf 1482805) (lf 1482805)) (node (lf 712735) (lf 140753326932056) (lf 712735) (lf 712735)) (lf 3408225) (lf 7896125307828606435400))))))
set_option maxRecDepth 524288 in
private def p18893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12562a384948aab15042aa45538a82154a2a8c5410aa10b8e15382e283fb05740fe416b82ae05aa09dc127027515662a08558965309b42a542c5854a0b12160c2a50581185e03386168157150c055418180d60602593c2a518712c661f88c0e961f014402b8a3e95ff0d2c1624107820e00820e6c5a10ba1071e0e3824503992bb6291853a82030c5461740af815e040255ac05f185d02ee05d81a515fd0b8601782e094ef11c46174a4780be30b24e3cc8f05a10d4622583508b9f0a342e745c58b961712472c33106b1185e0ac822b185517062c385de8b0b0cb4617439d8b0a040a170c2a1086e32020d8c2a303610b1e1ce8c72856f0a8415b41b1875e0b4a05dcb29017611ac15381b105ce326c16389c685ab0fb41d242c780be0b8205dcaff058e02ec4e340b983a211940aa82a306ca239430b861d0c4a172c2f085c10b4e0b540bb80ff017102ee05d805d195523961b2860f891612fa163cb1903620be4593417f8c56183a05dcb1916522bfc65781b1164e0bac5878b2905ce0be44e38aff11ca32ac04ac2a5088a00e416382c507da05640be817f010202ec5238a770a720e9426c83db070a0d6404a802094ef14d427d8431098612842724a4782b20fb42988517074a10c41ed80d709420d622d0c6290b41286631286168b4706f421d833f195106c62d181b08c33038c2fdc38f005e03b22dac0e3005202d22d1c5a300ba2bb40c58afe8b63117c1b282d08b472bfc0d189c68b1b0a9c2c641b19936271c59481b10b1f0a9c235858d86360b82241c15918390ea629182328363326c4e38b29023e06c21d3c3a707a60ea20d8cb19156a06c459383af15fe0c84587805509062bb4110858c890706c458c8ab5164e0ebc1908b0f090601540ac817f043e163664180e3071e040c1e685858b6a172c2fd41b1956a2c640d88aed15fe0884232805505462c9c1d782d30bc618642d8810301c6320a0d8c46d02b205fc55a8b19164e0ebc0788741156a11b40ac817f043e1612078c523078102ee1528445058a0b1c07880210362025405d8c288b0b0154151812101ae03445938a771432291c1d780e30052040c2d785b10c5618642c285e318f6106c16940b588ca015c0aa82a3010a074463d858f0b1a16142e585fd0c56179c2e185a305a605dc07f80b4996b0a941634cb385a232c605b85a50bc132be2368caa995b0f6c1dd4cab83162bb2638cc71051a094c0ee45d3805e0e3c07182b7020617442d6c6290b590d46152803f06a10f462e9838f0c5617d41e84ca989161272653c0e3020504de09b80c4994b10ac216802086a30d441624ca3876a0f92289c513086132860258462993f05640bf4c9d9916315e62b80709937068c57f4c998bca12fc2fe861a992f00140814c9583a612fa62bcc570ba5324e0138c8a88c70a8c23183ad05a532460218122991f307c2ef4c8d8bca11f42fe860a99170a8421e838d056d32260358c2c990f0e041df4c8589da113c2184c83824229da640c38f056d31fe63e810281970a940654c7d98f2178a11ac47500be0b8a119c233049608d263dc04d010a002a2d2c6250b490b7615382dc98f318642d8421d80ca0b8210cc21d0486086260ec06b183931de08783be873714741cd4c7582ae00f40b54c7387320f92638c28d045931be06381ad010e072a636c2a507ce0fa41644c6b838a07340d680a498d3021c0524c67825604940524383870613c2310c62b0c41319604380c498c7056c0d6802098c3006c2184c5f88ca0b4615182d098bb0a8c02b82d28c4718643114c5b82b211cc2184c5983a21c5262bc62b0b2d22fe62a85ea8bbb177431485948b7f24fc10088be82c7054c2df8162856b0a8415a4c558c521772629c3d907c60d52628c2a1086e0bfc15a4c4f8a1e1552626c10f027502ae14b8562815302a400780aa893712241b984e884d709ac24d854c989715041f785030ab1155e1f88556989315042aa855709da11242184c4780860b0a2c3c00b0b0e16121dcc49106690b9603482a7077211d41724c45888a0b021cdc2910abd0e5e1cb839b07c9310e106853a8bef142c29d458b8b1617dc1e64c31824a30c22b2c5430ac931061528157008a008261fc38107c930f61898c349877112c1a782c88b8f002400085c68b5318ac2d448a1914622841f24c3988a6011416245d98bfa17622e3c0ed0b8e0f3261bc317186b11ac617408d82560232304c609186718642fb4c3187ca092409942df854e0b7a617c2a705c130b6153847905c130ae23b817e98530cc40464c2787da0e8a612c2a705c9308e153847905c906060ac84790301306e2598c1a8adb15b42b785670ff1167e2ea86250b3d16ae30c85aa8c23189430845c78b8e16a2610c5410aad307e31585d2983b11e40bf4c1b86e60d5a2dfc5d90bfa16fa60cc3cd0c4f174c2e3c62b0be916e62e386270b71157e2a1855e982f174c3158606982b049c09580c48c6306ac0ef45918b2218c2609c15b02ba0972608c1ab0391303e2a0827d096e1562606c0590102003c062462f8b9a16de31785b698170aa415583e48c0b02840b281ca8b9f07cc0d5827704b9164e31685cc8197113c16340c98192005c06545838b26173a20fc5830c0a107a604c381074918b6317862c8b7b09dc0e245918b2216f2603c32f06a5301624a825907c9) (ReplayFast.packedGroup 6 0x2904653821f044a327c23b8a4e947f2924151805d05ce11cc64f821f0242047c51d8a3d00aa0ebc6538c790bc606c420a845b0ba6292c1908a42836301540d8422b812a12241154a1d875e2aba0e6c0850676073250bc02b06761ae61b885ed0bd6307c62a8c8e84571ae402880bb06c202bc02e809505ce285c5958a3f01ae28740428a6f167211cc0be8c9f039e02dc2d285e1059e118c1d78b3d04562ae2537c0510b6207546584a3f942e2cac05d86b906c21d541d7811f1571285e35c8a1701760d8404a807f0eaa0ebc08f8ca0942f06945804a1188ee05f235cc6b918bd283e0d98430938f3234168439f873e0b223f4c1d50e291ae6057805d184517161708c1708f902be0578a3f031629022cfc43b010a00ac0de80930b3e0ad2057c095017601fc08f8a1106c21ae405787e915dd02be04a82e7023e284405d86b905460484119832108ca30ec50785df0bc6179c63c8c330b8a02bc1d789c7031629c2508c09504660c6c6424a0f83162bea057c04f02aa047c0908b01156e29e411080e3005e05dc0578586938f0e3c1e648e79866178a45fc3eb0aa11ffe21a847c8fd30ebc3aa43d187a20b82159c3e906a5073605b81cd05651f2e45f83708d7f00ac62846bb887a0ada35ac0390b6b11141624095964216d404a8033023e1ad451e8a49148a0ebc02a812101ae28ec20d8a41147e08842328ca718fa0b4a35acb210b6a0254019811f01ae106c35d86b90d6a32dc58046bb95fa2acc575822103a21c9c63887108d732abc0c58aac8d6b0ebc3a0462b8bc631e46534625811202922dac0950066035c590841b197116063ec80ff0f95106e02e8080881305642398c9f004207e40734233988e2c0c0c78ae6812b025408f80bb081208cc5078a43147a292419d86bb148a0ebc3ff812114760e3c3128802846702ec04a8409023e08cc64d8121083601342c08b1b1622286c53c82a306c200ac042833b01c61ae22c0c04d017616d45868a1714ea0a8401580850676038c1c782b30ba2160435a86bf0c4b0fb41d183db06a9106e559836115762002119c0bb012a102408f82330c4a106c58d8361189d106e02681210b6a2c3458e8a1714ea0a840158c51086e021407185d1183e1604303841b08f918965088ab915662ac422d836100a200ac4e38c508b6b0d841d78800846702ec04a8409023e017c11a8629024208cc2da862516562bbc0c98b008c4b01343128b3d15e2089c65e46258c562bec5388b0915ce0a8421b82270c4918ae0c98ae914de2bdc1508437044a18961d885d28b6b2ae4557819315591026602805f0c4a2c4c58882ff1655025608f85b5147a221431580bb149210245258c9b148a0ebc5208801189a119c04a818b147d102651e86bb148a01541d7845b05a6178c6198409079d1aee51e805f046a18a45278a3f044e0ec411987e88b6b32bc315811f0176048435d8361100232ec55d83af0766239c53c8b330b6a11a404a8aee95772adc1d68abb0a662af235dccaf088a326c01c8cb5058a048419b862b023e02ec55988e1142e2c6c57e8a75009a021407180290d762c7c233809515d62cc41108233164632f61d887e8812b017404a46bb8d761ae635c85870bda0dc2657cb210c56047c05d8c4f06c2317a627c80118be32bc1d78c4f160132ee50883af143532be55c8ca1834a2aba58fc36306c22c7a590c05f05bd18ae05d862b1642326c52282f11491326e02f8624964332ec02e805f00e6006c01c862b088a32d416283ed054a047c5908467099a0d641ed8491086213ec09083a4964302ec0908b210a6232bc1198ca119362c7c58d8b2306c60ec43aa4c9b85e20d845778c9b0e5132ee01c862b054a32ec0ac846d012a04ac0948020997718ac3128cb9817632bc64282f1196f062c5774b3187da14c41d283db099a0d62590ccaf04322c84178836114f232dc5984b2194ea2c7c5908363196f081438f4caf95fa0bc45804ca1956e0bc4559462b8176328402f862a99570cc404648e391c2238c1f24ca181760b7c3154c9b8442088c55d4c8f856a10541684c8595d6062c57e4c5f98be2bf2589c30905fa2c4a641c33706e1320622d82d098a30cec6284c7b8a7e13b429e4c7388960b1262fc1a51639313e0d28b2a989b0d841af8a4c8c5718ac58d82f31655311e0d2818b15e13116239817c980b301458d82e91621301617e82f116192bfe2d5800a8c570c241788b1c8c5311e4171462588d60b8a30fc059185d02e602780b88c03151c60245fd854a2bfa2fcc2a5190917c62a08c4e85630a8415842b385420aca15cc2a1057105de0aa817685a70a8c16942cf85460b3a170c30305c1172e30085f08b4f172c2d3459b8b96166a2f7c5fd0bf117962fe85e48b6717f42d945e98c3e17a22cec6250bdd1626315859c8b0318a42c0400b8b12002a2c0c581001530ee232805706c20b4261cc47105b916c602885b0846b0a9c11a4c2d85f2328210ec2a704390e0e2a283829857015c62f43b9824e3132154c2a90771155e2a0855698530a946234c1d854a30ea607c2a51889039e09480e689e31514278455d8a8615722b0c5430ac1158e2a1856282fb05640be417b82b205ea19ac2a9066904ce092813282e7055c0b9417182ae05c20b6c15702d905be0ab816e82f305640bc42c3854a0b0a164c2a50591)) (q (ReplayFast.packedGroup 6 0x32bc0ac8021054a19822f8ccb10be221da4b0c427048e09640e483e30252093c1ec812b06b60a94010815903be31c465786771962258443b4cb1837206f44774caf995e07540e88918995f0f8c1ec83df110e074c4504c718256049c066496190be214c42d81d1037619da341c12902561a0a213cc71048e09640e481290256109c0dd81bd10b61a0e0b78157084a0082213c24704b207244b08c71084e0f641f1835b0d06305433f80d519411a06141829a8cff04a4095867f0d020082650cca1067a0ce44334ca190da0cfc4a54c9b81a23052341c2590252093c095812703ba19dc33080210d06197c64d867e8cc3049c34286810cc2326e059888f067e214a213c24704b207244b08129025631042138c8f8a1a0c84646cc8d030606644154c8d91ae0634413450d8a1a066c0c788d68a1b23ac0c18910884f091c12c81c9025604a41528021084e25841f183d9058a0d64286819b03061354488450d825604a462088d7190604ac09482a500423104127850d110a074433b4c8581a63052641c0d5182931c6123825903922584094812b122a31c40108157190531c612382590392258448a8c711907060c4774c71884a05ba628c0d3018525861f1812907b204ac0ac8021054a10941ad896110ee31440b788ee98a30a944ab81b90d020cec4c1819b09aa265a4b0c3d907c60a941ad8c5103761a044b08c7118fb066c4394c7187b20f8c152835b03761a044b08867067213544364961854a0cfc19e89611295317e26a895292c30a9426b896098a310941528c51037a1a0419f816f11bd31460b7885a8cef04a409586770cea00822f8c1bb10b5162e1f782790be1118e1d6858b08c512ae0488130894312842558430989f0aac15383bc988f112c22483a08923151c24883e48a1b056c0ac81dc842308440b944ff89fe14342184c4587b60efa61ec48f066930ee4e48b37032a2bca0b9c45102e5079628d856083c3079412681e08ae315c4611c4c9052a158a2bdc3eb0af505ee23b817a980b0e24073457b8af630820b6c44d02d9300e28e8560980315d42aac5050aa913d625684a30861099e13384f50a952f5613e8bd497fb112c65a4bf781f20e925eac3eb17a92fa622782c497ab15dc59f4ba987020ef25b8c06300412cfe2588c20967b12cc04e81c8967311d416e45e988da05ea2ddc5e90b752cce23a8ab49663111c0b64b2380d20b7a58fc38f005e306415b4b13888e00dc0b741fd8636326a072c0e503f91aee0328a7687270e4c35d40af80c602ba572c45315c92c36229804514f12c260208451042205c257bc453008a0b22154c08905512b960228cb4826f0c442fe406180c204da55ec445063a17f601f85fc826f035409b4a67888a299a55dc06b18792ade0348c34955711ac5554aaf81f2085a556c32f09292aae18b821c94cf0c4c1624a4f88f205f2503c45f009600941af85dd8bba0b42053cba9014e068c50345dd8bba01c251cc45102e126be2108c2e814f029c55545d384ee3042053c58f014d0d7604e835683b3042407340a795560d745f48aaf167e029c5fe81d905d60bc45ea8bf706ee2c9a0ecc0a70ba6029c0ec8aaf167e00dc2238171135e0d745f48157014e035c51c4a47806e01745564a3986c2014413b8a390392021412981af14de300c2338a1717aa0a9465a8431147f142c1c149af86ba2fa45578b3f006e029c5fe80d101ba035c5338bf7147201441788361135e300451ec44702dd26be22d82d1142e17845ea859d19062c9a1aec0a703b20d740538075155e2cfc01b89af135a0d9c1928aad149d174e0688a6686bb0c8455541d981ba2fda05ac38f056d029e08f80b5147200cc0ec8be900be029c51f8c00814f07645f4805f014e0eac1ae8c2316e1029e053818f16e1029e0ec8be915ca029c533804d17fa291c173831517aa0a8421b8483043e174c51e4a4783b2291c5f441d9814e02d451c803317fa0b2c1e08ab703b2106c5b84ab785ce2b941d78a67009a2adc600845b05a6177c60f8abb17ee0c7c5ea82e114792aee57283af1566299a55bcae5075e299c1918bf715670d843aa40a7814e293e5b881d983162ea2053c059016a28e4019808702b2029c5f482a708f2120c010817d051a07e411840a780b202bc60180b5147200cc04082e7010e2b945fe89af135a01541d7845f05a6177c60f8a4f18020c84556846d17aa2cfc0be843f00620ad40ec8337014e31a413d81c48e970ebc17882d2816b02d4533874b00b2020401b8b3f155f065c5d4474b816a299c02c874b17d20c6c18c8c0109c6063c0578b708e972ff457282cb075e0f043a58aab949e30023a5c08f06420c8c5ea8bf706ae0cec3a54a4f834a2ea205aca4f15ca048455580e300522ea403b807d05ce26bc4d68197167e0694600831b155a2fa405a8b70955b11b42238a79993e05f40b885cf02dd29d6229817094e309340e44a4f9752065c59f8037010201740c58b70949b114c0b7458f80be163a525c1b1075e162e2c585e28b83038c0428029054617040d84a4580be30d2520c05f147f0c6c0404a3d82422aaa51dc039064202021aec19317510d5e1ab83d506b908ae25984e2815f076c6224095815e017411580951846291204ac22b015e02541738a49147e293422f811f147a01541d781b10bc631e402e81211476) (ReplayFast.packedGroup 6 0x4a409582e9111e00e40108a17099a32bc33a869503723132447c8df111e24040dc836103a21eaa50bc2f305e2262a349ca6f04b21a5c03c83e307b20a941aa8909049e07746288693112732bc266850c8d2f242431d807907c60964094824f07b204ac0ab8c41006e0d54010889314de07746288693195e133434b8911110e2404179836100a2285a34bc1d1031e2262349c6930d2e0cec1b0888e98a3217c4298b3186c2074434b4a6f993618ea449c2a70c7621ac4a3833b0c8e0344153890504b2093c0ee889303a21a4a4dac157006e0082484c909031624aa4d9c4cf130d21ee43d886a800f0ba40158371142e17b40038589012521ee1af887a92c3256c44780af1201246626689b30a6226d2479c35f06e1215e0d189268c7718ec42b807911e613640d1894291e701e4427c4d9109d22d6415882f831620ba459c9091202235c19d81b90f69215e3db8842904f136c03c482389a201e2108c04104211ede0d189328d8302141b28a6e8cfb066c413463b834e0694417461f875e1b022f8c44b084f0d2416242bd825204ac65240cd855a0b9c33e8163056901e6213824704b207241f183d900f221dc066835b12ae0af442380370be223bc30f863b00f619dc4c187058646066c4cb467786761c1231dc9710c762274642898306760ba43da463b92e218ec33b870385d6263a33bc0dd0e0518ee4b8898305d20d843db461f80f2091c12c81c9084e03344ab82bd108e00dc2f883d907c60d6c43b861f14ee01ec18c87050676260a30fc079084e0af4423803711de09641278183033624544cb846d02fa0c6c30f81e2857b01e40af42a3834e265a0afc1a3126d033602280390cee23ba03cc427048e09640e483e307b20a8c066863b037a057c01c835b00f201ec15e88f31046328438248238646066c4a942bd837a0cfc382407987be0f6401c803507460f8c1ad80370c7606f403c833f0f7a0af445a885714ee22ca15ec1250eda091c12a896080f300e40de88f3057a328403c42bd8336317a0afc24704b2072421382a3019a18ec15e815f067e23cc26a882282bf03341518427048e09640e4863b02be29dc41b883f037a314442bc3e307b20ab4175835b0f69057e21382a3019a091c12c81c90c760af41f183d910ae0ab419f835b02bd215e4798833063a208e0cd884282bf0b9c21382a3019a091c12c81c90c760af40de8c831042167c0af42bd907e06f4123825903920f8c1ec835910760cf438280df1232057c15688570659057e092876d048e0954479883302be010c41182bd0f7a258607582130f6124663da86bb05e220da42bc4d3109d18ee1f183d9103e00e401b803506b617c442d819b10e61354650885710ce0f641ef886f07460e3c3de40cd819a18060d18862819b0a8c213824704b2072430080cd0c7624640d3889918e2076c0c689109233069c48c8953008a0664475491985de167a31dc63b034e25b231dc3e307b211c461782e706220d6c31d8c83037a223c19f837b0e0918ee2cf863a819b18044b08b3107c60f641ac8601037a01bc1518427048e09640e4870501be24640de806f19621ed4066832c99630b9c18686bb12d90336022812b024e03340ed850c96630f8c1ec83590c0206f4037824704b20724165896112320bd419587b492c30cf448cc1a712fd18060cc86008ef31de44b2830b12d11de617a82f912f519f6092876d07b20f7c65846018c0218360d1818d11f918061518467037a109c1238259039205f430684c30c01167e19f859e8c1b02bc03784d5048e09640e483e307b20d6406f80bb067a1c12300c015048e095402084471662316c25ec4fd042d0a8e48c81a310c624ec1ec83e3084e0f7c3008259049e12f40ef89190332069c0d1896106b6078c0118013002a091c0e481bd0546183433e833f19422aac4a3467d837a049c3bc460d92a60cfc38280d509c50a8e15189530876168c19f82ef083f18542ec82b48547117c15181bd091611b446d8923088e10ec2d1833f0862183433e84eb083d258602288da9233109c48c8961055a31464798197105d258648c881f037a091c12c81c907c60f64093835b10660cfc3bcc77908061eea48cc259049e12f40f180d10256049c12c824f097a03140f148f391e6011401c882691e720cc01b88de8cc3179430d44bd8cc212f44798827191a069c0be846d11d523ce25e8661191a06640cd817d08da210a25ec661097a216c0cd818310e61f0442f47a98256049c62844bd87b20f8c213803906b6091c12c81c90cc223cc2f880391232237c19f87a903a612f446b49198072066c0c18079067e254c3e0890080f301e438248f391e6066c0c189188cc3109c01b866112c2212a658c0eb07461ef24b0c18d034e246648c899b0f8311b40be466187b20f8c095812918820d6c2138037048e09640e48661103e063442f817d08da069c43946618256049c0de8661067e1ea425e80cd195d12f63d4824f02fa11dc2b287c1097a1eea330c833031a24040be846d0c77069c4a94427848e09640e48683084e091c12c81c90252093c09589610be219fc33081e303be056401082a51962328406a863a996317c4152887711de255c19d863b1306034c33bc199108d19862f88129025619dc33089a503a624540ac8021085605f2330c6770256049c06681290256))) (q (q (ReplayFast.packedGroup 6 0x25c415381290256191c010891502ae0624477461f807e0d2c633442f8c9a265c03a89830cfe0d2c4ab82ed059619344cb8259048e04941ef812b034e211c01980a3131e047c0e288d5077a187c217467f84b2091c092812b014a02a401e81c48c9b01e403a89830c9a30dc4b880db182a22741b284d51349193603a89830c9a211c61b897100f62af44ab82ef01b61cfa326c07901bf0364056c033010101d61b3864d01be21dc03a8259048e071406b80ac8c9b211c03a819911dd191e094812b02b201ac01040ad87c604941ec812b0152028c01f835280eb037c43b836707c604a41ec812b007a19fc48a807518820d4c63380ad019e1a22056c0df10ee04ac01e812900ea055c01082a712e219fc48a8259049e22740ee8b3080eb01d405688d480eb1a3c4b886470cfe245412c824f01fa193444e836103ba01d462c464d80b21932056c67f122a016c344407584b2093c056836103a201b40ee80750fa51a3e02f864d908e19fc32646478d1e191c423468f8d1e017c4b882f1131d1a3e06f8877007a055c094812b18820084153895705d225c233fc67f0cef017433b467f825604a406f8877007a0f8c1b383d918820d4c63380d70cef057c42340df811e037c44e867f0cee1a260c688468d070194195467f922a018c03d467781be2274047805900f110be094812b1369037e04780df108e10bc1b0897100be01e2217c42f122a02b41b383e307b2023c1ac8259048e049412781c903ba07443b787d701221eaa217c0df108e023c02e807881bf02b41b383e307b2023c1ac8259048e0494037864d00f6072406f806b085e25c2326c18d1229191e185898e885f0d84217463b88fa305c35f450d80d6293a217c6e90e0e02443a44427824a049c0a840b380f6003412c824701662084031842f084e213c217c07b01662084031882b031e210a059c07b016620dc03588b481db2bfc0764427839228f4646436b86920722059c83f059602b403d83df105e20ac0338825077a0ebc059883b01be2aca059c07b105e20ac0338825075e0f7c16583bd103e0964123812706d6075442584d10392211c0de877d01661f0a1b5c07b105e20ac033882507be0b2c1de80ad04b2093c1b581e3084e0ebc40f8259048e072442381bd0e1213541bd884305ee1ee2213c259015a093c26881e286d701ec0338825075e0f7c16583bd06d6212c1b287d886d701ec0338825075e0f7c16583bd0e2e135442182f706f61f52066c51b077501ee03c863b00f6033415ec44b00720c7c21340cd819a0dac31d842f006e0af40d2819b11b510be15e863b025204ac01081a5054e0f641ef8121023e0e8c45683bd118e248c493892f071e10b61d786d886d7055c0ac850c857b0af4411807a857b033403d863b06d63214066899b04b2093c0f1889903aa03344cd887300f618ec12c82470f52293c0be889912da0af41b28037038623ac0dc87aa86d724440c58932819b209c03dc07b06d626cc03c407b8c7610b40ac885f00f6193406682f305fe251a066c64d00f610b41b5847302fa073c21784bb0c76056442f8175019a251c4b0845b00a202141b08cb2819b04ac094842d02b20334010842f07c60f6431d885f06aa0cec323807f0d6d0336326807b00f210b431d815910be0dac26680af085e00dc066833b0d7e17542ce8371033622141b088e08c9b10b431d815906d611cc094812b054e008403e8c2e819b00dc33f407b80f210b41f183d90c76056442f835506d61334057842f04b204a4123812b12a60cec015807b054e008401b8035038623ac45b81b9087e03343da82fd131501ee44c885f12a604a4095896d05d20d8436387fd0e9201ec010442f86d601e421784cd10e510be216836b015e214c31d815910be219c094812b05fe10bc01b8021054e21ac1b086bd00fe1932217c19b10b50dae349863b085a0564094812b06d625fc21782a7004200dc0cd80ba885f1a4c1b5897f130a18ec216815910be252c436812b024e259417686c10d1e225a1b5c63b085a0964127812b024e0dac01b82bd0d210dae31d842d0d261a0c1f183d902b2217c1aa807904b2091c0e1836b085e11e434a867f0cee01ec617442f87c60f641aa842f0f7619fc19d86948cff254c0cd88de885f21ec217833b0cee01ec3da82e905fe25b2217c94706be256a1b5c1290256008433f8425085e12e434284e706d615dc3444683836e1a5c01b86828d2f1a540dc88eb034a236a34acc7d10b51a4e31d842d04b2093c095812708da1a460be81e30d1f034406240078676001a216c42d182a10b4068863a885b1a5c03c88930d26093c12c81dd0d1e091c34b81c30c76049434a842d0cea19640dc809111c21a440808c528d2b1a3c34b863b10be1b14173850d07c60f641ef8c350d29217e094812b054a00e401046c58d26096434782470d2e070c31d83e307b20f7c1aa850d0d8a0c6c34ac69512091b1628683e307b20f7c61a88b30d2b060c47146938d2e1a4a347c6970d1e1a4e42f818310b51a3e127825914de07741f18693048e1a5c0e189090c7601e41ec86950d1e0d54447833b0d8a285c0dc87b500f619da50bc8d7161e22142328361010a074465946c5825204ac010867f142e1b12347c24f04b2077434a8129025600e401088930d1d285e0dc836111091a3e647868e8d2b) (ReplayFast.packedGroup 6 0x29d242dc5b70c5a04bc1028b288b7316e410448578a0e10c22acc2330ab2066c0cc89d88ab3065c119450f84f2143c1f7855890a70d8452c484f85ae0caa425c15b02b2077a031c1e303be018c632484787da30fa3ebc28f0fad20de1488c028d13122429f45938b262ca2317c4b10d1115e6317829a841b094c10681c4853f15e414f482184ee0594410442d87820174216482f8346069c0c68b4689fb062c4e744f1870e145427e84f0905715fc14f482793aa063c50247b984da1ee2151c2a30385209641881a51089030e02c8081001e030a105c20b04b9208e5a689d5033a2be2410c0330385207e02e8a109007017464f47d9871a2e0a3ebc523022e08c20bcc33d0a99019e0bd818102f2019c1e0454b84c6152a3eac50b01f208622c0c573096216023e1c4b3038d18c608882d907810d6e1e983db06b5144e0d582950992144c38484770c611eee19f8b768f7315342c886768f6f09dc0b385090429042e244853a820f042c083477d80b202021cdc56b07350306136877d025d02fe06080be8f57059407b82188f532d8456d822117311df62c88b288ef30dcc11544ad84ee12b40b381ca8e97019c0be470784a6091412c87068e93094c1228214817f02fc010472d81de0082278c1f709e11c5e36b800d00723094195470983be1a440f147079826283c12e470580ca0ca2348c063193d086e348821a8e07097460986d9835e10c2341cc6f0d06016463744ef89de10c236bc32d064a017c61246c5835e2ab235bc58305351ad60d784948d2f0f6c1a9469581f20e9a349c517098d1a4612981ca8d1f082c0e545218a2e1484218468983560712263c4c3098e10c21ecc32307b10f4618183d08cff115c3ff467d85ea281a255c0550e9509a613484aa8b0309e42c0467784da04c2220c05f088119361828c92872700bc1c94647888e05c2307c36508be0754307439f889e0e7a314c045149915ee13a857a8c3f0c8435a460d80d618a2300c3e906ea104a2f8c50b074902ae264856b015503b6438886f07c900a6042802901d9158614b85608bbb142c5fb45c1821a0a3c11645818a0a154a2afc1df03c6021c5b845578a3614e228cc4b70aad144e14a84c90abd0d3e28c8512868b0d141a783e48a5704e414a80c888830c6406f439f80860e7a217c321148910b623b8c9e87b30ddc20d435180ba11dc586434d801a30ba18bc31712d2259417e8946862f0c5c4a782f112950c5e17582e912f50c4608f83be854712cc0524255803a3182127c31d0be1070618885f082bf0c44059c349164d01d6034815f0382057c03a80b3108602d433e41c1834e1eda0afc4cd02be02d403a80b30382068c49d41c180ea057c05a80b300f61834035885704aa018c12783650381095626d8778849f068c44541c188be01d40af80b501661804012807b008e177205ac03d0169057e03a884f0332136447c411d8a5608da05ac44d038205ba03ac11f024202d408e815f049e0c8418d825500ba0d4402e8125025601ec03a8c6684ab0f7c1de831703160f7c1ec83a3025204ac455890d120a0a8c480424f823a057c127825507be0d3420d8081045a016402f83bd062e062c4868905075e221c2208259048e093c12a81dd032e235c0b8821709e61cb438b822503aa246218bc18b1185057e18b815f083601741a8c0d700f5057e47e815f069b035c039807a862f24bc45688c702520f641ef812b06420c6c1d18923077a249c151c38f075e1b6436b80770041057e463805302aa24bc45683df0102016402f888b077a249c1d7846502be0af41a8892b10c60bc42e0415f925e22b41ec83df0746248c1c782eb100502d605a811d801a00cc03d40b5823a24cc05a818b1221047605a81a5031e23f205ac1290256056402e885f004201ec15380d7016a03f61928080816b0d34633407983ae0d942c0878480eb12cc051406980ea260c034807911de057c382884680f302d4006803d00f102d608e8b0900d20b9c05a899700ea260c4c7831712e20c8c423804b023a22ec07e8957071e14c423180a6823b01d44c18069016a265c1918847062e25c402580fd12ae009c4c782e7193a26a205ac15701fa255c0348075130604a41ec83df0256069c4238319131e25c415189a907420e3405a8077023a008446a8c4f085902d603a898300d2069c423898f054603f44ab831912e2116c21b815705ce04a41238255025622ec01780b50ba231540d888d500b60084212821702e10a8e03480751306069c423831912e2263c07e8957086e0b9c49b8b0911762c7c0c983ad075e24544d6861711a903f603a898300d20c7c423831d054501a630f842f01fa235402d80690c8d03f603a89830c9a211c06e842f00be19dc4b880fd122a093c12a83df131e0ef449b822d075e088439646778c3e10bc035805d0c8f25c442382f9131d187e3238957085e011c03a89830c9a211c02c805d00be016c06e889d122a25c446a861f131e04840aa846510ee170445d464d834e265c3238957085e003403a8983157a096412381c9033228f44774647885e19dc48a8689122a191c2178259049e0f7c02c805f00b622740ee897111aa263c1de81d1075e1f52323c647108e0c144c74647885e017c3818970885f01e403a898301b619344cb842f006600f442381a111dd10be3268997085e)) (q (ReplayFast.packedGroup 6 0xb9c5dd8be505fa240406f805d026d00ae02485310a6601c45dd8be517de28cc21e82fd071a00ac48084db09aa2fac5f685a3067e0ae430a407188d20b9c55a4049890a0b9c1528cb5058a01240bd82cf03820ddc1f6848508d214cc259835909ca071c197815700e1070629981c100490b3e2998a4108362d640e6c18b004905ee02482e7090a0b14012853302f602740e0cb13032e10bc592417b9482106c09bc18b16b1012629980250092024e4c989950316065c5b48a47166901c61a786470ba6132a024c2e705e201242998987131200940cb80bb06a2062c5b04049890a0b14012853307b213541bb877d031607845b98a5306ca1fa2012c4850a662e8c0e6802505ce0124162807113ba10bc5c782f117320af41ec84d506ee2eac5a68bad14761df402d8a5901722b3a038c2f9171e2aec20f40499746003401c89dd06160be45cc8c37171d0096299802513ba148c29981cd004a27742178b8f090a2e8c2988baf06421674152846900e2017402440719496119422f8b4d175a05644018693142101265a6846514950096299858d159e012409b8a27004a01c42998ba30b1a2b3c0498b8f075e01240e68531175e12142ca859918aa30cc47781b1059e0f345a6845f0b3a2eb418e8b99015e214a09bc533174616345678093171e0ebc02481cd157a2e6409b8a5906c20b3c2f085e30bce169463c859b00e2000c00280b7020606340e7821f02f62d3209bc533039a2af45cc8ba30b1a2b3c0498b8f075e14c45d784850912167420e85f318aa23bc2558b4d08be02bc5d640938a660734037858d159e32445338337009212141a38b99026e07045558a2717562964012808500e2165c2c481bd01250d1e29984690a6212140e6858d062601bc6488a6706ce174465a8943128a0e641a382c68733073424283130a6614c4037858d192232d42348a670ba20e641f68943128a0d14242846906b22ce461a832f0a2a09522e8c06f192232d41f68c0905b916761c58391196a010c549458d8a66185c20fc18d169910761d783cc839b14cc5c18ba30a622ebc0e689dd0c9a176c2cd802711f206345a680710092185c56741cd91f214c42998baf170610f45d187d908d2107c5cc841d144e0cec15885d10baa31542ce8661039a2e3c02f858c839b00ac19d88f3175a23bc5a6861700ba05f40578acf039e296402a8361039923be2328c5c8cc30eac0fe8b8f075e148e08f8ace883b14cc47c853117062e8c019841d17562ebc05a8b0b0062322c2eb85ab0a46060c5a6861702422b3c30c8a928a472ebc05a88ef16151076299841f173223e42988baf170610f45d187d906720ac42ea85d70c22188c330849d083a13dc0ff85230c8e2c2a291c5330a622e8c3ec8baf170610f447c841f17320ce415885d50c22198424e84170ba231542348183169a185c4018acf0a4612ac47e4661836e06ec5898b0a883f23e42988533175e2e0c21e832309b613545d58bad083e289c06c8660883f0cfc015841f0b45198601984410efa2e3c52c85b10cc2183a47cc53317062e8c23482e711f124065e282eb17bd23f60fe8b8e8fb31f645d748f985d60c144ee8ab5171d17665ac82eb16a506760ce89c913b606144e9419d8bb206740c88af28bb32c140c38b488573176415c48ef840e0484549416382c60ae2475c60d0a46120a471cb2505d62c5a425c3e718110a7e23582dc84b309f414f424784b201d424b82470391157e425855e8d730ba435c413184c204c23e7c285050209fc3e748579156224c2bcc9e305fe27f20ecc85714a2074c53240f1822603c2098c579026103be07781d889fb13f45a0818d13ad13f60d184fc8f4b0fe41fd83f50f491bf622782c88b230fe41fd86fc84d7164413548e1802e003405148df88f210c246dc617077506d60da84948437086c16148d5915622b64f188ad13f90b8e21082e2918f0f6c1ea83a4842b092c1208214838b055c0e248c38c7207a431e4385870a046245dc1f7147d22de1838bbc8a1f12c42874825904a22d60d181a71269083613b81650f56083410948b384c204c2455c8ab178e0bbc5f041c582b60712456c2ed13d922ae17d8307176507661c481d8913b2c9c1608c29089e086244cc445196920be5648ba1044e2d1210dc0450435083613b820c83eb20bc0fa818f034a27320fac82f13a2062c4ec41d983ea076244bcc4709711eee0f687108e0709dc381472d8f762e5201dc03b0e59224e5ec8bf105f627d2447c44b058100d601a872c90e3017c387c03701011c0601b877c843709dc01f804304351bfe37f87010e1d215e0ea81d116cd1bfe0f681ef0dfd1c060f487008033006400680fa8cef13ec42b416d8c5205b463a83568a9b09b42db862d0cee1534047887090e7003c439488b801e003406244ef981613bc1f2429f896a14042a9427584ea0a1c14f45b983e216e2443c515070e0eea442c5150a3e13d228cc27d0a3116e613285b910d521ee28d8c8690e3125c0e3412f8142070a074c12f165203a4438485b90d6164413346b790b61ada2dcc0eb0b71154601980a4895f12bc2a8487788d610c2281c5030a7d21ce00680c690e313cc60447c588061f1242dc26d10b50e0e0fd84fb070521be090832c80c7018c608486d8a0e14fa435c26501d604ba433c5cd10c709fc14d485f808a) (q (ReplayFast.packedGroup 6 0x2574481848b192910762a385450a8210c412a86d10932258c269895d08be12fc0e781d30f82240a15cc7fd0d8e0ae21e4c2cf12aa111c002894d006a22441b0841d0792178220ec5470a8a30ac2d8890312ba316c1e6c4890d790f2650c860f12ba134c4b143b39206064c492439980a20d8464040ed932202d40764355933214c40534347935602d443f42b9890210c2127c489064906c626c898882d702d426c888081b70ce419d8079917a02d442c400580f2209406d8079006a0014584816b049e06c40d288ae849f00d403c80db000a2c24167816a836300d403c80db000a2c240b5845b086e17120b5c95511720e3c08f88d3075e292c20a8b1e820b0eb42e38462800b036c03c8035000a25544cf824f087a0ebc58f81211171001600281a5127d0016002810501b600d422d818f12060e345254105800a047c46281931191001600280790a75001622d80db006a185c00281b102d5001623b8803043e036c01a85df0bc6307c63c8c3305720154167838d1916001408242cf834a249215cc61702d706944644105875e0f241fd810481b701e44c681a51261036644f895900a210dc4e340d5927206a44244079891201e406a84df01b211b40c6892081b3111c01a85470a8a055c322843081ab035406d84d504a2096c0f1803501b221f442a81d506ca1f4a06cc4d504a2096c0f18079006a0f8412483d707ba136c0e48a3d001a1f0406c88a112ba167c4d340d98d820634444407989b6107422382cb0a8e096c2a2825107ba00dc1918b1309aa0174380808100b605f40f3825508d201e202ec25b0492036201ac2e700ba05ac15c8b27006a0b3c26f8346859f0b3c17a82ef12990b3e41e82e9106900d602e82e705722c9c01a816b107210bc4a442b982d6017401a82e705722b94167833787c20f5c1aa80b506a50ae615c816b008203e432342cf89be0e6215cc05d006a0ae442f833685730f5c1ee85f082d705ac02e8035108a25bc17c83cc82d7017401a816b05f616220b5c4f71071036606c81c880e70d8438a405d84a205ac02c805b00ba007401a854704b6151412b815700e60ae444a8907119a0b3c4b784470862077423481d1046e25dc113870c859f05ac01a805d120e064c16742b982d6017415c82f7059e064c48742cf806a0b3a15cc16b04a2016402d805d006a096c1ee81dd05721104234846700f30f0c1288257046e04ec03c88c50316232203cc0791112062c446407980f223fc48f891b076608940ea87cc80f301e40c5893c8883244c0c58934857305ac00e85470a8a055c0e08431088e2554175898c82d700dc173808101ba0b9c01b8081006a096c124859702bf057c0b5896b05d225f20b5c2fd05d6259a0afc949129a0bc44a8403585ce16540af803700be21c4153825b07c2055c01a844101a60234010816b01de2c820b5c25b049205ac0b8844d039100d617380350b2a057c2cc82b905ce16540af887104b609242cb459990e2163412d824912aa165e3148b3d164d165601a858d034e2554275c58d02ae114c29182a1831a244a0afc035106a0b9c2c6884509d620f4314845304b609240af80e18bfa072201ac03501c20c0c1504439831e20b2150c1570a46063c48740e1806a0c0c18382e7135e017c420404f854e096c1f0824902ae110404681c9004203bc0b540358b1a0b9c21c884500be26bc2c68439108a0b9c02f803710e20a9c0ab852302e2244c014898105fa2632014c15503fe0a8412d83e101a6036444d8875011a013c010803501c222e4014838f131916360ab844707b11626187896a8b0b316c271406b86ce11e403585848a47151c2a282a711bd13de17b884089d70c244204439860a2632217c30112ce107e26f8978883b137c42843d98a8e15141538876879b263417d8840873325e41a3c96305de214219bc337108225ac1778950866f0cdc41a82f912910cde175830510710ae615c895105fe25f2167c93105ee24a215cc30306122532127c11f11a50736494805711fd07062a3854502ae0a942298430836710e41c68339056105f602e870e82f7113c425400185d20ce421d82d100020ad20b1c27907d6300209bc43f02c501c627b86210be9012602481cd13e500ae17384850a6211a4299802b002a00340098071008600e409b88eb02fa327c0bd852109b613540d98aad092a231c60741378a66009401580710072011409b417b82f607045f282f517e9070617c830b17bd05ee50089fb05e227ca09bc823032206144e54093826e2f7c5dd82fd17c901c6015809305ce00dc00680250a6605ec0cb807082f711a4617409388d20b9c015800d0a6601240e08c2f039900ae242846905ce14cc015817b0a62009404981c1039a23ac27e8305031a2da20e6cbbb060a2f920e0c0250a6627cc644818b13a905ee242853308d214c4012802b012605ec0d1802482f714cc4f98533157607344ea409385ce01241528cb5058a0e2c19b809305e20be450689fb157a093c26a89bf1412282c0de8439091612743098623032e272c0ab864702de07fc13b84f7039213ac36c409383462802024c04914020bbc5e7404985d60be44f4402b804a14cc024802b026e0b2c04982e701ba106c0c585d8826f04dc5e782e917e904de16582f1120101c64718b34805701240128533005601c406b8a4080e3) (ReplayFast.packedGroup 6 0x119c0ef884d06be074c24087d2800f069c21c40058002125c1528453000e009c002884506ce151c2a2818f0b0a20b2002c027000218a424b825b049207240e0803b000a11cc014803d12dd00a600280010c52125c12d8249039200a40e08473004e013c1b0816a809f00040e0800508de11cc314849704b609240e4803b0052035c08f825104b6077412b83dd02760f0c11b8729009e01cc0e886f70eaa03fc462404f9112220c11388a4800b125c01380048053000442f8045054a095c1ee8157005100ee0008629062a21c404e8b2680530164067808718ca3104083803b01cd009e0008629092e096c12481c9000e070422a8045006a09442c6846708d211b401383210c3e2b9404e80810e02016c643813b0052013c1b0835f114500a640083ff0f25009e41c884d105a122c1af81d3193230aa003c49706ce00040e080070b1a11c42714007800218a412d82490392070401a800708ce11b42408b27013a1cfc013835f00f1009e0c6891a800f0004314825b049207240378367038200d419584e3164e11bc04e81a707ba0eec0378367065626344b789a1075a1d02001c25b04920722000c001004e1634003806f00d6000a013c007000216340d382a080030004013896f034e001a013c007000225240138003006a00a44b9843b06720ad42ea861101b606dc65480d912e9036e0008007088e151c2a28157147a00540b7843080f3241c0c88928800f000c1b38337000200d42a3825b0a8a09240ab8007088e16344a48839162600a44b981c9067203644ba82b9021a01e206cc4d312f100a6000858d09b225e2003c007005101e61b1889480530004014896e807b063c483400782ae001c01e807910921134291843880f301e406c81a51271036615385470a8a055c2268523086211c40c7891a80f3055c03c8959089a148c1d9407988ae000c01a843708fa181c60f86bf01b60b8406c8347161201e206dc3e107ae0f7407640d9806a115c001843708fa181c60f8393071a0ac409080da807b001c153800306ce0cdc01a854704b6151412881571332255442280b5089a21d429184310676244c238899d03be074c3e8807f0e25001e1538003006a151c2a28157000e209401e8955133a11c42188451133e26340d985d70b56047c09088d3117224d41028618807b0b3c01e805f02ae148c228848308f22bb4612403d80060ce421a8497054e0d9c19b80350a8e15141eb83dd02ae138c238843108a2063c48e890f074206cc1c6803d0baa105c30884e90afe12740f787f4807b06cc60f86070ffd001e24b84bb000600161b384e2800700040018007092e00f406c817d12de0014422417d8b1a20e41918b1309aa0174027c04f12e9036601e8003000203644b78001083d05be494846d0322241a07ec191122503662c688b4809f00dc25d803504b609440be877d120e22540f381d70e2100f60018007092e00f4023803700be0c6443880d300ba013c171816e808f11ec412403d800200a60d28928800f0004003897309ba25e2003c157054e16340038955133211342918913031a211401b805f063221c40148170800f055c0038523089a322418c80d4800f063c0d3882d000b0c6406e8870800700044b3858d000d000600080050006001e4c081a51259000e00280010362111c00080050a8e15140ab8003086211b4485818b1259000e00a8a3d00020014001833704b609240e4892d003a096c12881a3031620f4485810d03c61f02001c001000a134c4c44001808e00d40038003099a134c01e83390002229c05789210316251201ec4d31361000e023800306720cec01e8999016a21d201ec007008e000c19d803d016a133c440403d800e011c001833b007a116c19c803501fa0d8406c4003800e001419b80350792000c05a887505a200f442a40038792001c0238005059600d41cc899910ea000444d80af1226063442280cf064a1c02000c43b00a20d841b886b90bda17ac001817f183e31542d08001016e105c0f4849c8733001c1e48035007a03f41b087cb073103f60d2888c807b001416580af079a00f40c781a7105a016406780fc879b063c43042d185960b421e4c3c9008e001419b8035011e096c12481c905960f344cc81bd064a1ed21e4c047000e00d426783cd134505ae44d818f1111001e0238035000e05ac4d380b510fa0f244ce83cd88b610dc31d43c989b226da0b5c007008e00d421d833902d62134025802718ae0ad20b5c0470672125c0038005066e05ac27142d186c20b420b5c0350a8e096c2a2824902ae111c58982b906c2228c0e4810d80b200dc0678c69027a3192003c005066e011c086816b008e0d7c05a8005066e151c2a0844d097206dc00383c90676069443243c986be001419b82cb006a0b4619287fc800f001c43a416b800a0cdc02384e3021b0d7c01a85470a8a055c223810d079a10c2086c35f08da111c01a854704b61514128815709020ae419c833b02d6245c0ef81d30fa5011e1678955008e256426c8962808f00144a6842f12ba0d7c217895d08be00141e482cf12aa111c4a68337006a151c2a281570572107419e861b10d217940438c2b05a2240c023804b00aa11b434888351196033c08680c4885f0f2405789030316249220ec2cf12aa111c0028337006a151c2a281570572107422a846708da))))) (q (q (q (ReplayFast.packedGroup 6 0x33c00081a503362372068c23910c5033e067800101a220c40cb882881a300040cc81a311b9033e06a80cf023e0484068803301ae106c29980d90a6a038206cc3dd077e000412b82490426037406d80d911d1037600080d911b9036e1288257045a000406d80d91181036e00080db01b223da06dc22507621f7a068c00104ae092410980cf04b60f841eb83dd0386136406880db01ba187c1d180ed088603843d787b3055e25444af83911161038600080e081db0f741eb83a30a82000412b82490426151428884df01da038607088dd11ea081445440ed8f5e19e41ec815e81c316fc1018207115d03761eb83dd07c230c412d82490002070c12b8213019e150406880db0c3e1efc3d8876d0746216c3de40db89be0d6206cc197030623fa06ac00111da065c49a40d18002035406888f081ab06ec0dc887881a306f442e40cf800223ec0cb8944819b0e041d040c184a6091410940b7816e030451a83391459030619e833f177902de5f98a3706762f2204dc09b038502d611981970336060c5a340b3891214f201dc48909cd0056573818d1389001601d80150009024e13c855480e7000453c406b84fa12c42a9405184fa2cfa014c14b01010016002802880930a1c1164035891213a200ec50b0d29005600a84890039005600a801d800a00d200ac2a7054a0de41924005812601cc02482f1018202d405982a5000a134c26c8bc31782005406880d714ba28ac028860f06ca0754042861d0b4e02da00ac2e7000a007400a808080930014173801d002a012406082e7000a024c03980b3003a005404082a5054e13645db84d317722ec406880d714b628a41ab836300d503060498073000a0b9c153801d002a0a94175830305fa02d45ed808101ae048426c853514622a645ee8357074e0e3c19f86c8816b0014173801d002a0122049c00505ce007400a8049054e0a9404940b3854e0a940598bb506122ec2059c2f705e22efa039c42b084a0a9c00e801500e600040598969170e29e40c58b548167005400e800505ce020406e8015003a01cc212842b01660ba400082a7054a0c5c5c88a7903162d6a059c425002a10ac000801d054a253c5bc8a79010f062c5a74073854e01cc58d82a7032e2e1a039c2a7054a021c03984db09b2024a039c015003a00141738081054a01ca043c015003a00141738081054a021c039c0dd00e5021e04384d5054a02ca043c00505ce007415280b301be071c04340b381660ba405d8197172102ce588819716f1021e1738015003a001404080d3010e2cbc5968a1b149206f41b28684810f060c0cb8087037606e451b4087885600741538685059a1a1c0788c9f168901ce0398bbd05da2fc2039c2f305d22f1a024c0dd0101001615282a700e601e400284df009101e645582f9061e0c145da4073800a021c26f807300f1021e15282a7009101ce15382a500e6012e17582f713c90016002804a806300c409b4079854e0a94456407393be017618189ee80970a9c152804b13c627b417489f480970a9c152804b054e0a945de82ef17b1001600282a7054a0172035c33d0d8d017602789df05e22782027c2fd05d627aa025c30105ea2eca002c3050009011e13582688053194c0148047054e0a9406e824e808f0a9c152837b064d00f61b9835680770a9c15583f507ee0fe436680cd0da900a60148035829a1912014c0290cce0fec3614029827e1912003c38d071e0302002c2a7054a0c2c17c8bb0800711d42fc4001800a000c4968001034a2602000c003000a000449681c108da062c4854003800e011c00140278a3e0eea003c00110be0f5c1ee831f0bba2b92001c00108a618a412d824900060c7c15e80e0800700a400081c108a6055c00180070b1a148c07e8844800f00ec41c4003800218a412d8249004e00a4001800110be001c58481c103fe00d41c5803d063a22e44228105134211dc07e403d8002114c314825b049202cc0704029800600040e08035007a20c401489350b1a11a4236831d02de25040e68ae50716118a01ec0030002070422a8629008a00d418f82bd00ba21c40408ae51252016c1c58a4b119100a6000845302ae20c401489290a46065447f4029800220c40018453054a00d42a38545009600a44a08c2d08c617941c5860b15ee06541a488ff01aa316c33f893c805300040e08477031e23fa001c0010c52000c0008931164e0c7c18e884103522632001c34b0692000a003c0010c52096c1248007004f2bdc1a5836a800f000442f824904ae2aba002c005000207040138477000d009e013800110be001423d85f6804f001423d80010c52114c15285470a8a2b9457b802718b61de2013c005000f063c0d288fe800b001c000800506420d9c0e0885f08a618a415285470a8a24d40c5891318b611dc11585f715ed00160038027000a000442f8629006a2c9c5728029096625ca014c0f9071607fc1248257042e12cc1aa88bd020a2642013c001055a0c542cc40078002001c013802909d600040e0803b82de25ba014c1a7004f0004003845302ae20e42c6852308722112003c2cb06ce00040e08453054a151c2a2800708da316c19580010c520d9c1158b26800f00d400081c1000e009c165800506ce18a40148467133212cc1958b26805300140c68917123602d433e8860804f096c128882d108a) (ReplayFast.packedGroup 6 0x146c2a1827b024a0a5c1df8c45013e0e1c1c48097026603cc00d80ed011a14ac064856504ba076c0e680e4854f06bc0e442a587f61e5a151c0f119120732150c75f0e9e1d1415783c706de2ef214ec13d0b2103d61fb875a813f09ec07a80ef013d0a5e1e983be852b1254010429184a61a3a147c1670e9212b2135c26b00350a2e2828b1885130b2457b844508961a0a10bc52f042d0a1e3db800484170004105427f89ba0722060c0c1038504ee149813a84f30e1c1df427385b20c94138c533078109be1e3840a84d3321c1348c4a84db12440a3426b81da32aa134c4b5094a084a068c25f01a1096e088825a813f04cc04bc097013d055e0d581c280c706ac14a84c902ae1494294806284b7042400d425784b2041a04fc09f003509460718103001731e4005424f88ee14b2124c2af0681018e082806282ff0fec1fb879c801705fc005423782fe161a119c32508ea1b5a116c411179d08ae2018810844b089437c81430ec60fdc3aa405187de0142112c4030ea9081e1c3802082ff08940bf820707ee1b4a106c27f0091081e103817f07ea0fdc10642078456081c0bf422b87f605fa112c3f902fd064600e87d50a16114c29c8689020e064426081470c51084e28f851500410566260815882ff05fc328813f0425086e087887a842705fc33784030d9d08362b5829703ca1b2a103c3f70cd1080e28d856b0ac107ee26280d883f30c845f041e991c20b7a0f3c4f90201077e16e82df0842003416241d7858a03320eac5770825074e16182c1001a26ba0bfc14d02fd06de0f987d682ff05fc0a1863682ff100c0a6864a81af11d406b413b817e04ea020c0410c8d004e009817e81c3004c07040038026000a0bec01307b105be00984ee826f004c0be410d802605ba05fc013017d041e0098136820b004c08641018026041a07fc0130209037600981008053004c07f40218026037200dc0210027006c009814b0051004e0db80130c8507461f884ae8317062c0cb89c2803707bc00d41b7836e006a0c3cc3b03a22dac0c38a0283a306840c489d2838b0f9c1bc8412837b120c46d41bb89ce123427441b98aea22fa0d9c1f9180906a628b81fb04610676242886c805714e4015853e8333038c11281028307217c1ab416b8a161a240c8403b8afa00ea025c2f90095058617e81b282bb00041a8415b87ce104a0acc5690371055e14a81a8819b0f9c066409b849a026a01bc447006d051e25386c481d303dc10640bd911e086a04dc25b02d5011e145856f03c9007e04e87c2803705740a3801f02ba056c0ab809b038a16f413e827b0052006c0f681d1017a055c34d80470d31026e00f815d0052125c0ad81570962075c04d80bd03a207b434d86990f72023c0e182770036011e0ac80470d1900a6321814d0d620fec09f8664803f03a40b08643003e199420280290d6505860ae81478296051c0f340e981d205720acc26103a903a607480290caa100432440e982b6055c04d80e904c202f2074c01f01d200a40e8867307f219b2074c15702b6026c014840502ae056432e868101d217342a686e2813709ec04d415982b2055c11e818b032e08fc35788d911ae173c355415d802619ec0f686390cea007c014865f080a1a2a00ac015030606644e6411d89e606c2014c15902b600a2074c27d0c5d006e00d869e80530a54014404984da08f414d404782b207340ac815d008e1474148822e808f06743d2401b8036074405e86a70d52011c0ce8048808f1a7411e826110c6173402386a107da03a41fa86a4808f09840ab804703a619e2024c3fb0cc5006e05e826102b2047400d86dd0d5221ac2db85cd07ea1b7c024829b04720734356401b82c2006a0cec15902ba17020b0c85b02c20fec3354161827e193a08ec1d1017a1b84353885b0db50126141828504fe19c437180490d59045e2be8600817b074432d81ed0c66196400f83fb0cad01ee2c9829a80930a3c0ac815d022e0472014c4c903bd007e0ac815b052602f200dc3f70d45004e00982890405004e00982491055004e00f801b0912004a00dc15902ae02d2009c013003600a200fc04900f6007c0a58638803f09cc009801f037a05840a580a282c305640ab81bb002a062c509407b82b6057412e814b00f5012603a8049182502f605e81dc809309bc14e81e9033a052c0ab8639023e0584024864104762c2a0cec15702b202d40ad819d099a077c101c14b118507a60a5863e80f7004c00d801f024a028c03d41e784e2004c0ad8157003e0a8c0e241d1829e07440a6864283a305340e8857d080a195461181d783da18f20eac23903a7153443341d1828618d201dc379007501260ac815d0091073608983a883830fec2028403102906e624f85630482093461083d5092906c611c85b8835313242b2404f80f2215c027819b8096277a052c017001a02920c8c01d164e1f52074c5b70c5a03a20bfc07d00ee0082070c46f1842123407040278702009a002c0050e0505f6002867682df001444240bf800a02fa0b5c0050e0d057e002855e826f00141a7410d800a13d2083c005098d041600285208203001425040ff800a13fa07ec005081103b60028c6281c3001462440dd800a10c2010c0050041036e61784290669036628d855c81a7034c3be40d780be040201bc03702e1035601c82c2819f)) (q (ReplayFast.packedGroup 6 0x130405f41a787f20fdc3b9419b835a32aa07ac3f901e9065628b838281270fc4049418386ee02742598183003d06461bd832c82db0dec195416986ee05b208cc02502d10046008800d023100960c880250265064617e8309061627920bcc9f711260bdc4f541698af227d20b2c0430589051e4ff8bf9032a2d9206bc7170df9032623780208053035c13e84b101922c6400f8b3d06ee06bc1ae81470a1e00a457284810ef211c403f832a828f035c064801f09620ddc1ae804514722c62064c14b01ae160406440eb828e16ec45940c981d6101406440eb827e1e443cc80eb0f11032606b8549019205942b6802a82cb03240a587fa819304fc06480d704fa05140b4828b096e2c6428c8c4b09e6159c40c87a70eee05943f3416981ae15cc2c0802b02d1032606b80c901ae16040f281698fce03ac40740d7827e052c06b879108061fda0b3c3ff045503ae06b84b10ae6014401a802b00d613cc0b381c102d203ac200813f0f3d03ae12f87f11032202c0f8823901d60abc10485c90b960e520b4c13f05461e7c1fe87a282cb06c40b241678ae600ac0a2877708021dc20b2c4030fd9035e0b381ef02ca035c20287c882cf059c0f787ac82cf07ac3e28165827e1dfa0a8c2af145d051e1b48248827715ac41b413987ce0e9209bc88f181e13a209ac411172504ce5df8bf1060a27da097c8d500f2066a093cc8903c103b6242802080570564035825901da13e401541158ad613241cd8512821f14f4118822f08fe1d2a086c3f70549042e1fb83f90f4103de107820a81db159c12b40e9862a07e2073c57d0d1103962b5819081af159c61140c78ad607ea00dc56b01b207ec260801a81830fdc1fd878e806b0dec01a40bf89e214240104047866606d2001c003028216440238002817b00e416440b59542064c54040b3834e06345b740a1840a0e443ee4097823e0484602809680630cfc018408b84a6039c076407b870e0d1202dc05b00be2ea2036c1150365018e29e80630a7d019e01c86fc80cb2adc1dd406388a2084a015c021098a1572012c30f0606278200dc13702d1000e00181cc800f0f4c34b400380c6101c0a88003026606ac13b810f01de04ec0b2812f000d000e03d80070966101c03181330006054400d849b0266101c0318151036e001c001808b00f6006c3e7828b00ca14fc0158025047a1c9a00dc4b3021e03bc299801b077a0f4c1ed806706e60cac1ac80990025019e087801b077a0f6c1e981b70966019c20380a10a66109c13b80b300da1df4072855915ca0d4a036c10f077201b41258121042d02ce08780ef04ee02cc0768081027231bc1058122803706dc2598067080e028429980ef021e109c13b80b505b202cc076801b027231bc04c83310416035c60d40b5966607d203dc007080e018c099800300f60542059c0ef04ee0ee404b824d0c0901ee63b8387021e0f0414b84b300f614e429e8509091211fc61a8021001a051c65a84d5180d01ee08783c1188a0a5c63b84b301de028405983730c620d6403d809681670e1c25980ef0166108416d8cb5012e031c04c835a8167087405983b904961eda050c27702ca028407b80c0816712cc0108c2f028e003426b80b28117101c031812680f702640634007880e018c0a88007026a04ca027c47508d20caa024c2c1089e02f2003c40700c60544087813301de02fc0998581080e018c0938151036e1f3c003804906fe019434440498266018c203827709ba135c0748c6b02ce0dfc03d8213035e1254312827e800f013c00384890a7a0434274400780c6101c0998151036e013c033810f024e1f3c2c0889d0542098c00381cb009216dc31688b30a9605e4279802b0e7901262e683f900921cc2003cbf50f522f1437280070e55013e099840700c605440db81270f9e16041f98427009e01ec244810f01de09dc29787ab016a0ee46348289051e09cc192821300360ed42a3808b07c902d6297824b042a085c57b886e80f7018c20381330b0205440db810b00cb13cc1fc86ef0e621da4130823d00f5013e099840700c60544087812709e2109c13b80cf113a013c1dc887318d2019428f810d0a5e0a3c3be80050522048a027c277049609343db80b5021a14cc10b83f909c604843a381db009d02d627882770782311464481db040607d443880b480cb03bc13b83c100ca03b461a825d1886070a101c4d908fe0a520edc4cf14ee02940e440bf83560a4c05f412784060542001c3ed07020544093826d070203e40878c77184e0b540018ba882d3146c2b585370912042209ac38101f200740878c771752035e06b8122817f0ee405f80f71042048a099c1cd07ee023403186e90e3e04cc09a81db02d104ce03183f70e3e1ba43a9885b10d61d642db85cd01a21ca409981e58ace20da0edc27d021e09a20e6c3f70e6d072e373836d0dd105a637b875910b61d4c10d813387f21d6a084c3810a3621ec2b581090ab904961df81098776044453b40c98ae6146200ccc2f0032048a059ccb5180d027e1208a70812f09ac04c801a811b0fec1fb86f680c70a74031856b0a3602ca031c29d0ad6079412680d9098207ec09e827b00c6032428d808d077e027c1c38255090a14f2046c27b0222042404b8a77195a221c04681050042096c0b481ca81e708fc11e871a81cb137c0fa409f827a) (q (ReplayFast.packedGroup 6 0xae001801b02861014379401b829a000e099813f03ca000c00d81f1017e00aa00dc13f00c5000e09f813103ca08fc060828300060604131829b0b9a18b413381fb003600ae2028166803b053c0a6873280330f4c20940118a92018400e814f002200642a48061003a0fac0ea40198a92018400e814d17aa00ac37f40118a92018400e8573029a050c5ea8163011a31ec29f853d0a02024c00c811f00220894109849f09c100461d5824f002205cc2ac40198ae61524030801d0a7a14fc28080930076140c0488375058205245ea8c7b029e05340a18163011a00641128b39049e01fc09186ff03c2222c069407f82420844025807e803300ec2a48061003a0fac2b98163011a084c28f849f1842091424a83db077a2ad400c409382b2041a048c573011a139a03fc07f025e08ec11e87e080771524030801d011a00ea015c54900c200741f5808d0ae6136c23f8c21048200aa030c061093e12a42b980c701220fac030857309b6104a030c091011a15cc270847f090a13941f581b9184213e42988243048209140108231021e078c0238060811b0234048408f81ae1b5a046c08d011e15cc049854f0a7d024e047857307d6038429e408d811e02342b984e8811f2f5426681b90af6023c0a686fe811b13442a48093003a0df45ea808d0af6023c37f4093811a023c13a809106fa2f5437f40918006007a046c4d10ae61a24046408f8a02079a046c57303a206e4001837e80ff081c0a6872680d70b140bd82c280c70ffc0f24051830610040bf40498296007e00f81410092014408a821a80a306bc0b44049835a007c0a081ef01a10076028801d0ad6024a00ec05100d603d4101808d012205140cd81db047a083c06c81ab04ee027410a816b00fe012400e81f5030203ac1b48b79011e2ddc1e285d302ae07ac25184db00c503660f781da8123076c0f68216811b014403580f5011a02440f540938126066a048c145036a080c0cd8091012710040b64091841e076c00d80350a3607d408e8536811b014407a83ab018101ae028814b01e90146028800302820364001840303210146001821d0ae6042c02881190b0214142c58093035a1a240fc889d041a02a404881510265014600180d10216069c2b98003025a075c072808d00d6014427981b103f10236001808c83af15cc001858103ee14142c580930d1207e410680a90122227409982af144106be200819082f305e412481af049a27b2048c20d0122069a066c1d7019a010c425425788fe12140924029871e00a212ac0391921086e06881ed0435093612482f313f909260bc81af06120bc44f741af861a0c2c0d7417982f2224c18782f917b508e65a58189027508be5be8b950676289201fc03f0b6907de0d580030359072e0fb84bc803b0ab400181cb003a060415781f4837f0c8401c8cb4806306fc0184029860630641704003800600a2115c00307a10876001872e8437000c38c421780061f6a10ac0031019083e0018774841b000c3a6420b80060f2a104c003079d081e00187ea8407000c3f741fb800620120fcc0030eb907d6001881683e3000c40341eb8006206a0f2c0030f29076e00187f8839b000c3f941b580061f920d6c0030e1506ae00187c6834f000c376419b8006204a0c8c0030ead060e001879e8303000c404417f80061e9a0b6c003103905a6001876682cf000c405413380061d0a098c0030fc504be09781310266062456583af171104f60cf819315e904ee5b68b3b030a2e92099cb43075e2afa098cb9b03122d12097cb01143a2bf202cc0590e09049e142813081bf029406f409b8202026c0f141258a8a151c010411980061cec39782390e45030609f814d00060464060800307fa1e7a08cc22b0f45009608c8025024a04cc1808bc6824b0c3445b410d843a049a085c13d0292007e001801f0df5042635a802081ff052409e800307fe1bea07ac0030ec90396001872281b3000c37d40d180061cea046c00303de1c2a00fc4030ead000e00f817f00060232063c0ff0a7902ce28d853c806b036426080c709121214103812480570914384401f82960fec046801f027e0454085401f811a060c2b5802b0966007c1bb835d006a059c0728ae48057060c09f802b017e04ba03fc1910d1100ae0c1856b027600ac03f8489016605b2015c183027604fc07a808d027e00ac0b481090c0603442c1878b041a1e1a084c3f7025e04343c98109036a1e6a068c6030b0603443c1878d050206020c8c07f03220e7c0d64183827e042a0c0c2650bfe1adc3014169828a05a2092c51b024a03620b4c13f029605a40d540b3830202ca0b4c1a7011a04540f683f70edd0276259801f02ce02742e94167830605a2060c3fb02cd00ae2b9802a815702640cd408d818202ac04640c1829603020e5c07f032312240c841c38a3e14f20dac36f04dd06ae1fd876a81eb0fdc3c740c181ea02ac06040f587f602ac07a83f7036a06ac3c240f587f207bc3c040ab828204fc37f80ab027e03d20dbc09b092906d62b58c22835b0dec0d6405d8906017464f410b87f6042a0d9cc9f03c105fe1fa8224825f0fd40bf4079890610b202ec4770781012e46a812f00f2012c02e41af85ea2f82059c0b3104d06b6244807f065614f41728122817f15ac05f41ab83d61dea0b6c48902d902fe063855701b2) (ReplayFast.packedGroup 6 0x2418d811f02420eac031807b034a2b4c071805d16a20884029816680bb0eac090811f00120c6c18c801900c601ec0d28ad301c6017c02e821f01262984026816681270c6418d80af09c501ee0d28a9680c700240d2806280e7028c054808903a9018e1d5811f063601f418c801900520484031819714f5018e09083ab023e0c6c03e8319003200a454f8aa500c62a9c19c8a6d0252017c228807280c7018c0b04073954a10ec16b83ab00e62a0c1108053029217d42f98c1f0b5a325c0a04029871e00a4017814b0bea307c2d48145086610fc21d8ae302122cda004c11f02420eac03d807d01260c940da80e101f203ec1c78029005e052c2fa8c1f0b520514219843f00122b6458e810982121862004c02f071e052c2fa8c1f028a10fc21984150be631542d480290266002402a85fb157204260ff817081f7069455440f980f6024c19281b517a601ec0498325036a0eac0a485f318aa2eec08f83ab08b604cc02a8ad481c301ec0498325036a04841d580cf974e2a4c0148b828127047c0d7807b00260ef41ef83db07a60f042348323027a06e203dc11f077a0e1c1ed83d30782050c024814d054601e403d846904e206e426a8c0d03c21214047c1090dfd01ee04781b500eb01ec068807480f701ec07a80b3176901ee03d8bbe811f047c1de83d30372023c049812f17cd03260478093153a2f9c1158be480830f6c020409381ca03845fd408f977607440858bd2811b0064271407b81c22f6a03ac0ff021604bc5d840638c4e0522021c1bd0ab1010659983108033006408f804109b2163c0b14041837e14fc22480c8803304fc00c804100c2023c02181c10702033c1a2809318e5010e4478bfd04aa033c046404189b2056c0e68136803304fc02084d9062601ec0ad8019077a0eec57b8111022605cc00a4041827e112c24b8061109e0b640928043036201d4031809305920e041f2848f004203ec09183bf01f2149c0b980410ab103ee1c081430236044c17280fb037a22ec51c85588127003c12a83b70125010e09f815b037207340218af70246044c00c817f0ab104fe01284d9091205a2021c0431839047608e81a701ea04fa0d3cb7701c22e1208ecb87172203645bc40ff823a2ef45d980ff178d047608e8bd901ca2fc208ec0d9023a2f82028c1a700a1058e0b1805081f703ec028407b80f601420eac2b300a1006600c805080d701ac02840cd819a014209ac13500a10746116805081cf039c02841c5838a014208bc11700a1056e0ad8050839b180402841c998da01420e0c3e700a105360a68050837f15f40284143828601420ddc37500a106e62098050836b104402841b1881e01420d1c40d00a1062e1f48050827f02cc5ba411580a2056c2998064821b11ac086405980b23192015c3290055030608a8050802b00540d1818a80a303040e0813f00a1010642f8041004906be1c483bc835b038c0b340dd870203740828c47112e04942478ca2827b121c26c84d3008e02fa09dc1ad027a04ea0b6c0d700062f4a0a7c16d140101260a780488353046407a80b313bd060e5c480c716e9023e047818312fe035c41d418382320344421408f830620fa00fc1af0dea10143a8808f0e6a007c2b881a8819306ec06441af8286007a0d4c1ed0e2505be2f487c1001a05bc323400584ee091c0e484e104a611fc002416f83e6091c26d846d04ae027c3a581a9050d00163db800481d705bc5e780eb140106b611c8b06835718240a841a787d223920cdc22115c105be0b7810f00062eea075c0eb17c906460c88bbd13c2043c5d841918322000c0758bd8832327ac07089f482f3328c59c4165816604b44ff401782ca0b1c2108179002e30ba0c1c97b01a6262a0c0c9ff020e2f8a0bfc483037a0ef20bdc17b1792035c5e8417b8262000c5fc407f825a04645e4403b845e01fc01d417988460afc19a416982d22f3c5fa812d140105a60b48bc5023227a20b4c0b3000627ea060c01f006a030209fc13f003d0456030841102d205e4087811517f505e64f98be701ae2f92084c1050211025e1bd8379003d01de03e8077012d05ce30b805c82df27a407089f282db281409789e882d726e44dd80e1137905a65008a05021627ca09cc111175103ee4258385027103de07b80fa82cf0e740a4416380320ef20acc45b025705244738132811f053c00f404f8a7a08cc0478067009d032629f853d09ce13b40644129825604a4009415783c21bfa0a8c2e708f9052e173820a82930b9c104414585ce0ada0a0c2e7056904ce17382d280070c140014131860e000a097c303000504b61808002823b0bfc00141198616000a08ac2fb0005043e17c800282170bdc001410785ea000a07fc2f3000503d6178800281d70bbc00140e585da000a070c2eb00050366174800281af0c3c00140d3861a000a068c3090005031e22281be800b049400240bf824a05ba059c2fd000500d62b5803501650196643838100c9027628a8278812730f41f24091828a042a046c3b706890096012832d000501fe19e872c800300045938ae50686211a03dc4d90c01018e03d80dc80c30cac0bc8002809706a404d403b845e288419c8a228057012c001401d855e000a00dc0ff0449000e00d8003003a073200dc14f029604ca001c01b0f7600ac001803b029a1d1a01dc5710005)))) (q (q (ReplayFast.packedGroup 6 0x1c82019cb63033e2bba017c3ab0242047c003814d00622ea406380090016008c01683c1063e00640b1802f16ca2b045b1843500aa116c09985e500b100be0178b5d158600cc20a84190a5e2db40a48205072201c2019c03d095500be22d81490be617bc62a860b02660154562843502a100b65408a69150601540ac810a8047047c0a68007006200a2005c009000e047c0a680311752031c09083ab005e002c5a28a8b15922e1c5cd807901c6015422d821f0045002e08f814d000e00c40d7802f0026020c00483bd07be2ea406383c1055a04841d5803303062d1c5468acb02ba01e407180551606087c6538153005a002a019c11f029a001c0188009006600a45a14033823e05340038031005e0c7c00c81af002600241de83df07b60f4c1e08ba902420eac22d803b00f2087c0208067017a10cc0198b97159a2a4425580550c5500ce22d815900aa00cc5354041903e11dc15d80bf0986011a01dc3ab157e01540ac402f8012001c08f814d00622ea406382a300f22d145a1810b168d002608f814d000e00c45d480c7001200bc01d804101ea042c09a8ba6808300bc00483ab08ca015c095403b805e119402b8009075604ac01d403d8bc630cc0a4403b805e0024003811f029a00c45d480c700720484151810b15ca032c01d8185157100ee10c81750442061409d80a114f500be003811f029a00c45d480c7005e00ec5728193030a2c7201dc02f0012001c08f814d00622ea406381210076064c56c403b9752031c1d580530442064c0d68a9a805f002408f814d000e00c41e08ba9055a04841d58a8703061174017831f0032058c5c58435006614bc5c64033872206ac0a5402f95ca062457e4009829a001c0188009005e2e1a018c03900be0c54040402f807200bc040805b00be031c0c98be0805f064c0744009800e047c1658ba9018e00240268ac88013001c08f82cb1752031c232805702420eac004802f02662b940c98185165500be11081750bc631e408180e301690026003811f05962ea4063818f1735001e08f8143029a0024003803b036a00cc02e802f0062039457082211736136c26a8c0d173a2e7c05c8a56806300bc08f8009006200cc02e803d0076018c11088d1119e010456b4063805e047c00480310066017401e803b126224bc0208b86805f0174019803b036a001c004811f02420eac18c81af0026020c0178ad704422e1a017c15500ae119409985df03362a2c564802f01c608da02ec03b036a00c40048b688083068c0204033807606d4018800916d200ec0da8009023e00cc57040418082328a019c155007606d40188007001204840a1814d0756014c03182a3154601740368729181a00cc05886f080db135460681e103b21c32031c05302aa00ec0038009023e04841d58319064606bc009808300ba2a2c0c98aa080bb00bc128404d83262b7201dc11f007602342c7827102c500f6417822104462b7a01dc019023e06fc274858f09a6058a019ca570326298a018c11f00f20a8c0188033003200ec18d81bf09d100ee151816309a60c92019c11f00f2025c1514031823e01e401882a30632006418d84e28063047c014c0f100f1008e63f8132800f002408f812107562de45688a9501c600a401880790546008c5d9800700aa2f2c081845f18f2178c0994007806202bc0034023823e00c403c82a300460c6c18c80af011900c6004808716f100a6568821f044201e45a7402380122de40a6802306320a8c4388483162206145a74023800e047c0048ad114be01345bc81210122053400c8bbd00462f2c5e4805f152a2b441d5803300e629040408bc7086a115c0148bcd076a022c018818f169d00c62868483045201b40af402980ba0662003c11f00122b4452f804d12a2048454a8b79129e02440a683ab006200cc0148019179201cc003805f148202045e38435007a00ec5e6819908b201762d980598c16054201ec1b1179d00ee08f803300be04841da808b029a020423881b9194612442ad80890552132c07e807704960772003c0190066047c048814d07820ef40b1846f07a60f6c00380a50aa2020409e8324806300240a68023177a00a600481d080470d9c00c8357016e007a004c11f0242050c0a683ab001200a41518483006200ec5428ac71682008c1138b331701008e029887115f6054c071805f010200cc5108023194e16bc2d982370b86021452a80c30d76073c02c8b7e807700c40a6800900be00a4040803300460a8c24188710242047c0a183ab007600f45748ab1142a055402980e30442040c2d785b3046e170c0428a4301861aec0e78b1500b311840bb403d80520a8c00480310906067c0c2858f16a100ee539818514fd00c60148009029a048443882a30906017c0408033007600f401881b5166614f2018c12f0166006405d8031153d00f62c78008806302cc1c78201030a287c0188b5e807700242c78029025e02cc09083ab026a033a014c00900be047c0908091028605341d5831b00fa0c6400c805d007600a45448a8d151e0ce402c803d00e6063c271801f14fa02ac00380fc80b3016401ec03d003d00ee02e80090632006418d8143029a018c52a8059007a00ec00f406380ba002418d8b7b063200645be843502422a1408f8ac701c60eac026814902ce17bc10f860b0906054422e8b4080bb) (ReplayFast.packedGroup 5 0x53400d8007029a07a2003c003029a006c003814d014a0b7a003c4b3000630e414f84e2800700940df8011001207041c08007003200541d0802b000613ec283853d0426147c24880dd09c1006608b848500ca14c40664015804a06fc08b800900322c9c00a81c3185d0066006819d058900560048007004a0a8c0138139193e1562004c117004a002406a8c0f0182009408b81d3001300940048007037e0062004c007005e136c01280010092053408b801f012200d41518009002a275c5bc810f16ea120c27e4015803a0cfc39c86eb024e1d82004c02f090a11fc012814d0546012401684f1004203bc0a184d509b6024401a800907b60f8c249817f006230dc55b810d001a048c14c80f7002900c601281bf01d500260a68009011d00be01281bf000e05a2016c0f30e4a08ec38e40258912001c04b8061004a00b40918113076e00c40178045008500c604b8025089e039a017c097039206fc0dc402d812e001c0128117073e039a014c117007203542da82c50a0e06fc29f4003805200b44c5800312a500b606b8131129d00a6421883f025e20ca00bcc3909cd000600080170052041c0878bf28003000400b802917ba04640c040298002005c4f889f901ea060200bc001002e06d45f5810f17fd005e0da8a088003000400b816513f2000c5f94017836a0004504800317fd000600080291912005c0c68b6a802f00bc00b8001005a01a4235829f186a2adc00688990062211a017c017037600ba018c09d065e03b2017c0310051005e000802d005201a400b8bd1005e00c603f8bc0805f137c5eb401783be005c035800f001a30bc06d842105820e5c066402d93322564222817c805300044f38a03088a11ac014834d058900a6222884900d20a7c61a800d196a211c1a18114800300a44f389ff01a227e442480690002029c01684751672005c617800d00d500b60c5834302f100064ff80d113f2053423d8069191200b40008186805b089459183b1138100a60168028802f005c614402d81ae11ec016860d028d00b606b80d317e601a400081a1165900a623d817a8047008c5fa8a01020e2f92011c0230232043c5ef402393e603d44fd4019829e05b45fd8131179d004e03a80fe801706440d481910016278c06c89ec80170644083812d176500260108101036d001e003811f029a00c45d4802f063e06bc00980190066008c0058009018e00a401640338c522bdc04c8050805f008c0058009000e047c0a680311752031c1518ae500f200b6575819f16ad008e0058009000e047c0a680311752031c01c81210756008c016802f15ca032c10c803302162bc45b682010722)) (q (ReplayFast.packedGroup 3 0x14000816b003e0cfc27e4005813e071c0908037000a09dc0e5401580921bfa009c00b090a11fc0a1800700060a7c26a84df00260784075811f10060a340254013829a303407540118006001c005829f09be01bc075400b800606fc005853d16720302005c1bf000e06ec29f800b00722fa2005c00700062c840df81210191001e00181bf001600a40038013046a14f2003c14300160534606800b0052000c0fe811d090a11fc0908007032e025401b8b1304ee072c0108105054d002e0df800300160a7c011400b837e000c00b8060801311b40ab4007800e000c0a6801b022e053405280ad001600fc03040078006) (q (ReplayFast.packedGroup 2 0x40018097037e12240e2804f01cd0006003800b037600042da800f029a303c0a1800d018a136c5938abd038e111426a814d0092002400281b30dfd00160ca86ff051a026a000c003000e002c14f84df029a006c0dd800101be03aa000c007029a0044009800b00060a7c26a84db09be06ec00a81c702de) (ReplayFast.packedGroup 0 0x22e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18893 : (runProg 6 (evenMask 217) (s18893,get4 s18893 0) p18893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h47 h60 h64 h76 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5762 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1321,(R (R Z6868 u64 64) u108 108),Z1321,Z1321⟩,⟨(R u47 (R u45 Z2396 45) 47),Z7835,(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3763⟩,⟨⟨(R Z190 u84 84),(R Z6100 u64 64),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1555 29),(R Z7220 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2660 120),Z4336⟩,⟨⟨(R Z533 u12 12),Z6410,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1831,(R (R Z7515 u92 92) u108 108),Z1831,Z1831⟩,(R u124 Z2983 124),(R Z4802 u8 8)⟩,⟨⟨Z988,Z6608,Z988,Z988⟩,⟨(R u109 Z2110 109),(R Z7695 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3317,Z5221⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5958,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,(R Z6982 u92 92),Z1368,Z1368⟩,(R u113 Z2506 113),Z3843⟩,⟨⟨Z292,Z6154,Z292,Z292⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7272 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2763 120),Z4434⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6448 u64 64),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1860,Z7536,Z1860,Z1860⟩,(R u124 Z3034 124),(R Z4831 u8 8)⟩,⟨⟨(R u20 Z1005 20),Z6668,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z2183 u108 108),(R (R Z7716 u92 92) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3382,(R Z5291 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6004 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1484 93),(R Z7084 u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2549 113),(R Z4002 u8 8)⟩,⟨⟨Z343,Z6240,Z343,Z343⟩,⟨Z1759,(R Z7325 u108 108),Z1759,Z1759⟩,(R u120 Z2815 120),Z4568⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z6528 u92 92),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1946 u37 37) u46 46),(R Z7578 u92 92),(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4862 u8 8)⟩,⟨⟨Z1140,Z6774,Z1140,Z1140⟩,⟨(R (R Z2240 u108 108) u111 111),Z7743,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3501,Z5480⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1503 29),Z7131,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2588 49),Z4196⟩,⟨⟨Z406,Z6366,Z406,Z406⟩,⟨(R Z1814 u103 103),(R (R Z7382 u64 64) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R Z2888 u88 88) 120),Z4702⟩,⟨⟨(R u20 Z894 20),(R Z6566 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1984,(R Z7611 u64 64),Z1984,Z1984⟩,(R Z3260 u111 111),(R Z4888 u8 8)⟩,⟨⟨(R Z1197 u88 88),Z6840,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2325 109),(R Z7776 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3645,Z5598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5781,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1330,(R Z6877 u64 64),Z1330,Z1330⟩,(R u47 Z2440 47),Z3797⟩,⟨⟨(R u65 Z227 65),Z6120,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1581 93),(R Z7240 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u120 Z2671 120) 124),Z4352⟩,⟨⟨(R u76 Z542 76),Z6418,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1835,(R Z7520 u92 92),Z1835,Z1835⟩,(R u124 Z2987 124),(R Z4807 u8 8)⟩,⟨⟨(R u20 Z993 20),(R Z6628 u64 64),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z2122 109),(R Z7699 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3323,Z5242⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5976,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1404,Z6992,Z1404,Z1404⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z297,Z6180,Z297,Z297⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7282 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2771 120),Z4462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6500 u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1868 u108 108),Z7540,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3042,(R (R Z4841 u8 8) u103 103)⟩,⟨⟨(R u20 Z1009 20),Z6678,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2188 u108 108),(R Z7725 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3413,Z5422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6012,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1488 93),(R Z7088 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2553 113),(R (R Z4018 u8 8) u103 103)⟩,⟨⟨(R Z350 u103 103),(R Z6252 u92 92),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1763,(R (R Z7346 u92 92) u108 108),Z1763,Z1763⟩,(R u120 Z2822 120),Z4596⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z6536,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1962,(R Z7583 u92 92),Z1962,Z1962⟩,Z3158,(R (R Z4868 u8 8) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z6801,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2263 u60 60),(R Z7749 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3569,Z5502⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1508 29),Z7175,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2603 113),(R Z4223 u103 103)⟩,⟨⟨Z459,(R Z6376 u108 108),Z459,Z459⟩,⟨Z1819,Z7491,Z1819,Z1819⟩,(R u120 (R Z2892 u88 88) 120),(R (R Z4760 u8 8) u103 103)⟩,⟨⟨Z928,(R Z6574 u108 108),Z928,Z928⟩,⟨Z2031,(R (R Z7617 u64 64) u108 108),Z2031,Z2031⟩,(R u120 Z3292 120),(R Z4903 u8 8)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R Z6847 u64 64),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2357 109),Z7789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3675,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5823 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1353,Z6918,Z1353,Z1353⟩,(R u80 Z2481 80),Z3813⟩,⟨⟨Z267,Z6132,Z267,Z267⟩,⟨(R u93 Z1592 93),(R Z7245 u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2719 113),Z4386⟩,⟨⟨(R u76 Z547 76),Z6426,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1845,(R Z7524 u108 108),Z1845,Z1845⟩,Z2997,(R Z4816 u8 8)⟩,⟨⟨(R u20 Z997 20),(R Z6636 u108 108),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2152,(R (R Z7705 u92 92) u108 108),Z2152,Z2152⟩,Z3337,Z5263⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5988 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1409 u92 92),Z7001,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨Z315,Z6196,Z315,Z315⟩,⟨Z1733,Z7310,Z1733,Z1733⟩,(R u120 Z2775 120),Z4534⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z6508 u92 92) u108 108),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u109 Z1906 109),(R Z7549 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3080 124),(R Z4848 u8 8)⟩,⟨⟨(R u93 Z1082 93),(R Z6688 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2199,Z7733,Z2199,Z2199⟩,Z3427,Z5434⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6028 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1492 93),(R Z7100 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2557 113),(R Z4031 u8 8)⟩,⟨⟨(R u80 Z384 80),(R Z6268 u108 108),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1788,(R Z7355 u108 108),Z1788,Z1788⟩,(R u120 Z2869 120),(R Z4644 u103 103)⟩,⟨⟨(R u80 Z827 80),(R Z6544 u108 108),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1969,Z7591,Z1969,Z1969⟩,Z3205,(R Z4875 u8 8)⟩,⟨⟨(R u24 Z1154 24),Z6812,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7754,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3632,Z5542⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z6076 u108 108),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1528 93),(R Z7204 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113),Z4246⟩,⟨⟨(R u76 Z489 76),Z6384,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1823,Z7495,Z1823,Z1823⟩,Z2942,(R Z4772 u8 8)⟩,⟨⟨(R Z933 u84 84),Z6582,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z2053 u8 8) u56 56),Z7625,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u120 Z3298 120),(R Z5167 u103 103)⟩,⟨⟨(R u29 Z1255 29),Z6851,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2363 109),(R Z7797 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3713,Z5701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1357 u92 92),Z6951,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2496 49),Z3823⟩,⟨⟨Z283,Z6146,Z283,Z283⟩,⟨Z1604,Z7257,Z1604,Z1604⟩,Z2742,Z4402⟩,⟨⟨Z564,Z6434,Z564,Z564⟩,⟨Z1851,Z7531,Z1851,Z1851⟩,(R u124 Z3030 124),(R Z4821 u8 8)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6656,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2171,(R (R Z7711 u64 64) u92 92),Z2171,Z2171⟩,Z3355,Z5280⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5996,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1414,Z7029,Z1414,Z1414⟩,(R u49 Z2527 49),(R Z3990 u8 8)⟩,⟨⟨(R Z325 u8 8),Z6212,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1737,Z7314,Z1737,Z1737⟩,Z2785,(R Z4557 u103 103)⟩,⟨⟨(R u80 Z758 80),(R Z6516 u92 92),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1936,Z7553,Z1936,Z1936⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z4852 u8 8)⟩,⟨⟨(R u24 Z1107 24),Z6721,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2235,Z7737,Z2235,Z2235⟩,Z3454,Z5467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1496 93),(R (R Z7127 u64 64) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2577 49),Z4134⟩,⟨⟨Z392,Z6352,Z392,Z392⟩,⟨Z1800,Z7364,Z1800,Z1800⟩,(R u120 Z2877 120),Z4652⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6552,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1974,(R Z7604 u64 64),Z1974,Z1974⟩,Z3209,(R (R Z4881 u8 8) u103 103)⟩,⟨⟨Z1186,(R Z6833 u92 92),Z1186,Z1186⟩,⟨(R u109 Z2317 109),(R Z7769 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3639,(R Z5560 u103 103)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6084,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1533 93),(R Z7208 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2617 113),Z4318⟩,⟨⟨(R u76 Z501 76),(R Z6398 u64 64),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1827,(R Z7500 u64 64),Z1827,Z1827⟩,(R u124 Z2973 124),(R Z4778 u8 8)⟩,⟨⟨(R Z983 u84 84),(R Z6600 u64 64),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u120 Z2073 120),(R (R Z7690 u92 92) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z3305 120),Z5213⟩,⟨⟨(R u93 Z1292 93),Z6858,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u47 (R u45 Z2385 45) 47),(R Z7818 u108 108),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3730,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5768,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1322,Z6869,Z1322,Z1322⟩,⟨(R u47 (R u45 Z2397 45) 47),Z7844,(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3764⟩,⟨⟨Z194,Z6108,Z194,Z194⟩,⟨(R u29 Z1556 29),Z7221,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 Z2662 124),(R Z4338 u103 103)⟩,⟨⟨(R Z536 u12 12),Z6412,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1832,(R Z7516 u92 92),Z1832,Z1832⟩,(R u124 Z2984 124),(R Z4803 u8 8)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6610,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z2115 109),(R (R Z7696 u64 64) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3318,Z5223⟩⟩,⟨⟨⟨Z35,Z5962,Z35,Z35⟩,⟨Z1369,(R Z6984 u92 92),Z1369,Z1369⟩,(R u113 Z2507 113),Z3847⟩,⟨⟨Z294,Z6156,Z294,Z294⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7277 u64 64) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2764 120),(R Z4438 u103 103)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6494 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1863,Z7537,Z1863,Z1863⟩,(R u124 Z3035 124),(R Z4833 u8 8)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z6672 u64 64),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z2184 u108 108),(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3384,Z5298⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1485 93),Z7085,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2550 113),(R Z4006 u8 8)⟩,⟨⟨Z347,Z6242,Z347,Z347⟩,⟨Z1760,Z7326,Z1760,Z1760⟩,(R u120 Z2817 120),Z4572⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z6530 u64 64) u92 92),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1951,(R Z7579 u92 92),Z1951,Z1951⟩,(R u109 (R u93 Z3147 93) 109),(R Z4863 u8 8)⟩,⟨⟨(R Z1142 u88 88),Z6793,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2241 u111 111),Z7744,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3505,(R Z5482 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6058 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1504 29),(R Z7152 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2589 49),Z4202⟩,⟨⟨(R u1 Z408 1),Z6368,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1815,Z7383,Z1815,Z1815⟩,(R u120 (R Z2889 u88 88) 120),Z4730⟩,⟨⟨Z908,(R Z6568 u64 64),Z908,Z908⟩,⟨Z1987,(R Z7612 u108 108),Z1987,Z1987⟩,(R Z3261 u111 111),(R Z4889 u8 8)⟩,⟨⟨(R Z1198 u88 88),(R Z6841 u108 108),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2326 109),(R Z7777 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3647,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,(R Z6880 u64 64),Z1341,Z1341⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3799⟩,⟨⟨(R u65 Z233 65),(R Z6126 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1583 93),(R (R Z7241 u92 92) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2682 49),Z4366⟩,⟨⟨(R u76 Z543 76),Z6420,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1836,(R (R Z7521 u64 64) u92 92),Z1836,Z1836⟩,(R u124 Z2988 124),(R Z4808 u8 8)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z6630 u108 108),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z2136,(R Z7700 u92 92),Z2136,Z2136⟩,Z3324,Z5245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5978,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1406,Z6993,Z1406,Z1406⟩,(R u113 Z2513 113),Z3868⟩,⟨⟨Z299,Z6182,Z299,Z299⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7285,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2772 120),Z4466⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6502 u92 92),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1869 u108 108),(R Z7546 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3044,(R Z4842 u8 8)⟩,⟨⟨(R u93 Z1070 93),Z6680,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,(R (R Z7726 u64 64) u92 92),Z2189,Z2189⟩,Z3417,(R Z5423 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6014,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1489 93),Z7089,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2554 113),(R (R Z4019 u8 8) u103 103)⟩,⟨⟨(R Z351 u103 103),Z6256,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1765,(R Z7347 u92 92),Z1765,Z1765⟩,(R Z2839 u103 103),(R Z4627 u103 103)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z6538,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1963,(R Z7585 u92 92),Z1963,Z1963⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4870 u8 8)⟩,⟨⟨Z1146,(R Z6805 u64 64),Z1146,Z1146⟩,⟨(R Z2264 u12 12),(R Z7750 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3613,(R Z5524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6066,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1509 29),(R Z7177 u92 92),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2604 113),Z4226⟩,⟨⟨Z478,Z6378,Z478,Z478⟩,⟨Z1820,Z7492,Z1820,Z1820⟩,Z2893,(R Z4761 u8 8)⟩,⟨⟨(R Z930 u84 84),(R Z6576 u108 108),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2032,Z7618,Z2032,Z2032⟩,(R u124 (R u120 Z3295 120) 124),Z5062⟩,⟨⟨(R u24 Z1203 24),Z6848,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2358 109),(R Z7790 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3689,Z5667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5830 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1354 u92 92),Z6946,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R Z2482 u108 108) u111 111),Z3814⟩,⟨⟨(R Z270 u8 8),Z6134,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1593 93),(R (R Z7247 u64 64) u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2726 113),Z4388⟩,⟨⟨(R u76 Z548 76),Z6428,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1847,Z7525,Z1847,Z1847⟩,(R u124 Z3026 124),(R Z4817 u8 8)⟩,⟨⟨(R u20 Z998 20),(R (R Z6650 u64 64) u108 108),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2156,(R Z7706 u92 92),Z2156,Z2156⟩,Z3339,(R Z5269 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1410 u92 92),(R Z7008 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2522,(R Z3978 u8 8)⟩,⟨⟨Z320,Z6198,Z320,Z320⟩,⟨Z1734,Z7311,Z1734,Z1734⟩,(R u120 Z2776 120),Z4550⟩,⟨⟨Z722,(R Z6510 u92 92),Z722,Z722⟩,⟨(R u109 Z1917 109),(R Z7550 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3083 124),(R Z4849 u8 8)⟩,⟨⟨(R u93 Z1083 93),Z6690,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2209,(R Z7734 u108 108),Z2209,Z2209⟩,Z3428,Z5436⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6030,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1493 93),(R Z7106 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2558 113),(R Z4032 u8 8)⟩,⟨⟨Z386,Z6272,Z386,Z386⟩,⟨Z1789,Z7356,Z1789,Z1789⟩,(R u120 Z2871 120),(R Z4647 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1971,(R Z7596 u64 64),Z1971,Z1971⟩,Z3206,(R (R Z4876 u8 8) u103 103)⟩,⟨⟨(R u24 Z1155 24),Z6813,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2314 109),(R Z7758 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633,(R Z5543 u103 103)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z6078,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1529 93),Z7205,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2614 113),Z4250⟩,⟨⟨(R u76 Z496 76),Z6386,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1824,Z7496,Z1824,Z1824⟩,Z2946,(R Z4774 u8 8)⟩,⟨⟨Z934,Z6584,Z934,Z934⟩,⟨(R u120 Z2068 120),(R Z7629 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 (R u120 Z3301 120) 124),(R Z5171 u103 103)⟩,⟨⟨(R u93 Z1281 93),(R Z6855 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2381,(R Z7798 u108 108),Z2381,Z2381⟩,Z3725,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1358,(R Z6952 u108 108),Z1358,Z1358⟩,(R u49 Z2498 49),Z3824⟩,⟨⟨Z287,Z6148,Z287,Z287⟩,⟨(R (R Z1629 u16 16) u64 64),Z7259,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2754,Z4414⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6436,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1854,(R Z7532 u108 108),Z1854,Z1854⟩,(R u124 Z3031 124),(R Z4826 u8 8)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6658,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z2179,(R (R Z7712 u92 92) u108 108),Z2179,Z2179⟩,Z3359,(R Z5285 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5998,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1415 20),Z7039,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2528 49),(R Z3992 u8 8)⟩,⟨⟨Z329,Z6214,Z329,Z329⟩,⟨Z1750,Z7318,Z1750,Z1750⟩,Z2787,(R Z4559 u103 103)⟩,⟨⟨(R Z776 u111 111),(R Z6518 u92 92),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1937,Z7554,Z1937,Z1937⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z4854 u8 8)⟩,⟨⟨(R u24 Z1108 24),Z6722,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7740 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3455,(R Z5473 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1497 93),Z7128,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2578 49),Z4170⟩,⟨⟨(R u80 Z394 80),(R Z6358 u92 92),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1811,(R Z7376 u64 64),Z1811,Z1811⟩,(R u120 Z2878 120),Z4654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6554,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,(R Z7605 u108 108),Z1975,Z1975⟩,Z3242,(R (R Z4882 u8 8) u103 103)⟩,⟨⟨Z1193,(R Z6834 u92 92),Z1193,Z1193⟩,⟨(R u109 Z2322 109),Z7770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641,Z5579⟩⟩,⟨⟨⟨Z180,Z6086,Z180,Z180⟩,⟨(R u93 Z1534 93),Z7209,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2628,Z4326⟩,⟨⟨Z510,(R Z6400 u64 64),Z510,Z510⟩,⟨Z1828,(R Z7512 u92 92),Z1828,Z1828⟩,(R u124 Z2975 124),(R Z4779 u8 8)⟩,⟨⟨(R Z984 u84 84),(R Z6602 u108 108),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u120 Z2075 120),(R Z7691 u92 92),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3306,(R Z5214 u103 103)⟩,⟨⟨(R u93 Z1293 93),(R Z6862 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R (R Z7822 u64 64) u108 108),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3732,Z5746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1323,(R Z6873 u64 64),Z1323,Z1323⟩,(R u47 (R u45 Z2398 45) 47),Z3765⟩,⟨⟨(R u1 Z195 1),Z6114,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1557 29),(R Z7238 u92 92),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 (R u120 Z2665 120) 124),(R Z4340 u103 103)⟩,⟨⟨Z538,Z6414,Z538,Z538⟩,⟨Z1833,(R Z7517 u92 92),Z1833,Z1833⟩,(R u124 Z2985 124),(R Z4804 u8 8)⟩,⟨⟨(R u20 Z991 20),Z6614,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z2116 109),(R Z7697 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3319,(R Z5227 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5966,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,(R Z6987 u92 92),Z1370,Z1370⟩,(R u113 Z2509 113),Z3854⟩,⟨⟨Z295,Z6164,Z295,Z295⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2769,Z4446⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6496 u92 92),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1865 u108 108),(R Z7538 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3037,(R Z4838 u8 8)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6674,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R Z2185 u108 108),(R Z7720 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385,Z5302⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6008,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1486 93),Z7086,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2551 113),(R Z4012 u8 8)⟩,⟨⟨(R Z348 u103 103),Z6244,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1761,Z7327,Z1761,Z1761⟩,(R u120 Z2818 120),(R Z4590 u103 103)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z6532 u64 64) u92 92),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1956,(R (R Z7581 u92 92) u108 108),Z1956,Z1956⟩,(R u109 (R u93 Z3150 93) 109),(R Z4866 u8 8)⟩,⟨⟨(R Z1143 u88 88),(R Z6795 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2244,(R Z7747 u64 64),Z2244,Z2244⟩,Z3506,(R Z5483 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6060 u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1506 29),(R Z7154 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2591 49),Z4210⟩,⟨⟨(R u65 Z440 65),Z6370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1817 u103 103),Z7390,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R Z2890 u88 88) 120),(R Z4756 u8 8)⟩,⟨⟨Z926,Z6570,Z926,Z926⟩,⟨Z1996,(R Z7613 u108 108),Z1996,Z1996⟩,(R Z3263 u111 111),(R Z4896 u8 8)⟩,⟨⟨(R Z1199 u88 88),Z6842,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7781 u64 64) u108 108),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3649,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1342,(R Z6882 u64 64),Z1342,Z1342⟩,(R u80 Z2476 80),Z3810⟩,⟨⟨Z244,(R Z6128 u92 92),Z244,Z244⟩,⟨(R u93 Z1590 93),(R Z7242 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),Z4374⟩,⟨⟨(R u76 Z544 76),(R Z6422 u108 108),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1837,Z7522,Z1837,Z1837⟩,Z2990,(R Z4814 u8 8)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z6632 u108 108),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z2150,(R Z7702 u92 92),Z2150,Z2150⟩,Z3325,Z5256⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1407 u92 92),(R Z6994 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2514 113),Z3874⟩,⟨⟨Z300,(R Z6190 u92 92),Z300,Z300⟩,⟨Z1712,Z7307,Z1712,Z1712⟩,(R u120 Z2773 120),Z4506⟩,⟨⟨Z671,(R Z6504 u92 92),Z671,Z671⟩,⟨(R Z1870 u108 108),(R Z7547 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3051,(R Z4843 u8 8)⟩,⟨⟨(R u93 Z1076 93),Z6682,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2197,(R (R Z7729 u64 64) u92 92),Z2197,Z2197⟩,Z3422,Z5426⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6016,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1490 93),Z7091,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2555 113),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨(R Z352 u103 103),Z6260,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1770,(R Z7350 u92 92),Z1770,Z1770⟩,(R u120 Z2867 120),(R Z4628 u103 103)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6540,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1966,(R (R Z7587 u64 64) u92 92),Z1966,Z1966⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4871 u8 8)⟩,⟨⟨(R Z1147 u88 88),(R Z6807 u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7752 u108 108),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3615,Z5526⟩⟩,⟨⟨⟨Z139,Z6070,Z139,Z139⟩,⟨(R u29 Z1510 29),Z7182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2605 113),Z4234⟩,⟨⟨(R Z483 u12 12),Z6380,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1821,Z7493,Z1821,Z1821⟩,(R u113 Z2921 113),(R Z4763 u8 8)⟩,⟨⟨(R Z931 u84 84),Z6578,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2035,Z7620,Z2035,Z2035⟩,(R u124 Z3296 124),Z5093⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),(R Z6849 u108 108),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2360 109),(R Z7793 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3690,(R Z5682 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5831 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1355 u92 92),Z6949,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2490 49),Z3816⟩,⟨⟨Z277,Z6136,Z277,Z277⟩,⟨(R u93 Z1594 93),(R Z7250 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2731,(R Z4390 u103 103)⟩,⟨⟨Z554,Z6430,Z554,Z554⟩,⟨Z1848,Z7527,Z1848,Z1848⟩,(R u124 Z3028 124),(R (R Z4818 u8 8) u103 103)⟩,⟨⟨(R u20 Z999 20),(R (R Z6652 u64 64) u108 108),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z2161 u41 41) u46 46),(R Z7707 u92 92),(R (R Z2161 u41 41) u46 46),(R (R Z2161 u41 41) u46 46)⟩,Z3351,Z5272⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5992,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1411 u92 92),(R Z7009 u108 108),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2523 49),(R Z3982 u8 8)⟩,⟨⟨(R Z321 u8 8),(R Z6206 u108 108),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1735,Z7312,Z1735,Z1735⟩,Z2778,Z4553⟩,⟨⟨Z724,(R Z6512 u92 92),Z724,Z724⟩,⟨(R Z1920 u103 103),(R (R Z7551 u64 64) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3089 124),(R Z4850 u8 8)⟩,⟨⟨(R u93 Z1088 93),Z6694,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2229,Z7735,Z2229,Z2229⟩,Z3430,Z5464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6032,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1494 93),(R Z7118 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,(R Z4046 u8 8)⟩,⟨⟨(R u80 Z388 80),Z6274,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1791,(R Z7361 u64 64),Z1791,Z1791⟩,(R u120 Z2872 120),(R Z4648 u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1972,(R Z7598 u108 108),Z1972,Z1972⟩,Z3207,(R (R Z4877 u8 8) u103 103)⟩,⟨⟨(R u24 Z1158 24),(R Z6817 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2315 109),Z7761,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635,Z5545⟩⟩,⟨⟨⟨Z174,Z6080,Z174,Z174⟩,⟨(R u93 Z1530 93),Z7206,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2615 113),Z4314⟩,⟨⟨(R u76 Z497 76),Z6392,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1825,Z7498,Z1825,Z1825⟩,Z2965,(R Z4775 u8 8)⟩,⟨⟨Z936,Z6588,Z936,Z936⟩,⟨(R u120 Z2070 120),(R Z7688 u92 92),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3302 124),Z5185⟩,⟨⟨(R u93 Z1286 93),(R Z6856 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u47 (R u45 Z2383 45) 47),(R (R Z7802 u64 64) u108 108),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3726,Z5718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1359 u92 92),Z6953,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2499 49),Z3825⟩,⟨⟨Z289,Z6150,Z289,Z289⟩,⟨(R u80 Z1648 80),(R Z7264 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2757 u56 56),Z4422⟩,⟨⟨(R u76 Z593 76),Z6440,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1856,Z7533,Z1856,Z1856⟩,(R u124 Z3032 124),(R Z4827 u8 8)⟩,⟨⟨(R u20 Z1003 20),Z6660,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2180,(R (R Z7713 u92 92) u108 108),Z2180,Z2180⟩,Z3373,(R Z5286 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6000,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1418 20),Z7054,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2530 49),(R Z3994 u8 8)⟩,⟨⟨Z334,Z6216,Z334,Z334⟩,⟨Z1753,(R Z7319 u64 64),Z1753,Z1753⟩,Z2807,(R Z4560 u103 103)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z6520 u92 92),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1940,Z7555,Z1940,Z1940⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z4859 u8 8)⟩,⟨⟨(R u24 Z1111 24),(R Z6724 u108 108),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7741 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3456,Z5474⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1499 93),Z7129,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2579 49),Z4186⟩,⟨⟨(R u80 Z397 80),(R Z6360 u92 92),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1812 u103 103),(R Z7377 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2880 120),Z4666⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,Z7606,Z1976,Z1976⟩,(R Z3258 u111 111),(R Z4884 u8 8)⟩,⟨⟨(R Z1195 u88 88),(R (R Z6838 u64 64) u92 92),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2323 109),Z7771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3642,Z5591⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6088,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1535 93),(R Z7216 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2649 u56 56) u60 60),Z4333⟩,⟨⟨Z512,(R Z6406 u92 92),Z512,Z512⟩,⟨Z1829,(R Z7513 u92 92),Z1829,Z1829⟩,(R u124 Z2976 124),(R Z4783 u8 8)⟩,⟨⟨(R Z985 u84 84),(R Z6604 u108 108),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u120 Z2076 120),(R Z7692 u92 92),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 (R u120 Z3307 120) 124),Z5216⟩,⟨⟨Z1304,(R Z6863 u108 108),Z1304,Z1304⟩,⟨(R u47 (R u45 Z2393 45) 47),(R Z7825 u108 108),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3756,(R Z5753 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1327,Z6876,Z1327,Z1327⟩,Z2435,Z3794⟩,⟨⟨(R u65 Z221 65),Z6118,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1580 93),(R Z7239 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u120 Z2666 120),Z4348⟩,⟨⟨(R u76 Z539 76),Z6416,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1834,(R Z7519 u92 92),Z1834,Z1834⟩,(R u124 Z2986 124),(R (R Z4805 u8 8) u103 103)⟩,⟨⟨(R u20 Z992 20),(R Z6626 u64 64),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z2121 109),(R (R Z7698 u92 92) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3320,Z5235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5974,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,(R (R Z6991 u64 64) u92 92),Z1380,Z1380⟩,(R u113 Z2510 113),Z3861⟩,⟨⟨Z296,(R Z6168 u64 64),Z296,Z296⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2770,Z4450⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6498 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1866 u108 108),(R Z7539 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3041,(R Z4839 u8 8)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6676,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z2186 u108 108),(R (R Z7722 u64 64) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3390,Z5306⟩⟩,⟨⟨⟨Z88,Z6010,Z88,Z88⟩,⟨(R u93 Z1487 93),Z7087,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2552 113),(R Z4016 u8 8)⟩,⟨⟨(R Z349 u103 103),(R Z6250 u92 92),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1762,(R Z7343 u92 92),Z1762,Z1762⟩,(R u120 Z2820 120),(R Z4592 u103 103)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z6534,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1957,(R Z7582 u92 92),Z1957,Z1957⟩,(R u109 (R u93 Z3151 93) 109),(R Z4867 u8 8)⟩,⟨⟨(R Z1144 u88 88),Z6798,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2253,(R Z7748 u108 108),Z2253,Z2253⟩,Z3566,Z5501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1507 29),Z7165,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2602 113),Z4216⟩,⟨⟨Z455,(R Z6374 u108 108),Z455,Z455⟩,⟨Z1818,(R Z7490 u92 92),Z1818,Z1818⟩,(R u120 (R Z2891 u88 88) 120),(R Z4758 u8 8)⟩,⟨⟨Z927,Z6572,Z927,Z927⟩,⟨Z2030,(R Z7614 u108 108),Z2030,Z2030⟩,(R u124 Z3291 124),(R Z4897 u8 8)⟩,⟨⟨Z1200,Z6843,Z1200,Z1200⟩,⟨(R u109 Z2356 109),(R Z7786 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3651,Z5646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1350,Z6887,Z1350,Z1350⟩,(R u80 Z2477 80),Z3811⟩,⟨⟨Z247,Z6130,Z247,Z247⟩,⟨(R u93 Z1591 93),(R Z7243 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2713 113),Z4382⟩,⟨⟨(R u76 Z545 76),(R Z6424 u108 108),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1838,Z7523,Z1838,Z1838⟩,Z2991,(R Z4815 u8 8)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z6634 u108 108),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2151,(R (R Z7704 u64 64) u92 92),Z2151,Z2151⟩,Z3327,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5986 u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1408 u92 92),(R Z7000 u64 64),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2516 113),Z3875⟩,⟨⟨Z314,(R Z6192 u92 92),Z314,Z314⟩,⟨Z1723,(R Z7309 u92 92),Z1723,Z1723⟩,(R u120 Z2774 120),Z4510⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z6506 u92 92) u108 108),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u109 Z1905 109),(R Z7548 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3079 124),(R Z4844 u8 8)⟩,⟨⟨(R u93 Z1077 93),Z6684,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2198,(R (R Z7731 u64 64) u92 92),Z2198,Z2198⟩,Z3424,Z5433⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6026 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1491 93),Z7093,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2556 113),(R Z4022 u8 8)⟩,⟨⟨Z380,(R Z6266 u108 108),Z380,Z380⟩,⟨Z1787,(R (R Z7352 u64 64) u92 92),Z1787,Z1787⟩,(R u120 Z2868 120),(R Z4631 u103 103)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6542 u108 108),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1967,(R Z7590 u108 108),Z1967,Z1967⟩,Z3202,(R Z4874 u8 8)⟩,⟨⟨Z1148,Z6808,Z1148,Z1148⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7753 u64 64) u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3619,Z5531⟩⟩,⟨⟨⟨Z141,(R Z6074 u108 108),Z141,Z141⟩,⟨(R u93 Z1527 93),Z7202,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2612 113),Z4235⟩,⟨⟨(R u76 Z488 76),Z6382,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1822,(R Z7494 u108 108),Z1822,Z1822⟩,(R u113 Z2933 113),(R Z4767 u8 8)⟩,⟨⟨(R Z932 u84 84),Z6580,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2041,(R Z7622 u64 64),Z2041,Z2041⟩,(R u124 Z3297 124),(R Z5107 u103 103)⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),Z6850,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2361 109),(R Z7795 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3691,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1356 u92 92),Z6950,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2495 49),Z3821⟩,⟨⟨Z281,Z6138,Z281,Z281⟩,⟨(R u93 Z1595 93),Z7251,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2734,(R Z4392 u103 103)⟩,⟨⟨Z557,Z6432,Z557,Z557⟩,⟨Z1850,(R Z7530 u64 64),Z1850,Z1850⟩,(R u124 Z3029 124),(R Z4820 u8 8)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6654,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z2170,(R Z7709 u92 92),Z2170,Z2170⟩,Z3352,(R Z5277 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1412,(R Z7017 u108 108),Z1412,Z1412⟩,(R u49 Z2525 49),(R Z3983 u8 8)⟩,⟨⟨(R Z323 u8 8),Z6210,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1736,(R Z7313 u108 108),Z1736,Z1736⟩,Z2780,Z4556⟩,⟨⟨(R u80 Z755 80),(R Z6514 u92 92),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1924,Z7552,Z1924,Z1924⟩,(R u124 (R Z3099 u108 108) 124),(R (R Z4851 u8 8) u103 103)⟩,⟨⟨Z1095,(R Z6700 u64 64),Z1095,Z1095⟩,⟨Z2230,Z7736,Z2230,Z2230⟩,Z3452,(R Z5465 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6034,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1495 93),(R (R Z7121 u92 92) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2576 49),Z4122⟩,⟨⟨(R u80 Z390 80),Z6350,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1799,(R Z7363 u108 108),Z1799,Z1799⟩,(R u120 Z2874 120),Z4650⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,Z7599,Z1973,Z1973⟩,Z3208,(R (R Z4878 u8 8) u103 103)⟩,⟨⟨Z1167,(R Z6829 u92 92),Z1167,Z1167⟩,⟨(R u109 Z2316 109),(R Z7762 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3637,(R Z5551 u103 103)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z6082,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1531 93),Z7207,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2616 113),Z4316⟩,⟨⟨(R u76 Z499 76),Z6396,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1826,Z7499,Z1826,Z1826⟩,(R Z2970 u60 60),(R (R Z4776 u8 8) u103 103)⟩,⟨⟨Z962,Z6596,Z962,Z962⟩,⟨(R u120 Z2072 120),(R Z7689 u92 92),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u120 Z3304 120),Z5186⟩,⟨⟨(R u93 Z1287 93),Z6857,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u47 (R u45 Z2384 45) 47),Z7810,(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3729,(R Z5727 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5954,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,Z6963,Z1360,Z1360⟩,(R u49 Z2505 49),Z3830⟩,⟨⟨Z290,Z6152,Z290,Z290⟩,⟨(R (R Z1654 u88 88) u92 92),Z7266,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u120 Z2762 120),Z4426⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6444,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1857,Z7535,Z1857,Z1857⟩,(R u124 Z3033 124),(R (R Z4830 u8 8) u103 103)⟩,⟨⟨(R u20 Z1004 20),Z6664,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2182,(R (R Z7714 u92 92) u108 108),Z2182,Z2182⟩,Z3375,(R Z5287 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6002 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1424 20),Z7082,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u49 Z2532 49),(R Z3998 u8 8)⟩,⟨⟨Z340,Z6224,Z340,Z340⟩,⟨Z1755,(R Z7321 u92 92),Z1755,Z1755⟩,(R Z2810 u56 56),Z4561⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z6524 u92 92),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1943,Z7559,Z1943,Z1943⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z4860 u8 8) u103 103)⟩,⟨⟨Z1114,(R Z6730 u64 64),Z1114,Z1114⟩,⟨(R (R Z2238 u108 108) u111 111),Z7742,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3495,Z5479⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6050,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1501 29),(R Z7130 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2587 49),Z4194⟩,⟨⟨(R Z402 u88 88),Z6362,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1813 u103 103),(R Z7381 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2883 120),Z4686⟩,⟨⟨Z883,Z6560,Z883,Z883⟩,⟨Z1983,Z7607,Z1983,Z1983⟩,Z3259,(R Z4887 u8 8)⟩,⟨⟨(R Z1196 u88 88),Z6839,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2324 109),(R Z7775 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644,Z5592⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6092,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1554 29),Z7217,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u124 (R u120 Z2659 120) 124),Z4334⟩,⟨⟨Z531,(R Z6408 u92 92),Z531,Z531⟩,⟨Z1830,(R Z7514 u92 92),Z1830,Z1830⟩,Z2979,(R Z4799 u8 8)⟩,⟨⟨(R Z986 u84 84),Z6606,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2078 u103 103),(R Z7693 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 (R u120 Z3308 120) 124),Z5217⟩,⟨⟨Z1307,(R Z6864 u108 108),Z1307,Z1307⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z7826 u64 64) u108 108),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3759,Z5755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18893 ok18893)
