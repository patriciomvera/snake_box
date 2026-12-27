import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 7379382255796850196496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515577) (lf 1008900880974053420) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635))) (node (node (lf 40134926016521) (lf 3342697) (lf 40134926016521) (lf 40134926016521)) (node (lf 10846892702916925472774) (lf 7896107262643771342864) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4362592303) (lf 109956800544840) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 135255768875116) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 756694358065217564) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 15973179502) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 1153040265016705092) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 94568939356204) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751733905) (lf 100066162016286) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510157841) (lf 11812306956) (lf 6510157841) (lf 6510157841)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 121506572181645) (lf 6346391609265000529936) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416639129) (lf 900815588086579246) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 127554489745446) (lf 1843421) (lf 1843421))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 8264843990133075312664) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 828747552714588168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1153012775078117412) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 89620667334684) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511141) (lf 819754098697338908) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 1098986071620747332) (lf 57729259970569) (lf 57729259970569)) (lf 16577880279)) (node (node (lf 118207768879251) (lf 864790088998453300) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 783718699776720936) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 140749300662284) (lf 65426915254343) (lf 65426915254343)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 819749699845455888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 8265006135112823734324) (lf 516147) (lf 516147)) (node (lf 942181) (lf 107764488110136) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 900799095143686160) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 7379508360984463310872) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 972862741193359374) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 9002902910864219226148) (lf 15638257865) (lf 15638257865))) (node (node (lf 792713258540826760) (lf 878307491057238046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142112669538808283150) (lf 900805692481929244) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 972888033719779464) (lf 101164197019656) (lf 972888033719779464) (lf 972888033719779464)) (lf 17248985321)) (node (node (lf 7896026205551489900690) (lf 123158390030432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 7896107275837910876200) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 8707601871202370748430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473689))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 810727102864588816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 1008916279908368456) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 17181474884) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 810737553325326360) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104984289417) (lf 8265042148516679974936) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026930679425286276) (lf 1107970730551590934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 140750643134532) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 100066833752104) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 6789149491433807593480) (lf 13624729743) (lf 13624729743)) (lf 140753864851676)) (node (node (lf 10330573011789929414664) (lf 117660831105100) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669491) (lf 864791195556511788) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210304249880) (lf 8707601874500905631764) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 1138821) (lf 1138821)) (node (lf 221203) (lf 8264825971336519286800) (lf 221203) (lf 221203)) (node (lf 35737953443865) (lf 810743595539005486) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 108862657576996) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 1008885487811264528) (lf 100617059377319) (lf 100617059377319)) (node (lf 516143) (lf 1008916274136907848) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 17181818990) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 810737553593761820) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 59927477723173) (lf 7084324429206577840156) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 2097307) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724904574675183108148) (lf 1153055659521900632) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 810731505810817156) (lf 1008913530458210348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446912544912) (lf 864777995511398430) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 127552744914956) (lf 5839167571) (lf 5839167571)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 7084261372214724771856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101716973658265) (lf 1008901980485681198) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843423) (lf 135251071254566) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 8264852997332330070040) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691389105) (lf 1098963530357309448) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 7231952429390097743908) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 1008892084880695324) (lf 11745353871) (lf 11745353871)) (node (lf 130304812916909) (lf 8264952078723155656732) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745161) (lf 140750776483867) (lf 57730333745161) (lf 57730333745161)) (lf 16577650871)) (node (node (lf 100615582834823) (lf 98966985932852) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987412517) (lf 810740297004122152) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713788998) (lf 91268994875406) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 7895981161854204739600) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 8265042163909842763828) (lf 1564861) (lf 1564861)) (node (lf 942187) (lf 129754720993336) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 79170474893328) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 900819991233363992) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 10403086356) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1153040262869221412) (lf 15638012073) (lf 15638012073))) (node (node (lf 96766755192968) (lf 86867056287774) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318524510375) (lf 963856087936237596) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874296242312) (lf 127552476479496) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16443580601)) (node (node (lf 1253401) (lf 105558753960000) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 963862685006069800) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 90169885884436) (lf 48934106603593) (lf 48934106603593)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3539291) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 900819990696493072) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 123157516910676) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 135253218738246) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 864780748853870616) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 963853888913047576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027664485213765386246) (lf 1441819) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911023) (lf 140751985311832) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 900827139132686376) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 8264916051025648255006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783528134) (lf 8560117987306438590472) (lf 130856783528134) (lf 130856783528134)) (lf 134156258083004)) (node (node (lf 119307280507029) (lf 123158389325900) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 963870387358842924) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 11812388886) (lf 119311441666201) (lf 119311441666201)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 6641530507245635469328) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 100067235758126) (lf 101717107974313) (lf 101717107974313)) (node (lf 999920077649821850) (lf 130852890460196) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 5829873772398985314328) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 1008923970718318668) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 792724804888477732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 100066027659292) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532857727317475340) (lf 8264916049926136627228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 1044925283906158628) (lf 57730333745223) (lf 57730333745223)) (lf 16443662517)) (node (node (lf 17044108140563) (lf 95668450983982) (lf 17044108140563) (lf 17044108140563)) (node (lf 3557187603) (lf 86867056361502) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 135249326424076) (lf 64327403610181) (lf 64327403610181)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 1288046537603203086) (lf 8264852992934283558928) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953526441) (lf 864791196093382708) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 13288996934) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 8264898033328603856920) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197695665) (lf 972862741059141644) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577847527) (lf 1153022670682914852) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973581) (lf 774708756708950046) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 100066027798556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 1108013062084804712) (lf 128107668906183) (lf 128107668906183)) (lf 16577896665)) (node (node (lf 118208171532435) (lf 1008913530995081268) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 100066833039400) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 130851414065166) (lf 122610110881991) (lf 122610110881991)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 7084333429808762830864) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 1008905279020630068) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 17181376568) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 1008885487811190800) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716705222821) (lf 7379562404179991855128) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042086981) (lf 1098963531162615828) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726059) (lf 140749300875302) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 1008893184392323102) (lf 3422724115) (lf 3422724115)) (node (lf 97318524477583) (lf 6420223629252828135454) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315497035) (lf 17180983304) (lf 7315497035) (lf 7315497035)) (lf 17248755897)) (node (node (lf 31337759301641) (lf 1008913531800387648) (lf 31337759301641) (lf 31337759301641)) (node (lf 6936804533563976614036) (lf 783720898799976492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 118757188632596) (lf 48934106505241) (lf 48934106505241)) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 1008906381753581584) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581245) (lf 7896107289032050409536) (lf 1581245) (lf 1581245)) (node (lf 7047258149) (lf 135254426697816) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 89620398899224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 6641539521041959993372) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 13154607172) (lf 14430052551) (lf 14430052551)) (node (lf 909417) (lf 7969876246530466807864) (lf 909417) (lf 909417))) (node (node (lf 83418980732527781374738436) (lf 1008898686447255592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 783713202218582046) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783495310) (lf 1153055654153191432) (lf 130856783495310) (lf 130856783495310)) (lf 25636487230)) (node (node (lf 101715094446217) (lf 123158389325908) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 864785692092792876) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 118757322850326) (lf 14564270233) (lf 14564270233)) (lf 3260711)))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606868) (lf 702640711807500304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719513) (lf 864786791067549742) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 11812519974) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3309943) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707362447522) (lf 7379400274593406222360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864796144030826654) (lf 698140414741495816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274567) (lf 7969741127546529169444) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671497359) (lf 864776894858919964) (lf 10671497359) (lf 10671497359)) (node (lf 97318390292621) (lf 783712102170083356) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 1044936279022436408) (lf 7047028805) (lf 7047028805)) (lf 2023543)) (node (node (lf 10256777027746147745798) (lf 1008901980485607470) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16308936883) (lf 8265105202209998159902) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 8560027917512914272268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 7895963147455695224848) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 1008906384169500724) (lf 516157) (lf 516157)) (node (lf 140752589668572) (lf 15973351534) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1006739467) (lf 756694357259911184) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 8264916047727113371672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1153027620231151792) (lf 698139315632504846) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 8707745998485074772004) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 100066498166814) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 864776895462899740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 1153003977105915912) (lf 119310502109321) (lf 119310502109321)) (lf 17249001657)) (node (node (lf 118209782210711) (lf 12215148628) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 864783492532666408) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 7231862345302922264590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231))) (node (node (node (lf 1543626759) (lf 3211609) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 8264925050528321617936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 105565330767936) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547))) (node (node (lf 42334217674757) (lf 711652308504789016) (lf 42334217674757) (lf 42334217674757)) (node (lf 128105521160357) (lf 8265006119719660945432) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 882790749182656534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429720636300764741676) (lf 1153040263003439142) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 8264898036627138740254) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167947789) (lf 8560027915313891016712) (lf 5167947789) (lf 5167947789)) (lf 1153056760108089528)) (node (node (lf 48929945329673) (lf 1008916280780783688) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 135249863294996) (lf 53332287234073) (lf 53332287234073)) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 7896071233846752313360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 1008911876090331200) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 134155988795496) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523460) (lf 1008889885857701912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 14496784472) (lf 15503909063) (lf 15503909063)) (node (lf 7852679219) (lf 1153051259327840312) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 878300894926897196) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783057) (lf 7084360459103108497438) (lf 106114751783057) (lf 106114751783057)) (node (lf 794701) (lf 1153002877862707212) (lf 794701) (lf 794701)) (lf 17248821441)) (node (node (lf 972861642219094152) (lf 6420151563962208682000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 900814489111822380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 17181098006) (lf 680011) (lf 680011)) (lf 3375405))))) (node (node (node (node (node (lf 155659) (lf 3359023) (lf 155659) (lf 155659)) (node (lf 1269787) (lf 684626313297985552) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 1008900880974118956) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 11812503588) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 8265042144118633463824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 963880277192048712) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 17181802604) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 774708756574732316) (lf 25840603750411) (lf 25840603750411)) (node (lf 24741897609229) (lf 6420241642551826022428) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 16375832692) (lf 4899528773) (lf 4899528773)) (node (lf 1675403390463279188) (lf 1153051260133146692) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 6641530511650192507012) (lf 963864884028997667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 1008906382693105694) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 598033) (lf 101164465455116) (lf 598033) (lf 598033)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 6420178585559972954128) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703145) (lf 8265042160611307880494) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 129753513033766) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028284) (lf 882790748243132424) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 828759099465728036) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 85767544659996) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 7379508363183486566428) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 1107993270875504708) (lf 7047159881) (lf 7047159881)) (lf 16577880247)) (node (node (lf 87421443301511) (lf 900818892459933748) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579237) (lf 8264925063722461151272) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1153051256375050252) (lf 48934106488855) (lf 48934106488855)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 7379472327789397770256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516123) (lf 900818886621462580) (lf 516123) (lf 516123)) (node (lf 827427) (lf 108863999754296) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 89619861962768) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 810731500911099928) (lf 128104447402149) (lf 128104447402149)) (node (lf 614467) (lf 1044920335231418382) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 1153030367264423972) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724123619464) (lf 89620801486878) (lf 79724123619464) (lf 79724123619464)) (node (lf 11142328850567594852390) (lf 900805693018800156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 107761266884616) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17248985305)) (node (node (lf 7896026202252887867526) (lf 900825489529700416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 8265042157312772997160) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 9076536752677232869390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 99517413531813) (lf 810727103401459728) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 12214501452) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 118760544075846) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 810731500307120152) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160329) (lf 83568521478168) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026930679425286276) (lf 11006148635) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909419) (lf 1044953872617767000) (lf 909419) (lf 909419))) (node (node (lf 29139004497941) (lf 864783498371137576) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 7379472335485979164702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 8560036922513145774088) (lf 14966907023) (lf 14966907023)) (lf 140753864851644)) (node (node (lf 10330573028832560988180) (lf 123151745384483) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 900819992575541292) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 140749300727828) (lf 15101272279) (lf 15101272279)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 5829873768000938803216) (lf 1286299) (lf 1286299)) (node (lf 1405154423310975000) (lf 8264952088618760306734) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1728715) (lf 118758262374436) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 963849490866536464) (lf 96218610196615) (lf 96218610196615)) (node (lf 516127) (lf 8265105225299742343240) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 135256305746036) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 810733699330375708) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 747687708499165220) (lf 5973286983) (lf 5973286983)) (node (lf 13724904574675183108148) (lf 1153055660864077932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 810733704834072708) (lf 810743601377476654) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864788446912512144) (lf 8265006123018195828766) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16309215443) (lf 129751768203276) (lf 16309215443) (lf 16309215443)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 711647911062257680) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416622761) (lf 963865983540953134) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 17181229094) (lf 15101321375) (lf 15101321375))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 6641584554839210524696) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744817) (lf 1107970729612066824) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 1008892084880957468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577741) (lf 864791194482769948) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 1044953871208480856) (lf 119310502125765) (lf 119310502125765)) (lf 1112522164304265398)) (node (node (lf 118207768879239) (lf 98961684193332) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638464533) (lf 8264952085320225423400) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617969311018801217558) (lf 11812323342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 1548467) (lf 98961684267060) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 130854232637496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 963849490866135056) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716168335497) (lf 100065759297560) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663171) (lf 882790749048438804) (lf 1663171) (lf 1663171)) (node (lf 1049465172316979368) (lf 1153049058962374692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96766755176584) (lf 107212987596830) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318524510351) (lf 1008892084881031196) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925323) (lf 130851011411976) (lf 1925323) (lf 1925323)) (lf 16443449529)) (node (node (lf 13745439023113) (lf 963875879145463872) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 1008898681950863400) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 91269397528596) (lf 48934106603545) (lf 48934106603545)) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 100065222426640) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 1008923976489762902) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 17181491270) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118005452542083208) (lf 1008889885857841176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 1441947) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407344877742) (lf 140753327489132) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 92369916100648) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715618958) (lf 7084333437505344225310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122059348295822) (lf 1153022668803866632) (lf 122059348295822) (lf 122059348295822)) (lf 25636552814)) (node (node (lf 101715094462601) (lf 117653516222499) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 1008906383632629804) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 101165136543766) (lf 14564384921) (lf 14564384921)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 819740903752302608) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 963870387493060654) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 134151425392676) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 6346382606463792283672) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 698134917183275016) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 6789149506826970382372) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 107214598799388) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856059404) (lf 819750800162406428) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 828753601303609382) (lf 48933166964745) (lf 48933166964745)) (lf 2007269)) (node (node (lf 47830836387863) (lf 963865983540641827) (lf 47830836387863) (lf 47830836387863)) (node (lf 11289920812058490978322) (lf 963857187447865374) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48933972254741) (lf 17181016076) (lf 48933972254741) (lf 48933972254741)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 1288063580369010710) (lf 819747500822167568) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953526425) (lf 100067638345780) (lf 12953526425) (lf 12953526425)) (node (lf 193520556802136) (lf 14496956504) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 7379454317793767399558) (lf 98966985793588) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 774702703892070424) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 1044920335097200652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911047) (lf 7305793448880598712356) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973577) (lf 783715955963707422) (lf 1140973577) (lf 1140973577)) (node (lf 8707655931444491223180) (lf 963870386285101084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 5460866824533992112136) (lf 119310502125705) (lf 119310502125705)) (lf 16577896633)) (node (node (lf 118209782145171) (lf 105565331415104) (lf 118209782145171) (lf 118209782145171)) (node (lf 93089501971846011145191444) (lf 963870387090407464) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 135249460641806) (lf 119311441649815) (lf 119311441649815)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 783705505100316688) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 8265105214304626065460) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 108864805060676) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 864774696439644184) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412128261) (lf 1107970730417373204) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943819) (lf 8560118003799113007142) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221927) (lf 819747501761691678) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167996941) (lf 6125057697579801018376) (lf 5167996941) (lf 5167996941)) (lf 15638143161)) (node (node (lf 48929945346057) (lf 109964249628744) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 127553281785876) (lf 53332287332425) (lf 53332287332425)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 7379562399781945344016) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 8265042170506912530496) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 17181638744) (lf 7315693637) (lf 7315693637))) (node (node (lf 774698310208405636) (lf 83568521404440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 13288128539) (lf 13490512007) (lf 13490512007)) (node (lf 893033) (lf 1153029269094957112) (lf 893033) (lf 893033))) (node (node (lf 83418980840614172431630340) (lf 1008913530189774888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 7895990176750040891422) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 6051171644292049518604) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 210014640652350)) (node (node (lf 119307280490633) (lf 1008923970718318659) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 127553416003606) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3309863)))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 10478164998020038606860) (lf 702640712344371216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 864786791604420654) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 101166210285606) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499205) (lf 3342711) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 702645109854011416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 10402988040) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 89620667269148) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577771) (lf 783712102706954268) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 891820488761327684) (lf 4899512329) (lf 4899512329)) (lf 7986896983)) (node (node (lf 10256777031044682629126) (lf 1008913530592428078) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 7379472340983537303592) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 8707601870102859120652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 8264898028930557345808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 7379562419573154644020) (lf 499763) (lf 499763)) (node (lf 140752589668568) (lf 16376004724) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 2885787659) (lf 810727101253836816) (lf 2885787659) (lf 2885787659)) (node (lf 10920940896786378424328) (lf 819750799893970968) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1153027620231119024) (lf 10403037198) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 7969885242734605287460) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 100066161877022) (lf 97316511015053) (lf 97316511015053)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (lf 16577798361)) (node (node (lf 118209782145159) (lf 12214501443) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740197) (lf 8265006128515753967656) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 7305649321597894688782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3277145) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 819754097892032528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295240175770) (lf 963875885588070464) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892515) (lf 130855037943876) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 878288798956634136) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 900803493458673688) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 972862741730230294) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726061) (lf 1153049059096592422) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 774711499381112872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315496973) (lf 8781388844198808289288) (lf 7315496973) (lf 7315496973)) (lf 1153055660596461752)) (node (node (lf 48932092846101) (lf 5637767203) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857885867424645268) (lf 810742496027377708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438565960) (lf 17181081620) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 8265006115321614434320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548461) (lf 963875879145603136) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 135255500439656) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 819747501627473948) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 15570526312) (lf 14430036103) (lf 14430036103)) (node (lf 16443662547) (lf 1153055657374416952) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 100067102187564) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766697) (lf 810734799445983262) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510190609) (lf 6051207673089068548108) (lf 6510190609) (lf 6510190609)) (lf 17248821441)) (node (node (lf 972878684850667668) (lf 6641512492847125954576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558296054108602394) (lf 792723704437309462) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3391789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 237595) (lf 684626313834856464) (lf 237595) (lf 237595)) (node (lf 35737953542169) (lf 8265105209906579554348) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 101166076067876) (lf 1827027) (lf 1827027))) (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144904496058220550) (lf 79170474967056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 532543) (lf 1008916274136842312) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 134156391448686) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 783712100156727324) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403964965) (lf 6641602571436743295004) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 16510050422) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675403390463279156) (lf 1153040265150922822) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 702645114753925252) (lf 1008900880973791267) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864788446912544936) (lf 7379562407478526738462) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 794641) (lf 108861046964236) (lf 794641) (lf 794641)) (lf 3227907))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 6641539514444890226704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703129) (lf 95663149383726) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810589) (lf 130853024677926) (lf 1810589) (lf 1810589))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028280) (lf 972862740790706184) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 1044931881579905060) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 963856087935901724) (lf 10671480967) (lf 10671480967)) (node (lf 130304007577765) (lf 810733699934355484) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286921) (lf 972886381565771846) (lf 5973286921) (lf 5973286921)) (lf 16577781975)) (node (node (lf 100615985504407) (lf 98961147322420) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 819754099502645288) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 6051207674188580175886) (lf 65426915254295) (lf 65426915254295)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 774698305845559312) (lf 1335331) (lf 1335331)) (node (lf 417835) (lf 900818887158333492) (lf 417835) (lf 417835)) (node (lf 942183) (lf 118759604551736) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 79169938022416) (lf 11476787339) (lf 11476787339)) (node (lf 101716705222823) (lf 8264952076524132401176) (lf 101716705222823) (lf 101716705222823)) (node (lf 680003) (lf 1098963530759962638) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 8560262117887677497380) (lf 15638241481) (lf 15638241481))) (node (node (lf 792713258540826760) (lf 86866519416862) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328850567594852366) (lf 8265042150715703230492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 108860778528776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248985273)) (node (node (lf 7896026205551489900678) (lf 900825483422752832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 92364614500392) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 7896017190651223769104) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 117659958689868) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 127556637229126) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 100066498117656) (lf 95118293049483) (lf 95118293049483)) (node (lf 6789194545579406164104) (lf 963853888912982040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125357547602052) (lf 11007123492) (lf 125357547602052) (lf 125357547602052)) (node (lf 909359) (lf 1062968271127281752) (lf 909359) (lf 909359))) (node (node (lf 46731190542357) (lf 864783491928686632) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 774706002426953758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 1153012773199069192) (lf 16040648847) (lf 16040648847)) (lf 140753864720572)) (node (node (lf 10330573028832560971784) (lf 123156241842252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107859607) (lf 100067101474860) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1153055654958497812) (lf 123709622509721) (lf 123709622509721)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 6346382602065745772560) (lf 1302683) (lf 1302683)) (node (lf 11511056563710483300376) (lf 864791195690729518) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3178869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 1008885487811330064) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 117653516222540) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 17181868148) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 878300893853155356) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068316684945203691532) (lf 774704902915325980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 828752501791981604) (lf 7047028807) (lf 7047028807)) (lf 1675403389523623988)) (node (node (lf 810733705035423876) (lf 100067236405294) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 864788446778294416) (lf 900806791993557022) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134419) (lf 130851279847436) (lf 14430134419) (lf 14430134419)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 711647911599128592) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1008901980485746734) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 12349472824) (lf 1827031) (lf 1827031))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 7379454317788934766616) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171377) (lf 10403020812) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 900819991501799452) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 1098997066737025112) (lf 128106595147973) (lf 128106595147973)) (lf 17249001717)) (node (node (lf 118209782161559) (lf 1008905283517022260) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864357) (lf 864791195288076328) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788950) (lf 127552879132686) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 6641611572038928285712) (lf 417827) (lf 417827)) (node (lf 1548459) (lf 963869282075770932) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 134152767569976) (lf 1892581) (lf 1892581))) (node (node (lf 42334217674763) (lf 963849490866397200) (lf 42334217674763) (lf 42334217674763)) (node (lf 128105521160359) (lf 100065759363096) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 972862741596012564) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1153051257985663012) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 963857187447529502) (lf 1204243) (lf 1204243)) (node (lf 131403519221931) (lf 1008892084881096732) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663115) (lf 134149546344456) (lf 1663115) (lf 1663115)) (lf 17248887001)) (node (node (lf 31337759301653) (lf 1008911880586788928) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702859460757) (lf 8265105207707556298792) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 11812372500) (lf 53332287348809) (lf 53332287348809)) (lf 3473693))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 100065222492176) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 900825483691229248) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 127557845188696) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 83567984533528) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118009301034123400) (lf 6346391615862070296604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98531217821732469624815622) (lf 12349300792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976937) (lf 140753864360052) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509573) (lf 92369916166184) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959233624260750) (lf 7379481342685233922078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855441318030) (lf 1153040260990173192) (lf 130855441318030) (lf 130855441318030)) (lf 210014640652350)) (node (node (lf 119307280507017) (lf 117653516222531) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 107762206408726) (lf 15101272265) (lf 15101272265)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 10478020865789331144716) (lf 7084252365015470014480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 1008906383766847534) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 135250937036836) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338427527) (lf 819740904289173528) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 698136016694919176) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 7231871364596804927524) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 864776894657355804) (lf 9731956871) (lf 9731956871)) (node (lf 11068532865973856010252) (lf 7084333436405832597532) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 1044926383417786406) (lf 57729259986953) (lf 57729259986953)) (lf 2007221)) (node (node (lf 47830836371475) (lf 1008901980485435427) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282405043) (lf 1008893184392658974) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 7231862344203410636812) (lf 64327403610133) (lf 64327403610133)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 1288063580369010702) (lf 7379454313390888255504) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12416524441) (lf 100067638411316) (lf 12416524441) (lf 12416524441)) (node (lf 123709958095064) (lf 15570698344) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7379454317793767399556) (lf 10939367491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 774702704428941336) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933595545776) (lf 1098963530625744908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911015) (lf 7969876235535350530084) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 810737553727979550) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 1008906382558887964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 76974940848136) (lf 128106595147913) (lf 128106595147913)) (lf 17249001705)) (node (node (lf 100615985488007) (lf 105565330628672) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 1008906383364194344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 6125057700878335901710) (lf 135804116164759) (lf 135804116164759)) (lf 3162391))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 783705505637187600) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 900825490804768832) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 118760409858116) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888517) (lf 734172511369134104) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104984289445) (lf 864774696976515096) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926090784102505085681668) (lf 10403102742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 1153022670817132582) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1008893184392585246) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155279) (lf 7379454321087469649950) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 792723703497785352) (lf 42336231399437) (lf 42336231399437)) (lf 1153056760913395896)) (node (node (lf 48932092846103) (lf 109956800512067) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 130851816718356) (lf 53332287332377) (lf 53332287332377)) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 864770298393133072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 105558754033728) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 129757942218856) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907479523466) (lf 107212584943640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745468587) (lf 711654508132024348) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 13288824902) (lf 127008023060679) (lf 127008023060679)) (node (lf 202317522370664) (lf 1153040264211398712) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 8264925058224903012382) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510190665) (lf 81373255860236) (lf 6510190665) (lf 6510190665)) (lf 2105569)) (node (node (lf 119309428007049) (lf 1008923977362178134) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 134150485868566) (lf 761939) (lf 761939)) (lf 3326247)))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 7895909104260166680592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107875993) (lf 7896071250339426730030) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820701) (lf 107763280150566) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 702645110390882328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 738675560167014408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 8707610890496253411364) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 85767007789084) (lf 96217938911371) (lf 96217938911371)) (node (lf 95119232770189) (lf 7895990175650529263644) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745221) (lf 972885282054144068) (lf 57730333745221) (lf 57730333745221)) (lf 7986798679)) (node (node (lf 87421443301523) (lf 100067639058484) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308953267) (lf 774711499985092648) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9076536751577721241612) (lf 1761367) (lf 1761367)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 6420241635954756255760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499755) (lf 864790089602433076) (lf 499755) (lf 499755)) (node (lf 140752589652184) (lf 16510222454) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5033287691) (lf 100066498052112) (lf 5033287691) (lf 5033287691)) (node (lf 97318121824421) (lf 783709903146827800) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 738675560569667598) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 8560181053094384680996) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015049) (lf 107214598815774) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 7896071240443822080028) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 91268592222216) (lf 128107668906121) (lf 128107668906121)) (lf 16577798329)) (node (node (lf 6715326495144419672198) (lf 123157517459552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 900812289551695912) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 7969732108252646506510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3293529) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 7084360451406527102992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 1008911881861857344) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891))) (node (node (lf 81000833945388945089052676) (lf 756694357796782104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716705222793) (lf 900803493995544600) (lf 101716705222793) (lf 101716705222793)) (node (lf 125357748953282) (lf 1044920335768289302) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906676909) (lf 1062950678941237304) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 6641602572536254922782) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1153011673687425032) (lf 59928551661581) (lf 59928551661581)) (lf 17248985325)) (node (node (lf 48932092846089) (lf 5637767235) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957927) (lf 810742496564248620) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691760790363645214744) (lf 7231862348601457147924) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 900799095412162576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548445) (lf 1008911876090396736) (lf 1548445) (lf 1548445)) (node (lf 15906709733) (lf 17181769832) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 711654507528044572) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772016811) (lf 756690504405811228) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 15838961772) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443662515) (lf 8707836088069808390212) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 8264952079822667284510) (lf 97318390276241) (lf 97318390276241)) (node (lf 630801) (lf 90169349013516) (lf 630801) (lf 630801)) (lf 3162371)) (node (node (lf 7969822186296669536392) (lf 819738704729014288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 94563637755948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 140749300744214) (lf 1827037) (lf 1827037)) (lf 3440941))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 253979) (lf 7895891089861657165840) (lf 253979) (lf 253979)) (node (lf 31339638497305) (lf 819754099905298478) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 107763145932836) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 963849490866470928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 963880277192114248) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 135255903092846) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 783715955829489692) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538124849165) (lf 819749700650762268) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 2097179) (lf 57729259987013) (lf 57729259987013)) (node (lf 1675403390463148084) (lf 1153051261475323992) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 810733705035423890) (lf 1008900880973979692) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 797232803100295312) (lf 864777994974527518) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 118756651761676) (lf 1728595) (lf 1728595)) (lf 3260675))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 819742003263946768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526453) (lf 963865983540887598) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 134151559610406) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241189) (lf 711652309108768792) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223011896) (lf 1044920334828765192) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 140749300858916) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 963856087936163868) (lf 11745222791) (lf 11745222791)) (node (lf 103915728511117) (lf 810733700471226396) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028745) (lf 1044943975603830854) (lf 7047028745) (lf 7047028745)) (lf 16577781943)) (node (node (lf 118208171548823) (lf 107214463926324) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 7379508369780556333096) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 90169483231246) (lf 65426780905495) (lf 65426780905495)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 774698306382430224) (lf 303139) (lf 303139)) (node (lf 11584834534455200006170) (lf 7896107282434980642868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843843) (lf 127555697705016) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 107212048007184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318121824393) (lf 864791194214334488) (lf 97318121824393) (lf 97318121824393)) (node (lf 1614019) (lf 698140415546802196) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 8707836070477622345764) (lf 15638241449) (lf 15638241449))) (node (node (lf 96766755192972) (lf 107212987531294) (lf 96766755192972) (lf 96766755192972)) (node (lf 91277957943849737030778894) (lf 85767544733724) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044953874296258696) (lf 118756383326216) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16443580633)) (node (node (lf 7896026205551422750854) (lf 105564055633984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 1008898681950797864) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 82473304375316) (lf 53332287348821) (lf 53332287348821)) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 8264952072126085890064) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 123157516910668) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 134153707094086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 100065759223832) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034123428) (lf 1008889885857775640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 11141341222) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 1071975470382039128) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029701) (lf 900812289283219496) (lf 29138736029701) (lf 29138736029701)) (node (lf 8781442908838841073806) (lf 774706002963824670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 1044931879700856840) (lf 16040845455) (lf 16040845455)) (lf 140753327849660)) (node (node (lf 84122774184073) (lf 123151745384515) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 100067101540396) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 90170020102166) (lf 14564384969) (lf 14564384969)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 6420169578360718196752) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 100067235692590) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3195253) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 8265105194513416765456) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575599) (lf 123151745450060) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 17181884534) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 100066498150428) (lf 9731956875) (lf 9731956875)) (node (lf 11068532865973856059428) (lf 774704903452196892) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 882795697320525860) (lf 4899528713) (lf 4899528713)) (lf 2007283)) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8265042151815214858270) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 134149814779916) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 34636696838159) (lf 7895918111459421437968) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115288604825) (lf 8265105211006091182126) (lf 106115288604825) (lf 106115288604825)) (node (lf 14967038111) (lf 13154779204) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 756688305382555672) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 882790748511567884) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638257831) (lf 9002839860469435924516) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936768500368374268044) (lf 100066027733020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 140751984590875) (lf 110514274869385) (lf 110514274869385)) (lf 16577896681)) (node (node (lf 100615985488019) (lf 1008905279020490804) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864341) (lf 900819992307105832) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 129751902421006) (lf 119311441748167) (lf 119311441748167)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 819750799357100048) (lf 1351843) (lf 1351843)) (node (lf 1548443) (lf 1008905279020564532) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 135252279214136) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 1008906382290452504) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 1044920335634071572) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 1044931881714122790) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155303) (lf 8265105201110486532124) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996997) (lf 135249057988616) (lf 5167996997) (lf 5167996997)) (lf 17248886969)) (node (node (lf 48929945346069) (lf 1008911876090257472) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702322458773) (lf 819750801236148268) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 101165002326036) (lf 53332287348761) (lf 53332287348761)) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 963870385479794704) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 900825484228100160) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 134154915053656) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 107212584878104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8560118009301034107016) (lf 6420178592157042720796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504384708614) (lf 13153894427) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909421) (lf 140753998577782) (lf 909421) (lf 909421))) (node (node (lf 46732801187861) (lf 963862690173468712) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 783713201681711134) (lf 97318524526761) (lf 97318524526761)) (node (lf 130856783528078) (lf 1153049057083326472) (lf 130856783528078) (lf 130856783528078)) (lf 25636552766)) (node (node (lf 119309428007063) (lf 123151745450051) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 864785691555921964) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 108861718052886) (lf 15101272217) (lf 15101272217)) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 10478164980977407000588) (lf 7379400270195359711248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719529) (lf 7379562416274619760686) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 17181212708) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3277175) (lf 110511187370119) (lf 110511187370119)) (node (lf 6715398561535624495238) (lf 7084252369413516525592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 7305658340891777351716) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 864780749122306076) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292645) (lf 7379481341585722294300) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 130853695766555) (lf 5973286981) (lf 5973286981)) (lf 16443547829)) (node (node (lf 10256524826167014998022) (lf 1008901984982138926) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 1008893184392724510) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 7969732107153134878732) (lf 64327135043605) (lf 64327135043605)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 756683907336044560) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 963870387895713844) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1153045214564942040) (lf 15839133804) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 684626312694005776) (lf 1138699) (lf 1138699)) (node (lf 10920940896786378440740) (lf 7895981166252251250712) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1153027620231151800) (lf 1107970729880502284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 8560172045895129923620) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224988445433233416) (lf 878300893987373086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709974640019669132) (lf 7379562406379015110684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 81372987424776) (lf 128107668906181) (lf 128107668906181)) (lf 17249001689)) (node (node (lf 118208171532423) (lf 109964250497096) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025196665124454420) (lf 7379562412976084877352) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 6789140487533087719438) (lf 135804116066455) (lf 135804116066455)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 7895990169053459496976) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 105565330702400) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 702645109250031640) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168319113) (lf 7896071238244798824472) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 738675561106538518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 1153029267886997542) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 1008913529518686238) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 756691603917439006) (lf 131404458762415) (lf 131404458762415)) (node (lf 7315497029) (lf 6789140484234552836104) (lf 7315497029) (lf 7315497029)) (lf 1108019664322756792)) (node (node (lf 31337759285257) (lf 1008916274136809539) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972287513) (lf 134150351650836) (lf 48933972287513) (lf 48933972287513)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 864770298930003984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548469) (lf 963875879145537600) (lf 1548469) (lf 1548469)) (node (lf 7852564549) (lf 130857453863016) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 963853888912908312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234443) (lf 711654508668895260) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 14496235547) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986913395) (lf 1153049060304551992) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 810742501865848876) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524493969) (lf 819754098831556638) (lf 97318524493969) (lf 97318524493969)) (node (lf 630857) (lf 6051198665889813790732) (lf 630857) (lf 630857)) (lf 2105537)) (node (node (lf 828746454143238280) (lf 5756068777307456864272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 900814488574951468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 135249997512726) (lf 761931) (lf 761931)) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 103914386137229) (lf 8264843985735028801552) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639145) (lf 8265006131814288850990) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 118758396592166) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 747682759421771784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 9002758795676143108132) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480971) (lf 107212853313564) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 1044942876092203076) (lf 48933166948361) (lf 48933166948361)) (lf 1684411689229664342)) (node (node (lf 100615582834835) (lf 864790095440904244) (lf 100615582834835) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 8264916056523206393896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1153011673955860492) (lf 48934106587159) (lf 48934106587159)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 6641602564839673528336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499739) (lf 864790090139303988) (lf 499739) (lf 499739)) (node (lf 843877) (lf 2097328) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 864770297789153296) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 8264925054926368129048) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 882790748645785614) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 8707755005684329529380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97316510998665) (lf 864777994370547742) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 11812274184) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577667257)) (node (node (lf 7895918115861830975622) (lf 123157516910659) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 900812290088566824) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 8560027918612425900046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424537))) (node (node (node (lf 2617434119) (lf 3342681) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 7379508356586416799760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 109963377213512) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 135253084520516) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 783709902542848024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128105521225897) (lf 7896107267041817853976) (lf 128105521225897) (lf 128105521225897)) (node (lf 109964384813188) (lf 1098963531296833558) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307833233580) (lf 140749837828152) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 810740302842593320) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015105872015) (lf 819749700784979998) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 792724803009429512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248919741)) (node (node (lf 10330428896601853558792) (lf 13086916684) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957911) (lf 8264952087519248678956) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438467608) (lf 8560027921910960783380) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 900799095949033488) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204103) (lf 878288799225069596) (lf 17043571204103) (lf 17043571204103)) (node (lf 8633859947400709554314) (lf 756690504942682140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 15972810779) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108019665060905138) (lf 9002983993249698086980) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 100066161950750) (lf 106114751766673) (lf 106114751766673)) (node (lf 794697) (lf 91268860657676) (lf 794697) (lf 794697)) (lf 3187075)) (node (node (lf 972878684850667656) (lf 7084234350616960499728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 963864884029259820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1153040261929697302) (lf 1810643) (lf 1810643)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p28758 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17743dc882110bd138e26384e2a0db13ac835c1070f562102834c60b0c0e16e282cc8331142018c82c5067806e164c0a784d9033220c43dac89f0f694196321863f05091386263804709c1418e821869f011f0924047423f847e3fda830c14f0331408e35684c90a62408a7ccc3511f3140e632c865b00451a7e81c884486371a7c27540c586960c6c06282fea0bf18847d843f180ae410a1f6c3ed07e2116a82ec52d0d9520e6128829c8f1b1e3441c505b9f9e021a82cc83f1fc1411e8238086a0af006407b408f8d4a0a12046c6cd0dbd00060468001011d41561f3829ca093131c82450538f921f52828c2fd08b53f3e7e78832a09f087c0c5504d805a3f0a824c04b2091412e12486a705090b3635782cca09314dc27150478f46411641088471fc1410e26086a30b4213b2820c3531f3140fe0fa82dd016540f637b871e912b0ebc7d5889486330c9c18c845aa0773da441f503990d61fca81bc65d0dd540d619580f2a06719ac35f50318d7e40be7de887a9f8712fc33b859109b11706264852f1f8516fe2df86050b8140b62c984d8a0571a2c7e24f33898e3cca814c6a30b4e13b2813d00b00ae21fc812c08b0f4321ac3d0501d83da019c05843fd8d6e01ac27f43fb87f611441fe4faf848e3eba44ac24920391fbe3f787ab912a1eaa811c5b309fd408600580070379407e12482a905063f4c045501d8d36017c14247b78492053c0e6828503321fc41edc8850f6d0b8e171853d01650f5e1ed844b07ad406e103848b0ede3c7411950198c5a13c42dc4f6780ee3d9a80bc1a70c5e16f280ac6290c71404e01d80ab002203ca0e2c1d703ba37420e0c1c500260702808c24f008a09d2807c4831f4d2b1e2038403158d40360a981828fff222c3ff500b8d321afa804c6cd0dd5401e05f80eea00b047c01150038dc215a214fc495092e0a7a800c49307e93ffe0a981be9ffb193432786ea9e533ca41a24ffb81a62d2a7f9c82111011fee7f987fa84bb091c018830b04b93fe60a981889fef02fc0954ff5817e03ca7f9c8a311513fc612886b9053d3fbe2fe86010ad118f61bd8431016908fe318823e8c7718f42fe863a903f22c4223882f103d3fb6198833905ee03c2120c497048108a610582289fd710c425946358c5618d27f4c0bf01e13f9e381887d111f22844474fe584a60bdc0114fcb80ae3f2a41ec48f09651dfe3cd877f107a13aa7f1c0150ccd3f8635384eb898213aa7efc3570dd53f76260806309d93f6e3858fd98fca224644288909faf0e5422d4fd584a21ad43334fd39e5e1e6a7e8c2cb0d6a01a414d47e18fc23f3e450879c9f9b3cbc43d4fcb898213ac0448fc9907a227c3cd4fc785ea0d8a427c89d109d3f1626385391f8701042714fc1800a1f7c44f877c9f7f120424f44d7897e135a7dec89f10793eee7018e35054e38627dcc24704b93ede03b856a9f6b12fc337851909ad3ece3d387e29f6318a431a46fb8df618427d7c3ab0ce200d412f4fad8cde147435f4fab88161fac44f88109f530bd4062812a81f3054c0c240f581ea002407c4f37892a3cda7d3c6330b5b128c25ec87310ea20aa25dc20d047d06362d687930fad061e0c3800b03190b5e127803f0d1a0f1c16b827a816b12f422484ba816702d400380b28f07012c26f4781800a1e0c3c04fa58ee23e8e452886c9ea30dc47a847bf913a1efa7d0c68109b90b3612883e5059a0a727cfcf730f3d3e76338825c9f370fe41ca818a9f33094435782c905353e5e38f86410d7d3e561ce845a9f270e541fb4f91809606227c7cf8510253e3623b847b04f9216e44f887a8f131e2442d85dc902b221440a4f8b898e093c02680229f131a1c26e48939f121afa3c6c78d11253e267c2887c9f0f1a3c02684e09f0b22843f04f838b3a17727c0c15508b51fa602483cf03111e463c887e8818f08440634f7f869e0d2422d4f73910a216a3e9cf730fa53df637083689ef71a2436f4f798d720a727bbc15703793dd60a981bc9e2b188c78a4f73914e21b2120c631041a04a41204f7184a21aec14f4f6f88de12e23d3c8950f4d3d8e1058f629edb05cc7b5c8370f6722143d94883912a220a7b4c8a110653d9e35d829c90a7229c4294f658f9221ba42bc8a30ff51e4e3c988569eab082c7aa4f6388de08a27b0c83910d61f9a7afc6c90a913d762ee8833114221627adc80f113a1f2a7aac6251ea93d6621886c90eb13d5e41988a110f93d5623e82289ea701f46aa4f4f86ea3d3a444c2f506c91e563ca88889ea311b42594f4f885e12ca7a6c4251e350ffe1ff8f4b88ae0db27a4c25304aa116a7a3c2f506693d1641287c991461f227a1c26308e60cba406c8a310193d0626584cd0c213cfe1ca8f3d85ea11cc22d4f3b88ea05f41134f39883a07fa79bc20d034a08fa79ac2df07153cce34584e29e631f7c797c89f0fd53cb678b84389e5704046d5482d9162127c3ccc79910593ca63b888ad100f222c4034803914e200a793c15300453c9610682409e47081c24184a3046a3c864118f1f914e1f4a78ec8af0fb721d43ed48a5914e229278dc46b09653c6623983309e2f229445388229e2b11e411447978902129e23182050946033c415821b094b1e5c3e742278416089a21cc4a708721292789c2050c32118c10c4f11840e120c1194f0f81520802786c54b0ad1) (q (ReplayFast.packedGroup 6 0x435a871c06b1141436602090d921c31a0427150df8d5215b286ec68121b721ac2b650d9a1b201ac85c50d9a172010486bc4ff0c9a138a1ffc49307fd434e318823ca1a3156426b43398672434a861c67d0d950ce686b80672186228419c803b21a1435e03390c311420ce4020800b1d7607b40df81c3092a3c9431585f2a1ab1df441850d380ce0ce47cec00b1f3943460f68099219a433e6d381311af94336540885b150629fc2e38e0aa1870ce400580671f3a019c86681eb03da430c70250cd80ce0ce4005809d1f393ade29185171d6d432e35984fe86730ce40338e0503d602c416e8e02a19338342918e0a8fdf0a0c3f78108a18f15647da433980ce0ce4058901d03ce430c450856d214e1aa43658dc91c161004340867f1c0e0f5c7098593075e3112861ce0b1c1a43042b68e09218643168148e02a1871a6429190b51c0213ac831c2ab20c63ef470a887b10e6385c3968e1286730ce41708e02a16f00bc2c9855909a90ce685b8067067207b405690c31c06019c163813f1b4e3e747048e011afa01740a68153098209247d780b91b9220fc44ec02f0f010ce685b82a100ce430c19c8e0b1b4e38347ce8e0900ba1a640a984eb1b923ef40ed887b15be21cc2d08e131c2a1cb470b4339a1860a840f38e0b1b4e38347048dc900ba1a6419c889d1c0d430e03390c189fe1acc85fd0af1c1942f60a98f9ca16f42dc70150bb8c0a182c2b550b99c1a143470450b780ce0b84706850d1c1213fc35990af8de23842853ce0b0a163822846c0e1004542263158f24a0cf188c1125065820e1fbc141504b9f6218a4855502d8ada40a61a990278d6a0a6a75dd0271d76140c75a50278a2e142c759501f8f6600127cec1bf03861254453c6311e49228e35d84fe91431ab427f489f82061e0244ec69909d63ef443d900b0cd2138a42dcfb10c52216a44bc1cf20cd05667a081588f73073c3dc429d858a0a72445c055203d221628a902690f300ec857487580ca429a439c511211921ae354908890d3017c8324867898240a2432c2471f3908661028218846b081c11a4261848e098212dc24704b5097e123825e8437081410d421d840a087210ac2050429085e102821689ab12fc26a4237840e08da119c207046508c61038230850f0924143428184920a02276c4c109d90a0e124828289df1304277482f8a3a40b23eec82f0fb91f4641787d08f8b20bc3e2481990ea2062410c87510e51f0e43a87c28f1f20843c747a390421e8a3c5c86b0f15211643588448fef222c3fb47af91161eba407c89d101d202e451880a8f0f228c3c3481b914e206a1c9c8850725218e44288968f4b22843d2477d913e1df2325c8790c9517ee43485fa90c321942fd481b90c217ea40cc8670bf5202e43185fa888f206c22347879032111a1c9c80b072500163c380048f0b1e14002477d8efa00123c5c78b00091e3e3c780048637017418d42e383ea0b8a7f0c06320950ff626483fc87e3144c1f8429f84a20a7a7e8c2511fa1097633a825c9f5f018c7f04fa185623eba3c1c4c70f053d462478f509f1b093c7c64f89898e3e2278ac4c71f411ade1058f1482b7083c0ad42ff84a60bfa14dc25105350a6612882988447082c111422584160892115c20b045509f6127827c84f7093c13d4277849e09da13cc24f04f10a5e128829689bf131c26f44e5898e139227fc4c909fd0e7e12a839e8b1f13342c74275849e09d211ec20d0479090e10682428477083411d44dd898e13721f9c07307e516de35b85b6859b01cc16640c584a603127ccc06f1f313dc603b8f709f0f131c7c350b580ba018c6da50b388ae114c1fb50b1833a008a857c2dd215b04fc0554fcd8216008a19cc51d1f990a1634d82491ef20a12199c333089a0ce2855c6010add42a60ae81faa14f0b7409e80aaa14b04f481f502d806e40b2851c5fd10b718042b547eb8d321fac42d900a9e7f1a1c270481d89263cfa3e7c7cf088e21d440e50a1874206223fac8210fe9425615590948fd709243f58284a13f0f7422d509d808214e480e440d893610327e6c0371f5a3d5c8164895855622527bccfcd0d7d0fce12883f31ef1426e30585c287cf09441f386b905310a76128829d05360f747bf505584a24152426c8a3109940b625f866f205942661628f669fe7015435f8ff32125423e7a2849c8df7130484741598df618440ac858e91031a5c44044d9897e136284bc24905094256124869b0509031636880c48eff1a643bf4f978d3213aa440c88111363e5a7b3c2511ecd424e01481d9011542460908022a11f168c2764f6787ca3d9a846c66d2015415635c90549fe73fcc3d1508b829e073c0cc508183e24202811c0752045158e2b186108b6f132403a85b709fd1ede02f87b6a1130b8436545718006041a2b6c56d0c0e15c2843c6770b2e1c22842cfab011d1ea644f87a8a10707cc840c03d016141263409048a0ff02dc0834817914e205c223507d829e073c2c9803702e541ee0ec85950bb941e6835831aa0ef41cc04350758cfa0232839c7a31042211c274c4c109d141c623b83d0906712fc419504580c64114825506f84a23d9a44cc5eb03f5217639483fa90b3079c05848338b2600dc2ee885910ba2284435883311321364320871ea0c7018c8315045a08a1fd242fc78d0e111ee60a785930332) (ReplayFast.packedGroup 6 0x36e428085f1021204fc56f8d72821319bc82c83391ae6042443d8f2f1f7a13b42f080671b4a42542d38db70e7e370a084c6f320163704155832b1b8a377c6db410590f205c43358003113a14fc70085011c123a64082812d219e38343798e0f065620bc1c641058a02365c2608faf107e211c42087ab020a38340fa85011f5e21043d5805b1b2e1bcc6bb813f19c6042419d901307160cac2588ecc99c704fc2808faf03ea211c3fa805b1b2a379c0c98a6f050e106c6714d95940e1cfc6f385a71c2935de7d7883f1ed2381c19c8d94820b07d43fa805b0492019c2f090cf1b3235dc08280b91b2b1d446cf4d779ed2016c124822d037e3ffc0a6828702061e046ee8d95006e35da6eec339005e377274cce0d1f5e211c3fa8e0500b642526efc4b10719227629c8e0a90f3369c70081710cd6365c44e88789b33019c2f08d990172041411681bf1ffe05346ef802f0f1d338e19d838a913b000c2808ce3113a36762e280030a0238248768faf1c2e210c4318d9c9bf71f247894d9d8e721d1470a903d1c25227603385e1219e38242608faf107e21043d5805b049235f405c8105045a06fc7ff814d113a3722671c00303d607c402d85c50a0238246e490ed1bce3ebc42183db211521e67068171000614047048e0520c63eba0b8ce0102e2369a1fec3df038505c600185330cd60ff4705806b1b3a05c443c90cf1c1a016c6be80b9067200cc2ac8831106a1ea43d3810701be0cec1808385105f12c470b459f9f3a02aa0b8c00303d607c4706805b0492072425f85010b3e03246f38ce31b9200dc4178593029e20c441b877d0f663dcc05e81708b3f14046f38d7d0b3e37226cec0030a5e381a2f0c03b21590ff61fe8e0c8b3f00dc05c85591b390ff66fd83fc82e341f40b885e10bba119c30c821b0b3e3a5e40d87c69d2b123c25b4dfb855638126cec4bf029e164c3be883109a90ff6001805b0a5e140470383fd1c1919ae00186c90cd6369a56fd059067129a67de8fae8cd7000c150850115be19ac53482a11b3a3a5c74a805d09d71a64275866f206136766cb805b0542425c3f98f2f108a21ec7d78eb31af719bc35f466b95be000c15085010cd629a2369c6110da61baa335c539054214043358e971d32017434c84eb1f7a21ec43990331d3e3a743ae8ea08cd7365c150850100b60a1484b866b0cda1fcc4228faf1d821d74761466b80b60a1484b866b0fe63afc4228fae95bf000c280852f05423834700805b07fa381a534cebd208a3a6a1fec66f0509000e001806907fa29a405980b10076228c8784a69a1ca000a42dc66d0d7d0ce601990c68007369c0018e02833719dc26c40039c02216c00190e31c1201743538faf108e1fd42b686a910d6193c143833b0dd5000e6d3833910b6000c6fd83fd214e3eec75d40039c020ce41fe885b1d8a429c059812d21723aec09f8e0915be01647d7884110861eac1ed8a691d6e041400180b9033635ec2d3873f1b393ade42d8faf1086218c41f8d970982016419c8e0d032635f48778eb7007a381c7998e131c2e1ce481e8e1495bf2b7c2d385a321aa385439f8e0aa1730ce46f350a79d8a216c1508e09208a380275dcbaf21ae2ab45e0819316a929a67068a691c091e163c2810695030104870485b9502216c70190dd2199365e34d86a71d792a0685c885b80d6228427f864d10b63f1475d485ba14e01ac45090c887fb216c0fa81f3217e365c1fe8339150238243a383d71bce372470990d9075e381286ccc470b4e1cec70a4a81807643645408069015e43961638e02a1b307d4873485b8672365c85f885b07fa2a0609f8e0290b7216c54090ed0b0a322a86bc495047543567028e0d1c020aac34d805b212e1fcc4228faf1c1143061cb815aa17f01ac86588a1217d365e86c90c0990f0b3c03480ae87fb35f46cb8c872182381c1fe855903e6381c3a38dc91c26165c64043fd9afa365c64390cf067207d486083fd1c0e1564867856d14fa028c04881471c0a38345de902914d30aac70043fd80d60ff445088a307f638147068a691c01430686090cd9c12140c70350c180d6228475dce070a3238323c2c7ab0f09321e6438da69d6f00cc34c90c7207613b2643cebb21c6365c75b833921d219fc7058e091c0e384c8758591190d3f46163806920513aee75d81f1219e3b146cb8eb7067215b45408e05014602440a3902921ca380275dc3391b2e3b140fd90cf1d6e0ce42b690cd1d76051c1a98fd09d8b01ac8604a6985562ebc0518a689d77379c70580591c1a37247038d7d1c0220bc0a7802f097e02e412490d49d6f3aec03588a11d6e3ad428c8ec49b2f369c86c90d70d02438c87981f303ea40ac867856d10d6051c6cb50f3a1ae1a0486c90e9a19e438c19c856d10d6051c54050d7a1b20ce486b90e903e607d4815856d1bce433c0e48d97014602440a390291c1a37247028e13112a38026cbc3d714be38146e483af1c2535ee6bd85a31b2d43a686b90e903e243ca87ac62b047943ce86790d906722a040518091028e15b487990291c0143ce70484c11f5e20fc877c05b049237246be8de7029e00bc05c8780a1d3433c86b90d921d201a487780a321e340b40a350ef86722a0654090ed9c1243ae70585a31bcd43a686b90d921cf380470290e5a1ca0aac70650e5a08a382286bc04100d6))) (q (q (ReplayFast.packedGroup 6 0x460e23a9182a34f0a241fd51a581f6050a8d1c1ab03fd22ae455876ea34311f4113519f8d720a628cec58d02b50e1e2478386a33710cc8ccc777096d3d3e2478f4ea32f17bc31b5177886645da8cac4710ecd448e31084712245464e3bc86210c6d46462358425096d463e0378296a31b41bc2b6518b8dca46262458770a30f15340635185891e0de4259518382fa088a8c0c68904f13d362478f4ca06f195c81b4f7d81f63df28bfc8170ff20c3a8bec71507a520264048344a02b188c80a51078862441a775cea71dd645ee344827690131f6c404517988de44721dac259061e11141da517788de12da8bac68d0d121da28b9c375097145c62388777221d3d361bc8f4ca2df0bcc189516d88fa1d9a8b5c7750c6d45a63ba91678e2a1d928b2c6d50ed1453e2a6914ea2c70a448005161890a1dba8afc4031f7d3ec631185ef1f6145761bf915b886644f28acc11b06c5455e03a81fea2a303a48a851558806127a8a9c6e50ee145460718022a29f043c063514d86fa098c172514b82ba0ee28a4c719031e0fea8a3c47b0eea18843b251458bde417a8a1c6b505313b3e1528ecea2831a2413d512f8c4644ba89fcf550c4a0cac3b3513d8eee02d289dc26322721d74198513984c60f4a886c46d06e2443289bc0eb1ea944d621980b4a26717bc31d45e58bca3ec2898c06f00451dee311877b225f17bc896c6290c6d44ae3bd91298c52449e3108638a24b109c05a51238ef61d9a890c77b09714476246911ca23f1234238911d883612da88dc471221d442624b9108a233122c3b78f1d0469445e0b18218a22b0f6422b8330a227206445751118c4e178c31b510f86f2443624784b8a217119430d80db02de0872884c117211110be2179107870202d2882c11706d1440e3468276a20303ac11447bd8f921ef278dc48d081e3c6a87fc04904e943f60c790fb8e320fe287cc28906c543de3418276a1e7188c1144419891a106425b50f18f5e1f62877c493213e0db2276c0550a261a9c0458fc909d93ffe0f38ffe9ebb076c2c980371eba1362876c683007e09e2875d0e30a6a06b405850e38a6a438a82ec68120b943a685683ad1b6900060eb90130fc200027b0c039215a3d847e150e78086062c10582210c213c9e0368f26a1cb1e6c797869b00aa425a0cdc597033543860968fca86c301bc1b050dd8f4221fc86cc69b0d7d435634d8faca1a3010c827818b1e92423244fc8170ff20c4a323c0290a3e3ada140c04504f1065e3cd87b51e5e1e741248fb5029e191c140889f032d096e1d5825a85b3012416c4d978cf6365a867c62f1e491bf637e839ea09f010c8274e998d1e013474c50cd80920f2c13a847920194326024868d079e09ea863c8550b51431601481d7110942fe347804d09c942e6016808aa16f16cc29588a2a16b0b441e3827a8b5f16c42d7861082e705cc12f4f33809a158a74ec04b1e65158e1618e9c8ac315842b142d985b21a0c1e2c3c504f542b61d690aca15f19ec26b50ad8cf2097a853c67b21a1428635686caa12b0e541fc4f8f84be36d67c7840a82e736d40b9508b82a612ea141c6a10505418e534879aa08b0fec5d7503d80ee0a727e9c6a100aa04cc19f80891fa60a0a818c321053a193413d827907760c5c7bf845b07c60a5a190c321078609d2816c6bb05353cd618b845a89530d542548f34a04f014418d8fc9010d407e03480b0a02700dc1d5825e9f9b14f401f82db20393ed602f909690c3213c4304f9d8d1a09ea766c39509260fe2762c5fd0b793b0e0d0815a9d83067c7f24ebf80ce07ac0584ebd85b600fc0348e9c9d771a0c13c4791807219ec75b83ab10761e4412f4eb78b26136274fca690fbd3a7635786831d3320e414d827b103a09e2707c68f04f5379e7e8856c9bbb0c8c13c4dc5839e370e37d85a30f131e244214dc180ce07ac0554dbf8d3636f67d08671112536ee01b84bf029e407c83e4db980d614d40574db78c6212ea6dac7b30fc93696020853b015d367e33886be9b3b211443f8d998d3635ea6cbc0392142097a6cac69b055a0a0a6bbc055055a424a0a6c037029935ce0a98fcd1ffd0d861b09026832f053c0e681968df7018437d4ce38dee3f0c38f8863106d2b7e18f81718da205c244ec7ff088d20be319880b10dd19ae1ca83d08bbb0bf433345db8c0a182c2b7459f8c12183c2b5409ba0760c6a001c00309ce026c2cf85db00d240b470145db859e38322cfc09b0b3e1bc403490c51c21167e872809a82e3030417f40039c06000c04d90e502e2026c0349029215d05c670485351c19042624884b88137026c70141058aae3ed204dcda71c020414335809b021105362c984d48137000c29e8e0b0006092402d85011f5e210c7b9859f0bba20fc3d28f69098214d429e85db02e2026c09f8d7d105e02e4019855901ba1e04109814d0309176e867803b0bc2004c0338de721da16142ef85db03aa073c2c88e051b9206241e48e1282e3000c2cf85dd0d4e14d429e817090f30cac809417182e236746f390ed1c0a075450345dd8a0214f47058faf10863dcc41f8f69039221e40f38de70b4617742c88e130e82385a43ccdc91c2e00dc7e187411c2520be6e490b71af9167e29d8e0682e3019c2cf41098006041429a8e08820b19ac001817110f204146da8dbf1b7a36ec6cb90b50a72) (ReplayFast.packedGroup 6 0x14c83b43518542342c64f84551a2a0f9466b8ca11a2200ac69581d300a6182430690551a6216f41f983510f36021c28085131146349a1a8c5a503a6014c1508fbd0f521ed41f88d27205a0cec1a88cbd0ae206621f9c4551a2a3284105812d15d232f40978cb3065603d21f2c20f0c121834106807307e60f947b385b9038d32861598ce4993f115464f8ca119ea3462650cca119f2329a64fc4550542460464f82a1000e430a685c4550542113c22c8d251a161a248c08325009209dc1ea8747193e484c6ef4c9f9a1a329c64f82ab1941377e3078d0b0542460400386092435342e69284550542183c3048c9d2426377c6508cf91a16329a6efc2a108aa349464e92130c1e18246ef8d0b1a31377e15084551a4a3274909860f0c1233d4685ccd50a6215aa64ecd0b193a327c1518ca09a4b11546928ddf0ea63eda6efc2a1089e180c3448325078e377c3b24fb78542183c3048d152426486c304860f1f6e34523dcc20b04221ee2692c753240a0cac1508d25000e460422a91f71a2948161508d25000e460422a820b042203dc8fb87531a2947de03781429a4b1154150844f0c0634948fb9181064a01141e3876509620e1408d8142a3ef1d4c15084551a2a430e81486090c1e484c2b74d2588aa0a84326864f0cfa1a2468a829b0ea20dcc9174d159a2a430c6534d138f1a421a65eccc3056632f266bccdd0566335a64dc4551935343669291f69a17343415782a91a15343668982a51a19346668c82b31a1933d615a8cf49a2b481468a82a51a21481615682b31a1547de68c82ad1a25430e64f82a71939349615a82a91a2933e615882b5193933d665382af1a2133c60d681fa99ab1abc8614ae9842208341a8812a9067079c05547b9865603ba3c4c689065a09e2288c9b102de24b222acceb0f72115403382a1041e08343c4825107e61abc7e892051a0a430c6808cf10d3a140429e8535241e33e467a81bf1ffe16840e48833199111563dc8ceb15d2144415084550f131e246734455a42e00f4107844f0416115422c80690d5e20e41fc872f07a6062a574c5110542115422c87b919aa1e24673825100d21abc902883907f2430c39d853503f62ba23c4c51119da0a84151878890eb21d415882ab1a1521d668682a71a251ee628882a119da33ec158878999ca485c6754511854218243068875039207c40fa81eb1a4a47dc1289055240a16f491487b91146144466a8cf519f233246788d0500c21e223dcc251240a07ac0fa81f1041e0844280809f0046132466a8cf5199201846788cf90b461ee2914c6af084220e28fbd1f724513496032806900d63494914c2a119d648ac90b8ce49a4b18243078d250ae547de227860323ed485e01f9180a41f182430685350a7a16e243ac875007600f401f8041089e11646568ce519e233242ac8d090eba0f6490b8d02a14319f48504ae98c1218340c785bb19ea2ba467c50398e2a0f6243ac2a1089e180c9148ceb10ea02ac916920f0dbe0dcc8fb82a120720a6c9158ce4a41f083c108920ea45f113c30186df0d0a1d92916c20f0422197c330802290eb01ac67588750b3d48ae67382a719f548a6150918119d5489e3a7876495d333245748cf0a3030c948c04ae98b46164c0e78ae8a44b3f3c84950b58d1a42d20b9c679076205ca911c68305aa1b2a910c7e11f41487e02180eea43b083c108825100ee008a90dd0290add484e1a8806f2052484a90cc2a50111485e1d88597189548560358041240a14bc32984e2a0cb0cfc3509064a427183c304902d0ad1484679084a0a41b14842948d1ca05b01dc81651fd904a12728fdc7ff1051349600a80170d5247ea68dc6cd0d6a115422c867d23fa3f5439183f889db074c2d184ec8a23144490685070a3a3492288cd1b1a3e144468e520da41a349a907c6510ca6008a906c5051a55482e3bb84b8a41313242b452078a6a1b2a902c20f0422131c0208022a40729f450b80db148513567b4878102c21352900c70f0ec947fe38786fea3fb09448fdc67d08b2183436686670e921cf437f47898b261e228fcc19b209a33327d9cfb301bd47de3a787490ec90f3e02483cea0db017483651f5841e082c0248184a3e71b347ea51f18d2e1afa8f7c2a903ba022a8f6c3ad133940e6107821120712c2e5218b0b01a22fda687c4d71f9e0222651cca3009a010464e4ca3994600fc68750618b3a014c0e59060a3d71abc14d51e9890612828f3c55b0aae32ba8f2c6991f951e262d087892085478e35d8e9980ee3a621e3c3c704ed478606d821aa3bf0a2420e82eca3bb094c1288362a3b7186488b51d99eaa010c8d051d7836206dc01151d5840a186440543cf879e46aa8e9c2fb06d1474624a862f037212ea8e7c495034a08ea8e6c62f034e08f28e5c62f034e12ea8e4c495036a08ea8e3c6192379471630c91bd1eca18ca8e1c60b0c0e16f23e9c235062b1f4c3194311862a10f418851c1914a3c7c2459189046a1b8407d8572a37f18b484d8572a37b11a4067821aa377032407d8146a3730ddc0a451b788fa1d922cdc5890b96166a8dac6d522db18948b651a18c4a46828d9c43506ee153a8d8c1ff0e6e0fea8d7c17d07ad46b6230916ea3571a3413e45f98c4a3cea2a7c28b05c90ede22283b686d717e42a7859886cf0dac2298366a35318b40d085eb0b79)) (q (ReplayFast.packedGroup 6 0x2e5a64dc46308c22c4222cc1251e490e66216871522a611dc096913105ea11641318d1106de11441cc8c9b065e1b7436d80f11fd200748e98fd506c511668988715085a11dc91f8395103a0f4c301916508b144c68988463248315f45a55131890a128c4118825114a1f246909130a47f48fc2318b34a47f12142519139904a1f2489c523da11e085289ccb3508c644e291dc62d114548e62be8c909b5b36b42dd51ada3f646b291bc4f10a8148d686b8c96a467033c6c0523184d20f42917c25707a548763e4921ca45b2fac65e8c68a4572f54914ccbd1859489e0bf83d0a43b118c8188c97197a300290dc463192d485e032806d03f107be0f784baa4270bec22d520f89e215b2906c1ab09ee16fa904ccc3240b3c7411950fd998643f411951f98be207f28fbc25520b93df68c48f7d046947d60d38c92a3e333ac40e51ef85f2116a8f0c47304de1c5c1e950b1834642c28dbc47308b60f441368fe4a00b09bc38b83d6824b04948025091824e42428d4c20f072e3cf28cdc5e903fd45fe36287170ead421e0919086a2a709b40bf83d6a27f1ffc3e65139966a325c6335131963e325c614511784da3fa2880cff7000e3fd287cc073053543b60bc81810045435e7a284a2a1ab069464950c39e42128a85bc6c91d75349e2f38d26a15f0f541e991f508b5429e22b844d07a5421e08e8022a0fb194c3288457089a0bec1ea83d3009241ee0bb8022a0f32b3c635819317051bfe1cc86fea0cb0f4c1ea804904f11f0e3e1882aa0bb0e5c0114dad8c1615a26d3cda91b4e0a9c6d645dd9e92177422d505b89062e0a82bc0451d7541562408c14a09f08a411380431fe941367a28438a07b0e6422d5035820208d2818cb4d192e323a698cd3107b140962659208a0272f1c64b8b009fff11cc1dd8f349fc7011c2724fb79a7e38647d1c069052d3e7e1c48e3e9f070e3471f4f6b9e62425a7b3c38b1c7d3ade411849c9bbf125422d4ddd831e07ea6ddc0451bb9365e20484389b2b199c696829307ed35de1ca8d109a63115c19b4d2d8e461c9c3334d2b8c5a15ba693c4f10b7d065e02f8196857f0afc818469f8d4e1a7a2fbc05b20c90dae2fb836a9a4b01548f746bb8d7640f2691c05d20f113ae28384ea9a4312248a94d1f8cda47c23d8c6790f6134762c691a89a3711c48cd4d1988f644fa68ac467222d344e15590d49a2311cc89c4d0d8a5235da12dc03504b5342e01890a699f300dc75b43fd82ae0ff267ac04720690e4e1268392912b073444a4ce388d2331a64fc477193d338601c90ae99ab0b2466a4cdf8d5a417266ec51f2099066e01b819a99b7019c7ff4cd988f24402190c2d10641335e03a90b690cf01844334cb989224222649c63119711bf63448c9287830f0437e4cd38d162492668c4c92439333e31291b6999b0b6c8764a818a762a02451c0771145332e24891ca998f187c8f04cc5845247640794cc389161dba660c289200132fe230849c997b18748de4c978c3e325a65cc4970252090a65bc0eb230532d64368632996718643194cb18372435a0c6c18d046532be0c98232995704640a14ca98c62329e08c8f24994b18cc7d1876e9947124c87c4ca1834a12541fa4c9f8e2a1d8a64ec4710922466a64dc4570896098c1984c9986ca0da405f9130992f034410d4c95807e0b4c8c04c93808a0cb413e4ae9805619c444249eb8086087c82b904e8dfb055437e498380aa36524a6cf851b2d249602584e490bf1a042e047b98a5a138a3d9c06702a6079c0e1469f8df61a7c7da47b18762097a22cccfd19d60c94344844f08b20f1c1ea82768f1300e433d8fb885870b0c117477d802e3f8a307c57103ae40943f340018cf600022b8c67b2025147628e89fb02ca284228ec16f02d227da1f9c7df0f6a06621f8c6b120110fa633784d68407080c67543e589e61502117c0450f11080e67e845504060f941178c9d0e920f941178455193a1d3c301844f0ec908be1f282a1089e180c8c0804907d2489c11743e98cfa0c9438a827687cb0a843078609242615bc357902906a6005c0398d1b05310f1e024918086a301348c0422f88aa0a842278459193a0f5419290f6840733f468584550542083c1068c9f06a2095c3449181064a01241e38007004a09dc1d08203045e328c6538ca5192e32a4337851d1d6e164c41b87b31ee6224483e908719321bdc65583e9037a071c0e48f82845f33ec1568ce6840733f41a8868905420c9413b83a1193e0f1c6859181009a01240128007008a095c22a86090c1a0f9490990550b7a0fc41f982031986330465c8cc5197e4834117904c87e7337466c8cc719b6338466f866f0c8e164c37b885e840701441018d2b1a3a32c46668d2d241a04bc0e5905b23f1080e10185a51a62348c669866f0c8e08be7b5907c8407080c105820d07e6092c1268983124a2534234822f22fd0fce2b88cd307e632da2b8c571199e3344665920d0d2e338a2b8c3f3196632d4657920d209a1bdc68943f383a6014409780b91b76347c690920d20f63e7c04343f18c1218342de80251946329464b8c931932325465584bf20fa164c0a780b900b216943d889eb0ef90d4664d84551a2a32841a8800700de32f41f8812d025e1ee465943f18542342c64f84551a2a0f9466b8ca11a560d4403b8d270b46144c688802b03a6) (ReplayFast.packedGroup 6 0x2b64929d2a1256d46fe18e84750c4a1c543b486d525560984898820b17aa307c2428461256e209442b8c15072a4ab222cc6311e821162898c12d063a4aac7aa80c904c211d48df848924a60bcc1c491310e2a118495b882519d248ba95bc4610945494e8df848904c2494c5b451bf825a0c749558f5504c21894105899713362f545ba8c1f09160e6423084a3157e208c8d091d91e3e22940bc8c2d046a32bc119876f231203ec617818f0e321b848df84f109f6308c056802300fe175c06185af1a8d4aae3bb92aa846f3c7c40182370682063c95ac27f07e94ace3eb87bf03c5492e24a924a93d327944f4802285031a3414083d0a1fb122c78f88a521f91a361e8868d07a94ac638c85c2a55f12541fb52ad892a48aa6efc3951bbd48be42b922f0f0d4aae18e92a98e2a333a926c15d234148ae1e9845b04ae0bc418750f18b960632404c101101240d26b0c3d30d1241923cbc17108b5111e8788136863b490423b8715040a493491592a908d2033c1798d61071e1e5c3b486d506261ffc18e8481088d1e5e309879706394aa6926826124562fd4953c463254b1204951c4a32543358c411522ba49a307c231922b253f209494ec48509454a6e1c48d80a49b1ddc130929b08ee1c543b186d5249a15f4600529b8eee4a6a915c2610f9248aa94dc26117aa033c23b87150ec630b436a8cbd0f9a1ffc188825707a60e5460a524d88d2033c179924d253344fc189529580da06f26b0c46907a60f5412b815d1ac14a4e179830ca45f0e3c917830c9ac3358410a528d8c5e090a943c55719c14a0e24486e5068949a603e8ba2a4af18c479b48a781f6229a926c469197a40c26b1c8a51a41358689f830c9aa735846a982b11ac544e63e687ff06213b3e9348d411c360ab4723426184c210ac38a82611a220e546b34e919a4230526b3c57d18cd357e68c8e3e87930f248d0431d872a3172130c261063a357c23991a107924a6a6afc31d0802357c20a91390f7b15f463c473f8f7a079218fc61d2505098618e84730742359c31291a11eaa0f243b48e3b0dba0c0418f832d251a380c7178679007209843f288910e0a1c3437b85911c7a1cfc7194d679abe359c748831d082a100489c4ea58076495a748c12d17762b6459f807d1a7e31e40688c7d1b02059478e803b250e37326b3c42d063935560d190d299db33b47528ecf1acd33b66aa82ad05663a4218ecd5f063a4a4c94a924d253233b440e84730e2a4a6c89cd13908714a6e3128f5506561da294ccd5f25264a549268ced103a317294bc0671eed493694b91d324994a5e38a82f508e60e5424990aea52b4a4c6af8399249b31745dd8473103a180c9268202a5270c746af812d07154a4630e84632507059410c5163854e386a18ec31d23e2458a926c6d50e2a1da28b1d24d063a47c46af83990bf20c748b191a905ea1c548a98b3f18f203444e689d1025a36040788c991fd20044937c6e910720d8a8b1c31d0926458c926d24d23a638b2926cd5f18b9458e18e84931abe1ebe1cc8c5c896706a48b1431d9abe11cc3d784b31c5a33ac1cc924d25063d241ca871508b647bc8f083d307aa34b4136831d07f23d5407c43bf88ae0efc19847af9abe11fc7169283092a1ebc898926f08124a3e5d1925316b149be9378abea263307c9298b8a8f5f357c7169283092a11fc1cc85f91776307c5c58b3f020240d43ea87d90f921ebc4038c79192e034421e9130a50731741cc91d29abf109c9414d559aaa0a9c6af528d89ca42fc023832ea517003c0108184a513124425b528780260612942c6b50dd54a0e3bb913d08e612dc22884730e2a327c19283d2a5030cb41e952098e32063c904527f81ca031a93ec12521a51bfe2c587210e221bfa0c6c589031948162459205231149ee2f585be9dcf122c7735279872a0fd293bc4bb00da3c9293ac473030203b4111527381563c7401e8222a43b38646d5833f1c713ede106823f04753c7601d80aa9d83049411d46b989e218b42b444b39e3a11cc2598c1f13a204b45dd8e2d19d63edc1ca845b1d820fe435c829b00de47246d5810117153b067168fb7072a01cc14d86af1c6a0ac415a8e031a7e09b4760921c9f6f09fc14c8fb70d5e0ad471a4f1d88e612cc78e826305ce1b24938c58318e53c7623984b313a204b45dd8e2d19d6386462e82a9072a0fd469f8067243a067c78e5243a48635926d6c62d1b5949be9298aa8a4db121c929526ba4d60abc1548e00a4d734f41518d3aa4d349a415582a91a9149a671082b51a79499e1de845aa4cb17ac922521d88e6019c90e80aaa4bf069492f8ca0a4c73b546b282af1d4149861588e00a4bf0fe435c829b00de08ea90ec26d243949762f581fea4b71b2417552598e820baa3b9c7190ee546de24684b69e3b11cc22d91b702fe3f92773c2f506c6222407d86e11e3a08d2772c06910713b8e7738ee30dda3b9292bc01101e1495628086bea4a71b9481a8f1d9e3a4622928c5911de5493e2eb81e4a49b23ec2048972a4971ca40dc83f887cf0f9c8a18f71052e463c924c073237d491e85d85baa48b467c7b8829700e616fa921cd5d054e35ba91fce2b1f46354290ec03d07a1474e56784091769459622b83d8873317e41cc48098dca2022898c13705520d021ccc399090a326c2518825243a49027eacb69197a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c4528d1e8ed71b843b54cbd997a44f45d18489251d44f665e821502e24b9c5948b1f15f2122481a8f1f104644f459f92eb88be128a973ccbd02e24b9c5be92eb18154bde23184a2a5d7121c81a87d50f9205c46278c97087a2022973c215197a119c97592ef25ce307a977d13d04294bae2338489227a4bac97790c3a18640d297ac82309454bbe89e848925d6119c25188250f92383c5cb52eb971640d43ea87c91c1e31f289ec37b086244f2818c4671c1e40c25e5cb0108c605c45d584a3104a1f247078bcaa46b118c91a52e982d22d32951c1691bb532f665e817125462c7c6058c1f08c64b9e94e88250f92383c616529f8f924a7a951ccbd0f7a12240b892e11652118c95152e18912117c95152d3880a423c68a522d84ca02741775173849e0944173516384fe217282dc777200f106c25a4cbd997a15f45e34cbd842a0dec248846d1fd520161cd83f8842b08545888b9f100a4ba41208b6902e22f7c2338cbd17d53f568b18822997b0a247918bf4842b20140b892e9042a2c045948b3f08ca45cc57c84830946208c78f88a515f2120c66192b9231208cc38c80fb0dc2063c96f8b34842b4ba42348215177645cc5ac8483094620943e48cbc842b4ba410a917318ba11a482d84a3104a1f249164215a2e6201410a8493051211a48038fd50906128c411882525c20bc49794fd588d2121425188250f923f52803c17125dd08569749173100a2e2c0b88c4109260a240678469025a107c245821525ce0bc497992d2842b310410a816f18f908566c18493042a373c3e38043114a43f4803918908ae4baa979cf1f114a4ae48c480fb25d54bc628986a711154b9e067820525cd4bbe5be8f23890a3c8c25180fb10463c7c452823319864624976c18f0e321b841ff52eb8dc20db2974c777100a11c444e911d176932f665e8bcaa2e70904402489d891e45ca402c805113a2da49368bd4913b201444e8af925d22c7a44ec80502e222745be8c0b25d30bcc404c4871011227644e92298afa30a2402d22917aa20145fa848102e22f7c5888467094620943e48e0f18054b9e96c92e6a5c3033c97052e7819e11a410283a5042948a6402817124522ca46208c0b08d24a92914c80508ca48a458f92a5167d48a6232889d183e121425188250f9248a244ec0cf05e6122444e52e39ac61f1a44ed2e1115234821d2c3ab074a227418652d988ca4b62663c16302de2baa453d16f227e331a402c80525c62e7a402c80525c62c02402c49102e2033c9718bab17460bcc24486e525c2201445352e589123052971c43125c5229e4538344a5c71ddc2389288a5c311a410287c910ae1e1c10a83a706194b7e14483fea5bb0bcc60a52db8736330296cc7c70f9a205c3ff92d0a5af09fc1a152d1888a0e8c18652a98736116a913c2f51e8e0cc402292138d0609ea8b3c349216536866d090111d4d458e78f92b89efb414c95c4f4f9e3e229487e84571a3d391e39481ad10ba40b493d4e0f88ce18740b782189a3f122c7be477d8f9208621ccc04d1c1d0d2e61c8407159d09a661c840318b9098619a8331008a3e720b8cd67082a11dc13481711ace124c1ca820b08b646848288f490bf20984660828907ee4aa438a83d304d61ca4391872707321df41a590bc87331ca4696873713ea23ec4f885cb1c65098613082690c4a359c1ca8715257d0a068b18e4684d3359c20a81711ace0e5423b83990502330438a83d507a609a407c47af88ee459a140c12d04c205c423b8d67072a124c14092d1071a1eba1ccc12d04c205c423b8d67072a124c1408d1f1e9e330491383990352067c4e889cd25aa008c65692129a3f04b4130817108ee359c1ca849305021c1c130812d071a0e6496a8d8085034b5c0778d1f04220a0296bc04500860f4296acbf5019e2cfa969c7c7197a31f2968c171259f123c383470d959e31a48df8b3502ca34da383c477084e4662320c70d0c821c1a966c6e11a554b2e2478d1a8503484c14052c988c20c3a963c1290c623d046a492c58dbe1b3c2b752c388c20c4a960caa900fa2d6295fc4771ac21da27fdc0f91ff5487e1ea804907a50a0690f8280a57b35843b14d1f9a3e03bc108845aa44f09a491352bb891608ca95cc48b04694ab62f88548a4df3fec01f83d0a4d343f441151d3a3a63172923c2ab1ac948c6278922f8c5a491a8d6c6e101f60d9a8c6d18d06cd09ce0c0827307ad42be4168770a087094c12883649ff70f4434682788e230e5438b87111b29352637386e90ccd34f63709188836b06d40d780229a770f2403983629a3f115c17d80ef008648c21e4d26f06d105c60b88415079122366a48d3d054e34ea1e4c171085646b4130812d07060f247aa87af9ff636021e4c26102e204b48d683830f5e1c5471d83a107921d4439c874f1c6638f471a86f70cda1c14446888f1f7a21f48218d3f245e49a429490af00fa347a821c0b31e3a1404027806b208638c21e4c3c901e949a69348abe9ff73fec58880d118010f261e48ccea5572b6403e8bbaa45f2ae403e8b9ea37f2b3c03e8bb4913f0e3c44f51ad884e05c2898d1ad256d42be24492ac9ff7033c7fd431d8b1a18420b8c261255644c418e862508ea04b438a8769071246fc2fc8f5519d203240b890af09122fac17987bd08c24adc9178824a15f0e5424a90aea55b) (ReplayFast.packedGroup 6 0x1c0954ead808641ea74dc25105c93a4e8f38cfc9ad311cc88a4d598d0e3f8a18ac3150465355e02f82849aa735646b48d57054e0acc6a94d699ab20ad41558d529aaf355c1568e929ab335646b482a3055e354a6b4ced3054a35a26accead1d360aa46ac4d3188e6011c0258d30a557069c2f485baa52b0a8c701505d88ea082c7a4905d08b546e69088234a36f121c3e951798d421eda8b7c4830fa545663058572a297175453f4d1f914a3c7c17a83730926347a8a0c37d0146052a89cc1192399447e0098007031540c608c91ce9e47338c6adcf45256d1fee8b787fb1a41355605191b8997b036c36b913919c5229e240845f05e6348445488b110ae0f043cc92c90746127a3fec49519510d2e06d86d7114d085610a846f0696447461c434b842a11bc8188025197a1ff41a58a708ffb32f410a846f2062447c88792e51aaa02d420087fd176935562378f23221e2ed460a86e50ffa35545f58c6704b2119436b830f0ff2200c1a1916d1eaa0aa4155813f1ab641d46ac47fd9aaa2fac633825908ca1b5c18787fd101e333c8d087012295447e8ac8cbda2f208521a5c0eb06fe088c7b78453065e0cd40249140842b447c61c911f166a085489a911f159e08540b181871b99085688f8b35236e447c1bc8c15206246dc88f837f06f20d2c5da847122062fac23392e504b20bcc2198eb118d2187410a80db18cd0d2e1a58b35176a30545f5846704b20bcc5678cbd0daa0c3c40084a52609490627c85c2997b11c40b184670ec646543808613197a0ee28dfc48d1a3546de012911f14e145660128a70a06310c48184ca78c6212446535031a06202d281ac28922b140c62188025070229c423891b6a0230964620500783520a441fd4f23a02243fc111434b86962ed2307c02d0c1d105e20b8423073d37e620f82892166328a6d0c02b25e1219e43392949aab4b745f5426984d22ed2663c0ed02f6088a5e5c03f0155219e00c801302551c3636e87130ec51a9621a81fe874b46840ba8d55239d0a3e0cf92da842b081496c83a5043900969778da11abe00943868215051e1ef4242845f094620943e4930687c3470c695428f8842394210ac70d042a100c3de40259b42357c096870d1a120a3c6d08171042a38fc1c582f51796394421b8cc7092648b40b88437067604b41ef83dd07c237e47158e8f00be1a9414387ed0fe63da442288671aa215f40124867a5564b0422f8f22804b02cc28088671cd601ac29785350156398473e802507d1331e386812d051e38fc120838a9797100c2038ad882133464084470d8e1a2f2c89a8da108da401c14791bf051e36842368171025a34fc173801324e52f2e6d08d190e1b1c3489a8171030e331c6e6470d9b420dc4147870d193a490481887c71e3e15f45e58c29206a2e52752c48920691c360b88187198e46d4386812d1d4a35d463380d1166946d6236911c9d4b3a942f04cc79f06331c5504f8382c64ba26d0cda1051e04b424d8f82a2f7124c7a74da19b424bba775c2591c2d0e1e1c384b69b430a3c0b8812d1b4245ec5dd838d17ea09648da8eeaa2f70a3c0b8846f22f6440c8bc8e1704b22faa8bdc28f22f22ed26d0c28f02e204b410a917b071a2fd496a82591b4145ee8bd911f17d545ee147821502e209642388e172207440c8bd8762a5df05c42be8c4ea58f09647015007891a401a82dc471091a416a147c2a1051d227e07d8d2a851f0a3c6b344b98caa1b7a147c4b9051e08546af8171113e4b1c976c45f08c22f7a963c2891e46345a361c39b0d8535568ec90869a2f15f45ca489f999e1c3c3898493041611f47a4916d0c4a4b1a428c1b91925202635086a50ed912e61478215093604b425c8e3e8f8b1c842c585b88f2f04946aa80228eb305a42cd43c185e611943c3410988de0422147c28f07821ef2361c41f198112e668c83888783085431e847d113a45e460a8b8310120bcc5f542ed801200640c4428f842a0a3c1e08c5c85cf46848ec8188851f08541e082e702e231048b68ccf0d0a1c043128c790db627344e89201083e34b463e86670c361b0c147875907f617140c781a503722b6463f81690b3621443e281e100f60bb419282ea85cf08541e08c5d07822734105916d199e1a14312870f08fa05c424a92c718822fd423289cd13a21b540968c1f07120bcc24486e505ce199c63c86cd0da2034c68b889f08b50b9e20f86c3051e0bb4173803f04f90f068b68ccf08fa082c24892891eaa468425c841707820dd41bd8796a5cf03ec976520989260a242458cc124120fda95ac8570f0e0ea4187504d880a413468a520188f64802916c47b08b5404e00d801502550d06222838f256a0d027add0531a2932f67ad8d14979730a42438b94842b48b465e8215177609045ac848b179508561208b59042a05c45d58b0108ce0bd41b8848f202644f43e3522d997a085497792e702e248b45948b7d1882122c23184a302e220943e48c97189d48b691692fd08be4c1c3e4882525f14c1e59a93059c1e31a297ecc5d245b11ec97f8b8b12ae254c0b88b7d25fa0dbc17a8ca30926107c6758e2d08b610141cd839d155242446a486c724594c0e0ae83b2a6030e741fb52ff86de0a242498ee6a15717f485552fd86de0a242498888a5f7121485752f9a53a3172973c24119794a3e00c80f0a27b)) (q (ReplayFast.packedGroup 6 0x1a8c7398d510e8e1d4c74686cb1ca20a8416d82cf1c2e38ac01c8fe11e6242b2351c7f10a0a142428086590ca2102c3a0874d0e9e351c7378e711c8a1a8c36582a105b60b3c7058e1f0072018c7b590ac8fe3140432c86510992131c7308e530d961d04150840b0e9a397472f8e550dee1a8c2898d43059e387403187f1212d2ef626484c7177a394c2868e56977b140c28c8e6490c705946e847f18fe2218c5de4f03849609343c34f018992131c77fc6c90152151277ec48509413bee469817113613be62ad8e5891df15e44f085cf0b0a23bc05288c68e130f8c84f44b98c9a12e2381c67900721c0c3844aff82d2058c57f4ef580d24202779c0510266149c0444ef180a600ac0e882af01153b6674d89629cdb165c0cd83af1ed918de31586369adb19cc6b64def9db239b42868e628b4316846f785a51cd116862d185a11bed3ba60a78fc09db3148c2858e649daf38d41588e2c9d93140c82c928690d714ec340886a9d8f00e426c4eb983ea02c2419c06710653ad67e18f571f593abe02e8f969adb00cc6b64dc383aa370a755c0570052075c0454ea9a0b2066a1e2c049078938163fa82869bff014c0e88d649bcb00b40824de1a0e6022a6cdd063212535c609d8ff4881b10341c44027804e04d40444d6d8aba135a6b2c521217134e68178d389abb1c942dc4a7f82de29fa69cc66f0a0e402a5eec46f04451c262c886770e112ef62d086a30e3d216625883849027223415982ad1c01204623b862122d11f86315849109751a7e151869e8d57019c01e885888171cd45ee840b0d560b3c71546ab8e6a1cec6cd840b17ba1aac3f082c91db2147c6b247e197ba1cd46cd840b0e761aac5de8d508d573b5c1648ee08cd31f84856440b8e6a366c73087350e761cbc3b08bdd1b3619a42808505081616dc735440b8e6a1cec397876117ba366c334851f0d56102c16d8d508d571cd439d872f0ec22f746cd86690a3e35c41708eec88171cd439d872f0ec22f746cd86690b22147c15086ab075a102c69c82e11bf91aae39a8bdd1aba0b847534669854214043558f011e1219a46b6802d1bfe2ef487492231d9119a61708ee88817075420588110cd23cbc4344669902620444478f2f0cd1366e2808f14987f3eac7f04bdd8a02192435586ca97b3498c15482a31ab92efe1d583ad1bc92ef628f8ee893d70b544f54b9b805648624f5c32320ad220e3538fdc8ec31cd439e8e50845f0b6c11746698e1219147da46498e6a1cec36386690c9218ec2bf8577178d1c0e7ec825e8db3381470d82a51a8119a63248f050d0219f4341873d0e5e1cec39a916d193e1c343b086210cd21b64381857f1106100c75548838aee313a381c7030aee312a381c40304b23ac236cc6d917ba100c72846d98db230045ed85d308063bd236cc4cf0db2100c5ef85d31e011b662678ef28cd319a45eb8bf117ea2fbc2e984cf1dfe3bc41d68eb48cd319a461f8c751676096465e46698cd21b5c61e8c7904b2174c76446698cd2133c61e8c7904b2174c76346699dfa3ae42e990108c933c14363867d0d061b1439787350c922edc8b68c9f0e1a1d8c59b8c3b18de2fb4636816f04b2036c36b8de113d6366a324c6c70d0219f4362872f0e761cd4324870d177e2e6c7818bbc8c931cd439d872f0e7a1b14341867d0d022f6433484030c921b6475482590e1a1d843108bfa8db31cd439d872f0e7a19a436286830cfa1a045ec86490ec21884644464988063bd477d8ef31df23ac4783803904b2136441a88371106224438186490af21b62755c2591d533abc75485911d552f6664f870d188a2f646218f038dae3c0a928d0d71e253c2e2e38cb29e0f494477d4f058cfa1cbc39a932c9e073c0c7854a7d8afe161453e4dff8a12074478285b71bfd3c0e78385911e054cb62388762a657414c11953299a2a414c657512188e24482993cfd508714c963bb9194a6471c5498453218c32185450d481f85e6207c690531f80de47aa8edc48919492ba61598ae88e1b11ec386428f883a0a3a3d8c0350f61439623391daa0870ab487247eb80c61faa26ac4bf09a932668218c98a27711cc89d43b588ca0ed26b9c06d1ae5225e25f8896a63b171c5c8531b9692171c5a3530f88c64c3a98cc6151f4b3e94319514b8b66452a98bc46904354c563e492e4a62717c42f584fea623004400380f6a61f423c10d4ec382ee3b0a8dbc101236d4c362418caea5b305740fb51598c5a16ea302c60522b1452e03a84fe9ceb36242ad8e7497934b648a54bc58c2e18545e245cd8b9a2efc2e38bc08b9b174c2e68bc89a631c5c98644df9a62137a986c26f0d214c2e2348218a61311dc3b4530788a211241e951178032002c079433188e60cc488b8334a60b18943b452fd8be2151a41ec46b10794be669f8e35055a38626efc20d1bbd4bc60c283d6a297452c50052ef865a46ba974d0ed044d4b96231821aa5bb185c30a8c74a5b7185c30a8c24a5b317642e98a04a5ab175464044eb80ae13aa960c9ff0baa29da761c58d1d8547de30b86151509479e312904e98f719fc34183d295ab479c56a85cf18f5479e2ea85c715ad445630c86170c2a2d1a698c04d1a610efe23983bea0f711d48fb83d507a6093c8764fe3849e09441754ed3819e246a74dc24f1d353b0e1cb8ec285030a04702412b8012) (ReplayFast.packedGroup 6 0x31fc2e58ad892271b5c588490d88263b3247ac715235d23be22f915491b7045c8e74849909e2122463c6151f4d211e6fd886e86d30bd41b98368903f117c40f48399e3e22947888e6322c1207e20284a08fe3105487e4703892e4412331c729134d0cb6317832c8cbf118c77e460f855e183a32cc0fb243907be0f7928882131ddc084440f891a103a328ce291d0e0cfc6d9460981d60cba2b4c15d0431159e234831e899b1ddc64f440f881e4252265c48b195d132692182a505663b6a263ce651c2d0ff61fe845a896b3634708830b1cfd0e1e1c380b48897122440f442f88e23faa211c777085d105e43786328007105c21180030afe274a001c4c900063fbc26384b513a2112a263c4c9000615b407d84cb0ad218c422585c5082e108c48f84c709161f4a263c579128d12d620b893c8897105c21188c70006132c264856d0d72131c2a08417084604f44778e32882f000c381435980fa34ca196c1170fe108be2ac85571b15051e24192b680431204251401d89163e9200bc0a50291003e70288468007196432f86eb099a08bc37083590bfa18a400b894b000627443a6800e80072ef400140178cbe19641ac85670c1217f437587770cbe19643288021002e198c2478471232a1b7c17a837108b612d41b183dd082e20e2001c65f0cb20d6431485fd0dd6133411786e112962744001911b001f1ebc211891f0b8a132426386331cc239ac4368f07114a17c400e40038cbe19641ac8629084608bc2fe862d1296274448f86eb0ace13342e286e1001e0dcc0a38149019218cc39b8751000621bc0ae8e5d19b61f2410b8ecd1225000e1b98149028e11ec21189d1123e17143bb874d0e861d443b48633065a21b400183d7114a3b5c00e8d550be225a200ed18911b5003e32f865906b218a4211822f0bfa252c4e8891f0dd6159c2e28651001e007436f80f7028e050c1ab83530c661cdc3a18751264621bc3b487c9089624341fb8913136e383c87280a511e9274632f865108fa44dc36f87690e861d9a4a5c3590c5224f21acc6590cbe1bac26484cb0ad60d6408d8ceb1e82188449ec8c708450d2e234834a899b13242658631025215aa117c6e10cbe1964375822f0482417c211893d115e1f6c410857920be108c26484cd128e122c119818f22b227844ef89418c2a252a49ed1890ee2121449e8941133711bc28fc777223908be82f84230a3e08bc463451fa0be108c28f89d2845f196432f86eb0236090482f84230dc2132400b800f0996131c00e899b0a8215ac85180a5014e1824316928b13b2051c07b82f5045e123c6f78f5108da1c241e4422f801e007407b891f002e27c411789d108f60bd438a881d07b211441e449f188f64c8c91349d9898e196432f86eb023613248518541014a1944120905f0846132c2b5862d123e1b841bc83730dbe4c8c4e8c8db091623bc7d248c78af2231a4e0d30d1e4247a24d3c41f234d266e26484c70a7d26262bc8a7c8e7f0c7c0b2873e92f312f4250490d934e25e4671890c92e7121c994491f8c32185c48f49578e2a1ddc667492da26e37b247dc2591d45234e2eb808303c9141638c90948847108c496847d0c4a141432f86510042005c00784c7003a27c489b8f55131227a436f86d722da1da472c8e370e821d0c267813f0a922762282c8d30a0a26240128423125a3d5c3bb89d1090a4adc41186310c5a3c7c452895713ea08cc11a8cc323123484986818f01f61c64370899b11f62704249842125be0e347a7450591a600943bb88d31df6274473c8405080623ec4b985050b06276273cc9d1084624b423c820b099210e44118f1f114a12147ab86310c5a4584690877112ae27d44cd86e1264e08cc17a80fb0b4e27048778e428a0b17c4780442388462744231850513e2187494f82189ccf121495b4e5d8042003c0c54e57a0a6383a211c777042a395c4b98e5d0eee108a72ec3a11df5395e3bb8e57084e0a8423583a10ca2464477d80b508a20dfc38a90649caf109c150846b0742084c32c8021002e003c0c28efb230a0a6c213846b0a0a373c6e582ab1382374c88e87411e6126c624887068a0b26c42828f0488470e0421180b49bdb1b7c8b649b1a49a24b2288c7150a0f11dc1ea4505936217ac2f889f513b227c428281ed177a132426387470e76141c2cb8ded1ca6169c72f4505936217c44ec84c9098e14447298d430a2a141472b4511936217c44ec89f102ba165c72e91a10e2a144272ec4c9098e35347e08e668a0f13242638df51cba399c28385a71cf21cec7454fc18a1239727d6c73b05d53db63bb80249363147c4ec815d13e24684496816f136210b47b64fab8c5e4aaa7b6cefb1ed702941004f57841618947a04f459e8a0862798c395081e0f5278ac395081e12341fa4f098856098c1eb4f078a0627644e9c57913a5231e2c288c69e0b27c40b288fa9cdf12247d24e659aa20a947154e63831e1c642df46d9a4d61b624a5c5c70c6524de0c78f1091ff188c8b542db85b609ea46dc94711fe252c49b894111b6186c8264e098922433a6f7c48f1f8d35161bb811b1bf11fc624b8f248e0718a481246a38c52184228fc4c91bde141628086590ca213243f885051cd61b2c3a082a108161d343a78e671cd2398c72186f70a3e351416d8e09075a1c0a282c7f10a02196432885090a0a))) (q (q (ReplayFast.packedGroup 6 0x95412782e307061c04080847707a50406171844707ee0f3403d818d197204b44bb8101041a04dc006801b095a3d240778471253504de0c682e307ee111c65c83cd00f625dc120810184aa24d4904893504aa262c08082f3090e04dc11b87ac888f0fdc1e6807b07061c041718cb9049e12542499307126a04044c584471d490fde096824f19720b8c1c18d891afa0eb46c143cd87060b8c0c68cb9025a093c12882e505d61c04150800d04aa006c36483cd07120cec2498cc107ee16dc39a873b12de333c077496f84a2093c6be8d7f1b06361c69a8d8503ba36821e6c251001a0954127801b091a0fdc1fa87350e7616dc88e846f01de35f46bf8d831b0e34d46c283ad03ba30fa1c1c2e3031a04b4128824f079a12342498ca1031a0b8c1c183cd091a124c096825112de0fec3978d0292df3604096800d002a02b40e48cb9031a0b8c1e6849509261124150865b04aa093c0f381ad07a213fc4b78d891b0635d46c28d7d075630fa6c4c00d003603ca4b7c12d202609441278e1b1c0236a44b78dca9b0304b41e6848d09260b8c0c686c91a070e248b94ca187120b924b7c3ab02010f361c182e3031a32e40968251001a094c12a801b07ee0fd425680ef195a116c6c1824f1afa0a8400687310e5e361c7f18d890b4635d41e681e72019168e1d58fa103b636d2256c25504a6082c23e845a870738ec096800d003632e46c780ef1bd2340c23e8e2f1e91040649a810113150b8e20f818d825a32e40c6838312b2106c2d182e287072564006801b01e633a20c6ccb904a60954769818d195a0e0c4b1848d08e2116a1c1ccb9095a06346c18cad1da604b432d86530cca095424d8d810706124c2ee8f5508ee093c6be800d003e257c1d5818b1ae90636256812d0cb6194c006866504aa006c077820b031a38b46f48383092611f42ee418d825a003400d80ef04163b4c256865b0ca6094c00a866504aa093c6f48963031a380c6508f2b12de124c2ee8ec1043e257c1d58dcc9e5700341298015003612540d28ec111ba10144af496f92ba04b44b74ca1825a094412a83f5200212544ae896fa0263cac497418d801a006c0778de912c6094412a83832002063441991a0831b0954128849307ee1c64800818f04163e4c10f847512be101446e8ca1040206b449785c512de120c0c6896c9f27124c7a44de9841637a2769c4ad197204b4006801b19d203bc10587e11bd20e323f0c7e11c5933a6128824f1afa35fc1518d82895b32e4256812d08360e346c044ad825a003400d80ef08fa04b4006801b01de106c105865b0ca6199412a84ad05c633a41c144ad841612b432d86530cca09544ae8ce989261772256c41b025a003400d8cb9067612b4077820b05e61004129825507060b8c674896308c2120465f88231e3e205c769845b092a3a944974ed3849e380c10f84751b9a0e9c4af44ad995a360425683829c6302a492d4cfd9c6e0c2c7014ce599ca0c2c67e4e2f89260e2265cc0c91eaa32e26f4c48d08de3d22256c48d095a3d222d1c2a107190b8e1288e19049e380c1288fbb0542003400a82a51a7e370417180af015636e46d28de91c6614040f88e311c5e017c2d18dcd0cf6225a65cccb9120603444c04cb981a63b4a3f0c251049e4a5470c409d813a099417244b785123e4a1fec171150503c6008800701e10316248862b24ee1f8465c820d08e2448c3bc9121096e03141fe5057a42208ca829c4811e4540fe24190c2a05f064c2e78314a04b04648695011892e045c11d4003892e000a31ac6230c693fd6917856d031e1b849024fef8eea40527f5c62722d53f962e786329f8316340d885bc8b37166c7e08cae9e8f13c48ac493d85ea24f21b4c2f506d20dcc49ec3631e8e24f4197412185ea039409091869fbb118c7a2865e9fb33c7c78840038c56422400184ba9f9f120c7e5d2b304653f1e2428ca49f87064c8784fc1909e1f5a7bcc51b14f9025e04f809700453dd685d90189eaf1ca40d6927a89b300cc26c4d658cde015415690dd1ac9343e016851b00aa343a7a8c0bf0086000a6cac4770e2a4af232bc655082a0e5432b864d1b293d3e310862b08fa089c87991d9211212ec05f80029e8311ec900870d0ece1b6c3334ec78cf6164c7634f318d9a1acc3334f279b6604cc6a74f078c2a18ca782c47124153c0635a83530e120a6277ec0471ab2139434587688007000c7934efb80064ba276bc00320f53b06001905c9d5b000c7564eb9800643b20dac00303691e5e00187969d47000c8584e79800649f21d2c00307491c4600187109a93000c6a44e6580063b02731c0032121049600181249cbb000c84345dd8006177264cc003193136560018d949a5b000c6964e598006475a702c00321a137ee00191509ae7000c6b94def80063f92333c0030ccd008e00180229bdb146c9434d718d36015415790970d3619c41578f789aab0cac6b84d33a08627d2691c1331f952ef60248562847301cc11c83ef1ee92e6e15e91e285b700fc16d4647a44a191a57fc15303ce00f44a64ad580d20b3c8414a7d9a163f3c01349f580aa2e6a4f8c13f207d27861658eb893bf0eb44d149d9a1ae086a4e9c405138127460b28216936f02e4691496984b20c424a5c00301ce42324a3caff1b92375c1d68dce923f2b5448f493d80061a248f9491f98fa) (ReplayFast.packedGroup 6 0x25f4184875d1d0a218c72587f912c60ddc4c782f3102e0ea4215899e8ff31d3c2554309826e029c744808f131a25f446a8e7e860b04dc744808f049e3844404898d08fe11243fc8823110e0c1418484a312fa22f446ac6d7138d22f61278e111d1225b473f86f506261d7415380311d0a258c4318e4b05ba352c02a852720860222431c255049e10041d683d3133d0c261278e11131a1984329886312fa0c24446c6df1cfd218e330865304aa093c3f7843908c222348d0840107a6334c36f89811cb6155c73f4305910e208c21e84a312fa0bcc182898f0dea0ddc15389629013198432d82511fbe38923f7c46108c6240a3c3c4ff0ad90ba612a824f22f9029e71f89a3131a04dc330865b014e1cec24a86eb101238b448782e912b9029e71f89a3131a04dc3f78963014e0ba6128824f0e9e1d143a88739085625bc174893910c5029e4c68963026e3b643c380a70b0e25dc47489c3139a176471947ef9c7e268c4c6813713721fbc46a858711792356249880992c21004129825501de1e1c89d88d48fdf26e41288e19134611fc09b896d0872208c45289071266046c4048dab00b61fba483c587087220943e48823114a3c7c7168e3f1372268c09b8251049e1d143a8873912de24e40ae89071e2624244cb49b98676198432d86eb121f1b9471c4907920e124c48749b38c3e4c3a4d6c8cf001a007c12a824f030a376c81c873e934738fc127825113461f824d4c251049e268e3a78fba9273189489b8938931b1ddc238825304aa2634684845a931b04dc88d86610cb61bac246898c92e3161c4b8498d9d121b944c6492d84a238aa467c1370cc2194c496413792da04dc2c388ce933b3cb48c5496d8b0e25b24c5c579138d0cfe6738cbb067e34024bdc46324a125b60068015003e006c2c2857d13d1230e2338c9687070e0c4ce476184aa093c83846d989e23dd225bc6e5131d04de2c285791185023e330865b1fbe1124129824f06fa12dc09b833701d604fc3ba844904a2093c047818b1aa61d14855876883171d844b8408f84a2003400f824f0e9e1d04983818b0db2023c4b649479cfe1bcc73b47ad8dca241a255c251049e389470882a71ced04de3d6832b096e0dcc1be86610cb63f7c2559137026d07ae0f581f50b7904de32d856d0286005424c8137014a13fc49ac4211c8d04de0a1856d001a005400f80b10a6a061409b88e18e7e37543788dd291bb118c30f8218917b265c2bc89908f5b125419584b706fa198432d8fdf21a6196c00a801f028615b43d681c3014a13fa3d6c00d002a069c27880b0896f0df4224813d0276094c1278337096e102c3b0c57912d5102e128824f081512de128824f0eba451c4b8840b8f5a1d3c36c413788e6105409b4101882212da077c2a10ca60944006801504aa093c00d8935039210d43c391731d361b2408083a109c6102c76b930707ae079c1fa800d003603bc48788bd246625ea205c24f0e823a9c76f8ee10cf600e47c74101926a10d48b986c91d360a84127840b020205743b089770e6a25ba3b0c1c911c223740f6875488171d0471f4101926a10d48b986c9049e040439a876108163a9c4ef8eec820324d421a878722e63a6c1288dcd03ce0fec08088bc926b251c49a49778ea21d348b94935926a007c00681830e7e37324b7ce031c7638f47198dcd0cf21bdc2ca83b11fb61ec24a3c935085611dc09b4935801a005400d893508561c5476b49398cc2194c23e86df0ed124d600f82e69243118c847929092134ae48d6918891e346244a1473b84a2094c24b873a911b117c230897690271754783473f8e7e2234478473f8e7e204c4d448e58c4a0892470cedf04a2093c6fe8ed11d4e378c02f83ab006a42148748eef0e5e3bb246ec24f0ec2102c4d18bbf1d4d23564ce89b3080a239232cc1c50cb2112412a824f084e45f232cc1c50922196424689388cb3071432c848d091e263232cc6590f920714246801f133a1ddc89a89b91c1e0b9c4874659838a11fc12888a90faa08d423f87710dc219620e2c25304aa11c40e24863801a007c0f881828e77045c1b141c599d6116a047c08f038a1cec4318435111b22344704863811e071439d865304a2003412782eb0d92138c43188d51c9a165c72048d58b0e0eac4d6857f1345218e70985971c0d1cee128824f10c61b6412782510f5a1d4c39d8e130b2a382a39dc2510e76389c1528d4c90c7257c0b789008e77094412783b10b2a257c3d687531c3e0a946a341c584a2093c6e48dcb1bae23540e288dd12be0eb46e7842112c1071612782511b96235469b8dc90056375c8748dcf086a107c472408f84a21cfc6e5873f1212218c128824f1b9234dc6eb802b00aa248420081c5215a0bac3ef873b1e5e023c6ec49218e7e242443185871b9e107c49085d51379248639f8dcf12423742431c73f0b0e093c4b8895f12021754431894712431d446ed4909849e23541288dca91ab37241528d36911b05bc46a481382c624820dfc251002a007c12a81bf255e070a3d6c813111a38841528e0c8203093c0808e3f1c5a380c3a091ed1c751e1e0518e9a8e7f05940b489088b6f064c7e745878eea44a2223c07f249d0fde2eb84cf0b0e16621e6c5d70e7d0e0e20189b285c706b442e42378f0e47f20c6c46725a504de006801f04aa093c0c283d08203)) (q (ReplayFast.packedGroup 6 0x2143a6802900f61a0412f8e690ea6408c85087471c9e07dc7458c9f075d097e28786930d950216099802900a20a8416f82d50592393c70a8e29124a0eac042879d032e3e146fb825f204618fc734850f8a1e348a03cc40d00f2353c42f86810a76436a03cce71081a36cc6ec807b00a200a40ec80790f6e0a8416f82d51c9e080470a83ab1e4e149404384a90f3a39a47c2852d04be280433a89a302851ede6d9807b1e4e14942548cdf1cd112a602880870f363ef47d790271c52410474340799bb239c40ec8029081a36cc028807b00f237dc03a80731cd238a42898f27208d01e66ec8e7103b200a42068db300a201ec0c781f900f20a8416f82c91c9e38a40cb8f27010901e603d8e71095238542708e2900f20a942968525155913866d9805100f601dc73485a11e4e144c83b44a980f639c46d989eb1b2204bc3db85bf0b42050c503440d9bb21384003806d00ca01c40378df71a9e39a471481cb0052103470a8e3d05aa3aec909879f1ce222f428984a91f92220a270c4e11ce21e7e3a68e8e89c334142708e150f6e39a47998e29009a37643cf8d4f005207642898e3d05aa3aec9099063095301546828d25010e393c09684a91ffd1ede2968f868f3f26cc71e44e19bb2138471484e39f3238f2270ce3d1366353c15284e11cd214b445085650b3a3a1c35086ef1d02428416f8e4f13721edc29289791bed138601a825b8d4e38f44d98d4f054a096c28790e0881b38f44d98d4f054a00ac340800700da01c46fb8e6909da39c429b84e284b738f40568e7b1366353c15284e105be393c12d85010a1e14947348e711142159482485b30b3a3a1c6ec91791bed096e0568e7b1c7a26cc6a784e105be393c49282a500560154045879d0f363e148568e8b04b6376474e852d1379096e0568e7b1c7a138416f8e4f1366353c0158055054a2494045879f102a1e747c283ab04b6097c180863f11160cec20649bd94d239a24dcce3d1366353c01582a500aa2494045879b1f7a1a042ce88831cd214b426e492583ba075c73890491bb1138671e80ad1cf626cc6a782a50d0226e4270852d0a6e39a44de89251bb126f671e80ad1cf626cc6a782a51ce201546cd44e1815a39ec71e89b31a9e0a944dc8681146a04d42708d909373140428785251cd239c42b288a1204641243a98e870b3a37dc6ec91791c9d26ce032813d05c23692056ce3d015a364405f813b19ea24ca056c0ad1a9e149c09a8d32815b0a9c33880ad1cd214343f540ad808238f409e8065054e1a6c33885650a5e3a1c05780ad0dde0b747408e4f0d0e3f1473885231b7a355c6ec81e71bed26b62b28db293473cfc740499fa15a265e3a38e8a8fdb1a9c0318aff0fda425a4bcc5b31ce125de15a8d4e92df3f447438e4f0562385464a86ed1d01251e4878e29054e385464a89338de63a02487cfd1120f1bc4743490385623852142c66f05ba0b4c1638e4f1c2a38a414287911a2637dc6ec8aff10f923a653e860f1b2223567a88dd8917b01b403885a0916711f498243af875e075c55548a78016001c0e1488d890a1024857436989260dcc8ee8368910f06d4649436989260bd41b1829108f60da46fd820f25510da623d849305ea33ac7ca836890c7118c7d34833885a14420e7c4631046209478f87c91e22073c10c4809856a4312142c05f050912ae20a84aa8ff3117c4e947e58c3a27423f1c2b51bfd0e0e1c189608613124c18442e988ee0ba2171c42105c51c4601e88328e1718bc7e046f9895a3d3a33cc53d15a90b2e1658ef48c13143475742db8d060b6a220c46525690d06220834088b3083422c44d5806e135226fc207114d0a1615582848957124c388443b890244c21d4cf8909bd0cf623a8efa86130ddc81a430788764b42000c2af00010c164bc8632860733ac1298255014e48b212ec00d002a007c00d930f136618644f4415188f21822018c6610cb6029c7ef8030817702944d64031814e20241278e891c2200c425582a30e9e392a018c137014e3a2404780bb1a9604fc6c68303027a36c405c824f1c2200c4404805b0cf20c1467f896d08fe11241228255067a0d143ae8e850ff20c1c18484a3102e209412e86f907521f243f187e50fce1e9c44880dd0e16187410c815d02a20f64459878a8ff300c44434345849e12d44ac82e1128d0c0e33086530ff102ee744824f1c2219e409b80a7011e20244b684490cc2194c006801b054a218c09b80a71d12023c4c680c91eaa02ec4be830908d2245a05dc0c91eaa04dc0538809049e3844744808f01760a9419e830519fe11fc18140bb849e384401580a710120a947448679026e023c4b686610ca636c409d8d8d068a02ec3fcc55b11190d1609b80a71b6204ec7aa8355060a200c744808f19fe263423f8345131e0c0e3fc87ef102d02ee18180bb110f3ecc7dc47f9849e384401580a710120a947448679060a200c09b808f08fe1124222843b094620a43ca87f91b620d141aa813b12ea3634185825d0dea1f7c79789828ff3093c70882a51d1219e44b686610ca6003400d87f910c7363436f80f71cfe18948d0876919a6396c2ab8d0e8ff303ec03d81370192050a33cc6750cf21fe473f433d86060cf44ac837712e9097612e825f1cfe0ea43fcc75d1d090c260538305026e3a240478cff049e38444c6847f0892) (ReplayFast.packedGroup 6 0xd470a802b1a9e013c734807910f63ef43048db3015a38a41638e3c80f30a8401a8e150ce20134280804f201639a201ac02900f20134280804f1cd21a640158d4f0a7239c401a8df70df6211443f88730de60a8474083511c7900d6347802b1a9e0134280804f1cd21a64014804b1a0a054c03381e71f1602dc01a8e29058202ac13c827b219a04b46f783bd08b60fbc11c8fa31b660cec83640358056353c026802902a6079c3f48e8b0cda14040278e690fd60a8415580351c9d013e0158d4f0a5e0132015c1eb0052013c73d8681009600ac3dc8e68805700ac014804f1cf64124738807b0a2604bc15282af1c7a38a47278f99059a36cc6fb8f2703a61384254412f8052013c73d90491ce2144c02b84e7005604bc6fb85a103a63782097c12f1c5200a40278e7b209239c4289802b00f60b340398e4f03ba138c6d98f27095238f2097c02b0052013c73d90491ce213b43538df70a1e36cc036825a809f07ac0278e29025e39a434c82b30056143c6d9806f0269013e02787a110fe0ab402685010052334c745866d21b1013e026850100f6013c70a89f5015a3c9a027c1f5009e00a20fac04d0a02393c6b881eba17e3852097c077025d04d671e80290096341409a82b50566393c15f8e14826b04bc734869904a2013428080291a0a1bc474386b506a640a415e8e150056143c6d981eb025a04d46c88f51047e0a7c7fb41eb80564792097c907025e076615090291c7904be0978e4f0a4a38f2097c04d0a5639c40148d0503ba38f45cd8e15005643a403cccd31d15013e01a82d11c7901363c18028806b1a3c1e2402980f239ec0148e4f025e00d4158804e806b00d4734812f009a37dc0f580291c9e38f403c8e7b1bb207647458809112a14dc6a741d9825e00d473480291c9e076403c8e7b1bb240ac6a78f870a2a3aac9108e14825f00d473480291c9e076403c8e7b1bb2140429c8d4f056a015c123404d8052393c03c8e7b03d604bc481804c83d701e473d8671009d013601a8e690052393c0ec80791cf637640978e151f421f9c3d0804d1d1640ac6a785151d5501360148e4f00f239ec6ec812f1c2a3e847c2887d006a39a4026850d10b504be01a8e690052393c0ec8e3d00f239ec6ec88091a9e0b4c84e403583b214ac01a804f9f0e385201ac1d90a5600a472780791cf6376401a82b1009e353c8158e8b025e37dc0e690e8825f452c3598906809f00a472780791cf6013c71485231ae1013e0148e4f1bb201e473d8fa10fce1e840ec8cd71bee149c778404d8052393c0ec8e3d00f239ec6ec8d050d321a6c34a8e691c523a1c2958b9b19ae228c7e88e151bee16746a78fa100a6072c0a783f2805338f403c8e7b0052011e34c852d1cd100a60ec8e3d00f239ec6ec8d05008e38a416281eb1a9e013c0148e15009a1a3c1908b9b057e36ec13c8e6900de01cc6c883170a2a36cc6fb8f01025e072c1d7404f9c7a011c71482c503b207ac6a780791cf60acc02741eb808214e40fa901e809f0764027874b1d15013e71e80471c520b140ec80791cf637643d887df0f6a013c0f58d4f0082097a0f5c5010a2a39a484c88a320c237da027cdd90f623e1443e80791b3e39ea023c0791cf6376412481eb1c2a0a9c294804f1a9e01542d180471b22170474587b10fce1e8401345c18e9607622d1c1eb1c2a01e473d82a70a5219c46ec85a31d16224c3d845a38d161392027cdd9006a076471e80410a7240ac16e90a503ea427405889f112ce3a2c6d98df7009e36443d880b91dd114a60ec8e3d00f239ec2918d4f00820b7412f452380f2149c73d425f8a0207d4058806b0a1a39a20f5ce3d009a0b448c0825e83b338f403c8e7b1bb2341473881eb1a9e14a40ec8e690a46393c29685a31c2a013485a8b9b1d1638a433682ad1fe5168e03c8e7b1c7a076473485231c9e14b473881eb1a9e14a46ec86710566168c7f98e288b4701e473d8e3d03b239a42918e4f00ee0b1481489068a5b1a6c34a8e291d0e01dc292c2c52051148e03c8e7b1ce207ac6a78dd9056a148c2d18e148a4701e473d8e7103d6353c15a81d91cd214a471e8dd91a0a2e6c714869b1a1a1e8443f885b20663a2c74082df8eba3a3a0eccdd91ce207ac6a780791cf614a402b81d91c9e0ad4123c77f1d55076603c8e7b0d32376473881eb1a9e076429480291c7a34141238e15009a42d4745866d0b2a22146e282ad1bee38a403982be848f076457441eb9ce20b7c70a81eb1cd201e473d86990a4619c471e8dd9048e1494727852d108a21fc35f82a70a6f243c714452d80f239ec34c80411c7a1bec6fb8dc1027a18246d94525856236f2123c2a105ba14920f5ce7105be38542918e3d00f239ec6ec81eb05420b1c16e8e291b7e393a0f5ce7105be38546ec80791cf638f402085230a5e07ac72782b107562e9c3ab87170b8107ae03580af027e364409e8db3017202c43388035048e3afc6fb814f00b214b41538e291fa248ec45185db03d514b64b384210f0241bc43e90d91c5114966de8e4e8a4701e42918e7a881b1bb474342df9c7a325412fce8100f202163798e7a80f338f4206868100f214dc0428d4f10be436a042cdd9081a01e46d9808504be0b7c86f85370d021b2a1d7d0271d0d0b7e68286ad0ea6393c15482af1c523a6470a425f80f214dc6ec840d1b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102462a837f1c79017601a8d4f009a01847348ccd049e015c0008e29001e397c2e2805d1bb20b6486480791d1616742df86770b22220c03381530e2220fc6fd8f69016d017602e8057001e397c0558e4f1d1619dc7ae859d015902ae01a8d4f009a01847348057000238a40078e5f05ae02aa05bc4d91b2102b601a8d4f000238a402680611cd2015c0078e5f00f2376402e80ab9d523a2a03cce4f000238a401a8d4f009a018473486a7199a0b6c2398057001e397c8648e8b0b22370c6fb87b319b642cc6ef40618d061ab49034057801e397c3cf85171ce1013601a804c809f003c72f8039000238a415180351a9e01ac81190830e8e37dc6ec8e8b039a053c2cb8172806b013c0008e2900aa003c72f802d055200d402b87f30f422114692808b1ce207446fb9023010d00d601a8e15001e397c28085091cd21ab40564057800238a41548055001e397c0168057106220ec3d18d25011639c40e88df7204626f202bc0351c2a000471482a900aa003c72f802d00f601846d98f270112015c6fb8869032e135c71e8dd90aae0b541e38e8080af000471480550552003c72f806100ae39a403c80351c2a408c7388cdd1d1602ac6ec86470ce63a0471e832520e902ae86482d51c79018602b8e69006a38540008e290552003c72f85651d0e1a847da8e3d1bee0b544f590231b2239c42ac8d6d029a3a041e38dd880af000471482a91fc100d60008e29055201540078e5f006a183c6ec80570f3a3da47c2878906020182043cfaf1cd101e67148e870ca20a0a030c00f1cbe00047148e3d00aa00b453e8ded1b223a0402190751aaa3a1c7e98db280af0004714800f1cbe00d4154802d1a4a3bc47388df7204639a40008e291d3e267a01ac00f0a36397a000c001059238f2015c0770ac500060008e3c805317c41004001805237640078e5f0056353c28d806100ae393c0008e15006a00dc7cc89eb1b66364402880b90ab2021c3ce8f690f4a135c06e864309a901862718f2680af00ac6a782cd1bee014c0078e5f0a3600d40148dd9006e021c3ce8f690336041a01ac02b1a9e00a46ec81d70396393c1668df68057003c72f80291bb200dc6828ebd00d238548f5833b005636442718db3017215640988e3d1fa23a1c01a80df06163a0466a85010a6a26dc73440358f4e20d43778d0b1d02140466a402b801e397c6828ebd1c2a19ec03491eb0d5e3b9424980291bb200ec0158f9906c20d6c09c8c991b72321c0558e690a0214f40cf8e711bee018402b402b9b6600ec03486af1dca00a401580351cd2438c29a80b10842226201acdf700b2003c72f8d051d7a385433d806900523764273850300ae39c429e89e1006a02c202bc5a1112d00d60148dd903f600d44cb402b8076003c72f8d051d7a385433d86af1dca01a40148dd921d639a4281805703da39c40158cf880af178471e4035801e397c281819b005720c47de8e3d06363f4474340298d5e094468280290b3a00ac6a7867900d23b9401e90e31ce247ac24985a102a6079c3888cdb07d6008c6b98f2505f6181c22d80c7043e03e2015c00f1cbe341403d802d0a3600ac6fb8053006a385416c8bbd2192393c0378e8b03a23c9c33b80870f3a3da426b85570ab23a041618d90806b00ac6fb8035009f02dc7274035801e397c28d802d025e01e2015c6af04a234140a982cd00e643e47278bbd0676013c70a802b1cd2408c73881dd006a003c72f851b005a01440998f79011636443cd80430f5241fc011402b9a0a01cc5de8e15059a393c35790f9009e054c0078e5f0a3600b403d825109ce015c7bc88e91b2236cc7938043005602242a0879d03d22532097cef1055e19a2083c7491d1500a601480b78e9e3a3a015c13301f6003c72f851b00f6041a014c6af001e397c72780291a9e00ac2718db31e4e146c05b804f020f28d40a48cd506a63a043778e86816f003c72f851b00a200b481690f91cd237dc0e89076815b488c71e402b8052353c7278d050a0200ac734853100ee40b47388bbd009e38540078e5f1ec201e6745805d8e823a3a015c501001e397c0148d4f005a393c357805700564c7c87c8df703a23c9c83b402b89c6393c0148d4f009e1404015404f9a0a0abc70a8e3d00923aec909834f077a3cf2015cd4f00ae003c72f802d1e4e41cc044402984a201a401e91eb067600a435581530e22140429a8023025a043473480b71b66017483584e8805301a48f5833b0d5e3b942498d051d7a385433c8e71007a393c1288df71d9a0fe40ea839b004602dc01485010a6a39a4030802b006b138c6d9402b801e397c274883f1082210c7b487ab1ee63384083857b0bbd00a601e825100d21abc772839b0046115c8f584931a0a321c702914e801f3414014804b0056353c0278e69006a39ec824853b1ce23a74745800f1c521abc75e82cb00d20b3c14d8ee51c2a393c05886ab121a3d5c1d6850b0b42311a007c029006a39ec8248e710056353c29d804f1cd209fc03186a700f21aac2d08e3d136621ac328800f09dd01e601a8e7b005601366a782e11c7900d60158d4f009e02b471e80351bce38a201ac04d00f2211443f80351c2a19c428082a721b102b601a8e150056353c71e80ad0a6d01e603c802b1a9e013429c8e710a02013c734869900521bec3048df71b661c4409e8e3c80f3) (ReplayFast.packedGroup 6 0x3d5401b8f491fbe005416e80a3008e06143b04015826e04f401780150315011e09b813f1eaa003400f82e10146017201bc137027e3d5401786610cb611dc01b804706ee0b8405186eb001a007c02ec18311c1011e4b586d712b100de09b802f027e04f409686610cb609446c58e231b5e02e42fb83450dd60ddc4b5895901b62402017c98d005e01a401b8251049e011c301844f10ea11543b4874119f5011e01b8775026e00dc034802f00f2095432d86530cca0a841c2805d0bba04fc3af845d04a6094409e836d0dc23d540238ce900c212142518823114a23c40438a810109021e1178ef880bb04dc09e82a100f20e14330865b0ca6094412784491fbe124c85586df0ed20ba43a0805c802b15b4855865b001a005482585330162179427f4079826e094c12a8057811e48b2017c2a1006e01a402b84b1008e1d3c2008587026e04f412782511b4e04fc09686610ca601e421c8823104a3c7c45287c9005e1d7c36f8455011e3d22017c485048a02144a188b513ca246c7888f1304ba462c0a7802f001102162bc8e7512a61bc48c4407993162732034c40b006d015e09b87451271011e09b82411952023c1c24037826e09441278069006e04fc193832b00a601bc3a48762806f01a401b83290542196c3298251049e015c3658047098d01be5ec8ed51d620a946b54047817604da01bc069006e093c129833708e6011c09b82a104a2093c03780791c2d01be32d8653001a007c36580a500dd01a615081370cc2196c329800d003e01a409f80570d96029436f8f55193e01be0c2873f1bb5015e02b806e80f339f41538e2a80df093c70b4069849e0944263405780ae24b2031c9751e462642030c97d122e036c4e3405d87060a0202bc2a71cf901567ea92b680a713249218ea1055a3b2a028c20b08f23d22016c8a51e3e00b4119404f8b8e3e9a026c18f2561011e128824f0816131a01bc253049e11e419b40359e3e229495d802da292330a013c49724590046091811d004606d4361400f87de0fac22d400980b202e43c24001801e397c0008e7b0a32003c72f80011cf619bc00480111a9e00b40238e4f004e1e743d08f691f0a223c43f8de506723a046c88e8f0eba3a2c856885b1c2a191438283a10df9009e000800f002200d42a18d4f1cf6009c01b8906804f000401a800f0022150c2a48d4f008e393c72f8e7b0fc637dc2d9802d00123bcc6d9808b004e07240eb8d91037e2352023c001006a003c00885431c7a397c6a7802d001239ec027804710fa21fc7b487a107d215f404440478002003c71e80471cbe00246bd8e7a8073445c173403780a226b2008ce3d000239ec4998c951c2a00447438fd11c5200dc0008e7b0d36003c72f8039001200d416f8e8b1d6a39c42998086802300043788e7a8013000473d80111d02241c0008e7b1c7a002471482ad054e353c64a8e14801338f415080011cf6341402680091fa238541598d4e802338f40008e7b002238a415689471a9d00460008e7b002238541598d4f1fa21032008c2a1000239ec0089029081901360008e7b1c9e25bc4bb40118542000473d800f1cbe3414008800700de01a403b8db31a9e39a415a8e4f0642013419183171b223c040308d6c809b0c8413a8279077619343278f7f05320bfc3844035806a353c0268d050542000473d8e3d056a393c1568e29056638540048e810dda3a3c74381d906a6450c003885907ba0f8c1908f3480131a24192918104ee002400383c307760a747bf865505fe1c2414b404d806a353c0008e7b001e397c026805309d639a2026c00f1cbe00d46a7802d000239ec337879d0f361e847b48f2f10fe041486c86bf1d0238a434a8e871c7a1b34026928480a7003c72f80351a9e00b40008e7b1de636cc2b28906809f01540298e29213237da026c0011cf60cec1a989831c51011e00080471cf500d601a8e291c7a00044878e7a806b00d470a804d1d02325471e404d8002021201ac0011cf60a9c01a887d009900d601a8e6900d638f40078e5f0072000473d82a71a0a3da47c288650602013c74084b909fe0ce46c8803b027e03cc07a80af0186468411082850b5e39c2027c0011cf60a9c0078e5f00723e144328f690dae0fa2026c00f1b32397a01bc00f1cbe000473d82a71b3900d60078e5f000239ec1538d39000239ec0318f968003003c72f80011c5200d46a7804d00ae00dc70a8e3d009e376402e81f100f24204059806b027e39a46c88faf2076342a03cc0011c5200dc70a8e3d006a353c0278dd900ba07c402b804d001e397c29a8e691f5e20fc7648f691d02342c6c8813f10f101760278dd9006e385402b80351a9e0004714800f1cbe393c151805d1ce201e429a8e690d3e1fb46fb4079806e38540008e291c9e0a8c0278dd900ae013401a8d4f0d56411202ec0371c2a00047148e4f054600d46a7804f1bb200f402b804d0a7a4074822404f800238a401b8e1500ae013401a8d4f001e397c02e8e4f054615c43c887df1ce23ef429e804f010d017602b80371c2a003c72f87531ce23b1c41b88910b261d2474583b10c8100de02e8e710ea600da030c09b1d0d00de01a8d4f00ba39c47e68df700c237640a7800f1cbe00dc02b8e4f039a39b44cb4061806a353c02e8e711f9a14f46668057009a000416c81f31c9e0fec0598ac9175e)) (q (ReplayFast.packedGroup 6 0x9da129c4bf098a46840ae827713d9090e0f88587053a161c4f78625097e13142618cd9130e46847aa815d0192279c0e685990dae090a128d16d0e8622ca124c62f1c1212447aa91a101e612ea122d27500f107ce2c681b102f243020f8c58712560a6c0f981f1123107ce2c3892b04aa23f40e58927048a10040f988d704a6242c0eb891083e718bc79b891083e3161c49584c5098607c4248825111f907c63bb81cb124e13040f882071a5234bc47e85b10b6612ea0f8c587049224aa0e5c1f103e624640e591bf122107ce14f858703e224ac12a829f0b0e07c449581f31056208431941f383e223f414f81cb090a07cc38c8911034a108424a909525d6242a14fc1f10b0e24ac14dc615124507c62c381f105360a7646885870afa279a14dc1cb0536468425f84c5098205740bd8175039a27742cc884b10a616ac0c784c50986029c4a2820710350a6e0f8857b0af2231213dc19f035202ea0f8c1cb03e209ec142857912890a168d08f5501c247640f4427ba34205d48ec858712aa09ec4df41cd8b0e093c0e689ee850702ac81241f183e20a0c127c615049d0a0e12a81f1840e161c25f84c5098627bc4f391a10c3605740f84279822209e213dd1cf04b609e6085802284ef18542cc884d082d09d67b688d084bf108412ed17b005a0a241c641cb8b0e072c47c825d0c2a23ca12ec58711f2239c12a88d90ffa161445b425b8222472212ac4c509860946103882e83e7131426085a903e61e4c22188aa848b1314261863304a221b421f881a839709140e58193031e25244dd84951b6d094e22f840504a313142618305088620ba127c61713b9091612284c1098a16ac3c988710c66185c0e589dc848b072c2c389ee8397161c122892b0096072a121c8490abd012e23e86251dfa23940258cd309ca1a1c45941cb839616742c384bf098239547298d430a6617ca0e5c587048a072c0e6c61b13cd072e2ce8243097e131411c81cd1096072a122c245049d072e0e58598849f1854124c4c5098620ba123c41502a109162ce82438b0e12fc2608cf719e633bc29585f2847f05bc2cc4239898a130c40d41f3898a13040f9423786fe3c6a117c4c50986187474b85668453189c47f41cd898a13040e642259d9a238a111c1bf043f169466141f58bde18d2001c4790d6e039411380ed000507ce0a690c6838b1dd40e241f190c216620f6c6d50e0222ca0f5c187254507a60ba80ac83b31ca449d41d7872a492a0e6c14d10aa16aa0e2c62b0c4618e20dfc207098a130c2fd87dd046506d627890690d71050e0528142833713c47fa419788d63f5a0c5c289083e124c6fc916706d901a60348242830712141798461046d05ce77b8d6f05523b6a0a8c3950a0d053626184c5101504f622f8163247904e60ba80ba826f010c9478184826b0dbc65141338c5602bc25d413188fa479a097c3fd1891049623c8228824711447a5411da26e12e48b641078bde18da082c105020e2a640b78adc820f058c0b48b42820b2c8c56081651889004634286cf008d0036006801081ef003444340f3801a3d4204bc00d012d03be0068f3081bf00347a04003801a000a06ec00d0cad02ee006894a8173003419e40b7801a3ab2058c00d1d7102be00681b4815b00343cb40ab801a3a8a053c00d1cf1026e00683a4811f0034255408b801a3522044c00d1cc9021e0068458810b00347314079801a0492034c00d1cb9018e0068d2c80c3003472c4057801a37ea023c00d0ccd008e011800d801a011a028c223044a1124017c5fd097500360068051135200ba028c00d1c7d011e00687e1005d00c62448f28805f00bc006830301dd00be017896d117100be006802f1202029c256402f805e258c023800d0e7625742408031040a0c0c4ac82f3256e208c41288170f92014430c897080a3093c00683031c0638fc4ac82550436086467e815d074e1d7c3ae83d912bd00be006802f008f0034023865912c5011e497896d117200c4241800d04a2128c4118f1f114a24243b886e512b900c60068253049e1184231895902a22402017c4910389006e1799282802b10b46ca400d802a00bc0069129026e006c1be818a803734247a480310cc2194c36f86ef1d05003600a88cf049e385c3308653001a006c23d86df01ee3a0c6c9830b0ab6260200ac98d005e0144023801500ae22cc2568061070a124c4b0406184a2093c3a2925880af00bc028804700ae09040308063122e263c4e3834b12f9018e3f7929c80c3006c00680f71046229403180611a422642031cd2112e9018641287c90cc2196c375824f19c61eb425a4057805e014409b805706ee258c4b58959120201762428f2280af00bc023805100ba12dc3f7805680bb01744a189c7130223c478b814680bb198432d86eb0036003407b8d8d0ab639fa02bc4b70f5a121425180631046209445287c900ae338c8c5894280af462c4984051808e04dc330865b04a2094c12a824f011e0dcc1be922d08f6257419b813b0dd60cfa023c1370cc2194c12982550dbe0dfc047837306fa48b4028895d12c62404106848108c624bc25180379046007e452918a802b04dc330865b0ca6007c36f837306fa1bac00a401f826e04fc09e8253049e007c227859f242a0cdc7498cad19ca260200fc13704a6095402b8137027e198432d800d003e) (ReplayFast.packedGroup 6 0x4c003818885a346ac37e88b2810f18c4845808684133c7c22f84051d6d07be01b82a903de0822111c29107fd07be31486210eea465c0f7857d15c907be310877503de1214408857d189a3234641845f080a05a424e87c3088d082615480370c421dd42c18222830708241c88182859f118c4ec42cd81da008a165c6150c2e3232164c62502fa1c54216932325de23920ecd1a102f607647aa419983320f6c00242c7890a186425342c5892610541ca83f907da4002161c57915c90a8620a8ecc81ef186430b8b48801f11ec24b820b05ea3e540908129192603dc00780ed06da012c472808b00920a8438986dd0d2104ce1b6807302650b0636e86db008d0aa61548036857f107c38a8d76856b161401b42b388ce086a121c479198d0896112824285630ad492342a98b0a48e2035c6d70875000e3118002801301ac004400580d60012153c06b0f1d090e035864a844b01ac3c5404388f2010a111cc7103df17b489641c38a9a49fa099d1a9103a070a083c6210eea041a021c62321e6089c0218495026602fc84440f3a34203cc7aa41d981ca07a20dcc42d200900de01b8a2f03b22a3c0dc8a1d0df2125453741b9806e28bc0ec8a8f018a29e423192a503710316315849108e21de406281ef2325055e1f5815700e6070a0dcc24114ad00de245824314ae00dc8c588b10f32088c5438579151e089453c81b9094508963bc8d5e844728741218a57231622a43e48223044a299201bc24314ae29241538a79091600dc95b42a78486295c52482f30916081c8c586e5115222b49028807031e0d0c13f8a6f14ae29242468f1514ca0f041c7841b07e909de1ca84112411090e111824304ee29e415381d90eea2a3a153cd5f22da333c342848b14ca117c2518823114a1dc43708f1f257203ec0ec8a8f0c524b1213bc24304461ddc2378a6505522924153837504ed0aa624783711edd0a9e2478f6e848701ac1118a650676122c4658a1d08ce090c53c84a31046209478f87c925764ae4543861f11ba4b940af816b0011090e0ec8a8f143a088c532862104aa090c52442779472440c77542558ef24432121c47108ce1ddc992889d0eca2a2c36a8a390e0205bc70782590f9a1f2c3ff880f076e0c3a112ce0f1515088e0ec8811151d07662bc8a8683970dc40dfc427107906e622f881114c901ae11181b9193a072c26284c3037e01ac8ea88a90c32081441787191986076413b41cb84461ddc0dc843300d606fc30c84c50986081441785c5054e1f443aa87150af201ac4d28e0f13b906e626284c3037e01ac8ea88a90372072c30c8205105e171447982550ba606d447541b98396088c15387d100d606fc30c84c509860814417848b0912236446f88e7083623cc12a8e0f03721ca411241cb837e01ac30c84c50986081441785d5054e1f4468a82230486122c4a48255135626ec0dc81ca848706fc0358619098a130c102882f0bb217544ea84c5098606fc0358619040a20bc12a806b037e186410284c50986475441785c50485088e15482b1037e01ac30c84c509864754102882f0b8a1f54454893f2312088c95c92bb19861b844e580fb031e1c641f042a985521ff40df82b10b0a22fa158c1bf00d6131426191d5104a08ba154c1bf00d6131426191d5104a08bc4da42a780d606fc30c8205098a130c2fd42a5873a47fa14fc7250ea909d63928721008d06fe0358587037e18744f74239890a494a0dfc5870986131403582051036208c0df89cf045f118c94e41cd90464bda0e5c729081d06fe2c389ef0b0e09d40358587037e23e4102822f130e0dfc82d89be837f01ac30e8587037e1f1c70789af02e223442c38f4d133201ac10284c509861b946538955103222bc8c441bf80d6081411c41518eee08520a6c15d02a101de36e876880d7161c03581cb029a27cc03b8955039a088a0a6c1cd00d6161c03b8955040e1314261848b1032053445787d52312330c3708719257203ec0df81cb053717141f040778b0e01ac14d88f90b0e01ac4f781cb0b9627cc2eb89d700ee24aa14dc58700d618c479b89be80d701ac2bc891c837f063c0df425584aa175414f425591e6173c4f6406b8b0a01aa127d2b704ba208a03bc4f1055101ae0e5806b009601dc2bc88ec80ef12fc26085d90baa173c4ea89ed09e2394a035c1cb0b8a01ac8d08f5500ee0a6c12a81390eee10cc0489157054d01de035847d0c4a072c7aa8f3b00ee232445f85d3264a346c8ad87770866230437e848d091e0cac15383871ee238c203bc6251e763d548d081cb0b8a12fc26091370272012c04881ab03fe10d4219896521fe27244d0897f0ba609644e284f71d6501ae0e582a900d601dc46485d309e2230203bcf55234213ec09c406b890a18942e284bf053644dc79d91a11eaa04e4127804b00d601d403b81ff080210d487f8cef1a863874703814d054a209465f895a855312fc260804b1ca50a9e8b684bf09823d546ac8e52817702ec7aa42a18cfe19f4459429f8b8e23da14ec42d07ad088e26284c3040e444c2458222853723342e388c884ef253c2e3894884ab272c2e389c8807702fc0fc92170076008a129c17d1d86460c05d81ab012207e2121c8a9036b1dbc3b887190dc206d20f8c2f30061072e12181f10396094c8d0815d04ee073412a894923a226ea13bc4bf098a))) (q (q (ReplayFast.packedGroup 6 0x39ba18bc26f0c7a021216ec62d0ada15ac834854b0d621baa04fc09f1f390ac63b183530ea90ab62ff85fd1ab90a0614082ad05564982156ce0d054638820b9c173056235ac1568ed484df1ddc04241f3841e3e020e1c263214e3d0a0decf71231e450c14b919f249105e62a385410c921392036cff700da0b72044c3350d120cba029c085226a02244c480b508620f9c02940e5810a0dec04483e71312014e18b85011c5613c47358faf108a21fc2f38e730c5a16ec80c90210e661cf46e083831d1a39f402988728113082c042846d0c5e124466584bb1312474407281b10bce2f7404484f102f106ee14881bb10b9031e01182cd018d06e617b81c281e3170c39b85ba81db1c5407840bf8a7e01042a3408581da1bfc04287af07b60c844c485ff0e4a4062042c1f3017e03b42398715010a04de1ca87290926105419c909501e30f5490f80f8810b07cc120862d01da0c8438a86ff01e21b6c36e82c104ea022c27c83610b7241a42b9806d0b1a02140de842d22a503c605f81f3048203b419087150dfe4c8c30080f11d8610b48a980851a56022c09b81f301da4c8c30080bf064209040788ec30e2a10b48a980851a561bfc045873503720ea46984137a2fe2622078d3230c020bd40788d2b024e0cc41aa91a9037a0f0a078d3230c0618b438a86ff05ea11cc04586e904de0cdc78c80f1026e0d5c18c8f77077a0f5a0f9c32101da07cc37f835113120e741948f6686a303b40f9842d06a21cb439a9153131206e607684f1075e151c0f381b909ca14fa1a8c98901da07cc21686ff203217fc38a83b083e707cc07683510dfe0e7639283da86a316140f98e7317920f1c07641f3817e03b41e2898906a21cd4394847309e20ebc81080f90a8e4a5c0f9435181da1bfc1e289890c5a13c469390190bfe1c541ce8757082a219c1a843c581da1bfc1e2872507b20f6e1608c9e87b303b405f8989078a1c9437f82c10e721cd439684f1075e06c40db854707b20e2c5e587111ad10f6613180a125e10f160768989078a0f1e80c85ff0f5d0f164c480ed0dfe11cc2788d27203206dc2ff8715073a1d5c215838b0a8e3c743888bcb22ca0cba1d4c4dd0d160ea21ddc4f11b590ede2e281b487630e743ab439f8c32185459d402785ea009a1a6c1870732376a0d0ca151c1e2972076c0ed0bd60d344c483c703420d841e28f4683431c3423d8d0909e23d5c2f5862d0f8a06840d5839f07760ec413a86b90dce0eda1e3c0ed131213c42f5834d034e3eac1b083c58bfe037a1a6c0ed0bd602fc31683c5131213c43e28f5708f60ebc0d081ab073e0eec39a872507624bf429f82c10d7215ac04f8fe906990eee31684f10f8a406483486d90bfe183435c8fa900ee022c1dd43c581da17ac0d383c3875e26221dec47b0e721d141cd85bd0ed2162c160431d841e0c721ddc49924590ede24c91ee87630684278862d0f8a152c2a6827506de025c16d84db0a8901de23d871300ed0ca605483290d9210d41008cd30ead03b62c280bf0732061c4c485e71ba24b0424280ec873b11ec360874107390ebe23d84f10c5a1f147a385bf0bfe1cb4392839d85821da21a6d0bf09ca3fb419b834d1ff90e6628e8a1b140a058c53143758d0213921adc47900460b340bd822a848b28cc2018a5a82f31f141ba839f073102261228088817f02fc2e2834f02f234744c4920d059a3d520bcc585017e0d3c02581790b8a0e745e4434f8c4a1c941ad80de81db03b419fc823114a06d2076c48501d905e62e2862526461c5416486ff0dba1b6c5e482c104ea1b0427a87570a8a16fc215834f1b8102fe2c280bf024a0c6c7ab41258af229aa05fc585074e12148fb863310ee1e6405f80ed8af2280c40f8a60817f0e9c2c291f70c663f1c38c886d0c4a11e499186ff058202fc113812502f20b3427e83210b7e20e40dd8a26817f121423c862f067e039405f80ed04550e9e2c2857914e9075e20a81d6874b03ec0cd439d862e40621cdc5ff1d890e668f7836e8723121440f4383a4260e642a242b1856205ca0f9c72d0e720f520c0c48509123032076c18103e5039607280ec83e706dc0d881f280f301e42c6856122b10dd67c8803d0a890dbe36086c5008d0d8627c87250b7d0d6e390872d068901a624b806886a71c8416040ed81da01821a8d0690ad50cfe39284f921360cfa1a7c0ed007a23921a2c2c111650cfe39284f90b7e17148018fa4867b18148ac4339835a2432195c42906de098c04a854e865317ac2788efe85b706ac16d42cd81ca0b32193c39b24590c862f38988863713c44c4431788f217fc2c68125044e03b40c4430b89f649ea181c6150c2e2e4217fc733199d0ba62f4920c85c310943838715099a456c192930685bf123c78242dd89f616fa16cc0230bd6483439c82d885b7068401142d98bd2008c04b91a2848b01e40db81f380c237bc0e140bf83e60912038c5eb048647340d3927b0e16405c03885ff004602fc09241e9a39611448e681a7023e02b40f4919c85a71c643b5836685530b4c0f791a102ea0b54667870f0b1e456c68c86251ec611c41058cc501861a8c15442d78b0a009216ac77703dd0b4e0f7895705ce18947b1911703de11c43bb911d0c4a3d8c99289570dfa46840038ccf221a0cac05a84310e9249cc14b8ced1765004e12c8f52800f) (ReplayFast.packedGroup 6 0x6cc2428c630baa231a0d9c485011e07543948d4503764bec0d986e10c2a0dec2bf8c80837710242028ba883674bec18286e106f60d4a047c7290926082c23a841501ba0e5437f82a10376414402381b3011e1a34139802307a60bec19e429ba26e06c20eac46108be2f6a0dbc09f0af2315c0db81cf80a600440d8820b0c4a11f48ec91a11eaa331488b82fb052a06220dbc09f0af200441ea80110af2027c96e8c750baa0074370837b078d06c60e781b10af207540298b0d002206dc1208af4836f06dc0a341d58af206c40e7801107b2090430c805314562d9424284a6839f027c0d880530af2004453a8bef167218648de87c904820a6c5c341b18af200440e78117196206c459741b7905620844098b4683630f2c30c81cf0022125c08b928d036e06c46588579090a06340ea83c5102632cc5fe85c506a60cfc95b41d586e60ef20e7c579039e2cbc2bc83cb00221ca408d8d4506d22bf41dd888d0dc20dec1a641cf879615e41ed8619039e07541e18632839f18640e783c50c650f6e2428619031a0f645bd814d8e2a10540a6897a87b3118c30c81cf201d0f2e0088579013e0f2a1eacb87022e32c462b43cb82360cc41b48c568793345461e43c78afe31b21e2c86f0f924a4463143c38baa073c5c8433196722fbc1988c74877b0bd402b83c91e8630ca1ddc46108c62c321b7c8770f32315c0a38be4813f15e404f836f06ad0ed62f3819a875f1ddc3d7409f802209041d78579013e0ec62c28a2a813f00441d78053091e00e42bc83af222a16142458989013e175454243af80220de424783af0eee3dba1d7c57900220de41d7905b16fd0ebe0088579091e0de408d911520b615fc1d786e1085e46321d7d205003a063c2e2923118bd0ea60c880d500110d9e50c8d1514c1024e049814886cb046c0cd40398e0e00e214ac4931fad018637f806101160b0414a8366811311e417a80eb01110bf698188e483b741d436f82fd06c9075643787c925222e020e7c46303b6073c8f487c703aa3f620edcf1308c6073c0ed91e8873b051c582438388c22bb21bdc11b241d0dbe8b8801086c3203442b844107690cde08d8368861b338c06d9298849308143e791bc8083096418640118af20044020858514a5010619b8011008247dc88a824924da0c0a19bc0110af20cdc1abc58514050cde008857906320cce2ea858515090cc64098f650acd004600892db0af20104653801116de2af4198848b013e175461240118666185430c8579008200445a3433389120104653857906662a9c3728fa50baa2e42199c579066e348445783210fb620841994337891215e469088af0afe1f6c4108333066d0d566048d1516310cce2438235046618cc07d818f06650cd60c792308667171491842f988a23582008c777002109c602b82c1066a0ccc17c8def04e2011a026c8a51e3e18b48e092bb1986182c02643538bb24b521a8c57f17190d362bf8b40818f37bc063413d880a04f20e7c619039d0cf61e5926685a301141684197891a065a19cc42d11e90ca602982b4854b1c8c152413585ea04d2015ccd100550406249810081bb124c06e42dd8906415a020c57905ba12141948041066215fc19bcc810dca175498c43318afe3082020c5e7010a0b742bc83290082179c04280fb090a06d445787db104208d44098b90808304640204329957a0c842f392a50dca021421e80fb00610c862bf8ada863b12042418b6e8637014c522429b91521f544378cc323124aec95c86330e321b840c780fb05350c5e24584f10c5a3c7c4528235046603ec0c7920f21761b843b985c2813f1f4c7d280fb013d0b761568579183234844578821102631d2156c57915a50a0630c86171631089626984d1044909d621e826fa5ae2172122c0d7029e0022110c0e9030906f630b81798c2a2b8a020d1d1008104ae24092b6817f11847df40118c5a18948d091d922da333c3d781891ff21a14387858d063a152c00882752481028602b8f428083014c0208f9e811b1b94529406181622392024c27d009201144724041931213c403080410379021627882dc80c3262427885e7010a18b4106808d00c203c41378d27097617fc39684510892487c03c4061810a2624046811f00a6018438a84f10bce1bfc31680bf0e6a0dbc80c8f0d0bfe41d4984408d841a262427885e7010a18b402980a11e4a114422484530e2a0234288921f07a6018485b854d230e1d5c69580f504421c942da86d2814313c42f3862d01e2349c19e85ff0e5a0fc49844085863626240de80850083219c0958d270e6a349c2f383bb02f214fc7fe8040810b0c6c4c485e70c5a021425d80f11a4e0eec22485ff0e5a0fc43b44085810a0c6c4c481bd023e179c03080a1017e1b247198e2d0b0a091496040a1886e1d3c0508546837b0c6c4c485e705b9023639c8745037a16e469585ff1ffa02343b4426f8e721d442df41bd8e721d44834403980723d52072c5211ac902161c48053810a014c137910c813f1b849074053862e0214236805304de10640de8585064210cc2f582e11312027c36080df056217fc3979018813f1d6c767809f050102d649a926480a709bc0428053016a34642c28989069a13c42f386ff0f5e0ab41ed4053810a09bc236911d0b0a109c1a680e500a5010602084e4864315e451b43198dca)) (q (ReplayFast.packedGroup 6 0x44dc19580a306fa0f0c064814a8793099c7aa91a10bf203241688139077a0f1660a92a500d6117c5ef43bd886a028c13d828d03fe3eb41fd432b877a2c7a169c2250b310a7e23d829e8597395c95c42ab9046209489e87c905a5035e23184850cbe209478180d684c301742318485173e261425180d7104a100c3e48bdf17d60cb446e424588c60b2a050c4850142118c25192a5104620944ca8f1f0f924aec11a8261048a2372050c48516022c7c37292a52316267421e88a9115a201c3ca8b35068624d45a682ab169e186c37a85890aa2202a00cc7150656028400c8f088787118c30f848513b1035e231861f090a197c98782dd1fba208c06b814f1e3e002411a4019803205da1dfcb691e462be2184c41d0612115c90443bd890a1b94952918b133a10f4231845f115a1004594880725ae4532133c2670563326c952426797aa0cc458f41358d8e099c177409fa022236c24b8117033a068c04f8057076d02761b98289051e04d420e809c853f17ac14f409d8226043404e8022853f0a7c15840a186e60bd405040ef8b7e0e6c0778766876f028c1bb8140872702448d94029814a00a21c0c5f107c905de0bb817f00450b4e46e845105a5028619580a085ef0bdc8a7436797d60d2c60a435f80ba2faa126cbf501b62cfa125c24b049a205a1aacc4105e20cf623b829486630d2c02e8c1e864f09b4011400587260012062c6210189018e2498289083e018c980430f914a3c7c89e917b12120d7c8c642cb9c1e100c8474273905a4582076c58715ce03b42388777004a2824139910f157d09ce3bb821512ae2a841a58ab9236a2b3a058c56f0ada153427980b081db03b42c38a090afa2b9a076c58715b22b9c13980ed157244dc550846304824a9455f40ed890a1b5c7918aa11eaa1ff4064843b01d909ce2c38ad904e62ae489b8aa108c64a9455f811b06d22b3a139c58715ce118436b8aa909064adc7918823104a2a8478f88a510ae082c23e91a11eaa476495291610ee24aec11a80c9157e1c64370818f01f64b0c178857715c2349c83c82c5092643bc18740c5a2220312130c61f25c9072e13f914c82770efc130413385ea124c1934109890a48d2076cacf22122aea030c381085d00e601c80610af2004463283cb18ae09cc2bc85cf0212121410680111fca3e9443b86e10dca1e6460792b701d90426619845f254a0f1207bc61910c503b60998be480c300e4076862508fa03dc0308109015e0cf2084c0390af203b407b806102121ff409d858523ed04ee24285cf1fca3e9443b86e50f320e4495b8c09001e2f6a084d2dd0af201847f2886d114a348460c83530203161453a40618b9e15e408484850276091c0ae806106063f947e38fa510ee1c64372879916de365c0808b5680c3173c0c980610b6e481420486e5178a09dc96d413b8af204ec0e5858514c1072e3fc83b0827715e41e1813b16f6064c265901b240a3c7c38c86e5104630240a38d97226e35145ce413b8ff20c0a084c5cf170e064c2658061240a1f5c2fa86e10dca1e4c2d58c1909ce16142b6811b14e903de2bc8039002231dc0f780f70ffa2e4a07bc4850af2004407b8c4d059632342ea801d062a3f1c372818f0e320a8461340f78af200441c8882b10420f22076c0f70b9e00e42bc8109092a04ec23b8395082a02bc198911501da14147e3413b8af244542e78fe510da21bc43b88a50f921e641de83911f8e2c9438c865f1a4206ec2c283551a8a0d9a084c5cf0212091c0ae813b0c322bd459c819309163f2c90284090dca2f1413b828082770edc0308fe5108e2e1a084c1090c322bd459c87f9164904261db8061170e41345bd40f7807215e40088c7701ee2d24242846307b206349528b93189a309c6498477072a105407640878922021a01cc3d50922072c8d08f5523b204244ab8f0500723fe409d823a839700442bc81b718ca44547f2886d10de22943e48d21165e318c6078d150ace30cc0e58be487ab15e400881b718ca0f2e2bc827300c22dfa1e4c81319190f161208c0e878701847f28b7b10ee1e641c843bd87922ce21dbc06115e90be617c84cc876704ec7aa40c181820a521b7c37323e10bee17d829486af189423a833c81733d5407080b886a740440d782e6866721bc3e48332815f0e5424a820d245a0bdc23991ef015d04ce24b81290266324a19ec715060e4c8a199cf13065b0574123432188be0964964844507650c1e6ef84150da23dec85340f9860e0f02017c0f9005d04ce17a8132861f3fe4402818885fb125404342478e2a091a043c62523b2021c8d042d382ba144214dc4cd0e2a35820e7cbe7036f11c428f41b38aaa16620d8c37705120b4c6fc417988ca101c12c8969061e032422282fc815f105438a91e1243e018c0579094813f045c69d9010812747647fc91a0811304540494061891640ba008c57903620d5c2bc81b102f206c42bc809f15a6004408d81b308c2118c22f8ab315362b0c1b980eb011204843128061264506ce0d88579159600440d88579013e2b4c08d848510a20da45538ab3028e208c7d388a5076e0c820d8c1b1036e15e40d98485053611840e7429b80a62f920e7c1cf04e7185463141cf86663e9a0d9c1cf036300442bc809f036206dc14d81b3065a09cc2308b6506de204c5fe42738af206c40db80110536) (ReplayFast.packedGroup 6 0x5a02dc1ed077100be24d801700b601ac588861f090a06345ef80bb17d61c5423b81c9072a091c20a8307092a487c01787688177016c24d801700d62c4430f8485031a2f7c0968b6904ce0ac4130827717d501ae02d8beb00b6126c00b806b0ffa2da2035c4850c4a01ac5ea808f17be101422f87f9103e0b746028827031e1ca43df8d27134e300c5fd8b9f014305a4469408f872a1c5420a8277257d01ae242899d23161b949528401115a481421e8807031e064c1a191631809016e02d806b00ba2cd2035c05b0dae01ac1208f55019210ec60a406b80b6121424d8017256e208c78f88a5170632bc95d8cc318d6063c38c8d270aee318202dc7fd00b6126c242806b08ee0e5438a841507a6095c65e8af904ce4adc249926880d7126c00b84850dae1184096805d077e4adc4948b290142209413382b1080a1ca442b880d05ba3514993819116020c844b481670011016e36b849b002e072423e805b092a0d5c1a982e723423d540d781f304762b7c1d98e3680b702ec242847d0c4a082c36b84610936005c95b882510ae213402d83950e2a4c8c12384150dfe023c1e984b902ba4afc12b826b20124b2402382f30d9e072c616405b890a4adc4148795104a203442b88231006229405d87290b3a1b5c24d8017028625445be840502f22d646a28b7505e601ac00d86e503060d0c06680d900b61db437a82a70aee22020a1c485256e209440688571046229405d87290b3a1b5c24d801703b63514101817923121b842bb81428407013427885771785076e24292b70176208c230804d09e205062bb81408397186c31686b90c220fdc0a040bb890a11f410586d708c2126c00b92b71046209478f885701760e5438a841524560f4c249825725920bcc5ba84cb185d02ee24292b7104a203442b8823114a3c7c10986d708c2126c00b80bb16fa34840bc8b7516b2046c0d840bb995e030462992b901f602ea0a5c367166902862418b2901422d3a0a1cc5306f631220a0d2a5184503069528c2e81772d3c602876f2576462436b8719031e1b840bc92df179902861048cae809311f431291750091027e1b0809902810276052919a8113042c051817703ed005e00b80ed01122e548188c668113005c63c80ed18ce022460091371696118c9528337185102262418461028e4a944118825105230a478f88a510ae1fdc08d83090466330c8c48bc7031e1c64370890d07fe313c13f840304b20adc37686bd12d232140648142808b0dcc17a809e802f03b40508045002e022419b8c5c811302245c5903118b9022600b8c5d183e462c45787db084215dc63980a50be207fc0c781a9033e08c402b91a4802f005c5dd8c5d17ea1b5c1e18b3f049a187c23480891002129410e815d048e31048858c7c8113080c4b483550625005e5fa8385183e0bcc37280310aee03ec00b8c72808b028407680450112027462e4089814203b4022837d014602240a08b8a8113028460f80ed008a31748c588ad100e22a442687c9091203b421a86e5226e2cfc30f80a3057e0d7c0448c4118fe31cc63e84cf0b92162411f4089883a0df40518089029210f423380fb068e072c62040898112052c0648057043a067c96c40458176307c1678c5d06ee028c1268bf50dae0edc6758493083a0a2414791df05ca1a0c0ed8da326220114011827d1f1a030205dcbf50dae02ec59f824d08d21fea05dcf55234217e40ba80bb05a20ef462e40a181da0a0c14a80a106e6090419e826916b22e0c20191f116f909a689b829d08c610041b982f5090a0cdc13482ab09450cf6120833d066e2e0a19ec33b226e04b406b829d866e2cd2050c295226e0cf420080a1053a0e4c201836d08c6187c1028b7517062df449a8247173205745cb8d210b1222a43e4880b0aa608721c9c40116b20db681882690e2a454c1b0cca9204a114c0ce81a30156015c8a7433da26e1214050829d08c6127c41188a5067a40c4748433d914a0cae6908b74853b2be48188b34814304b410380a0852b1214195833d078a326c14e849f08020e4c46d8b6916b21b5c4778203052a2df214ecc9b104a090442b87c916d22d6457c86d701b6187c4b48311043a2df412b815d0e2a0a7219ec32b067604b41e482611602244c101833d0802100c5948b35052b11dc38a8395052a4194259907c867b04b419d82611936081c242849f1046209441488a50fee462466186e10e322cd442b8b111602108419e82f108ae11348b383611dbe3b74594875d1ac10cf6249811b04060db413f83cb067a2ca21e5c25912d20adc06486bd02862d1206bc20701ad0f261958485078b3d542fc80c9078609a45f583c523f632fa1e2cbeb176a30e436b8968878746840ba80bb01223d54210900704f61cc439b8cce84f7108413d81fe86570e141338f550bf2032419583c508be10849528e2d08062e8a1dbc3770146477c39a8d4486bf06b492e432b97be01ac605428381da0a0c1af832a872709045c1435f813a44dc59a811b078603241db432b865612141678241077d0cae167830906be2cd2167cf55234217e4168839302710a0e076832b079244dc1414141a04a04640ce81a300ae0502141c4852282032407480e3059e0a0c57c42cf8c3e0b3a1e4c2671eaa46848ec8175019203841e480ad16e90f2603580ad16d10cae07683c90146)))) (q (q (q (ReplayFast.packedGroup 6 0x39e2bc8c3c816f02ac01c8ac30af627ea056c06f21ee05ca055c0ab01ce02dc21684770e2a04643188ca9204a11442299307033a068c419921f217e02b40f3854d229e05242b7856b13d64ab486541118af22ce2073c0ab193a02241d340cb836a07ba060ca150af62ce2055c089007226c41564089818202ac06580892062301a065c0c101560224953828520622c8205ccca908a64094655914f017102ae0448039011f15e45614089811e030407381110156022458981370112045c3e48f1302ba032c41941378af2309a08bc86f1e163042088c0390ffa2aea073c0b7002102be6718ab6811312541ca91cf0826069492f825b0111023e060808f01ce44dc95380af00722a52047c08f02210286050882a811f4a9c69088a910ae10b438a8477011e17e4654902508a2114c98381a31066095c0bb914f01922c1c089c461252504469538715007204344598f550daa032421d8579156504362bc8a9a81cf11cc654836108a205fc136842d07a102de2f580b681573cec8c180e701c202aa05bc0b702fe02dc0d3809903f1042e99080f71f4e118450640c1818216140858a4d015e293a085c585018201cc08592a703b22842085c2c9254a118c075c579143103060398585018228f452685f9141e017452940c1818208e451f40c18bf24a9c11c8a0c814320844a0407380721614034c5791405015e10083cf0eb500fe0cf8804803f25a489f821a802f03ec1a04015802a11ec00f803f041a005c17a83730e06045c24b8027207a24f41b191a901d2015c35a828b00e60b04034813b0bfa4c2200bc03f194e005c0e480c1002a007c01f80af23a644dc05040cb88a232a2050cc5d20aa03aa01fc015007e0dfc00f91250eee00fe085803f003e005c0e480150196028408691d2814300fc06580170142005c62e848b01d5043638a837305ea11ec1318f4308563c24074930703e60612085c0c1002e072401f91d3019602840e491d318ba267460a40eb966a248463440c1803e005c0e4801506fa1c542158f091a22070c1cb80eb044100fe00f801506de08dc00a801f057e091c0ae871508f60e5420a83d323c2487c00b80cb007e030463c8b8b183e2cfc372918b240a22a445681930f92201c30f8489031e31fc13a82188183102458092a7174500fe7168325064639246c184e51c82157401f8b4a81432e2c57c8b97090a248201fcc79063a028200fc151002e005400f803f188231e40658b3f0c3e03041b48c5c81832cfc07d811717163d6c95c403f803e005c065803f090a030201fc01506e60bd423d83690926045c086811319d604cc7ca8057004609c4197803f0526099444486a925f23b9c5ac40c198722cd40668c66803f007c62e801f1872032c00f845f20aa005c952810a803f007c09b8017019612140858111080a4a9c594401f802e030460f8c4118f2032c59f861f1a2a007c3e340c1802e04f46148c0b08be10143fc82dd0182063c3948d27028104f6245899d0dca4a948c58401080a481421e88ad031e064c403826f18a504de3fe8b8a8217042c6144111a54210e2085cb1f1816033630f818c802f0054076915d002d02de8e68ec304f102ae05585ff0bfa12ec11e8451022209e405b815a819744dc00a40b9813202aa058c61d08d2208c4128f1f0f924ae495d92e50432016406a80cb0199023e1ca91cf034a096c209810b02ee020e0fb80a324dd01ae21384710e0e1c5417c40618eee441a02dc0a31e7100be210835e802b00bc00a805b194e2fd202dc05b194e005202dc02f18ba0054017805b00c22cfc63c84771bbe0bc423486d70619018631280b904b6317202dc015194e0054120802f1882307c63c84650dae0d2c59f8f5501921fea00ac05b00d6072403080170eee1c1c228801480c3108c0304063a58e2eea023c063008d01ae02d815100c3072400b405b805e016c5fa806b17d6109c246839500c101ae017815117e9016e02d808300d60de40df406b810601ac02d89570296319a030c47100c20a6a041c15100b501ae0db805b805e317402d8477005e2e2c56c806b167e04f40418c7f0e2a04da041c4cb0faa1f246718c7880d718940478625264600bc60f82f30dca01ac63f862d048e31e425c80310aee402407d80b118e501ae0c9920480b700bc62e802f17162b64035805b005e310459f8465027a1ca459f8d4502362eec1da840718e6020c1e68c7c827b0cc463c405b805e31040178ad918fa05a4394805b183e046c6a28bbb080e09641da8c7311a61af404187c10fee0aea02dc46509160bcc8c586e5115222b49028857101a201c0c7834304fe2174200841f00b62eea035cb8b18822b6463f84cb0fb622bc0c9848b18fa247c0b48fc31f961c642038bbb1a8a462c60f402f805e3004017806b18cd02864908c8e80d71ff40178c67029e01ac050802f027a0e542428493172a4adc3f88822827b121419d812d256e208c78f848513c62d2c5ca8c4f25764ae41d4813c829f028464d802f254a30a205dc0bb07fd050e0a780d982da0022066c161033102ee13f82b6814300bc0508c0080b705e412c805a814300bc0508b950ffa319a050c02f090a11840358625028e4a94411882718ce30a478f88a50f7e046c65792bb19864624648818f0e321b8469392df011e32145e381bb191e0284627406b8936) (ReplayFast.packedGroup 6 0x10b406a801d0b3a065c2e2806b01d5065e1d786030eee133438a87550eb6192425c86df0cba1b440cb872a81d7067c88a84cd0e2a11dc1d080d50056121c041842d062a063c075839520b63c541e982bd1ac103ae319886f0f9246dc5358ce301d5067e1d080d5003a068c2e3819e83472ff42bd8a46833f44541d080d5005646dc0cec5791489044e09591fb022503ae8db8a12800b1c6c00240d5810617e412080d501d6020c0a68b5e833315e458640eb8106053407580d503322fa42e38be683372fc42e38bf2833303ac2e280d50b0a15e42bf831b06ca2fda0c8c57917dd03ae06a808301d6053458340eb8c3218cc43b8799045e020c0a680d517c23d342c28a4081ab090406a80eb02c315e457a40eb8482035408a80eb02c217142bf819100ba2e442e38b928323121402e8e67067e2e320b0c24100b103ae06a824102964b2c04140d581060354075814d1662020c0a686150906118495b900f1046171c2e98f1f114a3c440c78cc30e322ccc6938b2c81d70354041842d01d50536216847702ee091a075c483256e03dc4bd88230b8a05740a640d5810603540b08b3b1e9a03aa0b0c0d5010603ac7a6811b02c217142e385d302d32cf40cd8b3682c3020c7a68615091632940b0831481d7161407541618e32063c4868b2a81ab035404185790b0a2a147a68c7481ab03542e985c70b8a020c2bc858502c23d340c2836518d9058601b8a750e2a020c21684cd075e1ddc30087550eb61c6483a889f223103562348619238a18cc43787c9262e4c2c06a81610c6621b478f886f040e0cec2458f03030501662428168800b18cc437886d040e0c543e98f03102e0164002418598ee171c63a4183a576002495c4177872a12cc0bb817f84220bea041c083074200c4039837323e205fa0bccfa5194a1f4c973831481070e84018808302fe1c54459820b08ee124c1ca841507a641443448182828700e456540bd8af22a9a041c0bd074200c4967803902f21c5423b817f072a1054041827720c9020e1d08031259e050c0bf83950e2a11dc20a83d3243e124c344826b18f64c8c64f8ffb0c060a8416292790e6e0d241ae8ee30b8e020a0c1c0dd082a0e5438a8477008e41920bfc0390af22b2a0bccaa7154a2a4402e8aa2815f00440b980af153d059e3be886e828700e4008817302862a7c02e8ab682b71614502415988d2186410c410f8c4a056445940bd87420904018408d8d920bba018c0b7003a00e40188615010b171c18c4083807200c62bc8ae2803b043c00e8031017a056a018c579011202dc087801d029e00c45ff842508d617e45a48585006e11a430c82070dca3484225920511520e3c0c787c90ad2020a018c173003b15e4087801102ce004404280b70bf244542c2808d0636007417985c500620e944c44085821e0224042801082cf10943bb8715053e01aa042c4250bd60ec41a8808502ce0294669923682e700e457241699f4e03dc1c141158c32185457b410f821e02dc044814f03de05a40b9815b085a04542bc8b48822b121c231897b01ee128c2bc857f02ba17144118115190505ce2bc8c7682d317e40adc0390585053e2bc8b92829b3c7c6ee8f10822b029478f893703f9043e05b8089021e045400885eb085a1c540a680850af24a9c1a6414d80a64a942bc83ba822b045400841378af20ec208ac71508ee04dc16483390c4a05f44598689045612e436f91012012152c695410f80220e9c2f5842d0e2a0504042c4f1010a02942a08115021e42fc0bb83d6829715e45c341498dca07c20a1c03915ad05062bc83c681b34a9c57b40bda2ba0ca205bc02b0af23022015c14100560b84055806b80c201aa055c5850af2294a015c141011202ac05b802a81431864241886d10de3c7c3e480a0816f32dc140812d0162052424180b7017a053406c8579184a250461340d988c6120c103886d10de3c7c3e48f031822304c78882351e264b940ca80d8817b120c1038281120a2c6c58e8b191626171c2c48941048e45bc18a8fc71f4a20bc437815d00b2065438d871d0dc602f442682d2816f10b438a91530bd602da050cf11046a028478940b78af215fc61080a509e248dc1ba8546816315e45b7402b828202240a5802b02b502860a192e4805707240a480a1016217ac05b814f0bd61c5423b842d072a3d5c39482e3243e0f4c0158756829f2f3c02e8c0e816f120c1408b03163602dc230900f1046174c45281b5162d028624180a1029e0534608414f92820ccc0a740b1963a30ac5e989930162051a0a7c941029e21da0adcb6b15de2dc45ad8485256e03dc2bf88230b8a171c5b688a5036a2dca0a5c5f9028104de2f58252815702ac044814b026e0ca40ad84830b0a295450785c701ed056e140832914a2306c58a8c191282034443787c902b60cb410b414b81560b240a040ab811204dc05583890e2a38ec2c28a51141e120c0a5897b0b2a2952055c089026e05040be80ab048e2f3a055c17d0e2a0ce447282471166095c06486d50622215c41280aa82cf17a47b5415b8b0a293a050c0b701422c6a0a7c7990155052e2418585021505262bc8c18828300e409ec579157904ee25e92b6826f161451140ab8156303208bc4610c2a403a05bc147160502ae0a38bce811302dc65380ab0112039a05bc0b7011202ac64e92571861)) (q (ReplayFast.packedGroup 6 0x2f6c5fe8bff0c2a171c1828be508060ef45ce40558036005c5b280550af6288202ac009002e006c5b2801723423d5409c857501222d8c2f8827b16bd013e05186a4803715e400d402da34205d48ec82e905b20bfa00dc01b005a17ac241814710463c7c4528f11046a063c07d91610e32470c9669188805b005c1d880170012006c8d08f55027202440d585eb03fe10845bf401b805a04b40f7801708c2013c0a3903f0af6208c41588211282318c00d8c24809f04b40f7830308c212147d3857b263900b601681ef08c2013c8fb80ba809f47dc00b8a2d090a013a016c0550012012c8d08f550272024401685790afe0e04641402d8af2120c23080bb0c2a051c9528823184a318c148802c8177040c319814701b2208a02ac017029e005c2bc830308c212140278b908037122c12f40098176015400480fb002e00ac00d8b6117ae0b2c5f8401b80aa002407d80170056161400d8a2914ee3df40d0401b802e002402a80bb01f6046c065848b046a1f543ec87c9100e006c06040cb82922daa060c0b71c1e306a05dc055018201540048b0901f6046c0a48b1480ab015405d80cb001203ec24182350faa1f242c280f7005628fc7078a4680ab032c00480fb09060152065c0f70196005c2c28a20819703dc05d8619002e00ac24284a7019503de05d800901f603dc24182351e3e073207bc0bb08c6002400b811b01ee4a945ad40f78236005c24292b71046229406a8d21016d02ee00480fb005603dc24182351e3e208c975839c801300241d385850012067408580bb001200ac089805d14c1029e23192a5090618644bd84a302d6057c4118825014e4c52089c48308c618641028112821702ec00480170056032e512848512f605bc51640bb8b0a005c0048a0b090628340a3882302163c7c45285c50afe3c448b08a170b4a032a016c4210059029e78f82070916092c0c14097a54a2c6202cc40304b246248b086e10de21c6405d40098012016400b8097014e15e463a40a78056045c05387c7029615e40a083170309045e2e385d302d22bca04bc009073e00ac319886f0f92045c59d809717e1045e004839f0c6621bc3e4802b0222029e04b80a681b33c7c452821f257501ae20188fa8013036402c911500d6047c00481170af22ff2004c05901b24454035811f08c6120c096814700ba208c412897b1e3e1f242bf815d02de05ac0af8f11046a086c64089db031e032400480a503fa0cec0a28385083a318a08fc02b023e04ae2bc8bda823f00ac0818633028e01742bf88231896310c78f85c71e220cd4626406b8332445408f806b028e15e4411931b069a3c7c49b9230823f00ac2bc8b24822f120c0874113828e208c412897b1e3e1f240b5815f1e2208d410d8f03254a0022087c16f12f5040e241813a81b3005c01580d901ee040c2bc8b908207383c3e488251cce15e45b240f7802e058206ccb5d16f6017457840d5890a25ec0b780d916e1016e24292ea80b3016488a85c5005618cc43787c900b6025c5f880a79c1e2f5a04bcce302b231d40b78c3c80b7044402cc5c500b24454241806b0b8a005c07b805a80b344542e2801700b101ae22f900e80b700ac5938b05022e2bc2028caf31c1e2e2201dc0a90d920bac7b885448017002c0bd803b00a1005e00b805b026247347aa847d0c4a331406191a102ea4764120820d005618c4053810f21ce12e480485da80b70a1400bc10300d6005c120805b193a0224233861918362fc424482f3238e09243e3838f114a31643b781a5092a108487d405b80d6016c06a40178206186403584630226005c24282c717a22f9c01081a5092a1084411897b1f4e08ec452815d0b02171408f916103fa2fe438c803f012d005e089810308c60814035805b14aa1214523812b05e629b44118817034a12548e784211006005a089c10300d6044c16390d517cd044e035805b21aa29b2035c05b0206044c0358e0f0f8e1f24452886f12823c1c2e285d3048205f4665858514a229cc24481b482fb32740f7411382060904044816f090a25ea081d2570206327459541038482022402d858508be4a94507405b8ffa040c120805b194e044c5f38c1120a6318a081c05b0ffa2cc202dc615048202240be8e0f08ce1f1c3e488a5104a21bc0818941011218540cf8485033612840d28401080618cc2e285d300b5067e8e5847f034e4734250840122c218cc38c85c50e1607fc04c827880b7016c0ff80a51781066e609812b17d105f63fe80ea82271ff462c4103994e040c89c87fd18b5040e10285c70b1201ac0b787fd18ae2f8488587c70f96206c427836a81d715e459740d5a4ae29b2035c241011100ae07586150c32184c03583a101aa02240158083075e2d9c081817d11ca0ce4064825702262e22081c23915e503ae1d080d5003a03ac2e380830bf2040c03580890056065e06c8b8882070e84041842d01aa00742ce802b032e171418c4005890e0c540ca87d3020600148ed406b810617e41d080d5005601ac0cd86190c2a2c3c11c839e8337066c03583a101aa007401583190b8e067c11c8b3a833f0e8406a802b0336067c123815d25c64c2a0cfc19b0742035400e802b00d60c642e3823918b1066e1d080d5003a03ac2e38b0f0742035400e80eb00d6167401592a7033503ae1d080d5063200aa035c3a10106) (ReplayFast.packedGroup 6 0x1e1c2cc85f1215101662c2805880af01dc02b4059803201cc002862500ee001400f812500af048431282f508f2082c24980451f2a48b41ad808b0522049c0914053800a0024194401f805e161402980590032015c00f89f880b3015c02c8089003201a2029c05700b2014c09e4057805e161402b806f00b20224653808513ee119c99083a107324b8c10c408580b2327402bc58500ad01d62bd8c7480af01bc03a801900ad01d602c808925c200240028329142a00b453b406f8b0a006402c805300ad016600c8059026d01a652a802d141d016602c926d015501660558039006e47dc2bc83190b8e2a1202bc02f00d10156239841302fe01541ca866b09660c9a016c5c70059014e0ec8004809f2cac4618c5680972a5c4618ad28073004402980048063068453b401f86520012005d1cd03d2069c005401d88ce036c36b801e803300648b8802f001200740258031159a021455d4031836e0066004802f055a006424580310012020c01785791586050c22f83371566128c41188291e3e22943fb811b1e2206c40c78059155d00c60048083005e0ab42bc8abd25c22b0a00cc0090072329c004802f017a090400c8030807300bc05e40318012020c017808f001200bc1568009006200bc2bc848512f605bc5714031805e043200ec579009d00660048031002246840038119217a4092004c00522ba001400e8373023600e417a806f0012015c30c833700ea02942f88145019203a404b848b012218cc7d2886d011a1b842168019061d025e16d9230812315e40c2408d8c3221bc3e482b31861007603a806f0012015c30c808d0c6602443e3857918ea2504707801d18790246452831701b246243728c1c811b21b443788a50f92462437280c080eb0504037c00900ea00141b9811b00ae186404880a50be2051403780c9011a4b943e388a51a3e34f48c64091800a0cdc2bc857f18bd01d6004848300ae118c096809112f6128c0ae88231e3e3c440c78075085a10842bc80a71865024623185790afe4a94610408d826a02347af826509c901d605291f880df120c02b84630c3210048dc91bb261d0026037814b00ea015c231800506e601bc24284a310562084004406f80de001203ac075000a027c00283370af22dfa03cc57916f501d6002809f0296001404f807500ae002630c82130c6602c403c8009003a171c0cb40798426035203ac48500ae118c2d6400980124a9c5bc406f86c203a405c40298c3200a2030c45f22bd015e002915d000a44dc088805708be01842bc809680c3001419b80ea80af15e45928057016e007469088af104225045a34057800a0dbc5974055882605da027c01102e5012e0de80ec808b083c0994027841a009a01fc777018900ee05b8c0a80630e84018401d8742007201cc0e305ed00be0e48038802f083403c4009808a0222002c009000a073c01d802f002d00ee0028017001210cc237918500561ddc0248f5522b6147c030811d027e0a640378579173900b6233802c802f001400b803f001200ac025803b0b0a283452184670ba600b2025c0091a3611fc21984710a3e2c1c233802d012217142e9818f03fe02945f1403f805604aa00bc0050012005c238851f16bd00be0158009005e262200dc54d1a55001600d8005001200ac01dc02f0eee17c421984711a36147c1c3848f01523d643648f0f00ae0bac88f8ff0805f1ddc2f8843308e201247aa917722da147c1c3848f1ab200ea016c61502de00ba00dc989000b006c002800908de10cc8c285c50056456c3bb806123423d54025811d0a3e04e409f829903fe02b40d580750a82173200dc01b009e00fc0048433040e00ac238877700c2461488184651c2e394412c83a308962e8200dc0050ba6013c00d803f001200b4219802b08e2346c3bb8061230a11fc88180b500aa029404e806f031e2bec048d32b1c1d015670b8259175d013e00d8009002e013c0168b80809f006c01f80050b8a174c0048471002e00ac219802d0eee01848c29103248a013c052806f16a5013e7758b54803700fc0048005002e00ac238877700c2147c881801b1dd6173201fc005007e00142e28009005a10cc01584710eee01848c29103248a394470b8e2b05462e9201fc00900c200242198017005611c43bb851f230a440c00d85cd1ca2385c15182af247d00be0b38632805b17ac219802f035a1ca42468cf1013200fc7cd4029a27a32d2002c00500121ddc2f58e72800b15e40028009133600248d08f5502720244015846f08661ddc0309185023a0a640568bb0803710cc01485f1014a447c0ff8153038d00160048471002e072401584331a361ddc030851f230a11fc8818d071ce6394470b85f1003600141d583ad1bb63a3488f8e9d21061d1c14b8e611aa239f40728e2a800b02dc59082f30c3211a4319886f0f92086461b8c3502da001200dc11516ee18cc1d1825910de0f045a84009803606442bc801b02020024015801b187a01248d091d91eaa31d40708139012201542f582db009e07fc5dc802d04b231b42e98e0a80ab00248d08f5502720244064801b18ea00ac0248c3d18ee250462b886f04f60ef442b825117721b544b4401b8af2015400d858514890156004801b23423d5409c809100aa17ac13d857917c901562bc80091eaa468409c802b00920154241801b03aa))) (q (q (ReplayFast.packedGroup 6 0x118c03140c588be119c035403d860200f490180cf168100f601e9202817b1014063404b810a012c202809a81770904029400ba3a2002c062407182ca023a01ec0d101a601b2005c57d002a02ec030800b00aa01c404a802901be09048e88181080a00f205dc00b002a01540388095010e037c20280bb1926121422f849f1046358c07140bb80e2002c04940b18482038a038c015005a075c018403d924202ea010c1110195005e41287c91c1e02f2005c1070bd6002c8e880cb23a247d406a91cd00e2069c2f581ff03f600f400b861302ba02c423180208163474466580c080433d1401040719996108421a842d034e043c2f5839b0bca002c03891cb08fe030406580c7048a02c2088d21b0189043e39c85eb0c761ce4210913905ae00c206bc99d01ad04362c38014821707746f84103890a09ca080c58d031103fe00a862b01fb1dd4893406d80da1dd403680fd22662a4a07ec06d161e1dd40e480fd102201b207ec1eb160903de12080a281db03dc07640f98482027a07bc0f901ee12bc00440f781ee123c8cc40f98eee11ac74a80f78962109c00440ed802a038c03cc77705ad01ce03c819300e500160028f8281d7001407640e9800a04ba073c00520f103960028aa881c7001452c40e1800a2dd206fc00514f503660028a8881ab001460a40cb800a2cd2063c005187103160028c668187001463040c1800a317205ec005191102ee0028a8c8173001464740b7800a2e5a05ac00515d502c60028c68815f001463e40ad800a322a055c005169d02a60028b8e814f001457c40a5800a2e0a051c00516f902860028b8a813f0014518409d800a2b6204dc00518e502660028bde812f00146274095800a299a048c0051589023e0028c50811b0014620408b800a2b3a044c005154102160028ae0810700145254079800a2ac203ac005175501ce0028b5880e300145da406f800a2eea036c005162101ae0028b3e80d300145a24063800a2ca2030c005143d016e0028b0080b3001451d4057800a2f0a02ac0051411014e0028b1e80a3001460f404f800a2a0a025c005189101160028c22805f00145fd40198c420062016c00502e100560028014805700141954023800a451400a4011800a006c00882a90bd6008c31280491fd6299c0028011055217ac3128feb1496002c5188a890dae137c52c802d14e1006e00d8011055217ac3128feb004b00143de401b80220aa42f58229004600940028011055204c48e6848508fa18942518823198a229400d86e12312345a012c00525d9008e00882a9069e004415480250486048468e82db0616008a012c01105520d3c00882a900e200942f5806d1ea9009600882a9048617ac23c81b905b649ec8e1839b044e13ec0bd8175018d00462fc8011225e1dd4008c005005e30e4002802f14ce00943bb8005005e3104008842101362df4015803917bd00be01792cb002100be002802f1ace00c60028a70805f0014017845f0022026c2108031009200b4022804b051238c42c18b8e809700145b4838d00d62d62022c48504ba4bd2016c00514961084022802d147501160028421051238c454180050aee2a2201cc485049d00c60158010805f001462e801100560124008800500562fd453d802f071a018a017c00508420a247189270805b0e34035402b8c4a015a00cc77501bd00467d88011003217e401d4019803216740ec802a803300442fc800516fa49b453340118022167400c802b9eaa11f43128cc50186413c8d08175041618c4308858f206e15ba00cc1d9002300447d8800514b2001491440119f62001400880191a2e28c200cc0050902189422f8207207e348445488b11eaa46845388799019205d421080611f7e28ec00c8a4b059a06a4146802b07f61c9c06f402b884206a41468095236100a63bb8008802300443bd8011003f00141d081508033215c07c40119f62001463c857d14f5002610a80058022001404180090b0a0492008c005010600ac00f804500a9001600c8011000a012c2e3805300e50016039802d003e001417a802f091e0dc40148005003e0dc4008824120b62dda017c011005a18643198039003e43540088031005e012e2c28a628073161452d4031802201e2017c011003e0cec017858511760282017c01101cd00b602c80110b0a2842008c019005a00bc00882b50b9e0142017c039003200bc016803100d2016c018802f005a01a402781ef0652007c120804a80d3014c027c5c70b0a29b2017c019005e013c018805b8c3212140c6802d00b6043c50282c71569016e19480518b8e056a018c04f005a01442ea803080a316144ff404f805a014c2e385850af22a12018c07514ed00be00c802d00b200bc029832903de4744018804b80b2012c2ea85d907222bdc5a183171045012e02c8a9315222a740a385d310460c5c54c4031952e175459d402f805a171c02c8585143500b600c8059222a18cc43b879900b6016488a863310de1f24016802f00b2014c19480ae805b016488a863310de1f24017802d006200e44fe857b159500e6238801f091e00141b8920a8063013c018402d836e016488a863310de21343e4886d114a3c7c01c802f003e00c40258075005a162448a8b3921aa014424592b92576330c8c4817901f603fc07e818f032a1a7438d86e10dc60a4c1488421044a) (ReplayFast.packedGroup 6 0x1402f8286804300b402e800f08ce004c0e481871b9e101403480af24da013402887c7051200d200bc62d005a04b4014872908fa18948d091d901260bb408080f10b7a0a9427c8743068a331200ac62d005a07240968029001a46848ec8ff9020203c42788044801b0724010400980f601540e8810a800f038406a8003892a005492b8009000600f404991a11eaa476411d8007001a3eda004d257036e474400a8009002e061c030802905aa003c075801d006637443a88dcf080a0092019c0eb0b96247c08480b88037172c30e81650b1208140c9848b09964ca47e1859b0faa1f5c38d87c9109a1efc3c987e50b3207842d580c70cee00cc01f80490f1a1c1200cc04f1c1e028a002c187000a371a001c00303ea000c043801b050a0022001c1c5004603ac0438047025a006401b8027007210dc0018e2d03ba17b47194003810e000a01cc019092a1be201bc12d0072021c69f803700860e3201bc4371a8200dc02b401981d6021c03482fd086e00647164047821a071400440398072019c3888f1d20cd00e631590f5097601942249272803309040174013801e058c00e400f802a0164004802d018a01ac0078039014d003e065800f00da01640358009005a031481f805305ea018c00992ff092602ac02d87f9080610e404493270206006416e8823084203ec38c86e1031e16942d392f30446391472182932625004e02c8009005a0314031800f00da01ac81f805325fe0bd4249805b080610e44118829062e4bcc3fb804704fe012a007c06f002a0024007818f00b201ac230801300734a9405d401380b201ac0538013028d003e007805900d6324c9708052801f04b4065805900d6118418080a7001e02ac3fc903f0112014c2108038801f016403580a7028e208c452812d05ae032c18087291a4e462c0298039134e1d3c02d838d001e38d2037c02300c5016600a805880bb00740314021802a002416b87770182005400482d70eee00c421c88250f92008202cc0790011006e016801a806300c40604057975a2b1c61840559a8239140e98dea809f161c05b404d80d60c7c04e404b801e0ae2024c50109ad003e35e800e808f020400740458b06003a020c5d1001d00fe284800e8023126c008401b825a006a01ec811004500de2048405174900c605e808a805f04341c5402985ae0022013c07f001d008e00a8016803f0054004401d85ae1ddc016808d003a120424180f700750076016808d0426031425188250f924a440474019a5f601aa00bc02d0013034406f80190106118400b8031082a0e540048475041618947aa8715264603241e992bf0daa1a243fd80e301ba124c82880468033005c0188415072a002423a86251eaa1c549409322802f00a406f80950012004402a840508be121424f80190052037c24280170012004441188a50ee2348437080e30016324c094802702ae048a00cc0950052002406f801100aa101422f809f0ff247a40f7882301b215dc18b800e802f00a406f80950012004402a840508be005c00c8037138203e200cc02901be0254004801100aa101422f8485002e128441288571046229478f847d0106082c005809f1986462495c809305ce3d548d087190dc200c407d81550192124c96f845b00b20bc40204017810600a406f80950012004402a840501c64a8405f400f807a003c04d8017003a0064568401d801e00f48a2809a802f3fbc007809b002a01e402740139e424aea001c38b00060e32007c01d003e008c00a80e90936013c016801700360214242881f10462294690876f0ee2011438c86e1001e04a40c5802f00920e3402b80b30025008e00a80e90936013c016801700360214242881f1046229478f804b041602a475284cb25764ae48c48cc3008a02b40c780fb0dc21c6400f804d25be0ffc02b80b300fa34fc6a0847d0d75005e02e8485002a03a422f8017094500767f78022803300fc40881c9020a061c00c803d18dd006602e87750c42187400c801d007a2e1460b8973222231c201ec1b7003d0076408912b187500660e488110eea006461d84712236227412a803d01ea01c45d380b306b1006602e861d0eea188470787c70f963c7c427801d228e01dc23d8019240209543808b850eb24ae495d801f18e203ec0c787270526178c07783fe803b01743ba801d223600f407a8d78803b31b45c28bed003a2edc26592bb18e2063c331801e807f00fc0118c6d007e15f40374023890a0174231881100ea03ac01190d7090a02c491a88dd14fe01c2058cc431c1e320203ac485093601d406684051242320203ac8110eea311461d8075202a017203ac48508c6435c94840719022297a037c0ff14e501a60348409080e0232034c06f080a01d2030c005011202440b780b4800b00140388062807b00f4585405d8b0e01a200fc0c30eea44a406140098012018400f80df08c6017406f401f8012124400f87070129017695280b080130364067806100ba034c3bb834b01060b8400440d380ba038c07682de80bb027c06c80cf00c2037c23180d7254a0174071808301a6053401840d3812a037c20180d2819f0364030809f00aa034406f80cf0c3e041c04180db1ab64c5a083c463254a035c071840901a700c497f805881a306dc01840cf8916027a063c61f109a05942e585890366202a062c0c5011a)) (q (ReplayFast.packedGroup 4 0xc420280030145000603c802d0026000400480a3080a0282004c12d00f200040168069039200c4014800505aa132c78f88230012120c20292b724da026497f803a801304b4014800505aa01e400084cb0fb622bc0c9802d00d20724018800b24da330c90280510e321b844d380f3031500060968079002600a400282d500021eec3df8f1f104e10e426580a08003004c0ae8079005a04b4014800505aa00040ef81e50326169405180a108be040a000c12d0052001416a815d002a072403c801300fa005c00081e3031e064c03980a10872208c452841f0056002439b89a6800301f403d81d3025a00a400282d50b9617140e4800b005a47647fc80550e721d3c3a28000802f04b4014800505aa057400a81c90026039c0e08deb03c61ce43a787450b9600060008df31bea1a5c37b8016802b009c02081e48027004c0e4802d00f2000c01880c10872208c4528014802f19b47f39254802b08b46908c93000d004e0e4802d000600144538ff8801700b40e48186800b002c09680290eee004c007801d000a028424284051242013a009c0050392005c0524005802a00b42ce81c9025a00a400b80130e52000403c818700421d3c3a2841f1ba6375c34b86f70e3e226c3fa8dcd0392061c664802f071a0cec249847b05ea48b438483df1b96) (ReplayFast.packedGroup 3 0x180fd0001000e3148001803e01e40128001000a000c045812d000a008c008849b018a12142518823114a08b46908241000d00160118001025a001405180e508be0044053929d104a1f2400c4005800a00040754005825a120c002845f094620943e480230022003c91a8e0f01710016241812d00460004048801100c648d404b400185ae04b40028001001200b416a800b0ff2468402e400b80f204b400482d7000a0b5400091a1001e006c057400980f20024050800301810026000800900064684016800c801300b403c8009087220943e480012342006400740098392))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28758 : (runProg 6 (evenMask 217) (s28758,get4 s28758 0) p28758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h40 h47 h56 h63 h64 h80 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4741,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1413,(R Z5476 u102 102),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z160,Z3800,Z160,Z160⟩,⟨(R Z957 u27 27),Z4862,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u29 Z1555 29),(R (R Z5754 u102 102) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,⟨Z1095,Z5083,Z1095,Z1095⟩,⟨Z1818,(R (R Z6334 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2946,(R Z7753 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z502,(R Z4334 u102 102),Z502,Z502⟩,⟨Z1244,(R (R Z5251 u27 27) u106 106),Z1244,Z1244⟩,⟨(R u40 Z2048 40),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z715,Z4769,Z715,Z715⟩,⟨(R u124 Z1449 124),(R Z5542 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨Z989,Z4916,Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5986,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7500 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4162 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1132,(R Z5115 u27 27),Z1132,Z1132⟩,⟨Z1834,Z6558,Z1834,Z1834⟩,(R u124 Z3028 124)⟩,⟨⟨Z542,Z4427,Z542,Z542⟩,⟨Z1307,(R Z5333 u106 106),Z1307,Z1307⟩,⟨Z2197,(R (R Z6981 u24 24) u64 64),Z2197,Z2197⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R Z4801 u27 27),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z5603,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2492 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4011,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1018,Z4981,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6142,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2662 124),Z7536,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4212,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1169 u24 24),(R Z5148 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u104 104),(R (R Z6782 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u124 Z3089 124)⟩,⟨⟨Z561,(R Z4496 u27 27),Z561,Z561⟩,⟨Z1343,Z5376,Z1343,Z1343⟩,⟨Z2240,Z7090,Z2240,Z2240⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,(R Z4829 u102 102),Z908,Z908⟩,⟨(R u29 Z1502 29),(R Z5667 u27 27),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z4070,Z275,Z275⟩,⟨Z1034,Z5016,Z1034,Z1034⟩,⟨(R Z1761 u102 102),Z6286,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2787,(R (R Z7651 u24 24) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z466,(R Z4266 u27 27),Z466,Z466⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6807,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z587 u16 16),(R Z4600 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1390,(R Z5443 u27 27),Z1390,Z1390⟩,⟨(R Z2268 u60 60),Z7210,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4746,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1430,(R Z5512 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3829,Z164,Z164⟩,⟨Z967,(R Z4871 u102 102),Z967,Z967⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5769 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2555 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4138,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1113,Z5091,Z1113,Z1113⟩,⟨Z1822,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1822,Z1822⟩,⟨(R Z2970 u60 60),(R Z7831 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4352,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1251 u120 120),(R Z5261 u106 106),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4773,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1453,(R Z5554 u102 102),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨Z1637,Z6018,Z1637,Z1637⟩,⟨(R u113 Z2602 113),Z7512,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4169,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1136,Z5122,Z1136,Z1136⟩,⟨Z1838,(R Z6597 u64 64),Z1838,Z1838⟩,(R u124 Z3035 124)⟩,⟨⟨Z546,(R Z4442 u106 106),Z546,Z546⟩,⟨Z1316,(R Z5343 u102 102),Z1316,Z1316⟩,⟨(R Z2210 u47 47),(R (R Z7069 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z5612,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2499 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,(R Z4023 u106 106),Z247,Z247⟩,⟨Z1022,(R Z4992 u27 27),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2674 124),(R Z7551 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4227 u106 106),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1175,(R Z5159 u102 102),Z1175,Z1175⟩,⟨(R Z1870 u104 104),(R (R Z6787 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u124 Z3093 124)⟩,⟨⟨Z565,(R Z4527 u106 106),Z565,Z565⟩,⟨Z1349,(R Z5397 u106 106),Z1349,Z1349⟩,⟨Z2244,(R (R Z7188 u16 16) u80 80),Z2244,Z2244⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,(R Z4839 u27 27),Z923,Z923⟩,⟨(R u29 Z1508 29),(R (R Z5688 u27 27) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z7459 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z285,Z4078,Z285,Z285⟩,⟨Z1038,(R Z5036 u106 106),Z1038,Z1038⟩,⟨(R Z1787 u39 39),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7672 u24 24) u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z475,Z4276,Z475,Z475⟩,⟨Z1198,Z5217,Z1198,Z1198⟩,⟨(R (R u103 Z2024 103) u104 104),Z6833,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z595,(R Z4604 u102 102),Z595,Z595⟩,⟨Z1396,(R Z5448 u27 27),Z1396,Z1396⟩,⟨Z2277,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2277,Z2277⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4755,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,(R (R Z5525 u27 27) u106 106),Z1441,Z1441⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7407 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z172,Z3847,Z172,Z172⟩,⟨Z979,Z4904,Z979,Z979⟩,⟨(R u93 Z1582 93),(R Z5802 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,(R Z7489 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z331,(R Z4143 u27 27),Z331,Z331⟩,⟨(R Z1118 u24 24),Z5097,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1826,Z6378,Z1826,Z1826⟩,(R u124 Z2976 124)⟩,⟨⟨Z513,(R Z4386 u102 102),Z513,Z513⟩,⟨(R u29 Z1260 29),(R (R Z5278 u102 102) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2150,(R (R Z6944 u16 16) u80 80),Z2150,Z2150⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4779,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u124 Z1457 124),(R Z5587 u27 27),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,⟨Z1004,Z4947,Z1004,Z1004⟩,⟨Z1650,Z6074,Z1650,Z1650⟩,⟨(R u113 Z2612 113),(R Z7521 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4194,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1143,(R (R Z5131 u27 27) u106 106),Z1143,Z1143⟩,⟨Z1852,Z6666,Z1852,Z1852⟩,(R u124 Z3081 124)⟩,⟨⟨Z551,Z4452,Z551,Z551⟩,⟨Z1327,(R (R Z5354 u27 27) u102 102),Z1327,Z1327⟩,⟨Z2220,(R (R Z7078 u16 16) u80 80),Z2220,Z2220⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4815,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5633 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z4031,Z262,Z262⟩,⟨Z1026,Z5002,Z1026,Z1026⟩,⟨Z1729,Z6222,Z1729,Z1729⟩,⟨(R u113 Z2714 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4233,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨(R u40 Z1927 40),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u124 Z3097 124)⟩,⟨⟨Z573,Z4536,Z573,Z573⟩,⟨Z1354,(R Z5424 u106 106),Z1354,Z1354⟩,⟨Z2251,(R (R Z7195 u16 16) u80 80),Z2251,Z2251⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,(R Z4844 u27 27),Z928,Z928⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5711,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2526 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4094 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1042,Z5060,Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z6310 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 (R u40 Z2846 40) 56),Z7690,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩,⟨⟨Z481,Z4294,Z481,Z481⟩,⟨Z1229,(R Z5228 u106 106),Z1229,Z1229⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6882 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z605,(R Z4656 u106 106),Z605,Z605⟩,⟨Z1404,(R Z5457 u106 106),Z1404,Z1404⟩,⟨(R u124 Z2288 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R Z4759 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1445,(R Z5533 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3856,Z178,Z178⟩,⟨Z984,Z4911,Z984,Z984⟩,⟨(R Z1604 u127 127),Z5966,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2578 49),Z7494,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4147,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1124,(R Z5106 u102 102),Z1124,Z1124⟩,⟨(R u40 Z1830 40),Z6510,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2999⟩,⟨⟨(R Z536 u27 27),Z4403,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1287 93),Z5298,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z6953,Z2158,Z2158⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,Z4793,Z767,Z767⟩,⟨(R u29 Z1468 29),(R Z5593 u27 27),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3986,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1014 u24 24),Z4961,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1656 u80 80),Z6102,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2616 113),Z7526,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,(R Z4206 u27 27),Z380,Z380⟩,⟨Z1147,(R Z5139 u102 102),Z1147,Z1147⟩,⟨Z1859,(R Z6778 u64 64),Z1859,Z1859⟩,(R u124 Z3085 124)⟩,⟨⟨Z557,(R (R Z4486 u27 27) u106 106),Z557,Z557⟩,⟨Z1333,(R Z5364 u102 102),Z1333,Z1333⟩,⟨Z2236,Z7085,Z2236,Z2236⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,Z4821,Z894,Z894⟩,⟨(R u93 Z1494 93),(R (R Z5656 u27 27) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z266,Z4055,Z266,Z266⟩,⟨Z1030,Z5007,Z1030,Z1030⟩,⟨Z1736,Z6254,Z1736,Z1736⟩,⟨(R Z2759 u62 62),(R Z7617 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,Z5203,Z1184,Z1184⟩,⟨(R u40 Z1937 40),Z6800,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u124 Z3103 124)⟩,⟨⟨Z580,Z4572,Z580,Z580⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2260,(R (R Z7200 u16 16) u80 80),Z2260,Z2260⟩,Z3464⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z932,Z4853,Z932,Z932⟩,⟨(R u93 Z1534 93),(R Z5720 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4103,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R (R Z6322 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2902 49),(R Z7726 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z491,Z4320,Z491,Z491⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6916 u64 64),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z613 u80 80),Z4737,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1409,(R Z5466 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z618,(R Z4742 u102 102),Z618,Z618⟩,⟨Z1424,(R Z5489 u106 106),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z959,Z4863,Z959,Z959⟩,⟨(R u29 Z1556 29),(R Z5755 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,⟨Z1101,Z5088,Z1101,Z1101⟩,⟨(R u40 Z1819 40),(R (R Z6338 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7762 u64 64),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z506,Z4345,Z506,Z506⟩,⟨Z1248,(R Z5253 u27 27),Z1248,Z1248⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z6935 u16 16) u80 80),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z4770,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1450,Z5546,Z1450,Z1450⟩,⟨(R u109 Z2359 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5990,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R Z7501 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,(R Z4163 u106 106),Z343,Z343⟩,⟨Z1133,Z5117,Z1133,Z1133⟩,⟨(R u40 Z1835 40),Z6562,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u124 Z3029 124)⟩,⟨⟨Z543,Z4430,Z543,Z543⟩,⟨Z1309,Z5335,Z1309,Z1309⟩,⟨Z2198,(R Z7030 u64 64),Z2198,Z2198⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,Z4803,Z776,Z776⟩,⟨(R u29 Z1475 29),(R Z5608 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2494 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4014 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,(R Z4982 u102 102),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2663 124),(R Z7538 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4218 u102 102),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1170 u24 24),(R Z5150 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z6783 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u124 Z3090 124)⟩,⟨⟨Z562,Z4514,Z562,Z562⟩,⟨Z1344,Z5377,Z1344,Z1344⟩,⟨Z2241,Z7093,Z2241,Z2241⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z920,(R Z4831 u106 106),Z920,Z920⟩,⟨(R u29 Z1503 29),(R (R (R Z5673 u27 27) u102 102) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z4071,Z276,Z276⟩,⟨Z1035,(R (R Z5022 u102 102) u106 106),Z1035,Z1035⟩,⟨(R Z1762 u106 106),(R (R Z6293 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7667 u24 24),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z471,Z4270,Z471,Z471⟩,⟨Z1195,Z5212,Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6812,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R Z588 u16 16),(R Z4601 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1391,(R Z5444 u27 27),Z1391,Z1391⟩,⟨(R u124 Z2274 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4751,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5516,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3830,Z165,Z165⟩,⟨Z968,(R Z4883 u106 106),Z968,Z968⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5774,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2556 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z4139,Z328,Z328⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R u40 Z1823 40),Z6350,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2971 u62 62),(R Z7847 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4370,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1252 u120 120),Z5263,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,(R Z4775 u102 102),Z722,Z722⟩,⟨(R u124 Z1454 124),(R Z5566 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2412 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,⟨Z998,Z4939,Z998,Z998⟩,⟨Z1641,Z6022,Z1641,Z1641⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,Z4171,Z347,Z347⟩,⟨Z1137,(R Z5127 u27 27),Z1137,Z1137⟩,⟨Z1846,Z6630,Z1846,Z1846⟩,(R Z3051 u127 127)⟩,⟨⟨Z547,(R Z4443 u106 106),Z547,Z547⟩,⟨Z1321,Z5347,Z1321,Z1321⟩,⟨(R Z2211 u47 47),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z5618 u102 102) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z4025,Z255,Z255⟩,⟨Z1023,(R (R Z4993 u27 27) u102 102),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2677 u120 120),(R Z7556 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4228 u106 106),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1177,(R Z5160 u102 102),Z1177,Z1177⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z567,Z4531,Z567,Z567⟩,⟨Z1350,(R Z5398 u106 106),Z1350,Z1350⟩,⟨Z2246,(R (R Z7189 u16 16) u80 80),Z2246,Z2246⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,(R (R Z4840 u27 27) u102 102),Z924,Z924⟩,⟨(R u93 Z1527 93),(R Z5693 u27 27),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1039,(R Z5037 u106 106),Z1039,Z1039⟩,⟨(R Z1788 u39 39),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7681 u24 24) u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z476,(R Z4278 u102 102),Z476,Z476⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6838 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z599,(R Z4649 u106 106),Z599,Z599⟩,⟨Z1400,(R Z5449 u27 27),Z1400,Z1400⟩,⟨(R u124 Z2278 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,(R Z4756 u27 27),Z671,Z671⟩,⟨Z1442,(R Z5526 u27 27),Z1442,Z1442⟩,⟨Z2329,(R (R Z7408 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z174,Z3848,Z174,Z174⟩,⟨Z980,Z4906,Z980,Z980⟩,⟨(R u93 Z1590 93),Z5954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z7490,Z2575,Z2575⟩⟩,⟨⟨Z332,(R Z4144 u27 27),Z332,Z332⟩,⟨(R Z1119 u24 24),(R Z5103 u27 27),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,Z6406,Z1827,Z1827⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z519,Z4397,Z519,Z519⟩,⟨(R Z1278 u27 27),(R Z5279 u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2151,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2151,Z2151⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4787 u27 27),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u124 Z1458 124),(R (R Z5589 u27 27) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z192,Z3923,Z192,Z192⟩,⟨Z1005,(R Z4957 u102 102),Z1005,Z1005⟩,⟨(R Z1653 u80 80),Z6078,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2613 113),Z7522,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4198,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1144,(R Z5132 u27 27),Z1144,Z1144⟩,⟨Z1853,Z6714,Z1853,Z1853⟩,(R u124 Z3082 124)⟩,⟨⟨Z554,(R Z4470 u27 27),Z554,Z554⟩,⟨Z1328,(R Z5357 u27 27),Z1328,Z1328⟩,⟨Z2224,(R (R Z7080 u16 16) u80 80),Z2224,Z2224⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4817 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z4032,Z263,Z263⟩,⟨Z1027,(R Z5003 u102 102),Z1027,Z1027⟩,⟨Z1730,Z6226,Z1730,Z1730⟩,⟨(R u113 Z2719 113),Z7582,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1181,(R Z5196 u27 27),Z1181,Z1181⟩,⟨(R u40 Z1928 40),Z6793,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u124 Z3098 124)⟩,⟨⟨Z574,(R Z4556 u102 102),Z574,Z574⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨Z2253,(R (R Z7196 u16 16) u80 80),Z2253,Z2253⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z4849,Z929,Z929⟩,⟨(R u93 Z1531 93),Z5712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4095 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),(R (R Z6313 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 (R u40 Z2852 40) 56),(R Z7696 u64 64),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩,⟨⟨Z483,Z4296,Z483,Z483⟩,⟨Z1230,Z5229,Z1230,Z1230⟩,⟨(R u103 Z2029 103),Z6887,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z606,Z4675,Z606,Z606⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨(R Z2290 u106 106),(R (R Z7301 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),(R Z4761 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1446 124),(R Z5535 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2334 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z180,Z3857,Z180,Z180⟩,⟨Z985,(R Z4912 u102 102),Z985,Z985⟩,⟨Z1606,(R (R Z5970 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z7495,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4154 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1125,(R Z5108 u106 106),Z1125,Z1125⟩,⟨(R u40 Z1831 40),Z6534,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z538 u27 27),Z4404,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u93 Z1292 93),Z5317,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6954,Z2159,Z2159⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4794,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z5598,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3997,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1015 u24 24),(R Z4967 u27 27),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1657 u80 80),(R (R Z6110 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2617 113),Z7532,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,(R Z4207 u27 27),Z382,Z382⟩,⟨Z1148,(R Z5141 u106 106),Z1148,Z1148⟩,⟨Z1860,(R (R Z6779 u16 16) u80 80),Z1860,Z1860⟩,(R u124 Z3086 124)⟩,⟨⟨Z558,(R (R Z4487 u27 27) u106 106),Z558,Z558⟩,⟨Z1335,Z5368,Z1335,Z1335⟩,⟨Z2237,Z7086,Z2237,Z2237⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,(R Z4826 u27 27),Z904,Z904⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5657 u27 27),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2514 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z4056,Z267,Z267⟩,⟨Z1031,(R Z5012 u102 102),Z1031,Z1031⟩,⟨Z1754,Z6266,Z1754,Z1754⟩,⟨(R u126 Z2769 126),(R Z7622 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z455,Z4255,Z455,Z455⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨(R u40 Z1940 40),Z6802,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u124 Z3104 124)⟩,⟨⟨Z581,(R (R Z4593 u102 102) u106 106),Z581,Z581⟩,⟨Z1359,(R Z5434 u102 102),Z1359,Z1359⟩,⟨(R Z2263 u60 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z933,Z4854,Z933,Z933⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5732 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2532 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R u93 Z1082 93),(R Z5076 u27 27),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R (R Z6326 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2927 113),(R Z7731 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,(R Z4322 u27 27),Z496,Z496⟩,⟨Z1238,(R Z5238 u102 102),Z1238,Z1238⟩,⟨(R u40 Z2045 40),Z6918,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z614 u80 80),Z4738,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1410,Z5468,Z1410,Z1410⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7308 u24 24),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4744 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5494,Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z162,Z3823,Z162,Z162⟩,⟨(R Z960 u27 27),(R (R Z4869 u102 102) u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5756 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4133,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1102,Z5089,Z1102,Z1102⟩,⟨Z1820,(R (R Z6342 u16 16) u80 80),Z1820,Z1820⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7781 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4349,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1249 u120 120),Z5258,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R (R Z6937 u16 16) u80 80),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,Z3321⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R Z719 u80 80),Z4771,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1451,(R (R Z5552 u102 102) u106 106),Z1451,Z1451⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6002,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z7506 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4165,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1134,(R Z5118 u102 102),Z1134,Z1134⟩,⟨(R u40 Z1836 40),Z6574,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u124 Z3033 124)⟩,⟨⟨Z544,(R Z4435 u102 102),Z544,Z544⟩,⟨Z1310,(R Z5340 u27 27),Z1310,Z1310⟩,⟨Z2199,Z7054,Z2199,Z2199⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R Z4804 u102 102),Z830,Z830⟩,⟨(R u29 Z1477 29),(R Z5610 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4015 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1020,Z4986,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2668 124),Z7546,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4219 u102 102),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1172 u24 24),Z5152,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R Z6784 u16 16) u80 80),Z1868,Z1868⟩,(R u124 Z3091 124)⟩,⟨⟨Z563,Z4515,Z563,Z563⟩,⟨Z1347,(R (R Z5383 u102 102) u106 106),Z1347,Z1347⟩,⟨Z2242,(R Z7094 u64 64),Z2242,Z2242⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,Z4832,Z921,Z921⟩,⟨(R u29 Z1505 29),(R (R Z5674 u27 27) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,(R Z4074 u27 27),Z281,Z281⟩,⟨Z1036,(R Z5023 u102 102),Z1036,Z1036⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6294 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7668 u24 24),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z472,Z4271,Z472,Z472⟩,⟨Z1196,(R Z5213 u102 102),Z1196,Z1196⟩,⟨(R u103 Z2022 103),(R Z6817 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R Z591 u16 16),(R Z4602 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1394,(R (R Z5445 u27 27) u102 102),Z1394,Z1394⟩,⟨Z2275,(R Z7291 u64 64),Z2275,Z2275⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4753,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1439 u60 60),(R Z5521 u27 27),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2324 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3842,Z166,Z166⟩,⟨Z970,(R Z4884 u106 106),Z970,Z970⟩,⟨(R u93 Z1580 93),(R (R Z5796 u102 102) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z4140,Z329,Z329⟩,⟨(R Z1116 u24 24),(R Z5093 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1824 40),Z6358,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z511 u106 106),(R Z4374 u27 27),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1253 u120 120),(R Z5268 u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,(R Z4777 u106 106),Z724,Z724⟩,⟨(R u124 Z1455 124),(R Z5567 u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z999,Z4942,Z999,Z999⟩,⟨Z1643,(R (R Z6042 u16 16) u80 80),Z1643,Z1643⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨Z1140,(R Z5128 u27 27),Z1140,Z1140⟩,⟨Z1847,Z6642,Z1847,Z1847⟩,(R u124 Z3079 124)⟩,⟨⟨Z548,Z4450,Z548,Z548⟩,⟨Z1322,(R Z5352 u27 27),Z1322,Z1322⟩,⟨(R Z2212 u47 47),(R (R Z7076 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4813,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5619 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z257,Z4027,Z257,Z257⟩,⟨Z1024,(R (R Z4995 u27 27) u106 106),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6206,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7560 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4229,Z406,Z406⟩,⟨Z1178,(R Z5173 u106 106),Z1178,Z1178⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6790 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3095 124)⟩,⟨⟨Z568,Z4534,Z568,Z568⟩,⟨Z1352,Z5403,Z1352,Z1352⟩,⟨Z2247,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2247,Z2247⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,(R (R Z4842 u27 27) u106 106),Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5708 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,(R Z4087 u102 102),Z290,Z290⟩,⟨Z1040,Z5058,Z1040,Z1040⟩,⟨Z1789,(R (R Z6306 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u56 Z2841 56),(R (R Z7686 u24 24) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z477,(R Z4286 u106 106),Z477,Z477⟩,⟨Z1200,Z5225,Z1200,Z1200⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6868 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z600,(R Z4651 u106 106),Z600,Z600⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨(R u124 Z2285 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4757,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1443 124),(R Z5527 u27 27),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z981,(R Z4909 u27 27),Z981,Z981⟩,⟨(R u93 Z1591 93),Z5958,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z7491,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4145,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1121 u24 24),Z5104,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z525,Z4401,Z525,Z525⟩,⟨(R u93 Z1281 93),(R Z5280 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z6949,Z2152,Z2152⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4789,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u124 Z1459 124),(R (R Z5591 u27 27) u106 106),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z193,(R Z3939 u102 102),Z193,Z193⟩,⟨Z1009,(R Z4959 u106 106),Z1009,Z1009⟩,⟨Z1654,Z6090,Z1654,Z1654⟩,⟨(R u113 Z2614 113),Z7524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4202,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1145,(R Z5133 u27 27),Z1145,Z1145⟩,⟨Z1854,(R (R Z6716 u16 16) u80 80),Z1854,Z1854⟩,(R u124 Z3083 124)⟩,⟨⟨Z555,(R Z4471 u27 27),Z555,Z555⟩,⟨Z1329,(R Z5358 u27 27),Z1329,Z1329⟩,⟨Z2231,Z7082,Z2231,Z2231⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5653 u27 27),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z264,Z4050,Z264,Z264⟩,⟨Z1028,(R Z5005 u106 106),Z1028,Z1028⟩,⟨Z1734,(R (R Z6234 u16 16) u80 80),Z1734,Z1734⟩,⟨Z2734,(R Z7587 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1182,Z5198,Z1182,Z1182⟩,⟨Z1931,(R Z6794 u24 24),Z1931,Z1931⟩,(R u124 Z3101 124)⟩,⟨⟨Z575,(R Z4563 u106 106),Z575,Z575⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2255,(R (R Z7198 u16 16) u80 80),Z2255,Z2255⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,(R Z4850 u102 102),Z930,Z930⟩,⟨(R u93 Z1532 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4096 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1070 93),(R Z5064 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R (R Z6314 u16 16) u80 80),Z1799,Z1799⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7717 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨Z1232,Z5230,Z1232,Z1232⟩,⟨(R u40 Z2041 40),(R (R Z6902 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z611,Z4676,Z611,Z611⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z696,Z4762,Z696,Z696⟩,⟨Z1447,Z5536,Z1447,Z1447⟩,⟨(R u45 Z2336 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,⟨Z986,(R Z4914 u106 106),Z986,Z986⟩,⟨(R (R Z1627 u16 16) u24 24),Z5974,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),Z7496,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,(R Z4155 u102 102),Z340,Z340⟩,⟨Z1127,Z5109,Z1127,Z1127⟩,⟨Z1832,Z6542,Z1832,Z1832⟩,(R u63 Z3016 63)⟩,⟨⟨Z539,(R Z4422 u27 27),Z539,Z539⟩,⟨(R u93 Z1293 93),(R Z5318 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6957,Z2189,Z2189⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),Z4799,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5599 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4002 u27 27),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1016,(R Z4970 u102 102),Z1016,Z1016⟩,⟨(R Z1658 u80 80),Z6114,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2647 56),Z7533,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z385,(R Z4208 u27 27),Z385,Z385⟩,⟨Z1160,Z5142,Z1160,Z1160⟩,⟨Z1864,(R (R Z6780 u16 16) u80 80),Z1864,Z1864⟩,(R u124 Z3087 124)⟩,⟨⟨Z559,(R Z4494 u27 27),Z559,Z559⟩,⟨Z1341,(R Z5373 u102 102),Z1341,Z1341⟩,⟨Z2238,Z7088,Z2238,Z2238⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,Z4827,Z906,Z906⟩,⟨Z1500,(R Z5658 u27 27),Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z269,Z4058,Z269,Z269⟩,⟨Z1032,(R Z5014 u106 106),Z1032,Z1032⟩,⟨(R (R Z1759 u102 102) u106 106),Z6270,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u126 Z2778 126),(R Z7638 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨Z1187,Z5209,Z1187,Z1187⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,(R u126 Z3195 126)⟩,⟨⟨Z585,(R (R Z4595 u102 102) u106 106),Z585,Z585⟩,⟨Z1388,(R Z5436 u106 106),Z1388,Z1388⟩,⟨(R Z2266 u60 60),Z7205,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3467⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨Z934,(R Z4859 u102 102),Z934,Z934⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5733 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2549 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,Z4123,Z302,Z302⟩,⟨(R u93 Z1083 93),(R Z5079 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,(R (R Z6330 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u113 Z2928 113),Z7749,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z497,Z4326,Z497,Z497⟩,⟨Z1239,Z5242,Z1239,Z1239⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z6932 u16 16) u80 80),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,Z3317⟩,⟨⟨Z615,(R Z4739 u27 27),Z615,Z615⟩,⟨Z1411,(R (R Z5474 u102 102) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4745,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,(R Z5509 u27 27),Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3826,Z163,Z163⟩,⟨(R Z962 u27 27),(R Z4870 u102 102),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u29 Z1567 29),(R Z5768 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4134,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1112,(R Z5090 u27 27),Z1112,Z1112⟩,⟨Z1821,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7826 u64 64),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4351,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1250 u120 120),(R Z5259 u102 102),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2083,(R (R Z6939 u16 16) u80 80),Z2083,Z2083⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R Z4772 u27 27),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1452 124),(R Z5553 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2409 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z993,(R Z4928 u102 102),Z993,Z993⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6006,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4167,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1135,(R Z5120 u106 106),Z1135,Z1135⟩,⟨(R u40 Z1837 40),Z6578,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u124 Z3034 124)⟩,⟨⟨Z545,(R Z4436 u102 102),Z545,Z545⟩,⟨Z1315,Z5342,Z1315,Z1315⟩,⟨Z2209,(R (R Z7068 u16 16) u80 80),Z2209,Z2209⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5611,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2497 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,(R Z4016 u102 102),Z244,Z244⟩,⟨Z1021,(R Z4991 u27 27),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2669 124),Z7547,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4220 u102 102),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1174,(R (R Z5158 u102 102) u106 106),Z1174,Z1174⟩,⟨(R Z1869 u104 104),(R (R Z6786 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u124 Z3092 124)⟩,⟨⟨Z564,(R Z4518 u102 102),Z564,Z564⟩,⟨Z1348,(R Z5385 u102 102),Z1348,Z1348⟩,⟨Z2243,(R (R Z7173 u16 16) u80 80),Z2243,Z2243⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z4833,Z922,Z922⟩,⟨(R u29 Z1506 29),(R (R Z5675 u27 27) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z284,(R Z4075 u27 27),Z284,Z284⟩,⟨Z1037,(R Z5024 u102 102),Z1037,Z1037⟩,⟨Z1765,(R (R Z6298 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u103 Z2829 103),(R Z7669 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z473,Z4275,Z473,Z473⟩,⟨Z1197,(R Z5215 u106 106),Z1197,Z1197⟩,⟨(R u103 Z2023 103),(R Z6823 u24 24),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z593,(R Z4603 u102 102),Z593,Z593⟩,⟨Z1395,(R (R Z5447 u27 27) u106 106),Z1395,Z1395⟩,⟨(R u124 Z2276 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4754,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R (R Z5523 u27 27) u102 102),Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3843,Z167,Z167⟩,⟨Z971,Z4889,Z971,Z971⟩,⟨(R u93 Z1581 93),(R (R Z5797 u102 102) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4142 u27 27),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1117 u24 24),(R Z5095 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1825 40),Z6362,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R (R Z6943 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z741,Z4778,Z741,Z741⟩,⟨Z1456,Z5572,Z1456,Z1456⟩,⟨(R u109 Z2421 109),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨Z1003,(R Z4943 u102 102),Z1003,Z1003⟩,⟨Z1647,Z6062,Z1647,Z1647⟩,⟨(R u113 Z2605 113),Z7519,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨Z1142,(R (R Z5129 u27 27) u102 102),Z1142,Z1142⟩,⟨Z1848,(R Z6649 u64 64),Z1848,Z1848⟩,(R u124 Z3080 124)⟩,⟨⟨Z550,Z4451,Z550,Z550⟩,⟨Z1323,(R Z5353 u27 27),Z1323,Z1323⟩,⟨Z2217,(R (R Z7077 u16 16) u80 80),Z2217,Z2217⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),(R Z5620 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z4030,Z261,Z261⟩,⟨Z1025,(R Z4997 u27 27),Z1025,Z1025⟩,⟨Z1723,Z6210,Z1723,Z1723⟩,⟨(R u113 Z2713 113),(R Z7572 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1179,Z5178,Z1179,Z1179⟩,⟨(R u40 Z1925 40),(R (R Z6791 u16 16) u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u124 Z3096 124)⟩,⟨⟨Z569,Z4535,Z569,Z569⟩,⟨Z1353,(R Z5419 u27 27),Z1353,Z1353⟩,⟨Z2249,(R (R Z7191 u16 16) u80 80),Z2249,Z2249⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R Z4843 u27 27),Z927,Z927⟩,⟨(R u93 Z1529 93),(R Z5710 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,(R Z4088 u102 102),Z294,Z294⟩,⟨Z1041,Z5059,Z1041,Z1041⟩,⟨(R Z1791 u39 39),(R (R Z6309 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R (R Z7687 u24 24) u64 64),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨Z1228,(R Z5226 u102 102),Z1228,Z1228⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6873 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z601,(R Z4655 u106 106),Z601,Z601⟩,⟨Z1403,(R Z5455 u102 102),Z1403,Z1403⟩,⟨(R u124 Z2287 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4758,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1444,Z5532,Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3855,Z176,Z176⟩,⟨Z983,Z4910,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),Z7492,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1122,Z5105,Z1122,Z1122⟩,⟨(R u40 Z1829 40),(R Z6477 u24 24),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z533 u27 27),Z4402,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1286 93),(R Z5293 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6952,Z2156,Z2156⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z750 u47 47),(R Z4790 u102 102),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1460,(R Z5592 u27 27),Z1460,Z1460⟩,⟨(R Z2484 u80 80),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z194,Z3975,Z194,Z194⟩,⟨(R Z1011 u24 24),Z4960,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1655 u80 80),Z6094,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z7525,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4204,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1146,Z5138,Z1146,Z1146⟩,⟨Z1858,(R (R Z6749 u16 16) u80 80),Z1858,Z1858⟩,(R u124 Z3084 124)⟩,⟨⟨Z556,(R Z4476 u27 27),Z556,Z556⟩,⟨Z1332,Z5363,Z1332,Z1332⟩,⟨Z2235,Z7084,Z2235,Z2235⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4820,Z883,Z883⟩,⟨(R u93 Z1493 93),(R (R Z5654 u27 27) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z4051,Z265,Z265⟩,⟨Z1029,Z5006,Z1029,Z1029⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R u56 Z2750 56),(R Z7596 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4236,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,(R Z5199 u102 102),Z1183,Z1183⟩,⟨(R u40 Z1936 40),Z6795,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u124 Z3102 124)⟩,⟨⟨Z579,Z4571,Z579,Z579⟩,⟨Z1357,Z5432,Z1357,Z1357⟩,⟨Z2257,(R (R Z7199 u16 16) u80 80),Z2257,Z2257⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R Z4852 u106 106),Z931,Z931⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5719 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2530 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4099,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1076 93),(R Z5066 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z6321 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u49 Z2895 49),(R Z7722 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨Z1233,(R Z5235 u27 27),Z1233,Z1233⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6903,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R Z612 u80 80),Z4733,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,(R Z5464 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z714,Z4763,Z714,Z714⟩,⟨(R u124 Z1448 124),Z5537,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2338 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z988,Z4915,Z988,Z988⟩,⟨(R (R Z1628 u24 24) u64 64),Z5978,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z7498,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4156 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨Z1833,Z6546,Z1833,Z1833⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z541,Z4426,Z541,Z541⟩,⟨Z1304,Z5322,Z1304,Z1304⟩,⟨Z2193,(R Z6958 u64 64),Z2193,Z2193⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4800,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5601 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,Z4974,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2652 u60 60),Z7534,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z391,Z4211,Z391,Z391⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u124 Z3088 124)⟩,⟨⟨Z560,(R Z4495 u27 27),Z560,Z560⟩,⟨Z1342,(R Z5375 u106 106),Z1342,Z1342⟩,⟨Z2239,Z7089,Z2239,Z2239⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3732,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z907,Z4828,Z907,Z907⟩,⟨(R u29 Z1501 29),(R (R Z5663 u27 27) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z4067,Z270,Z270⟩,⟨Z1033,Z5015,Z1033,Z1033⟩,⟨(R (R Z1760 u102 102) u106 106),Z6282,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7642 u24 24) u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z465,Z4262,Z465,Z465⟩,⟨Z1191,(R Z5210 u27 27),Z1191,Z1191⟩,⟨Z1949,(R Z6806 u24 24),Z1949,Z1949⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z586 u16 16),(R (R Z4596 u102 102) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1389,Z5438,Z1389,Z1389⟩,⟨(R Z2267 u60 60),Z7209,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3799,Z159,Z159⟩,⟨Z936,(R Z4861 u106 106),Z936,Z936⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z305,Z4124,Z305,Z305⟩,⟨Z1091,(R Z5081 u106 106),Z1091,Z1091⟩,⟨Z1815,(R (R Z6333 u16 16) u80 80),Z1815,Z1815⟩,⟨(R Z2942 u125 125),Z7751,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨Z1241,(R (R Z5249 u27 27) u102 102),Z1241,Z1241⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z6933 u16 16) u80 80),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3318⟩,⟨⟨(R Z616 u80 80),Z4740,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1412,(R Z5475 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z7382 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28758 ok28758)
