import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8560181070686570725444) (lf 57349)) (node (lf 12148121765) (lf 1008923977362178134) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8707908112678497615880) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 112162266251316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1130517865209397262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 8781478919489890746382) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004465157) (lf 10940039198) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638441930791) (lf 6715398552731947221016) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 140754334023716) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 8560172038198548529174) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893333) (lf 878300893853155356) (lf 10268893333) (lf 10268893333)) (node (lf 2056383) (lf 9298239962830412316700) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1108015258624950299) (lf 1663131) (lf 1663131)) (node (lf 25636552766) (lf 1108019656671526944) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1335443) (lf 3506479) (lf 1153051260133146692) (lf 1335443)) (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 698136016694919176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 666609712812425228) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 131954281152576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130538756333289492) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298226494919463764140) (lf 140747420729364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 13423108168) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 9297978751853001097240) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1062950677531951160) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 9076861016248450646038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143888187405) (lf 864777994370547742) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 7379517371482252951582) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 7231790284410349322248) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 1153052359779008582) (lf 11074084997)) (node (lf 15637880969) (lf 95668115193886) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1153035863212032012) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 138554572243056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449747471) (lf 137999715434528) (lf 7449747471) (lf 7449747471)) (node (lf 1080995317913796782) (lf 8560226080294565445652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301523) (lf 16107462768) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 8855446045267516456984) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 1130538759554515012) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 891813885987192864) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771350710796430) (lf 1135014320024813612) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 7527055302971760164908) (lf 532543) (lf 532543)) (node (lf 141302345490641) (lf 1062924286098145288) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1153056758496673872) (lf 4764852231)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 936826793187606542) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 6715326495137909162008) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 138005084799008) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194349) (lf 1107967979624333334) (lf 16175194349) (lf 16175194349))) (node (node (lf 7896026205551422750854) (lf 878307490654584856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 7895990175650529263644) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 1130533262801600592) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 1098987168514752544) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164884652056) (lf 1080963973643788342) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1441187619047702584) (lf 9298059828740921819182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 8707745983091911983112) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 1153030368606601272) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1153030369411907652) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1080987063388209219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989885655097348) (lf 3539287) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 34637770711055) (lf 138550545711156) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 140754333843470) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 8707800029585975410702) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 7895990173451506008088) (lf 65424633258023) (lf 65424633258023)) (node (lf 2007251) (lf 1130517866820010022) (lf 2007251) (lf 2007251)) (node (lf 7986896947) (lf 8560181045397803286550) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416393365) (lf 918841536836894748) (lf 12416393365) (lf 12416393365)) (node (lf 1400987) (lf 7379472335485979164702) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130537662861443182) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686273) (lf 8560036937906308562980) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 872488965) (lf 3326259) (lf 8560226107782356140102) (lf 872488965)) (node (lf 1515687) (lf 94568469331996) (lf 1515687) (lf 1515687)) (node (lf 5839052807) (lf 698140414741495816) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 1062926485121400844) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581231) (lf 123158724870216) (lf 1581231) (lf 1581231)) (node (lf 130306155323533) (lf 137998775877654) (lf 130306155323533) (lf 130306155323533)) (node (lf 925807) (lf 8781478922788425629716) (lf 925807) (lf 925807))) (node (node (lf 17044108140551) (lf 13691543628) (lf 17044108140551) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 8265006119719660945432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540295949585891398) (lf 1130537659237564472) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980549813) (lf 1153055655092715542) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386137229) (lf 963859941058854942) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 8707529810309797806088) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 1153030367264423972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 8707908152260916215888) (lf 13221601413)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1153051256375050252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3408249) (lf 2080497675) (lf 2080497675)) (node (lf 12282388627) (lf 6641530511643681980440) (lf 12282388627) (lf 12282388627)) (node (lf 1504246260973486094) (lf 107762541953056) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1974385) (lf 1153035863748902932) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 16912769148) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 6641539521041959993372) (lf 4362543129) (lf 4362543129)) (node (lf 1843415) (lf 1044943975603830854) (lf 1843415) (lf 1843415)) (node (lf 135805928128694) (lf 140749836845088) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8191210140077751713934) (lf 864790088998453300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 7674584199774221926408) (lf 17248821457) (lf 17248821457)) (node (lf 3260685) (lf 9076734924254977064998) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 1153052362060709992) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 98967723868206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 882790748511567884) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1107963581577822222) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 17181138976) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952559) (lf 7305649325995941199894) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759301653) (lf 918841536568459288) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 8855247889082935050268) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 140754334384208) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 1062963868517138464) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 352291) (lf 963877535526600768) (lf 352291) (lf 352291)) (node (lf 1441187618913452064) (lf 7084369478396991160372) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1925315) (lf 7674737322161552801800) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 9002947957855609290808) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 9002947964452679057476) (lf 1597573)) (node (lf 10847144907794593103878) (lf 94568200896536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 9298122893429356281928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1153052355618258952) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 117659958689846) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 1130493676355878932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 9076861011850404134926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 7084360455804573614104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007261) (lf 1130534359494672422) (lf 2007261) (lf 2007261)) (node (lf 16577880243) (lf 8560226081394077073430) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 1080953531236483100) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 140753864188020) (lf 8389369885) (lf 8389369885)) (node (lf 141304157569216) (lf 8781478931584518651940) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 9076734941847163109446) (lf 1409392645)) (node (lf 15637733513) (lf 105563585773596) (lf 15637733513) (lf 15637733513)) (node (lf 1035937878814244998) (lf 738675560167014408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 8560027917512914272268) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 1974445) (lf 123158993305676) (lf 1974445) (lf 1974445)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 7674728321559367811092) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 14362632278) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8265042148516679974936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 1130512371275055172) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974963) (lf 936838887815544864) (lf 974963) (lf 974963))) (node (node (lf 990895282651873420) (lf 1080953531370700830) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091061) (lf 7896107270340352737310) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 7674521149379438624776) (lf 53332555735073) (lf 53332555735073)) (node (lf 3482023) (lf 9002947946860493013028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 9003074071839315427408) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 131951999451166) (lf 15771984011) (lf 15771984011)) (node (lf 13490512069) (lf 1071941932593037320) (lf 13490512069) (lf 13490512069)) (node (lf 7584161865) (lf 8559955861018387841038) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 7526974227183351070744) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 114359611818016) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 9076861015148939018260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488007) (lf 711652308504789016) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 8264852999531353325596) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255833) (lf 1130534361642156102) (lf 15101255833) (lf 15101255833)) (node (lf 7986913385) (lf 1062957271447273504) (lf 7986913385) (lf 7986913385))) (node (node (lf 35736342749209) (lf 963869282075697204) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 7084360467899201519662) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1153012773199069192) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 1153052357631524902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 130303739125901) (lf 112161863598126) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 1130538755796418572) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 112163272884259) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 6641602569237720039448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131956429430988) (lf 882795697320525860) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177961) (lf 1153011674626949142) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143619751945) (lf 1008889885857701912) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455200006170) (lf 7527136358968959959068) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 1130537662458789992) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 140751447654432) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 7527172400960118521908) (lf 17248559293) (lf 17248559293)) (node (lf 1597603) (lf 9076689871766028861448) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1153049060304551992) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 9076843027138708570180) (lf 1597575)) (node (lf 11745419399) (lf 105563317338136) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 9298240000213807661152) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 6051171644292049518604) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167116) (lf 936830091722489876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147957909) (lf 12885426211) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 2007189) (lf 1130511270958104632) (lf 2007189) (lf 2007189)) (node (lf 8389566565) (lf 1153035863883120662) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302683) (lf 1135014318951071772) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 9297942726354516951070) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 140754334695542) (lf 15101304989) (lf 15101304989)) (node (lf 1157563658807279808) (lf 8560172045895129923620) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153049061244076102) (lf 4630683653)) (node (lf 15637880997) (lf 123155772080156) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 828747552714588168) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1153030365653811212) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1107970730551590934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 7674737328758622568468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 15033720928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 8855355973274968883224) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577716439) (lf 1130531062973005892) (lf 16577716439) (lf 16577716439)) (node (lf 974903) (lf 936839987327189024) (lf 974903) (lf 974903))) (node (node (lf 10551816850933027127318) (lf 1135014319085289502) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1564735) (lf 8855355976573503766558) (lf 1564735) (lf 1564735)) (node (lf 1585320401323032608) (lf 882780298318970888) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178761) (lf 1153056755543883812) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9076870055333542608976) (lf 2617319431)) (node (lf 59926403964965) (lf 100067101294636) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 1107970729612066824) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 1153003977508569102) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667109314694) (lf 3416479) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 9297861658262689251352) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 129752774836256) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662138960) (lf 891795194289324054) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7895918115861830975622) (lf 819744752580083736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7527046286976412385308) (lf 12953526453) (lf 12953526453)) (node (lf 1646745) (lf 140754334302278) (lf 1646745) (lf 1646745)) (node (lf 206716105818216) (lf 936857579513495584) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 53328528777241) (lf 1135014320561684532) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 8855256906177794457646) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1153022668803866632) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 1153056760509939822) (lf 13355901063)) (node (lf 12684992653) (lf 138550143057966) (lf 12684992653) (lf 12684992653)) (node (lf 630859) (lf 137998239006734) (lf 630859) (lf 630859)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7895981166252251250712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 1130533259848810532) (lf 7718232147) (lf 7718232147)) (node (lf 141303419314385) (lf 9076626829067826954262) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330428900450345598996) (lf 1134996726496591896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548443) (lf 9298059818845317169180) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1071986464089030764) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 1108015258624950304) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894341157) (lf 963882483530252364) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 9298077846437966217268) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8781587002582412951560) (lf 7852597349) (lf 7852597349)) (node (lf 3244321) (lf 1153052358839484472) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8707755023276515573828) (lf 155653)) (node (lf 12148056197) (lf 1080981565829988419) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 9298059833138968330294) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9076842994153359736840) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8707745986390446866446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836929063844724740) (lf 10603749406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 7084333434206809341976) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130504672680280102) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 8707745990788493377558) (lf 1990771) (lf 1990771))) (node (node (lf 10268893321) (lf 864776894858919964) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 6420241643651337650206) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1108015261108060268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 25636487230) (lf 140753998102560) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1597587) (lf 3522863) (lf 1153052359644790852) (lf 1597587)) (node (lf 127005875364007) (lf 131951596797976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1130481580922486792) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1153003977374351372) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 1433773) (lf 138551351017536) (lf 1433773) (lf 1433773)) (node (lf 130306155323589) (lf 140747891441684) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 7305649324896429572116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6641530511650192507012) (lf 13422362691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 7379562404179991855128) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 1130533261190987832) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662517) (lf 1153051257046138902) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663781805736280084) (lf 878307491057238046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 7527091324072197799966) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 8781541981979301953572) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 9076897071433748742214) (lf 13221568645)) (node (lf 1044936279761125512) (lf 98966650126366) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 1130512367248523272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8707908114877520871436) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707908) (lf 3277173) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 5829873772398985314328) (lf 12282405043) (lf 12282405043)) (node (lf 7449698319) (lf 91269867290656) (lf 7449698319) (lf 7449698319)) (node (lf 131957436268718) (lf 8707800032884510294036) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 9298239960631389061144) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 140750642962500) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 1044936275599491104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999886538786652302) (lf 864786790262095907) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 9297942734051098345516) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1071931485487104008) (lf 15101305041) (lf 15101305041)) (node (lf 3358987) (lf 1153030367398641702) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 9076861061328427384936) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 123156845821996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 738675560435449868) (lf 14027399365) (lf 14027399365)) (node (lf 7449960491) (lf 1044913185855111182) (lf 7449960491) (lf 7449960491))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 7084261376612771282968) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078755400) (lf 135247849324571) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 140747554947094) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 900803493189935128) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 6715425576528734748700) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1130534362313244752) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 1107994367903711264) (lf 2056435) (lf 2056435))) (node (node (lf 10625756967207516209176) (lf 1135014320695902262) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11806208975238779568160) (lf 7896125293534955274286) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8560226100085774745656) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 8560226106682844512324) (lf 1138821)) (node (lf 1368103) (lf 1135039060579942512) (lf 1368103) (lf 1368103)) (node (lf 55530505150469) (lf 9298077853035035983936) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906709733) (lf 9076861008551869251592) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 698140415546802196) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 8781587005880947834894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537312403) (lf 13087637548) (lf 10537312403) (lf 10537312403)) (node (lf 65424633258007) (lf 8855220865286147522584) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728661) (lf 1130531060959739942) (lf 1728661) (lf 1728661)) (node (lf 16577896691) (lf 8707754997987748134934) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393353) (lf 963856087936163868) (lf 12416393353) (lf 12416393353)) (node (lf 2056347) (lf 7527046288075924013086) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1108016358136594459) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 7305739405685070168100) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 8707800060372300988486) (lf 1409359877)) (node (lf 1368201) (lf 95667980976156) (lf 1368201) (lf 1368201)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1107962482066194444) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3178857) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1974447) (lf 131954818023496) (lf 1974447) (lf 1974447)) (node (lf 130306960629957) (lf 1130494776001740822) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 9076626827968315326484) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650343447) (lf 13690830915) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8855301930079440338968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540278906820018198) (lf 1130538758749208632) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16443547829) (lf 1153056754604359702) (lf 16443547829) (lf 16443547829))) (node (node (lf 846763051944411276) (lf 963857187447791646) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1153002877594271752) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8781695128555888640080) (lf 11074183301)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1153052355886694412) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3424633) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 6715317487938654404632) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754050588686) (lf 138001863180320) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 62129856946281) (lf 8707908119275567382548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616408) (lf 6715326497336932417564) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1761481) (lf 1130531063107223622) (lf 1761481) (lf 1761481)) (node (lf 1112522164304265398) (lf 891820483057057824) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18144022470681) (lf 900827139937992756) (lf 18144022470681) (lf 18144022470681)) (node (lf 516143) (lf 8265060173910305767468) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 1153011673687425032) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162383) (lf 1153035864956862502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1153055660595642472) (lf 10134560903)) (node (lf 11611234469) (lf 100067235512366) (lf 11611234469) (lf 11611234469)) (node (lf 13490495625) (lf 1130517865075179532) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 140747018076174) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8855148807692109463576) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 17181925408) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 7674584207470803320854) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768329) (lf 963859940656201752) (lf 18143619768329) (lf 18143619768329)) (node (lf 516139) (lf 7084369465202851627036) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1062977065811017832) (lf 1810635) (lf 1810635)) (node (lf 1711436585662906428) (lf 1071971067906097184) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 417827) (lf 1008911876090257472) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 8855256909476329340980) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 8560181037701221892104) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 9076734934150581715000) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 9076734940747651481668) (lf 1138823)) (node (lf 10847144912192639614982) (lf 95667712540696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940559313576148996) (lf 9298122895628379537484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1153055654153191432) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 1130494775867523092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 1153052356020912142) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10537345173) (lf 12080144436) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957911) (lf 7379508360984463310872) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810581) (lf 1130537658029604902) (lf 1810581) (lf 1810581)) (node (lf 9224480056519836713138) (lf 8707800033984021921814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 1080949679992627228) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 140754334679156) (lf 1843421) (lf 1843421)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 1153035867104346182) (lf 2483134469)) (node (lf 1515685) (lf 109961632350236) (lf 1515685) (lf 1515685)) (node (lf 8486466154191170060422) (lf 1130493675550572552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817453) (lf 131955086458956) (lf 16174817453) (lf 16174817453)) (node (lf 8117504253868195217548) (lf 1130531059885998102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 8560172037099036901396) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 8855337958876459368472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 936856485035114564) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 1044925280483049504) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414155484147122316) (lf 1080950779504255006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 8855337962174994251806) (lf 12684992669) (lf 12684992669)) (node (lf 193520556802128) (lf 8707538817509052563464) (lf 193520556802128) (lf 193520556802128)) (node (lf 3514795) (lf 9076734923155465437220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3227973) (lf 9076861048134287851600) (lf 1105927)) (node (lf 8633859947400709554314) (lf 138549069316126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130534357481406472) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 6051207674188580175886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965261) (lf 138002668584992) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992464) (lf 1153051256911921172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532423) (lf 878288798956634136) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 9297870667660967264284) (lf 12953526455) (lf 12953526455)) (node (lf 14430052505) (lf 1130537660177088582) (lf 14430052505) (lf 14430052505)) (node (lf 7986913337) (lf 1071964470836232224) (lf 7986913337) (lf 7986913337))) (node (node (lf 53328528793625) (lf 963877534721294388) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 7379508373079091216430) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 7231952413996934955016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7305793459875714990136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 1153055660864077932) (lf 11208351879)) (node (lf 12684992677) (lf 117659421818926) (lf 12684992677) (lf 12684992677)) (node (lf 15638012041) (lf 140747891376140) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 6715389545532692463640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430984) (lf 1130512369127571492) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419347153) (lf 7305658333195195957270) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31338296188949) (lf 1008913529116033048) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564861) (lf 7896071240443822080028) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 1062977062656868384) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 7896107282434980642868) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 1153030365385375752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 9003074058645175894072) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1153049061109858372) (lf 1204363)) (node (lf 12282290311) (lf 109961363914776) (lf 12282290311) (lf 12282290311)) (node (lf 15369576645) (lf 137997836312584) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 8781289767206029213708) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 12819226767) (lf 112163071557696) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 1130531059751780372) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 1044916484389994516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 7527091320773662916632) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832672917) (lf 1130512370469748792) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 8707908120375079010326) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 810737553727979550) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 6715425577628246376478) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 5460866824533992112136) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 1153029267752779812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 1515657) (lf 131951865233436) (lf 1515657) (lf 1515657)) (node (lf 57729259987013) (lf 1130504670667014152) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095354028164) (lf 3375473) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130538756467507222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 8560181044298291658772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 9298077831044803428376) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 1062957274601717828) (lf 14967038103) (lf 14967038103)) (node (lf 7986798679) (lf 1107976775717404704) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551816850933027127310) (lf 918841537910636588) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362592311) (lf 9298077834343338311710) (lf 4362592311) (lf 4362592311)) (node (lf 193520556703776) (lf 891787497707929608) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1153052360450097232) (lf 4764803079)) (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 1130538755527983112) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 738668406630514702) (lf 15638241481) (lf 15638241481))) (node (node (lf 95668115988618) (lf 3441021) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 6346391613663047041048) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 138004547862560) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 936831191234117654) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900690) (lf 819738699561877528) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 9297933718055750565916) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101141145) (lf 1044949473161969744) (lf 15101141145) (lf 15101141145)) (node (lf 206716105818168) (lf 1044943972181000224) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 53330676293661) (lf 864791188510081078) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 7305793433487435923464) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 7674737348549831868472) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 1153056760912593012) (lf 13356032135)) (node (lf 15906218125) (lf 100067638165556) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 1130494775464869902) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 9002749776382260445198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944596496389) (lf 10469531676) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424645268) (lf 8855211858086892765208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12470512451469747699730) (lf 1130534359360454692) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952553) (lf 1153022669743390742) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330428900450345582600) (lf 1134990677303123992) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2056381) (lf 7896125283639350624284) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130534364192292972) (lf 2056403) (lf 2056403)) (node (lf 7986864191) (lf 140753326932000) (lf 7986864191) (lf 7986864191))) (node (node (lf 10773132750418740527108) (lf 1008918479804039244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9002947931467330224136) (lf 7047258181) (lf 7047258181)) (node (lf 3277089) (lf 1153055657374416952) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 9002902928456405270596) (lf 548871)) (node (lf 15369412773) (lf 1135024764781297750) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143286557491204) (lf 3473751) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 123157382692916) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1062934733740933134) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 1153029266276384782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7379481339386699038744) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1153029266813255702) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416393367) (lf 900827138327379996) (lf 12416393367) (lf 12416393367)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130538762238869612) (lf 1810525) (lf 1810525)) (node (lf 210014640652350) (lf 7305658340891777351716) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 1153055658179723332) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 698139315229851656) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 936825693675978764) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3260771) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953444525) (lf 112163608428616) (lf 12953444525) (lf 12953444525)) (node (lf 114912724033677) (lf 140754333892628) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 7527136356769936703512) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1071957873766367259) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 9076870023447705403414) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736280076) (lf 900827138461597726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559221) (lf 8855256897381701435422) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 7674512142180183867400) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 9002902910864219226148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1153055658313941062) (lf 10000375941)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 936833943771676680) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1153049057351761932) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 6346382606463792283672) (lf 12148170899) (lf 12148170899)) (node (lf 7449665551) (lf 137999849668640) (lf 7449665551) (lf 7449665551)) (node (lf 131957436235950) (lf 8781587009179482718228) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 6346391615862070296604) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 1062950674377408544) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 999903581552459926) (lf 963865983540813870) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 1107960283042938888) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 8707800042780114944038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3375433) (lf 1153051262549065832) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 131952938975276) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 1130494775330652172) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1062927584633028622) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 7379409281792660979736) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 135250333057056) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 6789140491931134230550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619768341) (lf 900827138058944536) (lf 18143619768341) (lf 18143619768341)) (node (lf 499763) (lf 7379508363183486566428) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1130537660848177232) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 140750776483872) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 918839882200670272) (lf 303139) (lf 303139)) (node (lf 1441187619047702560) (lf 9298077843139431333934) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892515) (lf 9076680864566774104072) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 8707800052675719594040) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 8707800059272789360708) (lf 1204357)) (node (lf 10846928735012479320070) (lf 85772107743256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512800755778) (lf 9298077857433082495048) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443580645) (lf 1153051256106614792) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 109963377180726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 85222083526676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 9002947934765865107470) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147925139) (lf 11678277678) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161703) (lf 9297942723055982067736) (lf 65425170161703) (lf 65425170161703)) (node (lf 14161584277) (lf 1062940781927301158) (lf 14161584277) (lf 14161584277)) (node (lf 16443662515) (lf 9076689879462610255894) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 963877533110681628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 8855211861385427648542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 140754334629998) (lf 8389369933) (lf 8389369933)) (node (lf 141303419248833) (lf 7674674287159932289060) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 8781587036667273412678) (lf 2483101701)) (node (lf 1908903) (lf 98966515908636) (lf 1908903) (lf 1908903)) (node (lf 1035945575462789314) (lf 85221278220296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 140746883858444) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174817455) (lf 138551887888456) (lf 16174817455) (lf 16174817455)) (node (lf 121509793800333) (lf 1130504671606538262) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 1153022669609173012) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836387863) (lf 13691805772) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9298023787849274884120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540295949585891350) (lf 140754334187576) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1135041812513980596) (lf 828752495148040224) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 990878240020267148) (lf 963877533244899358) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 8855301933377975222302) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340830) (lf 6124994647185017716744) (lf 123160269340830) (lf 123160269340830)) (node (lf 3416479) (lf 8707800041680603316260) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 9076843033735778336848) (lf 13221666949)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 12101532526851584983048) (lf 1062934733338279944) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161895) (lf 1153056753933271052) (lf 7584161895) (lf 7584161895))) (node (node (lf 3154370575) (lf 3449251) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 7084252369413516525592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 108862053597216) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 9076843000750429503508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 7084261378811794538524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761433) (lf 1062958374113345606) (lf 1761433) (lf 1761433)) (node (lf 135805122822326) (lf 936856480001851424) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 35736342749213) (lf 918841538447507508) (lf 35736342749213) (lf 35736342749213)) (node (lf 516127) (lf 8855446056262632734764) (lf 516127) (lf 516127)) (node (lf 843877) (lf 7305658325498614562824) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 8707908129171172032550) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 1153056760107286632) (lf 11208302727)) (node (lf 15906218155) (lf 105564793733166) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 1130531059214909452) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9297870665461944008728) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130494776941264932) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419347177) (lf 8560027923010472411158) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31338296188951) (lf 963853888912908312) (lf 31338296188951) (lf 31338296188951)) (node (lf 516123) (lf 7527091322972686172188) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130533264412213352) (lf 2056413) (lf 2056413)) (node (lf 1711436585126035516) (lf 1098992666072973344) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 9297978767246163886132) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 8707754990291166740488) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1153035866164822072) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1153035866970128452) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 1153056753664835592) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745452175) (lf 131953610063926) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 1130504671472320532) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 8707538824106122330132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 9297969744653746339864) (lf 105015777091735) (lf 105015777091735)) (node (lf 2007237) (lf 1130538757541249062) (lf 2007237) (lf 2007237)) (node (lf 2007157) (lf 8781587010278994346006) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 1080971123422527516) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 7379481342685233922078) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 140753998102555) (lf 15101305037) (lf 15101305037)) (node (lf 1157563658807279808) (lf 7305793448880598712356) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630618117) (lf 3227961) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 1351817) (lf 112160655638556) (lf 1351817) (lf 1351817)) (node (lf 1035945575395639430) (lf 747682759421771784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 7674737324360576057356) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 1974465) (lf 138552156323916) (lf 1974465) (lf 1974465)) (node (lf 8707800064226900869260) (lf 1062934734277804054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909415) (lf 8707745989688981749780) (lf 909415) (lf 909415))) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 9298059816646293913624) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1130517868833275972) (lf 14430134423) (lf 14430134423)) (node (lf 974951) (lf 1107975676205760544) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9298059819944828796958) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323032608) (lf 9076473698983914684424) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3547567) (lf 1153035864822644772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1153051260938453072) (lf 1006706695)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1098963530357309448) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 7674521152677973508110) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 3375485) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 8264843990133075312664) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 127553751547936) (lf 6510223433) (lf 6510223433)) (node (lf 1657386792662171752) (lf 1153052356423565332) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782210711) (lf 783709901133471768) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 6641602571436743295004) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843401) (lf 1130538759688732742) (lf 1843401) (lf 1843401)) (node (lf 7986815033) (lf 1107993268392067104) (lf 7986815033) (lf 7986815033))) (node (node (lf 53330676293663) (lf 1080962877555081268) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 7674728341350577111096) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 1153056760375722092) (lf 13355835527)) (node (lf 11611185293) (lf 123156980039726) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 140754333827084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 7674584203072756809742) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7084324427007554584600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898653896) (lf 1130531060825522212) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952557) (lf 1153012774138593302) (lf 17248952557) (lf 17248952557))) (node (node (lf 31337759285257) (lf 1080947480969109528) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 8265006121918684200988) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 140753058881640) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1108013059601661984) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9298059832039456702516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 9076861034940148318264) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 9003074065242245660740) (lf 1335435)) (node (lf 15503646887) (lf 112160387203096) (lf 15503646887) (lf 15503646887)) (node (lf 15369609413) (lf 698134917183275016) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 9076437672385918910476) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 16040452239) (lf 117660629778496) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 1062934734143586324) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 1062930883167911956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537312389) (lf 12885450816) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443285653) (lf 1130517868027969592) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 9076843001849941131286) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269899) (lf 810734798842003486) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 7379508364282998194206) (lf 8389107765) (lf 8389107765)) (node (lf 2072797) (lf 1152998479547695112) (lf 2072797) (lf 2072797)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 1153051260267364422) (lf 9463472261)) (node (lf 1908921) (lf 138548935098396) (lf 1908921) (lf 1908921)) (node (lf 40136939708425) (lf 882790748243132424) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8781587004781436207116) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187603) (lf 131956428636256) (lf 3557187603) (lf 3557187603)) (node (lf 7449747527) (lf 140747891458070) (lf 7449747527) (lf 7449747527)) (node (lf 131957436268774) (lf 8707754996888236507156) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 84023517546404981246148614) (lf 15033983072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 8855401009271242670104) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 1130533261996294212) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 140748628738080) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850382935736334) (lf 963864884029186092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 9298239963929923944478) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 936823494652723208) (lf 15101321425) (lf 15101321425)) (node (lf 3227913) (lf 1153022670817132582) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 9076897076931306881104) (lf 1543626759)) (node (lf 33538124849165) (lf 109962706092076) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 140747891343368) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 882783596853854222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95668115988614) (lf 3473789) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 6420178589958019465240) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 130852286480416) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1044917583901622294) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 864774695634100248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 7084333436405832597532) (lf 12416622745) (lf 12416622745)) (node (lf 123159665246360) (lf 1130531063778312272) (lf 123159665246360) (lf 123159665246360)) (node (lf 206716105719864) (lf 1062958370958917664) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 53330676293657) (lf 963870386754863158) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356228129) (lf 9298023799943902789678) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876131) (lf 7674728314962298044424) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 8560181064089500958776) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 105565196386356) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1130504671069667342) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 9297933715856727310360) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 1130537657895387172) (lf 1761491) (lf 1761491)) (node (lf 16175145169) (lf 7305793441184017317910) (lf 16175145169) (lf 16175145169))) (node (node (lf 84122774184073) (lf 711654507528044572) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 9298077833243826683932) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1099008061853302892) (lf 1728667) (lf 1728667)) (node (lf 25636552814) (lf 1108016358136594464) (lf 25636552814) (lf 25636552814))) (node (node (lf 10773348923200854310916) (lf 1080976073842098252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 9076734907762302648328) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1153056756886061112) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9076689904751377694788) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1135024762163740739) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 8781713103371979554824) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989885655097350) (lf 3490135) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026049810471) (lf 131953475846196) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1153030365788028942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876947) (lf 11543085091) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508503) (lf 7527055291976643887128) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728709) (lf 1130512369261789222) (lf 1728709) (lf 1728709)) (node (lf 7852679219) (lf 7674737329858134196246) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876937) (lf 918820090991370268) (lf 10268876937) (lf 10268876937)) (node (lf 2056371) (lf 7084324430306089467934) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 140754334613612) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 7674593222366639472676) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1153056757691367492) (lf 1089541)) (node (lf 1368229) (lf 86871887822876) (lf 1368229) (lf 1368229)) (node (lf 6912925767) (lf 1130484879457419272) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 1044912086343483404) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174669997) (lf 117661166649416) (lf 16174669997) (lf 16174669997)) (node (lf 121510062301325) (lf 85222217744406) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856897071) (lf 8560027921910960783380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044108140563) (lf 13690830883) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 7896071238244798824472) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1153052356557783062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663780156267462668) (lf 918821190502998046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 8559955857719852957704) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 9076689887159191650340) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 1153056757825585222) (lf 11074117765)) (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1130517864806744072) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 9076861010750892507148) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 3375481) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 6420169582758764707864) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050588742) (lf 138001057775648) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 131407344877742) (lf 9076734914359372414996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 16912449571) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1130517868967493702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 1107986671322202144) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 999903581552459918) (lf 1008901980485607470) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516151) (lf 7379508371979579588652) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 140746615422984) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244301) (lf 9002947947960004640806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 9076870068527682142312) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 138550008840236) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 1130504670935449612) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 1071934784021987342) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 7526983234382605828120) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 138005219033120) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 7231862349700968775702) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 918817891968114712) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 1558296054108602394) (lf 1130538760359821392) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 2072701) (lf 1044949469739221024) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 1441187619047669792) (lf 8855446057362144362542) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 8781587028970692018232) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 8781587035567761784900) (lf 1335429)) (node (lf 10847144912193109418018) (lf 86871619387416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953832472922519257092) (lf 8855401035659521736776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241477) (lf 9076870015751124008968) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490135177) (lf 3539291) (lf 13490135177) (lf 13490135177)) (node (lf 11142328842320922066958) (lf 112162400469046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344237589254090412032012) (lf 137998641659924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 1153049057485979662) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810629) (lf 1130533259983028262) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 1153030366324899862) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9297933719155262193694) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1130538762775740532) (lf 6241755165) (lf 6241755165)) (node (lf 141304157569248) (lf 8560118002699601379364) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 9002947965552190685254) (lf 4630585349)) (node (lf 15637880999) (lf 100066027552796) (lf 15637880999) (lf 15637880999)) (node (lf 963880284776317062) (lf 137997836353544) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 7305649320498383061004) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3228009) (lf 95118293049483) (lf 95118293049483)) (node (lf 1581229) (lf 117661435084876) (lf 1581229) (lf 1581229)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 909419) (lf 7305793440084505690132) (lf 909419) (lf 909419))) (node (node (lf 47830433718279) (lf 14362001443) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076626847213796245654) (lf 7896107267041817853976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585793046) (lf 891820488761327684) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2023543) (lf 891802890870751264) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 1008913529518686238) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 9298023791147809767454) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8781587017975575740452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 1153049061915164752) (lf 13221798021)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130533257969762312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161893) (lf 6051198666989325418510) (lf 7584161893) (lf 7584161893))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 138001997414432) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 1153049057888632852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 878287699444989976) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 1130533262130511942) (lf 15101255881) (lf 15101255881)) (node (lf 1112522164304265398) (lf 1044942872669356064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 53328528793629) (lf 963869287243235380) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575607) (lf 9298167914032467279916) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 7674593206973476683784) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 9076861025044543668262) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 130303739125925) (lf 109962840309806) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077641) (lf 1062934733606715404) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 6789140487533087719438) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 6420241640352802766872) (lf 134702322458773) (lf 134702322458773)) (node (lf 131955422757064) (lf 1130504672546062372) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 9076536757075279380502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301641) (lf 963877532842246168) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7379562406379015110684) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130534363923857512) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1107999865461932064) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 963880277192015939) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 7527136372163099492404) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 9002902895471056437256) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9076843020541638803512) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 8707908145663846449220) (lf 1335431)) (node (lf 12282355879) (lf 100065759117336) (lf 12282355879) (lf 12282355879)) (node (lf 13758963909) (lf 9298167931624653324364) (lf 13758963909) (lf 13758963909)) (node (lf 15906676901) (lf 639588115048153100) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 138550679928886) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 1130512368053829652) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 1153003977911222292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268876933) (lf 12215148598) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 7084369463003828371480) (lf 101717107859607) (lf 101717107859607)) (node (lf 1613973) (lf 140754334040102) (lf 1613973) (lf 1613973)) (node (lf 8389566579) (lf 9076734915458884042774) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286299) (lf 1134992876326379548) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 7527055295275178770462) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 140753998405750) (lf 16980386013) (lf 16980386013)) (node (lf 141303352131776) (lf 7674728330355460833316) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 9076843028238220197958) (lf 2483200005)) (node (lf 1908901) (lf 117658213859356) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8560181039900245147660) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (node (lf 131954281660588) (lf 123159664394326) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898132620) (lf 1130537656955863062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 1153029266679037972) (lf 909359) (lf 909359))) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 7896125281440327368728) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038151) (lf 1044942876092203076) (lf 14967038151) (lf 14967038151)) (node (lf 974935) (lf 140748494503968) (lf 974935) (lf 974935))) (node (node (lf 18144022421519) (lf 1134993975838007326) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091037) (lf 7896125284738862252062) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802080) (lf 1153003977105915912) (lf 193520556802080) (lf 193520556802080)) (node (lf 3383707) (lf 9076861023945032040484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 9003083079038570184784) (lf 1543577607)) (node (lf 24741897609229) (lf 98967589650476) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 1130537656016338952) (lf 14027399367) (lf 14027399367)) (node (lf 16175145191) (lf 9076473702282449567758) (lf 16175145191) (lf 16175145191))) (node (node (lf 86871016292486) (lf 3391869) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 8855139800492854706200) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 138004279394336) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662171728) (lf 1153056754470141972) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782145159) (lf 819738698689306648) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 7084324429206577840156) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 140750777180230) (lf 1843353) (lf 1843353)) (node (lf 7852597305) (lf 140750642249760) (lf 7852597305) (lf 7852597305))) (node (node (lf 35736342732825) (lf 1080962874132160564) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 8560172056890246201400) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 9076897093423981297774) (lf 11208417415)) (node (lf 15906218149) (lf 131953073193006) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 85221680873486) (lf 1663051) (lf 1663051)) (node (lf 62129722712109) (lf 8560027918612425900046) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1062939682415673380) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 7674674279463350894614) (lf 16175177937) (lf 16175177937))) (node (node (lf 31338296188937) (lf 1080947480969371672) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548459) (lf 9298023790048298139676) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 140754334580840) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 140753058463776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078338053) (lf 1135017070347386952) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 7896125296833490157620) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 8707800026287440527368) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 9076870042139403075640) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 9076861041537218084932) (lf 1597579)) (node (lf 15503515783) (lf 117657945423896) (lf 15503515783) (lf 15503515783)) (node (lf 13758931077) (lf 1130480481410842632) (lf 13758931077) (lf 13758931077)) (node (lf 9003074085041038983332) (lf 5534689831825006821388) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1130537656821645332) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 1107966880112705556) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12147990677) (lf 13087801408) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 8855256894083166552088) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269451923604) (lf 1130531062167699512) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 1153049058022850582) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7527082316872943042590) (lf 4094009373) (lf 4094009373)) (node (lf 1810589) (lf 1152999579059339272) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 9076870049835984470086) (lf 10000343173)) (node (lf 1908873) (lf 94568603549726) (lf 1908873) (lf 1908873)) (node (lf 57729796874311) (lf 1130511267736879112) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 9076734909961325903884) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707914) (lf 3457393) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7717953587) (lf 138553498501216) (lf 7717953587) (lf 7717953587)) (node (lf 5436399631) (lf 140754333909014) (lf 5436399631) (lf 5436399631)) (node (lf 1080995317913796782) (lf 1153030366190682132) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181766) (lf 16107044899) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543159) (lf 9298122867041077215256) (lf 4362543159) (lf 4362543159)) (node (lf 14430036119) (lf 1130534361507938372) (lf 14430036119) (lf 14430036119)) (node (lf 7986896951) (lf 882806686598234144) (lf 7986896951) (lf 7986896951))) (node (node (lf 105014031999119) (lf 1080971124496269356) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 1044909887320227848) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 7674728331454972461094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1153055658985029712) (lf 2617368583)) (node (lf 59927477723173) (lf 112161729380396) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 140754333794312) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 891790796242812942) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3506557) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 6641539518842936737816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 138004682096672) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 1062931982679539734) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900678) (lf 864774695835664408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 7527055294175667142684) (lf 12953526425) (lf 12953526425)) (node (lf 761939) (lf 1062963871671484496) (lf 761939) (lf 761939)) (node (lf 206715971502136) (lf 1071965570347876384) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10625612834976808796184) (lf 963870381587324982) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806208975238779568160) (lf 8855337970971087274030) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 9076689898154307928120) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188963496369373188) (lf 3359063) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 109963242962996) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1130512367651176462) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 7674674275065304383502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29138736029701) (lf 10603487262) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772796967) (lf 6641611576436974796824) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 1130538757407031332) (lf 1990867) (lf 1990867)) (node (lf 17248952529) (lf 7674728322658879438870) (lf 17248952529) (lf 17248952529))) (node (node (lf 101715094462613) (lf 878288799225069596) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130537662727225452) (lf 2056395) (lf 2056395)) (node (lf 210014640652350) (lf 140753461166112) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1153035862943596552) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p35474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165c27592158f0e172a909c8dd102f230440b5211848e0a42907c61d041114362868582a41b199435f520b812e02e2904c70b0e59071e1bc83730b52071a112c3d707b20892903c3d5065148160758158a40717542eb86bea3f321044594815a3f220520fec1e5006609840fe5201823e0bd28ffc09701b147f604b80d4a3f7025c05e474d8ec21e4a3a4c7490bc21d328fcc8d911cd03c60cc80f10b0547de08591eea3eb1914112483f91de0dc4426883ea3e70c448f8c8e9105f233441751ef8b3e0fa20d8c197036147b61e886bea3d7025c05d51e9833a065c05d44ff89fe1c4a8f3c09701ad092e0f8824b004947965078a0d039e28828e3d1c7010d478e31a86bca3c30c1410951df802e17ca8eec4010842002c24051db87f6019c21551d9853a1b0a461c8b91185475e161838ca3ab079c0b5830f00fe474e10991d1a1761ee23cec4410f39473e0b88a0ca39b020c3ffc7ff2397234c3dd51c9a17622aa3cec79d2379471e42d88d10f71471600a801b01ad470e225843f1885470669482d7193d46fe5508a3b039a2942387c5f30ec61c3c2c151bd87f6079c404885b04261cf421551bb88d219728dcc34106922fea46bc3bd07c11eb646b87ad112a16da465c8db0eb61ebe3d788caa36f0fe420851b58ffa46ce468885aa36307940fe51af80d602428d6ca0f039a2862645cc8b185205946124c8b82e205ac64551ab8c6a19728d3c6dd0c261dbc8d3869aa3530fe42fd84450821469e3c882a50d85469616b85fd006e07fa247c7290ee9030e23c8587091d02fe05f800b018543061eb90c0a32b46542db51a38b36105c25951a183260f1409581b8a33f064c1e480cd037546061de9180a33b1c9438f85f2a3371cdc3be519987421a0c3b651978b7246561f291939136227442441c5833207128c8c58d0cf622f23bbc5a10eed463e26c86a920b546363b087750eee1c2c30985f28f43001c3d0879ea317026c24c80bc8a87150c2c151898b72458e3c19147a12a224a3eec8cd0fb91f4e2fe81fc886b100c8b140dda28e191c20180dd02aa10d23d3c7a70fa5461e37586c2a30b14f421942cb85960e328c1c2c3065546061cb83e4a2ff095415b517d81d6057241bc8b9106d45a62019168a2f710040f6804f004945e637b84f0a2ef13f42c1517589461bdc277517391a61f3a8b8c61d009e108242bc89110ad45be46987fea2db1c2c3a5516b859e0d828b4c53f08ae10ba8b3c45922cb18e48ab51638a7e115c219516181da0e32403c53d0e951eae3d5880681430674050515f813e035a8adc403085d455e2018430a167100c8ad47eda2ae1fb23f9c7b10fe521ce8598872a2bb199435e515b8c8e10c23f4c5990fd145661d981aea2af23944495155823a042c0125153820e045c01251518bce1cb20d7c59f035d453e321914d880610d28a5d1370b7145262018647086944d60cb9134a28f07bc3238224a28b165427284b2a28713f428f47c7918a1f1a899c197226521be472886ea283040c42a87d191721f4245ac8c5116944fe3b08776a27b234c428487f91ca21fa89dc7e311291ec63d88872a273236440a5137a1422252443c89d110d220e3d788829063221c44e8830a253065c89451358b4644ce1d481b0a263215c4488804a25f168425c50898b464222894c5a5225144b642888d3115944ae0cc819d01ad44a61db81b0a24f1c6c1ce876aa24b42543c0512391761b5a890c6370cb9447e39c8f7ca23b17842f386bca23717542eb86bca2331ecc46f51178c7a1d1a88ac6a92212238e36c88bb91c6239445d5113a1ae19f446e86d7117f1ec445f50d7873e435a888c781221f425446a510d91ce442e85090eaa2131aa43be50eb873643aa882c6a92209441e1f08365062144164258782a2070e4c8485101866643fe1c182a0a1fb02d40d850fb83e207cc1c650f987821aa487ad0f507c543de1ca9090a1eb42343c150918d524242879c80911a2213a878c8090f3b1e74877c7b9010543b63b083b50d2e1de2875c5910e361daa874c3bb2189439e86783e2a1cb21143f1c8d90fc5438e86783e0a1c3034c0e340f181e20712415c8d91055437e20284070b05437649289210049436e15d82dea1b319f413350d78b2219f43b650d5858609241d6838ca1a706442c881a2a1a30d1438d83e10ed2433e8508844a19b0d241a28b12a1970ebc08883e8a193033452447b78f6e21fc29650c79436075c51950c585760c42861c5910ed543060cc8145038942fe306865ca17b1ff485dc8d110111b1684683e68d871b0c2ef86c481b7036c00980dc909723bc1f087b58f6a212a411c7b5104542e63db88e3216942de35587390efd42d635487390ef922863ce88a10ba542ce46088eaa1630f6415b50af8f0642b614890ab91d6207e460881ea1531aa43c150a78d5a1e0a40dc8e5103542960758024a14706640e348bd8dae1db445e90a191b2235a84fc06901ad42760c983bf07ca06ec84dc843213323943f6509791da1fd644e87f4a12b239447150938ac2132a848c3c10f06423e1f2908d91c62394421508b86d6099a844c197016e1fa61d981b08f671ecc3f4508789b216e2842c3b70b4a06be0cb8113035d0fa60cb81ae87cf0fa41b183e6a10706442c5839503b6068a840c47b096141fe19e83bb07cd41f633883890b05) (ReplayFast.packedGroup 6 0xc7c692651f0e49d47758faf0a82488a7d7d2651f0e3e346e4805b24ae1efc7d788911f66203c8f052579f1a372492b923b810e37227d7c1e7000618943e087bf10822244459880f0426084417e80030eae499c7d8863d1f5e1ab43298515247549d66e4805b000618948e952659f1a000c91180030c4a0fec6e4805b24ca1484215885b11a21ee47c6854124ea3baa932cf8d0006488c9328f8ca4eb05bc043526f864e499a8fac07703de0c9c8fa526780061d5c3a5870b1f614996322926380061d5c931525f80f210ba92cc09b0b05495618d925aa4a73ecc912c2fd0e91488e3aa8fb2a3f319143a24fab9d4a00ac93d80849ceb1dbc34c4b058f8247e43294963a3f21f0242fc43722ad000e42f80028fab01e4949450b8a16160a218c40300f21514219442d80c6489210cc4030859000e3ea8fab0c72086421b8403000610b60378430800749947c38dc900b21f547d5896300f23bac001860f1f2e00bc2168fb30c624754798442d84323eac3ea8639080610dc90d40039f1a37243ea896300f23bac0b792651f0e0c0c02c81e71f5618e42018219086e19743738faf0c5a084c404880d11a222e43dc87d9085a148409e800300fd258e3ea8219086e45947d547d590be1f523e5c8d10f95217e11e8faa9073016c0b380e3061e149c911924e8fab3eac42f8f9d043210f47cb85171f3a49947c38fab1f1a49640338ea502ea1f5431b8fb30f9e47823eacf9d24ca3e1c3ea8eeb1f56086421e8f970c1e3e3492c8067086e197437386f11f5e3eb4330807f0c66019c0f383fb0f761efc46988911146203c8f0924f1f660bf42a0874b0e061c2c2e985ff1f611f567c6925900ce4aac0b787cf901223443dc807e8c57239441c837084333eac3158219047a01e4037807b1b92014c7c38f8d1dd605bc18191d30c5a3ebc373879f1f2e00bc04287bf1122203c9378fb48f3f18e493a42199f5618ac11e8218864b0c643a44219847e3e746e492531f1a014c10c807700e23e1c73a925924ae18cc1fd922b010a0a0c14587c10f7e3ebc42088910dce18d4431880f0856478492785211f660bf436085e70e95086692c8f8d00a63bac19282191f0d0c960b792ac84333e34775816f24b20fec02980810f7608644698851064a495210ccea501c601cc73a863b1f1a0fec029801700321eec3e087b911a6210446888510f3e1f3c43187d524723ecc10c84691f2e104c08182db0bea18047d88fad0e16131493c85f284333a9407180731cea18ec02989632542001c385821b04321d2c5828521018e04ea929cf9d00a6497c03b80711f0e3e346e48e750c66079c0b1925924560214141828b0f821efc7d788411122499c31a86e710c6203c7d9924524a5497e92f8f9ca55b02148e892aaa4bf3bac0b18dc91f1a014c92c80850f7e2244407925f25570c0c92752a9830e4a9e01f8090a54b1c2c3a352a3880618e42308430a5433a947c68fb105ee0b6c589529f9d4a0594798462b9f5618ac42fc23f1b911f363e6885ea53b167c0d6529b91a21f5294cc303042512be2008049095d0c9628b8519064a3e5a173c29507190b8617382e1071947860f391e0a52f19843435295855a0362949c6390806117491752918bc61794012528f85060362925d24b10c112be2578420895b12b424e8582a4eb183c93a528d810a00ac7525185880618dc22e9184a5170a54136809d04a54a267d892878a2a3e5a933c059060a499c10943258c0a3ec218fc31f064a0e32942c5191d494a0e46988a30ba54a0628a8fb0a4ff0bac93ecea524f705c479852798cca3eba93bc1e700b2478631891e08113199434e4087810e0004044527588a61972939c3f922fb00bc209417f82fe45f2938c6db0c6a1b02933c80911a21ee492c80828c573eac933862aa4df079c109820d0c5a0a0c7d786e30d8549b63f187eea4d7093c1c651cba3962142934c1e70c620c3c10952678c72100c22e84308c573e7402d8fab24b2020c3df8891101e18ac17e924f1f0e49961168faaa4c73ec4930c70b0e89493e0f38633042518ae02d925901061f04420886307f6498477592391f6618ac7c38633249d49863dc88d124b63ecc31791bd24bf08b47c352558a2e104c7cb462b8c763ed492a925d0c563ebc371911ca4bb0fec927d24f0855496e2a08748a4b300bc0158ea50a2e3e5a8e9c1e702de0c0c8e98086a4af05dc798525587f61d2c88b85211f5e18ac215525387f6079c319821308560bf4290874aa38f471c215525184763e32927c5210e91493689e885ca443079c0b6830302724884109524b9122203a924c5730961491e31e9117248b179c35f524384f612bc05e453b8c7a1d3c2f386c68a6b14ec29a8582835309e40d4920aa16701ec859524180ae04f40018084a47f05ac798523d861e48a291dc5fb1f2d48e63178527085548de042923591221efa198c64300de10ca197c32f06fa0cc2919c03d23f548c602e81b7027546960f291a4a453079c91447cd918a1f32917c53f086548b60048158a457079c10891d1010948a631380630425489e201842ca44b079c07181690606084c911c13d2443203490fc8b90fb1487603a843085f7080c09082f785f60dd417b521b8a7a10b20afc4650c1e19720adc15f002a056a90cc3bf23291a8e07581228d3f1a8c2eb869ea42f)) (q (ReplayFast.packedGroup 6 0x39e2594c5950b952ba673984c11f452b560d082db16c923963e8800691b32ca457481cd15a923463238432919b18e421948c5818e1e823cec6310f39230602b91d49173189c91048a980b248aa453c1d524311f660cc87d88a3718f428d48a58cca469a44ec76520f9226e1d090d884271004109489187f648e2447c06725551f4e0f287d2891f1d8424740c389a2030a446c60f2375068e0c881a28377064c0dd488b8b4643f20fdc1e503f507fe0f281fe834b06440d241a78322069a206c3f90819103e1fc840e882b0fe420a487d866e43a20dec193037906e60c981b8842b079c10a420d83ce0832215c3fb085508460f38210841f079c107484d87b24382419c84d10651fde42687f68fd721343f547df909a1f7a43ac89d113521b644e88749083227443647c390821f0a3d4c8410f511f0642087c08f4b22443d2486191222182435c8c110d520b6466882c90532364414482591b22092434c8d910d120ee472883a812b239404a48279172209a3d1c8b90f451fee45c87fa90f3231443c47f9918a1fe23cdc8d10f35174e45485d290f7229c2e9483d914a174a2b3c88f0acd20ee4458566905322342b344fb90fa13ea413c87b09f50dc641e8370904b20ec1b842c1904e0b023e1c82905811e8e41282c0812b1f0c04a40078f46001a3cdc79b000d1e963d280068f531ea400351718bce1a6a8b4c197253943b631f9226a187019c927433188060cc27dac403243908960f782249f6707b490744ff8ec613fa0fec60303f91dde3b087769f3b01e48b4443580f210d23f4c1970fd103ce0cd80f28e271d8c389425383e2094a240c405090106ae0cb81aa835b065c0d641b3832e06ca104c1ed041119c63b286708eeb1d843ba47738ec21dca219c40308650b360f982cc838706640e141c9833207220e0c19903811de63b087789f0f0e8c861442188021082218c64308613bae0f891c69b9310048b848a38b4243b2109c4a50841000e0018f9d0426019c6e48f8682ff0504012400382fe000c217c06b0806117c29f842e80073ecc0bf800300da3bac03288a31f393ece0bf800300da084c451c64708be455a001c8a300053e362018521085d000e7758f871f1a000c031821302fe39d49114fb1803602e27cbc06f1d4b18fc8ab4e7588be100c29e83308427000c7ce91bd042610ec7cb85151f621d5c3a88e751f19084e10988a31f19084e8de821300063e743ab83411f62472428a8f971f663e1c7da924f08263a927d9cfb3000546f61098eeb237a4a7a257c615095d48be2d4855ca4370f5486a51c9800617e42fd92888427084c8dec17f1f6a4942408c84110213ed600187570a323ec27d9c7551f6619142a0926e9f5b11f425b42139146084a7d5c63d0e8939d692a8fb291a7472432948a3847605fa42dc15d00360362192c09f01b1084e7c680031f3a084c21d885b1f2d084e7c68ea500063e74312817f064a3bac0c188a31f2e17ec6e48f8703ce1d547d9841304260bf492d441380720fec209880a90a300e41fd88ad0827234c42884129b9308ac0bf48a382fe145423592a0864b3a947c68f9d02fe0c941158f868fb307bc11281c0864b000c1fd8f310eae202c7d888d30a2a21447cb85fb0072104a0bfcdc9000605fc21b844908863e5c7ce8401064a014c02c80571f0e3bac323922e864b3724001817f08923e5c28b8dc9000605fc2248f9708863e7421b83250a7e100492f43259b923a9401588a3000605fc2218f9d086e3bac07181671cea148429e8fb3064a04f43ec88b9101a48a48598f869ceb000c6e4817f08863e742248f97086e39d47d98fab00f63e1c3e7923c9f57000c6e4817f08863e7421b84491f2e10042174e75880222ce321921a91473e346e4817f000611247cb800310b71d5c9404809a1ca0f7a3dfc079229119d614b91fe8cbf01ec8a4451ba48a1d12286c51b0a190c96187926482ff000c6e4817f0a420c9429e8fb30a7e3bac3aa8f8d04523e1c91e830f1012203446888b90f721f6491f924082ff372442d817f00b24992208c1e7051608420bfc17f1b92000c2088fb30ea23ec428c8faa882305fc19292531dd601e442d8dc90636495c91d417f864a494c775807910b6372400187bb0f821efc8de88d3108222447c388a310a222cc40781e70c4e084c17e817f1d4a00ac9338fb300061ccc3a88fb51f624a1c00183f90bf610442e986530906197c36486751f5a184c73a52678006190c218916d08a23ec47cb85f924c70fe420952539b92494c91f923aa4a7000c3df8891101e46f47c3923d24a648a28dec7bb11a6214419284031b92000c03d8647086611447cb917d87f217ec8be485b90b63e327d7c1e70425216e42d83249e63079c313929890b7000c3aa8fb30c86498a192cdc91f3a016c7d780030c4a0fec19285210856216c46887b91e622184448880f237a150491d8fb30ea23ec47da83f304523e1c0f3821305fa49fc1b051bd9dd637247ce83250a4248fc8de51c78cd24a2a8dec0030c4a0fec6e4805b238d3cc60b1818925190c967ce8faf064a3ecc6e4805b000618943a88fb104523e1c8de88d10f7248ec7988171250949961148f86864b3e747d7832506361d2292bc17f24f9489614191fe864b3e747d783251f0e3bac6e4923f1dd648ec00187bf1122203c91292289f5f) (q (ReplayFast.packedGroup 6 0x3e3e7c5901f086e09e27c5c23b1fea08fc401cee920c51f463e888029f13189c772c22b1f9d09e611f906304f2391c11a8fb7006617f411d8ff51dca414c5d088590f5646940ff8ed105b214648384ee584f2391c115823b046a3edc77286c900663fd403484710bfa4aa476891a5100a215c8db848309ea3e162e490749dcb00cc2fe8fcf0c4e48ec911427984f2414c772822b047608d47e78fb70c4e3ccc80f84451e5d3cce7fa8ee98a2a1d5c8384ee782220ebc2d183e884f3025c0348ee920de188c01e8471012208ac7e7823b046a3b9c7fa8fb71e66407c2008213094a177491991eb004a09e48fb4f3380d23cbc21d903b0306061c8ad8f211da214842164f2f807617f432988ad227a45bc8db91b1090609549194ee79dce41d43648eef8b9213ca776c4a509e93ba614e80d89dcf3b9423890529dcb01a4367906f1d4f0a748ff4ea38076498a2b5c43708a2115c80f90530d9e488a25dc627042112d625a856b0975394e85d8e7d2186006c7294e7d8c66019c85d928f042139ee012814b01a939e691f8ba08a270f5c196450b8a26142a09cc0e302d204e2138c2711cb719a472d4371902e0dc273bc5b710522252739c2c305e139be12785f29cdb177c34c4e5b8132094a045c22b011538c62d188b89c3312148d44b658b2e1dca56ac7e3210502ae189815c811f018c798408b847e02ac001808b1cee12fc22f8f9e811708ec0558003011e022c055800315aa117c72d4ad5847611ac56a845f24552b56313805d086e3cc485d88ab097e117c7ca92230eaa1b3c7d3875715aa3e8a045c23b0156000c0458e77011f39bc22f8e730eaa39f473c87570fb239ea045c0ab0006023c718823b0116453c5b2408f847602ac045808f086e000c7368ea724ae000c72d80031c3248ac02f80031dca057417e8faf1d4612fc3ab85191f493b9602f800301d63a8c7d791e105fa000c25f87491f4d3a8e405913d097e3e5475185fb0072498a753c46b015539b622f80aa9cb712fc7c24e5385fa0572055c22b0155393e08680f2974300d49074ad59f4a1f663858faa86631814931423184622ec40958c00846304c40968ba081570cc491782310156394c11d8e6f143605b472d4331a4ca08c4917800304762b52118c0030fb20cc4736806d11a208c49104331a45e1f6472980030662497c92285171c9e39cc31982411cde10942164331a44239dc90e83310a2a39f43a88e7a8fb308ac3ec4e7186e60cca717c0430ff7183c21047d9847e499400187fb04761f6270cc6270c663e7a3fdcf85087e3e223ecc00324ca3e3c9178ea701560c0c7c78ea71e6605b40db8a170ff6283a055c18b0fb239bc932922f015638641188e770eaa39f432287450eae1c2c73d4e199ca639b40018e73030e393c0c58e6f1c3208fc73b4e198c6601947988757101642ec73d913d11561454738803915d3488c26991a88fb34994055922f0fb2062c001823115ab12fc7748f2f1f163e140db830314921fec54647d98006061c0c587d9097e000a45cc3a907d11f667748f9f1d463cbc7c5805d01c606dc45c8f8500da1f62429c3d303811f6652487d90c822ba23fdc3d703811f2616280f28157000c0559265047e3e62371c6e30cb902ae00180ab0f9208fc91047c980de233492d47c78c6e49820f0ca95026e2ae2055d265015648bc001818b0a2a07842ab91d50c1e38c401e84210b3612bc0db925503820dcc1eb83d30ef21d243c987c71f25078628a800324ca062c0f08f8e8f8f135425f8a93060e3e9a0f0d257087e4942055c163245e000c56a818703c202ac70c8e711c9e396c24381a1154a28cc2e7c5a3035902ae0019265015612fc71740ab800648bc56a818702c6078493287c907f238c402e8093006a121c25f8ea324de038c05587c50f8e1e6c42985cf236d1f2625f8f9483c3078490e925f248907869328ee5097e3e547178f2f24de00d42438093036e02ac3e487fb09aa0782772cee908723b9a718c4bf1dd12fc61818a8c96cb3bb477287551ddd2b567188ad51c32061c0c585151c9e396c7378e7b05ee068416d916916c92b567188043000649940c3818b0a2a12fc17b8e2f1e5e3e2c7518fa51f422b5416d81ad0b462fc293ac5a9038549be7178f2f03423a8a933c0930f414996037915aa4bf01bc466525589aa293a718c23f245e000c92a806f00da48847188f32a4b739dc0c585151cde1d5c73d5257897e3e7a929c47d01413a9e776843f1dd138c60c58f8f030e058c92983fb087e01847768e311f123a9c18180e3036e024c01881e70272487c003510187aa440292ac00324aa108c25f9220a4ab000c11d915b24a73e7c7c7851524a31d5c7d2524f8f4a203a925c487236d48be03590e1001a060c0ac815d07ae48bc85152459ce610e4738523fa25a488a7cccf991f3e11147ca523b915a48e689e9262a45712fc7c552238bf6194a7c7cf8f087e3e2a910ce77087e39ca90ece77088a39c290cd24b2185483e24391a8a3ab12fc7974f99887e10e47cc4fa18906121c2448f951f42472630a8420a38f1c4c2f951bd87aa0caa799cf33087e3cba56ac33505ee3a8c7178ad51f4946ae88d91aaa37744747d551a787ae43f62d490a2a1d3024c0d080310156078c3fd87c8a1c301ac86cc183012141f62cc81ac95d32ba473cc4bf097a) (ReplayFast.packedGroup 6 0x48d44588f84a2931f1479084a701c2391c83787cf20c6188c13c8e0b1f16014c7d1c05900b63f3c81d8fa320a61b3c73c901f0a7e11444684fa38c8e10d27c5c4a704f2382c0708e47160b00a404147c5894e09e470580e11c8e00a402b87c504f2382c02b84a701c2391c83787cf20c61eec89e8f8b20a619d45d08b049f1748d44588f850d9221427c2c4a720de1f3c83186230ca6488c582c5f924fe407a428c7bb227a3e143e7906309e621442318f8a90a3129c13c8e0b01c2391c01484f109e6120c23191b7203d1f163e280848fa300a43dfc8b1246a020a33ac0290c461b3c2b5cb050105129e2b584a71e4115ae3e7906304f2382c225905308863e7481d44a781c2391c13c8e0b0052015c25385338f8a01fa253c2791c161f3c8318449203e110c81d844b20a610dc6c28d830f7242ec25385330a1e0b9c24a91570baa177c8ee44a78f9e418c837807b00ea129a299c2791c161f3c8318443207610dc8ad44a79f9e48c474842e78a6e14cc2c140e18f9e418c13c8e0b01c210dc22584430892414c81d901f094a21446e485f50baa18647db8517086a41c40168ed11e420b740b380e302771f440ff40e184f2382c07080551d2201647e780530ce9038609d87cf20c603847db85fd1f46129c81d906f0c4609e470580850f761ee491a913d22de42ec45887d303fe194c12a86c90d9e414c83a81a91f9e08a47fa82d71f263b44838851d0ad6172480f84f5090646da0d4d06f0f9e418c31184bb1f5e0a0c19d82b707e63fd209dc7cf20c603847db85fd1f4641bc31181a902761eec3dc923522de42ec45887d303fe194c12a86c9068e41d490e8ff48353129c81d82791c16015c02c8f211f9e14fc3df413b9f4609e40418e0a81c33e8c13c8e0b01c23a4402a808301c24a2474840e183523b4402381ed1f46129c81d84030f9e418c13c8e0b012e01d401280e123ce06d48f59149010a1ee485d929b05ce14840a6813b1e41452613c8e0b00ae01647908fcf029a45228f5c279245e382a0d4c4a720764a2c0d48e9085cf01d406c914d0506191c8f541a9808e100c0f68075012e00940768d851b06479c06c83d903520b9a945c2791c1601547d18083251309e470580550f9e418c83787b92176089c7e79231851612ea7d1c4a7207609e4705802f203e00b47db861d10a2414c00087cf20c641bc2608e91012e01d406c8283246222ac85d84bb1f4548c613c8e0b00563b44017901f005a3edc253903b0c3a2144829906f0f9e418c36786230ca617e428e907090a3113c10944a7a0de1f3c8318623094e009c0248047008a407c7db8ed10bf648c44288652a50b059c042523184f2382c02d9231246a48bc04252318f9e418c83a86c90bf6203c4028fa70fa63fd412a921d87e60adc114828323d712ec7e744a7a0de487413c8e0b2462414c94282791c16016c3e790631ef248c482984a71da205c404287bb227a4a1c80f84a523d647ec1d991ee894f146425352878bf6498a7d1c2971f9d129e91887cf20c641c42fc9053094e22b489e92631f45129e3e7906320e217e483786230ca61b243ab90751fea06a42e483f309e21e642538778a50b00b40178fb7203e18742318212a4f708cc9288ff4a4f3183c23282138092084a7c9c2d924f11f3e83782791c16495c3e78e47005208dc11e822d1f6e3fd47e7862d24f610dc7c98e9105160844407923500fe13140b7903b1e424a0603c91649f2710dc13c8e0b250240ec03a88cd08b214848298447203e145c3ea8f931da14a0613c8e0b0052495c21e901f0a2e3b4416b817500fe1eec8b781ff0c0e49fe28a9070a4f708b47e782791c161f3c723802924ae49ea93ec609236d49ee837862d04f2382c04187b921761adc10844598c72116293cc60703fd492e304924aa4df11ec338525b85860cb292bc2791c16016492ac22d1f9d1f463e881028f9f08f47fa925120de08b47e7862d04f2382c02c82371f6e08f47fa87cf04223e94141828b1e42495474847cf84f2382c01687cea4ab01c48ff525184f2382c922c1771ef148fe31680590516020c91dd1d1042148c625e906ea45f05c47bc445988b23ed2915d2390f7548862298420a43b1314748520f84f2382c3e2c16b1ef102b63cd87c5015947568db912d0ca5436603490d8a29f1b8c83a4fa780720b5c0ff4fa580c60c0c7d74fa185860f541964f9fa2de22b43294f9990b21eac0ff4f8b8bf6407a798d2311ef11b8e31a86e29dcb2a9c50d812d14912cc641f877e84f309e47724acf959e41f45984ee98dd241d213cc2791d223ba422f84711f3240ea774c23b1fea3ba413c8e9100be3e7c768823f046a418c7db8627234a1ff485d8f311f5e3c841a0818314353ba613c8e9100be3e7c7688ee920a608ec7fa8f8b203e00e411a8fb70c120b5c0ff87fd217608fc83186271e6210ec1088f2120760a2c21a863f20dd3ba611f823b20c63fd42228ee9203d3e7e7cf903b00de117c9544f9f830e08ac7e78f9f255208ec035823f1fea0cbc79090631f4210ec7d1c517203d3e861818b1902da3de27cfc47120a609e425f8e909f3312fc8294f958dfe41d27c7c06f25453e2625f903a84f301a411f822b0476418c7e78ff51f123e2c80f8f8f04f2111421d905320764aa4768915b1f3a14847c9c42d1e4109e67c58279203d)))) (q (q (ReplayFast.packedGroup 6 0x23b26d7c84111bd36b646d87af0ebd361624085829b0301348e445e78bce1a623dec1250e5e0cb2230c5992265114e2cc81b0860301e48ad4279879e0d541fa427384e609e403380651b5909e61398dcd00c636ba139c05700b2016c779426b94260334507425788c2497a0dfc60d0c1e4072070c1751f4e1ffc04340dd81ba03840df8273082640ec12b863324a9095e12b8f2104bb03740708273082640ec0df822d047a09ac7e78ff50f7242ec44742579c1636143de80dd01c209cc209903b04ba06fc06286a51b0201c413587bb0f7245bc85d91b103fe0e64116823d1d4e3f3c7fa8e472186084416882570602114a135c2790f7a06fc11e826b1fe9382e774827301ba06fc31a85f50cb909e606e80e104e6104c81d81bf0c6a09e48f58e0a9b0b3edc06e8273037e18448a7481d80e24292139c1bf08d209ca3dec1bf04f2382c01682371f6d14ce319821084e706fc21b82791c16407c017823d046e3fd47db8609245609ae12e82791c164944042425da4ae06fe06e82791c1606fc029805700b2016c7908fcf207619043e841bf81c206fc81d807501ba18fc8a6854b0825077e07682cc837f09e470581bf005e00ac80f85171da106fe12e8fb7037e089c7e741bfa0c609e4705844304ba3edc29987b9037e42ec44781de837f418c31282791c16110c12e8fb70a661ee48d9842b0a423c8474887bd0ff220740df81df84663fd20dfd0bb1f9e430c17e80e100e2418c12e8fb701ba36146c1875720e23a9c30d8e471e6205840da81bf1ef2077c768804b05de082413582731f09077e0d0833f03bd3cc60708071003639f2748c25d044e3eda40ec25d24f63eda299c2791c1649ec042425da0c6038406280dd0d4a09e47058d81005a14cc81d805b088609740398fcf10be2074042485f8bfa00b43dd87b922de42ec3e981ff09760e641238812903b0384038920f1e41097613c8e0b20c614cc81d84430c4a016c070885f1c8e20747e7825d0ffa201485d91b3246a430c21580870a42058c0988e531e41207613c8e0b088608a47fa881d248a021a40ec2791c1600b43dd916f1f26469440e485f81c23a9c06e453381c2037403a885f0a6523162d581c490bf037431f80e100ea217c13c8e0b005a23144029235010e3a447fa82291f9e3bb602c80829d23038403a80dd0c7e453413c8e0b02de14fc79048c581ba0384831863f00ea217c2fe82791c1600b40ff825d1f9e08a47fa8f9305ae207683885191da1097683182791c1600b43e9825704ba17f40ff80dd01c203143528d8100b243c4409c62700b212ec7d782bb0786114a299cea71c8d114e412881d0521104e03a8ea4827f0bf42098fae81cf48ac04240e184f2382c0708e9100aa114c80f802f01061eec89e80e7066241c2073c51901cd038606e82791c16114c80f844920c618d421e903b086e489c29087d51e4203847e78e9100aa14cc3dc929b1ef205ac0db813f060608f47fa453388a6407c13c8e0b087a40ec22490630faa3c840178e9100aa14ca144c5fd005a189c02a87bb0f7245bc85d87d303fe12ec7d782bb07320a1414488038c56204c13344538a2e039e76882791c16039c7fa817501c200ac74880551006414c03f845320c6090c7988eed203d114e13c8e0b005601540ba807f1dd21eec8b780dd0c6a08dc7db82d703fe17d43048453203d04e63dc929b21761eec0f38fa50606038c2e8820d118a04e2798c0e71e65200e7688f9504f2382c0738ff502ea00ac748805500fe1eec89e8f311f6e200c80f9075046e418a83ac2791c1600ac22485fb236e41d42418b40900708dc4014f318f7645bc13c8e0b0056037416b91a503fe418c304863502be407a776c7bb046e418c89e82791c1600ac22492869dd33ba406e40e781ce3b42418c4631dd9039e11e906304f2382c0158e9100aa3cc404187bb227a45cc07380e302ce4a1c80f927f10620b741198fb6906309e4705802b0205039e748823d20c609e4705802b00aa03847e78f3101061ee485d84bb03ce0cd43138faf0512039c81d80dd0c7e3c8403c87d081cf00ac02a80830f7246cc3dd83fb0856032c3d080e301ce039418888310a593cc613c8e0b0056015406e84370896110c829903b0c7e10d49138f210a42038c0b3807f0f724a6c79851eb888210f4829901f20df1b940af4fa38c123a8a7c5c5ab21453e2621b865c9f0b0e34386c70d0599114e32e84531f112d062e484f090a313445a047d18a7e45323e7c625088600b43e2c5fd0ad519b6129838c894f19b412941a9805e0212070c0dd1dd2037414c86c301bb03743e7906320de129c7c28fb70bfa188c07086530d9e414c36488511f1503763e28f2101c206a47e7807704f2382c02a805b1d2240ec14b80dc81c31f1479084a701c2391c83787cf20c6188c13c8e0b116248d48a48e9100e23e8c13c8e0b01c2391c25387d0a3bb48d458241a984f2382c8378059094e038472387cf20c63e147db85fd0052188c32986c920ea3e2c3dd87b922de42ec3e981ff04aa06a28a4c02900aa020a7c2c2791c1603847238029094e45243dd913d0f9e418c8ee901f0bf646dc241906f1f0a1b3c82990750b921b2427851dda0de1f3c8318f850d9e414c83a85c90f8a3c846c28d8308c6372425084950a2a14d483887570aba06147fa4f85a292) (ReplayFast.packedGroup 6 0x1f2e2608d79097e353403c863f0fa1083691d91488267079c3e590bb0422083406785d102661e6a9d2c55b0aa2489a9d1c44b0c4e1f129d0d29122ad4e7e2fb8652a72306740cc807301bd4dbe0cb81992722065c0cc936ea73b293c0e58a38a73701a489553998b220e8c3b65397a33e4e5684d83e2a727112c2fe8674a1cf16448735391a722289c0ea8a38a723076c0e68a4ea71f3a9c84b91a0a3a7343465a8d4d1a42357c319844123a54e36620843f270a4dfc62248e591ca040a9c5d38518914df60db8c2ca6df37d454f44678c2a010c233937ca4e34dbc6644f9f8bfa3e7a634c66524e126be0cd819d0802010c012498f954a28cc0548a5c92e725cc4c781cb135d318e0cd819d18c645ec634440fa396103a9c4c17505ae2c4a174c19b032e012c1748189024531a6014802f18d14b0631c865ca2a3454434d5063a10e4b0444946ef8c16418c34e415f8dde182c251869d0bbe057a9c3d0bd0421318e016802918c54d76025935ca70b310421d8c3c9a674e14224844b1a654e1662284451879022630a80888f9f016c3e74089894602229c1c05b08554e0630a937c86330c643a3537f8c2a118c9bec4a308414a460cd819d25214dee30586ef08de19720b0c19b06fe0e140cc815902c2061419553798ffe01fa9bbc19926eb3b9466c537388ae3a929b8c05702ce01fa9b7cccd087633529b6c48b089246da9b5d235010d41be31a906e99e333c40278043186133c661e804119e14da61df83e2891f16741d8848ea6cf02a40d250e7a1ce1db29b2c58b20e14d8e8948045265d4d860ed81dd1419054e0a6815300494d7e0c8858b10514d76177933c8d1b100420284b08923161c24846898d1a1a242f947278e421c9c2f9535b9d4e451c2db535987ae16ac0aa81c4a6af0f5c0a281c0a6ab16ac0a381c2910b1ec444253538b56051c0e253518d6e42ba9a7c3d702a207029a6c68f09714d2e89d85b6a69344ec2dc5347816a06ca9a2c1bb20171fb42db4df59462073c52346dfa01637d421e902881131b7c044532b888e11147025231a02a379c225901a9dcb4cac7729230a687199c24052b3876e1dd2772cee51492155c9598a98a5cb1694972532f8b4a4cba9a0c39304cd4cfe2d283b70eea1bd43bc533d8c360822998c5a526614bce2c392f2a677044c8b452eb875e4baa8ccc58724aa466299cc217065d4cde33f933589a64b72999c59921954cc6088932f876e0fa2996c3b7225212a43bb532b9dca2a62994c3e1264f42343c053258b22391a947cea70e7247ca772ca491dca155c94753238e2a49ea980c597260142b635b90ad0f094c86378851709614c7e55582ad14dd4c762c49126a6371414079531985720e32947d315251d4c5e43a84d90b654c561d481aea6274b0c86b531187561e2c13c530f875644fa977c3cd0e824bba986c3a506b60fd2985c71b0eb54c2621888d106554c1e1e68782a60b19fc6065303879e0e32979c4df0b654bb61e490a6a5d704440d552b589be448a411c2911046132a944c0f525113b9652492b51dca4bac50d81d315524bb497953018f1644fa976c5990752297433e92ed0f162ab2979d2eb256a29247728a1b03a62aa41d4859907d229749798aad07424b0c3b4871b203e29fa979c78b25e54bfe2c6876ca5d74bac52452fd874a0fd297dc73711963e1a97cc75b1f6e1e02977c1370f0a425c0de4ee594924bbc55582ad14de03341e486b70f0623b43fa81bd0a923b9297bc3a90f1a166497ac3e925e714643ba52f18e723caa977caa903a6286a410c82105214bb6339867d227e2ab2975ca1b039628ca410c7f510414ba61d483f4a5cf186c30b877884cf091c13352e5876e44fa971c67d25b94b862c6919886d30da416f52df8b4e172a96ec3c125594b6e1f092d990864b5e84a929aa5ab049429652d39086425485452d18442481a967c737259b0f043c052b5a56a2922965cdcd0a594b262d98875119d4ad615792b515314b1e84a92c5879a4a6a94ec3b525394b0e46a92c1a12a4afe1e690a8a56b073495a8a32a57b133488a52bb84020bc295cc2c305e94ade2b984b6a56b4564918487d8e7a21f2959c1d515514ac63978125065d438e1cb90e30ed54abe867876ca55b1aa489151f18e820c448f88780891b11e424652ab8d52132a951c2bb25270e7494952a1905e1fc294ec59725394a7e28080f2a53b1e1c92b529b8e6e1e0294cc0cd03794a4e16f882d11b61daa947caa9039e28ca946c20105e54a2e159878ea5131c5417a52878e6e1ce4600527f88f2132a93dc11905e9497e35591228bcf17642f352578d2244fa92ac8df24a321d42d952458e723f3c7535123a2461e0a3f9c7f3099548c652481d1143548be2d490c0a43b1d0415d8b30972b0f2c1e68b949ef31aa47bc520f879a1e048f5d0970375453e3219226a22311e443950a58d6e1e0a83ac737222141c607e81a2a0c7177c32e48738f0621cc26550538146069a81dc8dd10d6124623c8490a03f047c1f4501d8e7241e27fad10f0ed53f3e3ad8fb78f5e23a27cad10f1d4d210642088ec9f0b1adc3c24f798d6e2f7a284c5090b053cce212852e9e6303d4790c59911713bce3a087809dd31ce409883109da34254753c3c71d231ce43c04e47878e1ce488891269047208c43b4e0b892221ac3f34dcd910e)) (q (ReplayFast.packedGroup 6 0x648ef4d37a36e44c48d84d2199b205d491b88049a1b076c0ea8ac299ef073c56640e18c12038266cc6091f4d32d60b1916a993b23b47534c858bf646da36ec6650dba1afa637c44f2701318e8a5876c989b1dbc460c3f30f21227625e8c448fa31dbc62e446988d230823e5c1a1185904d62ac813484bb30842628c50841b352421e8d36837f1bc4305869c831f46b450641358332065c8f24133833606742f485eb0049020609a81331abe09740df8d4d00b6063c69d808119ee00ec09a84370106020467b8135031e34ec304803b086e48aa0dfc1350266115c6af4081826a04cc6af820d037e009c0c78d3b026a10dc0998d5f08de35ac2fd9263026a04cc6af846f1ad618940df8041189a016c0258c9d004e002421b819b0332213c42c91b30f824e0c290808102c6059c0ac8cb4837f04cc6af8135037e11bc6b541bf8266357c09a81bf04bb11c462641bf826a04cc6af81bf041b115c6a641bf831e34ec01785fb026a10dc0df820d24564522106c625190a016c0c78d3b005e04d421b90ef00b6066485d912b01b601cc14182111a1906fe12e8c6e831f04cc6af8463026b04cc6af8135041a34ec9bb818f190a01d403480711a9a313465a84431ad649e428b851518de32746be82370052038c0b38cf70277181c16e813a831f4ddc1068d3b026a014c0998d5f037e32d40358079189a35342218d6b24f2145c6378029046e08f40c741bf99b206dc0998d5f041a34ec0df8c6f032e066451381a10a2e3272106c19926ea04d400480190266357c1bf8385041a3134224843d1ad6353431c867500f21bf411e90bf1a420ca46be87530cba360c2ec88068ba318c4460420d826a01bc6a6843b047e35aa09ac379032e0e1409a8d6b041a31bc2e88d3b0f964ddc2248c4d007e010411d8c9d19ee336469082f103420b5c51647cba256174469d81351ad6066c0ce9377087635342018ea5004a32140f78d0d07120dfc3e545d18ba2313411d8d21026a35ac28a87571af917462e8912b190917460ce819b0802174401281ef1a1a04d46b5838906fe031486e84431a9a3a943e5cd7905420a2c48645d1833a066c8bd8cf7009a32741068c6f06f2065c1c285151afa0be416e8cd9034228b2106c1351ad604cc6af8199037e34ec106803d189a11249ba420d826a35ac0998d5f041a35347528d790c46100c0df8d3b0bf6066c0cb819d252202e433a80251f6a095468681ed190a33dc02f828b00763bb22c0d0bd2361083609a8d6b033208349ba41bf809206fa106c1331abe110c21d8c4d1a7600f40dfc4a523d104d60998d5f0332459c11f8d4d189a04d40998d5f047e31348b38d4d00b60664637822d1a1a18cc8958c85037e43241064289808a02e20dfc1bf047e31320dfc06703360674631843d1a76145c11e917b031f33dc64e8d2102ea01fc3dd916f1f2614546be4135a4f234ec21e93748267227464287cb0b0204cc6378049026a115403793a0826b04cc63785810092100444e8c850ba233dc0c78c4d005a015409a86751a1a1f44041923f051235e40df8d6a8fa345cc6908581080204cc6378049026a19d46868c4d113a321402a85d119ee00b43e88cb50a2e05bc64e813900fd45ce62691c7089645ca8e3c581080204cc6378049026a19d46868c4d113a321402a85d119ee00b40c78083051245ce11e8d6a826b227409a4675833606740f7807b00491606266856f0b0212c469d889d190a174467b813318de19d48f48255007a313422380550c1200ec4d7d1cd2361227644e89ae9ddb4e1c8d849af833226bc14e80da935f353425e8d78913b04cc63784cd0cea06740cc80750546035233ac581032e15bc0ce80bf0172012425845d1826631bc023825d832e067413a80b8826b1f2c64241338266321412e813508d2343212ec25d0ba2313426685810ade028c25b8437088e372469d413584ba04d411b8d6a826b1744626802900b2020c3dc91b321761eec8b9913d041609740998c85099a16042b780a3096e066c1bc819d0332189c5d08faf1a7645ec6e4807500e2353465a91d308560ba428a8559026e04c409a8c9d1afa1de4576871b020509762e88c4d005204cc0c78cf704ba35ac22585fd113a343402c867510be020a44ec133190a11a614b939084bb33dc4d78d3b08d2183c20085d1189a13342c0856f014612dc2bb83850afa10dc220825d0842353444e8009001e18e48c28515238d11a60cc846926e926be2e88c4d0052111c9258859045a1f047768d0c8ba304cc9cd8c84826713342c0856f014612dc0cd819d0266313426084bf1af23534201863f00de17448ab8d3b090e023449480248ba301bc02189af08aa177421041338ba24744690813300520974113822d229233dc6b587bb227a45bc9258f93234a34ec6be851d1939474611481328f9712fc6a645d1898235e2099c4c11af209748a491d102650976220844b088e35346b58d3b037f1b9c3cf41338126015468684c11af21f2c65a81e7005245243dd87b9227a45bc09984bf1a9a09747d792290ba235ac3d080e3047a327469081bf046e33da0dfc4cd0b0215bc05184b724963e4c69d81bf009a488212ec283005213342c0856f014612dc17e8303061e348412e823d1ad62e8469d923b19ee4e8c3649246a47711446e447d18882112c6a687d51ad5) (q (ReplayFast.packedGroup 6 0x1f0a3d1c1eb0f452da61cf8b6898730f1c779438987460e2261ac03b24f91b7631e86dc8a67019c29948b38b3e407a448c40311650196032889098630f4c87e488b872e4342426c19711150b960cc884c837f0b940df4c2987564c02612c5a5256511b62368e2e91a301ec4684c1d809e3eca603c3d326a52f662c384df0b712da62c7936693ab163c1f190e526cd26c626c92ac9323162c1cd81d90b6e44ec9b248e583624d8c05e48d387d206c404b9154915f04740d948a5879a1e0243cc3a30b221f8c85081a325123e1a3e8c3b102321ca417a47cb842e481a3d0c3c10e6e4c9c33a470da13242540dc83070f011a5e2c585b68ceb0d241f3457d875e06ba2bbc093006223922b7c12d0371138e2d4878d0b9512ee2db84aba28e1e0224dc55f07821cdc965878088d305141eb8328886b428c77243898b2206921bcc4f309650ba634b877684bb126c2558582844b08940e241bf81da1c320b0c0590975057e03580eb02fa057209ac5c90f1d04ce0e581d31471037e22184491a5d030616e81fe809b020402686f518b90136099815f189202040268009271a03042ef85d50c42037c2fc864f18aa357c3e840df8266057c6248081009a00249c68c410182178c06f8161188a3bb4628863d18b2229462e40df80a61884405885d115a10ac32981bf18a213143568c21042201cc61a404d82663104060815f1892066c1bc8385033a4a4406f9385087645ec024804d19e2307461285150f96315206fc0c101be04cc62081350c420584405885d085606fc895825c837f190431e8c3518b21cf486141618182177c2ea815f1892020489e916f0aee06fc34e40df988a04cc06f8c40826b019c03084691869037e0ce8199097a12fc6288c21053a037a099c0c1026618fc628837f0c8631643238c3507120e1403a807918420a84614833305160c3c3548bd882670304321864702c2030431f837f0c863164323838518520ccc099912b184104ce61a830f18a20e241bf8199018a0a2c1508d828183057c6248d4918a204cc21b8135187a34cc9c583f91f6a308421a8c2905d230c40f2803b09c60304219853d115e3162060c05d02be31243118081032e0674004807b0a3230d4612828b01c60844405916f0f4206fc0498c1d09520302271c15f1892315427187571871138e62a8135187a0ba4618803b026610dc0af8c491a664e2c7da8c21086a30a402e85fb1a923144311819b032e15bc0c4857d09c6048a2bec403059e04840ff86750ffa30d485d841089c70024271456f8ade15f428f42e9826a15bc2be887911a60ba428f48d38266057c09a938b189234cc21a8c29086e3ed46108d4918a20e241bf8385033230e41138c3505420ca41458ea490f3020413b813302be04d49c58c491a6610d461484371a923144311935d184a21e42198521046630e42168227186922be0af8c49115e020243cc13302be04d49c58c491a6610d461484371f6a30846a48c5107120dfc1c2807b046630d41508c3906520a2c181865117b104d60af8c49026a17e443c48af8eaa31746268c38826b04d443cc51518a904d60998437010212bc60e840902be31241bc83850e2a04d4678804d009e30943e5c2f905ba19440cb87cb16d1138e21987511af104d638a8133086e02042578c1d0802057c6248d4918a2188c1bc8385271a31bc62286cf0a2e3094018813504ee3ecc198c23305e904d66128675186a1c540cd8379070a067461882f905ba27540ff80250ffa014c03a90bb1ad504ce0af8c491a92314431180810336065c0ce8199026a31143678d5f1afa31542fc8653115a22bc8b78879066230f4200861511a630c47768c07004a04cc4d889910d3a138c0e78c2c9ddb1b3c3118653115642ec0048053097a310433a8075186a35ae2088c2091a7057c62486cf0c46194c45590bb033606748bd8233044e30e461a84bd1f4a310403c8c288663057c62486cf0c4617e432988ad227a02044698e79186230741988d6a9afb057c6248c510c4631143678d5f0a2a30f473c9223183a22b489e8eed1afa30c2776c197033a4d740238c25018200e424191a89afb057c62485fb1d45357e0af8c49010209dc0df8f9f1861138e24184e28663009c1984c07804e01340ff82dd184915de2518576826b301c6128135187231740af8c49010206642e483f30f3230b43b78ee518aa118c2fc8c3d0072357c1198c30826b066462e85c9185a3b940b98134980f057c6248c0718721d5c28c8c54980f31741f985c926de30b2469c03b2471058629f8160914b1d444528c54913b234c1084577987a120c2548c85006a30720dfc15f1892020412a827b04ee307461880330fa5057e04085770c6a1bc490682a31afa31042bb80810de218d4906829d184212fc622822d186a019c1418533101608dc61886650c16057c61e8f89037d15de62885771afa310444e80810c6e4dea2bbceed18a208b461a8d7d18820204378857706fe0e142be819d0332316406b807118520ccc2a3830f0a4e1aa46034eed98a235f462084c518413a961818d83a6fa2e426bec0810de2182c22e92c09a9b01d489541bf807644f48b7927d1a9a120c12a81be9a6f182469b4d798a7a31626b5c197033a09fc05c4d37807634da6afc33105ba3e623e8c7d10d35353601d8609236135268ae80809a77) (ReplayFast.packedGroup 6 0xaec19c92c0979f0f349e6929a837f4b9461283b70ec2065c1e9938b22524cbc1a981bf05520abc72d47cb87aa085c1e687cb24560caa5e6c3cf06a60fd2132d139104a0b541324bcb9796305c5e7867f18312f2e5e6867b17952f3660a8bcc85d30ed41745411876a0e32885c39b2215434ea0890d2a86722fc9b2542d8b3612e4a1684b68d4f007400b80d48c9b1a9c32686d8a8631cf43ad542f8036005406c542d882e13ca24ec59b0b06127428f501f879a407a87ac3c121e950ae22d8090a85313cc7b854278722504aa12c39507c944968928842a8470e746af5421868620246204be78d6e1aa45f3541f826247c2a05c59128150a4e1498842a8270f04a09524f87f6493aa0dd099212a4fc498380c528353116200840504063112a0ec4251c69506e35282a0a76b18e42f9437187ae4ed2169c2d705a60dc413142d187320b42692c6c31a49506610b9100a49f019c9278532a7b34f643f2510ba2162114a09c34507c51f9e1d1941286df0f0c355921c85a31f843f3862b102e0dbc1688262a82f159429451f1878e47c28a8c61322a10a4e84c93f0851f0a4c1b5828ea2f7139c8bd54158fd62384875540ba81643aaa09c7e32142434c16d8f86a8230b747c34d79878a35e2a07c5d50e594a8609b8311254206e2a06c60d0e59502e46f87b318814a4e2c89292a813007400780baa80f4f3c3cb5405817e38b29d4c3b127520fd2a01c737212a1df29e5d3cb108550061e090a8a7ff0e4c132433186620be29fec5fd03fd4fee1ae93e0a7f30bd402582f2a7ef004c00480bc8407007c00880b8822b080c08a53f5879a06e29f9c3b10e5216743bc53f1879a06ea9f7c73922294fb62cd84b90af2147a892c3c122494fae156878e982b1a0c60a53e98abe14b2929c24d0162494a1efc3bb07bd4f9e1cb9090a5a30544968474b8c8a1d2a36ac8bf0da947ae98383cd23d5479e03491e68c2f185c34d53e58e821e12935c76524d54f8e0a8814b00494f86161923a86170f1c452830b037145de2cd9176a7bf002406c53a9a75230928f4c5a3075e47a26e6cdcd0a514f761c983e4a7b71ca48b547f18fe24f663ee8178a7af1aac6bd47bd879a426484a87bca7ab0f5c19553d380f205729e8c62b0f871f0c2e94d7d858635f29d8c2472761396e72d838ca79f16843478778a79b23b43fa856ea797425445253c9a12a31529e3c3c107c94f1684a90a5879642929e1c04924154f062d581c8a77f433c7c353bd874a1e241fa53bb8d560f2c9dd4c35890a30d2148c3cb0d560a429ddc291103e23ac62a53b987a6428a9dbc59b09614ed62d5815503914ece3218746a23f1aac88f53b18d5a20829d7c6450e8d4eb615a878ea75704940bc53a985d64cba9d3c09f1f654e8e3cb913ea743169499782eb0ef14e7e02c8faea7371694894827b0ef14e461e190b6a71b178c2f486bca7170f4c1fa522b8e5e049491540a18ae602bc05053878746434a9c2c6a91efd4e0621d8de8a6fb0b0c194470d87461644386537b838a01c4851411b875a046c05981aaa6ef235484a8c3885ff47fc0e0428585fe0a129bac739241d4dc601e80909ad7167c6b5536f8c6e1d1a9b3c06923fd4d9632886d8a69b1fd447688a4a4530f3461c813724514d061e5929aa6431e3c1fa42e385c60e32598c2c507190a161e18305050a2cc27c2c7f511da3e12980c06b02b94bfe6c188e0993b1fd464e52c182560c4295bc125038938be2cf8e2ea5670e5c1e09290a55b1cbc0928332a5230f94946c843212a4292944c58d09121db293ec3970ed5497e3a68ceaa4970cfc1f38e91908642541e08e909da30f0419f8ed0a48f4c9c1f152438c2e0be291fc6730ede09940fa82f2a477085c2344115822a0bc291cc68f0eed3b461f18ed1108548de0c281c4a4572294914d09703711ef645287bd037148860f990ee82ff0f040bf470d8eda44641c4461f8ad24ada0bfc8d511c21c3430f4143828605fa86ec0b721b9483642283e4a403050494f51e58b220e8c8f281a2a257034c89551e982364d1a8f2d1191f0d477e9a088170fcd474e97591d1a146025c7d951cd8212046c01251c7a1ca0f928d6c59b1d4946a61df8349272a15ba8bdc417096945ce38a916b875e48028a5c1530389452619f8f48a26311f47d9512b81a20092078c1c501e20572163c2c70e252f2e33e8bca84ff0eb408f859f036609fc17b50ef858a0092410d19f0792208286ec5a3036543261f490c9036139be87d8e6f07194346023920aa193011405e50a783620fa402291faa0e317642ea874a9a93352417c501fa72a46827d9c1c521463e9e03880d89f3f006c0ae4f898b463dc425481b09de713c47b84eed895213c2752c417096139e604e82529c5f047c0d948d38b3e234a30fc7b507c5106e20d861e9b071ed41f24d7d87ae0e32459c3af116535e609b81b89ad70eb408f80b70365357e33d92fe918b0f644624d4987060a02289c2c30a251aee1d783e88d731ae435d85f29a671bf4990413980c604e2697c3cb24bd313637a8c4c99e3189c9cf4c59888a39e262ac3cb214d030630380c0892313442484c5183b24d92624c02b26e131162d0934c81bf037c9c24c41873641c261ec3ad251902ae07780aa904f012492144fb87fe209a160c3ff09f506560f582c0812b065404a47c383d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d241a98fe68cd7162c1bb8a3b1f9628c4a4388870d521614a4283ab297219543b088f911fa28cc32890f11ab6412c361911d07a2463c2f98e6f0cd61994a5d851528e1463e2c5837714761aa432a8651209618fc31e9029209a109439c8a37145e15349ac81331ecd43c65198a3b0d52197437186390c7618dc8169059084a1ce451b8a2f0a9a0d4c1e78a0d1fce460c1a38a2c910f521c1d5858b06ee28ec32a88f911fa52142c2930f0eea1a2c8ce8887146619448278635231d221e2c59487091e28b444383470ab22832443c6551fda521c1d585850eea1c542c5855f06be0d4c5068a2f0a9628dc39e81310eb614b444388ce9f97162c1bb8a3b0caa521ca4283db24de0ba42478a2d068a3fb415b8229047608cc11e82831f9637fc001904f00b200b40b0865121e149be1bb83db0e2716bc3cb46578c72489a1bbc6550b16521ca42868f27e628b41bb871314520e6432b878914620f041a287711bea212c20ecea7253610723b8c5bb2326504a32bd487290a1a3c31086c90caa161c2c2877320aa145428c9471096a4054764847d0c0200e420a80b9227a00f44568dff0cae413c22492228e27162ca43948505d21e2451883c10d1e4fcc516834511461c5432a8561054e28ac85286b711d221cc3d780cd0eb6289c27fc7370e7210765179359146d0ddea4294870d1e162c2c288fd11f20a2428a87130b1652142c2948711fa23e43478289083a4fcc5168655279e228c1ba838f06ee0eac9e18a310ee21cbc39b873909fe28dc51785f306e249bc5138df50d4a4c1ca61d1470b751c4e2c594850b0a521c47e88f90d1e0a2420e93f3145a15e423d919d0be64f3c1ba838f07561c4c518872f0ee30d141e093288cab162c47c88fd290e52142c284cd0caa136426a8a3b14661a3c20b8289a8e212d4840857908fa467428f88a3051119562c59487290a195434784d9147519563b885b1099a162ca43948527e628b426c84d5147628cc2a584170caa28dca388475096a11f401e80b905d21e24a60ca31224b1cdc1c8912528251dc6266858b11f223f4a4394850b0a136426a8a3b14661a3c2a58417096a42043b8863f233a453445194948ee31a3ca388579096a026c51b94c1076a525405c914d008a18e428f87710e01530634793f3145a48e43c494bf946252f61c8834525b552eea43948506ea16143bc8673279e28ec35284d922460f041548a30a9731a543928778a96f16bca5ac79705d120fe123883f18a906f61e681bca9671cdc29754b1879612eaa57c7b507cd4e6e1da939aa93b0744a4e5451878a5142a56c3a9271548060839200818300dc0604c5187363142a55c02d0005394e0388e52a43b0f1c90e4e7b80e239ea3cec0670f39318e2c48c62a61301e4984497f878e2f52404c3951011254ea55897f03b2254aa55c1cf03a6253a8b1d1630b6d52a629f9496a94f0bcc28e82f0a94b0e843b554a3873e0692a50cb691791202640481a4a93f145417a5119a2324b82a4ec3bf0add526e03b9204a9334b8452d549780f210caa4ac013001202e2338c6470be509461288670a8c7518c47644ab895616e2a49c3c1232d52462dd919307cd523e00d800d0179523647b81dd123d522e2d28778883311d420084190be552261e09188a90f16242c58a3c96f316242c58b789c5f0ebc71741338b5e04ca162c501058952162c585871469520e0ec88fc9afb06646be54818d224fcaa3fd1cd07d151f61ca81a4a78f0e5c9e3547b8b4a44a404b88e4a8f3183430882f2a7871684a3893c3096d51de84d93dca8eb44dc3b541338266283c0ec8a26826704cc0e78a0c93ab0e7c4ea547387621c9c3bc54718b4212c28fac5a30961393e7278a3e844b19148fa82249c9f289c5b48a4a858b0b14727546f8b12162c2c38b7c8a2316242c38ab48a131444284546d9532076c5194d0d8fc62da267bcd0d19ee343457181d9169934360ee8d0c99ef074c67b546b858a0be2a34c39507260e5c5ad500ba01606e29b0d3611462076450c54678a820712a32c07100e64df26facdf503b607545134c0b8b12161c60550ef875e065c87d90ef0719518e43a85b8a5ff0e5c97f927ca8c34284970545f877e1fb62dc87ed037551769ca81baa8b718b42165459877a46049ee8b8ea8af515c0e981dd148d515e50781d51431515619f8a16a8a70d045454f9f80263e7aa28c137037943965b490e527b94b6e1e092da902b099c40a8c54a03f074480f53e9a7d2449a36ac6d511d5513e123828ca89b13dc2a347f1825a1fc42b7544b98aa443c6af52938e364a4aa24c2bb183145b630d872c8e171c2c39685d522d934860178d20a88f167c0d840d58d4e03542f9544580e20562087c0b3021e06aa9efc00b27bd510e005800901ad035669d801f01a94a8615d83c5254151061c99104a87f03149ab528da51a0f82a1ac5a3021e50d2a1ec84b187142ae35491109f6f3edc3ae428fa1560a3a1b7c24706dd4bf609b91f0a22b1cdc88a514b86b24bf2169c5ab22950b460c882d105a6069a86ec3b321b922be2cf83b3016622ba9f2c3c727c91da633e8768a8770e4416f54398cfa222aa1bc84327b950d605a81aca79b09ec15b52c1872e1db2915c607236144c69fb93708e1f190c3874e5b8ae644c260cc2470732209260bc58d224d1da638d8768982b) (ReplayFast.packedGroup 6 0x9dc37b8616810f110c02c88ab116242ec8d99235042210ac1418521230e349c2628c7d1ca6058c0434d558d92201c69186d11a5a34742b5c761026908166818235187609cc1028d1b0c6610f411b8d1f0ad6349c2628c7d1f1a01c421e863300b222ac45890bb236639f491a90c30856006c0d482fd0a42058c0ae456b8bf608d461d843d0c6600bc02c856b0ec21b244038d230da234b468e85c90f2a1efe15486c2840b1d943b181ed0806081468f8611276908166818273046a30ec6aa8d2b0c62100c22482050c7e349c3df8f8da4461b2436588071a451efe224802f00b21efa102c7650ec607b42f982051f1935563b18545196f190c3a24273846a1d8c1c08387065208dc1398c3b1a06347c6568627196e34ac8be923d1a32355492093b31a3535563b192230d92201c88b8d551a4549063138059115622c485d91b3246a430c2158131035148f611a8c3b046e347c8be862700b21d942bf838b0aea15b40f684010c3a1c3c68d923d115622c485d91b3246a430c2158131010d48f6a62863d1a4e15d40f684010ada1d942bf838b0c3a1c3c68d804f046a30ec11b8d1f22fa48f428a8d28a47b189c2fc84bd0ca63474365937f1a4545f622484431a32346c32194c4996f08d41398c3b1a06016465682371a3e0dec1c3923d101e48d465b917d0892346428b949f183945f63a88d2926ba325401592849f1b1d8c3b0875122da34a265bc23704e6347c6818cad247a202c89e8235187609dc13a8d2318ce32dc68c851528e135563658d26996f00a42fb936c885b122c8db4273846e08d41398cb71aaa342c65980590c6249dc0b7880f246a490469c802f010a10dca3184471aba4974167842d22fa4cf4a5d442d8012012c64d8f8d0859497693b880d106e0c143b0834b07b635dc37f8790a48308dc3a985151ae145f611b8d0b00b209d4636802900fd35563aa8272900f1d943b08806996f08dc11a8755189532be3b287610d921b2c627880784ee185a139c237070e0e0419482350ec609cc40393b318b5201e3b1880727663452403c059100e190c6b98cbb011e05bc407923503523504613c51529a906a622481a8900f100c3b2876303da17cc30d8c27100e5352613c763100e35ca139c237070e0e0419482350ec632bca62827329b2535ca31874f290a14846138cb1888611246984c27846a309c621427384e61d8c658874718b532c66aa8cb7196135563b18747197532de181816f196e223c0478d4a996f1d8c406880f243e48d492080850a4200bc3a78d4099631d8ca664caf846a09cc11b838707020ca43108caf1a1630dc6558d071a2a110c65887b923664972658c16f0886021a657c235046e32bc31e8d7318b632ec6aa8443011e05bc9b5880e995f08d41398237070e0e04194864929be0c0c6158cb30e9232c422186210a4210ac42e913d0eae32dc28a917d195d537e3108237046a3ebc406880f243e48d443087490a42537c6a58cb1188610b40b78c972482112428b8d30a9bf08d42158c27088632cca31842d29bb145c64d4c27846a312c615843b085a30fc28b8c2697af1cdc5eb54db9a8a10f462f54d998b6355421e8d40a9af30dc683843d1a094dbe3b1936e99ef33dc69594d58eae363a67bc75528e12eae3aa8d1c96eb1d5468c4b519bea293c54f81cd1471236667b88d916a207440e58b7496a32eac0eb8b50a9a734b43aa8d98a9a314fc18054cfa99e10fc2228d30a99f351c21d8d34a99b1d1c68a54cb8c7e1b1aa64c5d50e89531e31e86c6a98b1d943b181ed080218742f954bb8ea635c2a43c7571a25521631286271a0d51c63a88d28a8c7352c69c843d189521561d58854a787170c1734c6389be19ec63153b1a7622b043418ab2a76319fc33e8ab4a64f0ea40d5489d8c4e22727c2c3cb1f0a467a93dc3c10cab162432a526f8d5646228cbc3bf232d476e06693b0a31f0e8433e8c62a23b16243f65105838a3b921efc33f07bd22de2d483d30389221e44388b6a1e342f4447505780d20242825c02d01053f2e31991da9ab74c9c9e34d498b3612e2461d4632599221e42b841485a70f4c16948558f161dd238ec3ad04023522381c5910b6644dc7c346d78576507a149c29307cd19561cb85b70976225444f90a10f6a49f43a983e289ff0b0c1a8927a883b13643549087081b1b5c45f88988513162c2068a310782521ca4282890ce61a3c4d88a3a8513162c2068a3107820a2432a9487290a157c2c293f3145a0e441a287031476139c51987711bea4d8420e88e911061ebc27f875b0e2a1de41b99353146e1094294470394620f04882466b87c6464c2dd440d881a521ca4283770512193e2d7854b09e510362c59487290a0ddc51d86550abe158451b87370d52442447488eb11da220c3d888750a5a132c2dd8125018a06dc4298a2686ef0eac3c492388513162c1bb8a3b0caa521c2c494850b0e16147e58a31110e19ac21b841705121c0c31a86c30c7e18f432082830a9628dc39b904d2062404c7e4864f081a43cc29947038b160ddc51d86a90caa157c2b085590a9628dc39b919b20b223a447588ed0e92220c3d88875079e14b426585bb024a03140e081328513105c21b8a3b0d520eaca5c88f911fa0a24345876f0d7a17cc82b900f0e06181420685590a9621545068a3711861cdc38e9059068e)) (q (ReplayFast.packedGroup 6 0x176c32e49fb88924e024fcc34526d1273616183ad257525a688c8b6891e307a40f58824825f22fc3694039807224f4097873ba22e3344669879b1ee110b61ec81c4814b0b0c1a68878807304bc2c885b9014a00e420088950fc642849c383891f0e4e6407a80a30e2a19cc9f640a58e76029444a87e321420e242459398814b04bc2c885b8807304bc2c885b911e21cec492859107ee224c44a887f0fc642849c383891f0e4e6407a8039014610b438a86050ce6213c2ac854b224e1c5c4b489f9139a03dc052871d13751cee09784011e9a27ec097873b140324f42c89349071127ee097873b127a3eac4fd8925014628044968cc90dfe2512664c3a318c5280620284e7285927ee3b386f30f1d1cee39d8fab080217042e38ccb1992437a39dc4011e991c362f185ed0e8904be492870d0aaa04bc39d84cd13f522866658f5719921e6e2e285bf21bd1cee097854b0aaa461c4738a010bc6100c2f684010e8a1cdc8cd84bd200d04be268812e8e1b249438684cd0aaa27ec097c5910b6e439c44a40a5814a19e43cd88a1025e10a439d852ea1cf133420087e30712028c85093990ce612d449649fb93f6166c87351b787820f8a8c3c3a322fb1f8c8509289071145b6268892c8e1b121c242870ca25b1c5407a91e4a22f172467485c90b7a170c67590dea1cf1014200868d096619cc051870c9f5710047ab4f8d9a76036273ec44b0bf600bc8db91cb1c31394e2ea85df0d39386602a844b0105359602b8d64935f016c01689ae9b1317f43294d65805a05bc04244ff8e5213fa6aac3a10cfa16243b64d538752234a216c601085921562cb88549a7b0e8c8734c87897e12f46434d278b1252c2641c4c11905039e14e80e698ff130463f480d98ae1d444064d238ec21bfc4604d19886a337a682c56b1ab133862b58d8c996f016444e4cb19aca1d4413b8d668c8319043634caf9c3244b431286d1244510b601a842c9943016c01581750109327e8828cea8c8b1bfc2b543198ec6191418c473f8e7e4a0a649c56b1b0d31f66bb8c798ea2364a638ccdf098a31e2633cc67088210f469a4c67988e10e461f4c618b921d8437c878e984f32c4621843b187d3076099939d14412ccea2b8a21153e07445274b23a6c2288454f81d714712c668e18c470886351a582cd4b1a7210e46ae4acf83ce493a343c6610d961a1a41bc7551875203613b8c5a900f079c382830f0ba6204410a47d98d5e4a0a3e0cce10eae331a387d10519ad19c60178e188c371d943b184030ce1021e11380868c2f15042a2c76323f1021e119808684ef1d8c13b453b8a7e456a177c763276509de321853d0e8909d62fd844924e509ce3a880dc827f112469a40e78eca532a043c23701ce021c13987650ec607b409f8275080617cc30d8d7104ee15143a242778ea635ca13ac23701ce04fca628d0b046a352ca31827703531d8c3a287470a420bf40d4413f827e039c11b8d0b00b2021c13986210bc6175413b86430c7a15043a482fd1f5e203c91a827518da00a411a808300fe518c0ba94dc84eb35bc6a5804704ea082417784c519050bbe13a804706f615b40f68071012e51fc905427781ce08dc685813f010e0e041c3832b1ae60c1493b880d106e0bbc15a8d770dfe1d346ae87531ae2155c2aa851504ee111c69c42ef8ec61d843a98d771ae21e448b682ef07b60b3c64d817506950e2e39b8d9884ef46e458c833f1645081639b81a9a4323f2a09fc0e7046a08dc62541358a821d12073c08704e608d410280e7186e30fc11a8135188614fc30b8763196d04d6313823508761d5462d813524461d5c6578c570a821f6462941358bf610ec033875518b6189c45688ab227a42ec8d982111f5e10ac14182fd0a4214ec62984c5184601c48ff8c1f006a498a073c205010e09cc3b1876103da1d543ab81350c3645b4177813f01ce09dc2249273109e216485d87c1035215043a4874505fa1884321939f1a0d06a668a8ca100b205d40d442778eca15fc1c585750ada350469884030e1d04fe2fd85f71a8a34f437a880681cf110c02d8273040a021c3aa8757026a1d8c3b0916d05de0804167813f19263414015817501cd04fe221805b0c4a108c3aa864b046a15d41c0813f04ee1b2415a86ff0ca61d3423a88ad115615242ab913d1ca649cc21a8cca84ef201c13b413f8c4a534c6a28ca50a8204fc3a442778afe0dec2b687610f1e1e442d785c90a9215542ab83db07d212c405f827705fa0d043a48acf194231c40d08ce684ef430c405880d227a20dc939834b02ee332a09ac7630ec2363c6c985411f561d146c486431aa612f46b286ff0269081604382050a2a521a102cb05040a53140438c270c7a1454a62862106f60e1c28b8331183a0ac413b827518ce318463e8163097a2cca63ec44300b60214454923511621d5c3568cf11afd3186014802b18c1319e3ab8d889667110c3ab8d65193e35fc23181750d962cca613c0870eaa309a582c0870a2a08d43ab8c568c2f1d5462d420584e6185c04387570a2a354a043c273040a34640438d1b0c2f01e429f845122b5021e04382371a3d021e1028d19298a188411a8c3b1a06016413984431aaa021c68e8617115622c485d9235042212fc1418c7d00e247fc5828c668c2f33c469188070dea34b2043c4430eca1d840438cf11a46) (q (ReplayFast.packedGroup 6 0x169ca43948512de062aa4fc3d70389521e505893d130a16649c6894d076e1e1c97a5485941651c62ab893c9b2316f4032c0651b2148c69188ee4930b4e344c2891f141624f49eb88fd28c70e5401a8039129a24944df855b0a9e241447b91a912694f5e47e81d70aae23da9d9c33f2489282e3528a0b27ae4ecc496891f0b0e0f049f6cf8b0f054f5e505916ca76f146417853b5a02a40cc21e8dfea7674e344c2c5e90bc61b1a203c401080e044c4c246c7855a1b1a835c59b0965282e9c686e1271a101420086eb276d27fe1df93dc938327044ff906d0ea63fc24ffc7510eae3ff24e0cffb20f61d5483549bb9376282c4e0867f13fd352620284011a914cae9448c249aeb037c6ba4cbb83b6247a206c40d0b7532e647b89050bc6008c00c85ed0e8a24d40ac8737025a32e47958cbb0f361e3a918d2fd265648c2613cc2728c54e7e9a48b68a73b17a42ed84050802080c25984b50b421a6a9c0c8fd039e241292ec58b24b9426ea4e909b26d14dfe26c8944a6db16248cbc397232d4dae48281d311ed4d7601a894ca5fb100c20092fd0dbe10ec99ec4431bb94bf620184011ffe27ec81452898a324cba942d19307c534366868894a4e302a4716525d83b24972931c68f25c949762da913b18a1495e92a9126a49f065c2d190dea483166c28f523d869a0fd290cc0fd02f126262c585871311278e4f19128a3d7176c2f691cb91661cb281dc4d32075470e1eb814524b546e637e84f291cb16941db92e5247223928a0c3b524ad44660d187e3108a46da3afc64b0ebd443608c895291cb1a444724821848e033441049fd93fa210a867c59d1d471e24348930e9aaf449c6a1d3c511a931763c4848e93ef433c9b449f3876e1cb24f1c011003e0ddc3c480bd0d224b924e5c3b7036526162cf851e87ef0e941fb496587620bd24a9c401080e1ca42ce851e8d671cdc88688a48c0b1d840cb85a521bd0fde161834d05e90e2e75389e2862f0b0c1a683cf06510856268919883130f2c8b1406580ca437c0c48ce90802350c2018d57032e066400c801112a61554772843d012231720c4c06521be1004203851f0802350c2018d5706fe061c0c08c5d19d2156421e910480cb0e1c1bd808700ca0c5c0c48401080e147a0c4c0871a02100c6ac83810802061c0c0818929b634b467582d9220a154c10a431785f206241794065880235140438d01007618141bd8387080e147c03282cf05e6047c18b84371f323a8a18bc7610bc617b41fb83170a921d141c589f087ef100c6ac84011a8a10eca6d82411aed0c5e4b289f7130a27cc0ec803480cb019410a854b222e272a10ac5e30bda1d141c589d280cb021c68081e50802351430284031ab217a42f183f7004600642f682d91a5a446421b854b1d461d1442788571b3242ec8d9862f0e0a019443d8cbf02ba0c5c17e8d1700ce085414186b30d8e363288cc761222e1c6c4fb511788063564200801900220244a6d4d91880a101c6c88d930b05439e84a91089f571e047c5d1470b653d0e35f93d6937f165c3b08405080e26fa6dcd0890d3527f684a9400937f06646dc49bb937627f434189be937719ec33e89ba9e830aec97e4f3f87a63e2a74dc7610f2136e62d4858293d30f649a946bd84c21af24b9c56907d125be4b789e903a226b24a9c95312e527d63168fa48d7b122c4dd45c7928a253433e890a8a731e3c7b844158ece1e3a0c5c0350072062c20a85c70aaa00e42f485e3130a27d42cc8db90a721af4713c6a91ed536e64fa85e90bc6100c35e86a91ebd14e601c89f5080a101c6dc85390b0536e62d48a00914312f47bf45c78b2610544508f7108063d942e380350072062c20284070b0616a42aa8a01934a12fc25e91ea914300d401c818b0b8e1e6a346c5950d191be639b80dc8b8f10542018ceb199e334c37485c1897a337a20ac039082a249229cc5e90bc6170220ac0350072062c2f485e309ca13ac20a898913fa166429c85c18d7a1aa466f44158ece00d401c818b09ca17a42ed84eb0d32105433d89448a7313ac2f485e30d7a100c00c8405080e007c29c85831eca3dfc2d484c501ae39aa20acf7b19b614e20c5c1970aaa261201cc403031500d62018039006a062e0c585c1082a333421c873a8b83100c667843b08721be466b44158f36105229cc405080e17042e38582882b439c39d418b8802228201ac039086e100c2008fab0df200d47a58f4f088636e449e85bb112a42847c3841503161d5c79f44158032004404840359f5600d40518a00806b00e429c843b1f561be421b8f67087a36fc7a08f431eee1d9c00c80111c4e00d488b92a921c2024474d8edd02c6038c20a88950b7624f220ac7e7228242847c386050829445e2f485db0906122c7b986f30d313d0600c80111ec114e601c8fab0df210dc201801900223d6c2248dbb0a723d047b0c18b012114e601c84031f561be47ad8ccf080249c42028f610a121d547b185390e193d8601c84031f561be47ad87571ec11be621b85e30bb6100c88b8f590df23d9288bd117087a446411f8dc6a30f42f47c95119886e178c2ed86fb0cb9445e21b85e30bb610047ab8f4d0df31be432e4fab8072445c87386fb1f55445e2018401222e3d2c21f8f4ea22f10e42228f5a9f573eac01c50e7880610047ab84391ec93eae21b8cc98bc6) (ReplayFast.packedGroup 6 0x23dc47e81d728c5007e011891f132a261400c801f11fa49ec4a68605134624d42d580d7121e24541c88771099a253a4d1d27b129a44944878914932b008ca4649898046247a4c2c0231976247c47b8961869225162c585b7232617c2496cad51129243e08f895292170e441a183e291b70f2c450c6b722c520fe270868c8be30e548db4401880610042f8470d8a3230922e0c6c708061cec2e08cce8bd3228439d440d87822752101c4bd1ee1013691b938a8047013449e8203128a008c49685870bd2103438640238bd2080c4a28023009a24f48448289054a1c36487868d9f1631522f4c203009a4dfc49e44a9879e12a22b5c34d230510361528022880b0f2c937437f9e763df41458e6884070acc011418b9f163a9a011c023009a24f42b5820306ee26240c585e906fe13343464203809a24f40c580230bd21034026893d06fe062c011870d132a17a42b58203080a100427885a1097219cc20e470d809a24f40c5802311ee17a42b5858b0e1a22543f18c51122a242c1cf81a301ea254a386c04d127a062c01185e906fe13342dc456b8046062c026893d0ad617a6a4188f68ad7008c2b545ad8b66451c8cd44f58d52466a254c34d24b50b361e6856e8047008c2cf83a9003e4322032c0ab0719008e1bf859f1166065c03290df0752062c026893d004617b42548bcd059a17a49b585ad055a13d22d6c04d0b5a13ca2f4c3a9032e01942f4801f07a60e3415482528b5b01342a585ac8d7b14643bc44a98b3e0dfc89984a907520fa428c8779009a4eb2206c04d127a162c2c4837f099a10142008203131226644ca912f0ce61aa4206468d91fa242c622939f1259062e98a818a89eb178c2f485ed0bb6035436384031efe3d942628e6a8317062c1d582b5003e17a4154825306fe1334032804d127a13d40cc83d3071a0ae448588fd121e25140c8839f0b8f0f2c41f44f58b8e24141e4890e831701341bf818b056a080c2ac8d4909e9171e9c08289121e49bc4a2456ba6ba23f21bfc56b0ab2242c1bf80650b8e1af49ce924f009a24f49b585ab26fe1b1c4a289350d521c3434646bd91ee013449e837726d610142009483129a168c1d491f5249e0fa42c483a10ce616ac07a876d126a235446d88b30e6e425441689150f020d1c38d83688b8f15ac1bf840523461af44a2804d127a0dfc1bb84050802004400f80b923ea19cc2e3494f8d8e270425e84bf1ccd2286363840311423d9235ec6c9009a24f49bf86c71c4d15ae2b589248d1b1cdc82c456b8ad61af4664868d25f91af61bf856b00324e749548e308d1b013426a893c8ad715ac1bf8011080a100400f80b920d515ae1bf856b1249171e485894d074216243d6876c8ad7101420091f50752168c026893d00320fa495484d50806100497e86ed27690dfe15a837f055224b44858945121e106633f8d2e86ff01348b6893c81bf31c466740658aea15b42f180df06fe11bc63086fd217e01921bfc37f01be15b43b08405080215ac0c584188ad715ac06f837f0ec217a42ed84e70d36324a2b5c0df06fe1d842b584e70b8d15ae202840106fe15b433984198972080c1bd801908324aa41f444198802100c613892486ff0dfc06f84190032007c94a44198bd21d842ed86a108310dfe06f87610bd2176c1bf86a1056a10664dd8c9286ff100c06f837f08321bfc6ac4419880634121bfc0df06fe10642b58c8888331bfc644437f8d8e131406f8ce108021b1c2628d3f09ce0dfc21d86fd1add0dfe2ba83810d8e34620c5c5e90bb61bdc34d40df8d8e100c0c58d631a8e261406f84010ec217a42ed856d080a12c434d85e30bda007c1bf418b8ec217a42ed856d0802101406f84b10d36178c2f6801f03160dfe1568f8c83171b1c643896081bf1b1c2018761009a24f42f485db0d42037c008801f017a021c200916d000634d435e8c6a809b1b1c2f485db080601343c6878b0b8a16fc2e482af0d361a344dd808121be037e6a78d7b097a3582026c593009a1064614818b01bd083621f844b1bb5037e2f485db056a0abc9ce869c809b1064614867310aa0eac4df8761031613342de90df06fe0fd428c873b00460064026855b0a9e11c40ac89a31916253a026c23d003200447728f610806100402680df0419106615a841893831b1c2018f591cbe13047af49a391ee072c4824985898a32024b0c6c70806354463f8d468be3319c6a38c43088e34c220cc5570bc6006400884190b7a01942aa90bf012224942018401184e35d486f44198aae172c2d385a91971062e2f485db07520fa40c584190be236e434c45f18a32215220cc3a907d21184008801f0832062c4a28019003e036461886a912c217c448749618d8e3a4a2f8c0cd1209106615280bd0a323644346418b8566065c4b090df0b7a1184008801f017a16a42d389e307520fa42f184050bda34cc0c583eb079e1d3c8f589c083170044230801f017a17c42f485e3080617b420092e9047610644a69231031525862308011003e15d415985cb09d202f2363c5e90bc64e34363896092df443c9704961941624f44c2859912c2521c3b3896f23d601924b7c6e927192586a4288f7141624f4a4285bf0b52169c011801902b225bca4385e30bda1d144b094bb031525864d18961025a1cdc79554bb941624f42d481d1120925be505893d0b52)))) (q (q (ReplayFast.packedGroup 6 0x42ec18c8c2300ea00cc0518097081e0014000806303fe1f4c615839904aa10c462d830d041e0a1c243828323fa0adc0aa86f50866313c2f28c351cf6012461f448797f61dec35883e12506210c384862a861b0e6400281e7061a0aec39f86630cc2200a207c0871866189c6c488ad22de00cc03a85fd244a2272019c08718661d942bf856d0ec2307c01981fd0fa6313c12a83278dea103c34d43198516017c44e4277847a357403b822f1ade04fc13b430f8912098452f42778aea0e0466b8435220a01c425e853b1a9504fe11e8229010e0dec1c3813f19ea3574685823b19ae055c6258277088e00b46b98d390ba214546598d71030a145c64d82f902e20b7450a413f84760c3c28a813f0896111461f413f827e311a187cb19101a112c658422f87e61ba474d421f810e17f42fc8cfc843751844224205a99e2c120abcb191aba312c2208d4a81cf1644404407780ee055c6bb407780ee087c62f407780ee081418c8d1701ce356431280871a0215d41c0802d088606a42ea863d1b1a086c9c185210e920c6c64f421b810e34043b2876110ba21848b788b10fa6362412a86c90d961a6c6c3420581ce356410f8c5f0886366410d8d17045e0bf4102422f81ce356422180871a0200b431285fd045e081439e830f270646d48d8430f84aa192c63e8443010e340401686250bfa0fec0f287610e7a1ccc9c1885d10c245bc94188b103fe19e46c482cf1b0e1b248a8422f8ec21ce4601421b845201da073c01104ee366403b87650ec60e041c380e7043635dc31c87d50c1e145c65f822f1a7617cc65282411a2e0ccc4668c5f061e059c2a689588437039c13b8d990a2a31e2073c21b01ce0c9c7ce8cbe864f15d41c08125193d039e6b4821b064e31d410f8c5f0436021c6808d450c1200ec13b8d9900ee08a411e8d171aee18c424384831cfa475464486cf01ce3632243c2771b3201dc1148d170c6208f46bb821b1a8a1d943b08487090a361c13d86a10c2631f2243c0871a02182401d87611a6e30348ea82550d9219f434f8d86864f35a46a2857f0ada028c24384b31549087e11d80768437351403b81571aee112411d8c5e82af08f403bc0771a5a055c9b78d990ea617b46c941579a5a021c3b1837b0ec20e1c6bb875729a6364c3a385d50bd101de0ab821b1ab2234403b8d770a7a534a03bc15704363564323807707020e1c8c294a90659086e0ab821b045a35da10dcd2d010e34042ed8c5f005a110c2fe821b197e35943dd916f0bc607fa10dc157064e534a0abc2fd1a5a021c68085db18be00b41c083871a2e0cac19484311ab2430c405916f1f26364c2f1854103fe1f1c2fe8d7680ef34b40438d010bb6317c0168381070e087c17e80770436345c194815700f23564861880b22de3e4c6c987c70bc64ff46bb421b8436087a03bc381070e0cac03b832c843f34b42ed8c5f0eca1d8c2ba857b0c0a01ec03b8d59197e18cc6cc8547060e149c600821f29b6110c69d860f1aed18ce3b193ae8c0b18146cc863305de3562319c6051b32345c69687650c661b1c40785331f4a0a0c65f807119120a2ca638d8c8d8f345c31986051b3234b40438d010bb6317c016876310ae1b1c6c98f930ffa42ec2998fa5197e01c42a08c890e9e0a2c31e8d8c8d8f14549b78d4504ea35da302c0870bb61d94302807100f232246ac84c5097e36346b482430dca478a302cd2d010e34042ed8c5f005a345c02991e1101e48d465f816f00fd04d63b18381070e0cac1948637026917b6043876306f61d841c393b7281917a69db92088bc7021c68082d905ae364c28c8ca48bb7178c11f8d770456345c2ed8d2d010e34041c08387255232948d287fd2176023c65f818321c200340218d450876356473a853f065605722f1c23f1aee08ac68b85db1a5a021c680806f00d6356465f843b111e3514405916f234a145c65245db8bb6178c11f8d7682fb00fc035817d0121178e0438d011a5a1d8c1bd8761070e178c65282f1234a1ff485d808f0eae32fc6c994d30a82532490445e3841634b41c08387007e438465f832917e1176e1158d168b83471c0d2455b8686426a207c69f0c2a12ca203c02f081e020a201c00d24590e2e2dc889f0f6a0e644fc401982224aea008c0190a9a004201cd0a5212e467a01ac3910ab5008e1c88770803f0d447d04019803e24f400c80231312004401a89ad224a49ec4cf910d137100d64c483c1003e24f40118035259a483c47488ed110621d449a84bb0b76157c25f8528806b1cdc49a401f8bc617b400885510e8a007c00c80230d8e100c01c873b134a27c439b920f1402130481f4019802251c44c48023003200d41ca858b002216dc449889f212a1ed4203838b128a4b34a0983d7028a0cd4397925b13b1101e4c480190b16008c2db88950fc6420c07a83950022254c2ac854d080e27c44e9855b89aa1dc2203c9890032162c01184018b6e224c84a92ce803300640cc80231312004493d89990ec2167486f85ab131a4494886898081af16dc44f87b52849008e00c802301ae24f465d88fc81af4f5c4c4401f8ab6004200cc8b30022176c2f681af13e6101a008c01f127a035c0cb80110b821e6c2f44011803e24f406b8599032e008c00c8011123e23dc0e889050b52437c2aa8091124a10042e4911681af007c49e8023123e) (q (ReplayFast.packedGroup 6 0x43822f9c8b70a7630c22f6c397255e0f9208ec3b70b4a04749a345e9872a44622f1c6b72311176e9e288428ba30f040eb83910b2250822c0c5a921fa00440e2457f86920e5c0e8909a8af70f0425d4577805a01642c08fae84fb09bc13e838c8ab701540bb807e8a77025c02280108963428c1b981b0890f165c2d483b707d2114c9b190fd038a025c008444d8c7a44fc33280e0886b01d48ad442fa70e15dc1c4440f83a2156a1c3c66701361202008c01110390c9e0088d5285a700441694319802251fa187c01128e50c360089220860b0044877430380224732177c01127c5050e008814285b700448954299802239ba143c01111a509de00886b882a700440a9424b8022454a112c0110d1108160088726835300448aa41878022092a09ac01123390386008918c81bf00442f940258022009203bd1570bbe1202019c05910be00ca000c077000204d406f80e10c8a061ca68818707020e1c19482ef035214541028d67088a3502102c205088a2eaa102c51516e906a60c38381070e0ca41778cf6830f0e1c58c864b040a1454021838121c20ca467b81870a921d220abc589097616dc1b1947481c3037c09a864b000201dc04380e10486055c0c3c7610f1e0ad43a641578b92334c6628cc70eaa339c73a8ccf097a06a431e8cde81c3037c09a864b0002021c1bd8575070215b47728435220a4dec12180e1030646bc0d8800b027e0aa406c413fa18e2a62070c03d21b1037e1158001050e09dc06f8077026a03840c3813f0c2e33da09fc087070e0dec1788575070206348828ca9162630bc0b38c8e81c3021c1c3837b05e242cc3b187610c8a1cb428a85f50c26021c2ba838105323b949bd822501c233bc3aa8cfe81c315b42bf84b101c234746238d471a6a326402d8d2081c304fc68d8d311886038464b413f827e20dc62d413f8ec226bc3e784bd027e055c6bd4299810e333c6608c2f1996334c66d802d195d0a1e000813501be09dc28c857507021f04772937b044a33da13bc077026a42cc11586451631055e3b2864081bf01dc09a90b305320a5c322822b163215d41c0843501bd04fe33e9304826b04fc11f813f0002055c61d85ed045a315c09a936f0ea6316a0abc13f00ee1bec00087650ec208b46308e9b026a17b43c782af26de055c13b8d291a26363c6bf8305152a2a5c33e8a5884ef17b413b8087070e0dec17982871a56339c16c81770aae2852143c02d0ea6340c68e8cc70ba232b43ea879d1a3509de0438cef19fa1d4c67f422f9f26016c10fc17726f1083e19e901e830f021c0c38cef19fa0b6c6484187a3820b6416e8c9482af182c376869a827f021c0008077027e090c2ba8381030e1c3c625818702ae083c69c84470c8a3572107c1ef0c36347c659816f00ae021c67a802d0c3235c49bc8f92830f061c29f88d0830f021c67a8c4b005a347c6a5805b02ae061c0b180850f7644f48b78f931ae2083c69c860924e5083e043876306f61d841c3851d0c320bc439641879a3e055c625820f030d055e3228156841f145c0438cf51a3e0dec1c382f12712326a0c3cc4b184e335c0bb8a1a827f000409f81870456021c67a8d1f1a1646bc006803f0086326c69c8cd90ffa42ec10793010a8235cc8f08067085e352a107cd0b07020e1c17e832b218610c46a54187810e33d40008d1f06f60e041c38cb3030e0b3c17982f10a3a34e4115860900760ca4685806303fe1ff485d91e1111e35cc1778d4a830f021c67a80011a3e061c16c82d71ae2146464d4187827e00041158cb31a3e0e041c383291a160c0c587816d19ad04fe0c180770c8a15d41c081c5027e1bd437481871ade320c6ae41879ada35740438cf50afe15b403482b1055647f463684b7061d04fe00080770c8a335c2ba8381038a441409f8d39196635740438cf51a3e0dec2b68387030e14541788c9b07d235c401b82d7041e352c0438cf50456342c8788f92841f32cc03e8d1f07021d841c384231cea11346b9832d10ca219c183909521422e6c5f58bed16c64c1c3669398827f32cc0438cf51a3e0dec1c083870812081473a81871ae60cb41788c9b060e0b5c53d403380b2412a000c0771a460002002c02d02c21f4c141917e800301dc0438277000217f42fb821f189a33e2000c00100ee08a4117813f04ee083c002805905fa021c1438033115a22ac458916f236648d41f98319061a33fa18cc059010e0bbc3a485211f9633cc186c02d03fe32d404240338c4e1d840198652850f1ce4107400585fa021c6768d091a2207942fe86cf050e188c6c4800500b622b468382ef1a2a1ccc3ec420f800209dc09f8077045208bc0438761041e33ec68883f30c4e01647d790bb0f2222ac3648d88841f000413b813f00ee021c3b08623061a01647d7820f2176000c45583f30d9e33c43c886f519f10c3613b8623000204fc1148077010e1d942bf856d0ec233b4684802d0d9e362445688b122de48d43e98e1904aa0a1c02b8cab061a31940fe83271a1d0c36008822918f601dc1f9813f06f615b404b8cc51dca2a344908a9906ae4f8c863804507d10a1e0438ced005a188c36787c4841f188c7d790bb11561d846c480338d922302000c011047609dc09f8077045208bc19a8087188e30dc6298c3318360fcc0f386270d9e17f46c484bd115a22ac621913d22de) (ReplayFast.packedGroup 6 0x3ed2015c02b006708fc6e2402b9d3e00cc0428f6f1cd200ac02a823d045a3d1c79d825900fe04e477087d5097e3d8a042d279047a38ac7a38031047e371412c8237045a3cd416b8f3b1cd2015493c8e2b00fe1eec3dc916f217607ec0ff81fd04aa173406e821101120dfa019c033010a097a019c03304bf08dc79a4033806608b479d403384be3d8c22c80331edd097e3078ce519ce00cc7b786fd24f21194715825f01ba07f43fe90bb0a660a0c27980d90b7a002c4c4425f88ca45d2042c23f1b8a00b40388ee10a2e145474f8f8102ce038c09d403380663dd411f8dc5047a3d1c042843708823d8c46684130a2e14fc2908f7d1d3e516c770408580663dd411f8dc5047a3d1c12c802d00b202143dd916f1f263e0412f851d1d3d097e0198f75047a3d1c11f8dc5005a016412c80850f7645bc16b81ff0b9a180c45480dd05061bc43cf8f63097a266a12cc1750a2e3a7a019c033134a3712019c0331c56025c41380dd0da217f40628ce3005a112c6788cb7115a22ac141916f21761f4c0ff825f04b2204c25e8f6300ea47fa019c0c519c626946e2805908964e4c01949a584763d1c4d1c515133f1d5c7c0499b98d23df2465c5890e36232c8934999868e1c6c6d68768932b0edca45498d86aa1d224c4c4210943128424a85070b052616006800902b90c1e071830702d204f24c0c4d90b751f662cd87d884fb021c13e468783b21a5a207c391081d17de2fb868692f311144fd46d786721b5a243c74f090d15ae1e7856a89ff0ec427f496b8b4252e21c3c49f070d116e22d8f9684cb0e6413242d1873e0b424acc33b1f9d0a16145828481e34dec078436f87320dba18cc3af0631254e0ea945e8ed30e643b4494f86823ba2498c3cb2159234e1e28c14822b0d7408a489d89aa16ea43bc3b71f124b9242bd2c711251f9e08990dc8f8b0ef42b084cb104621dc1b38d828f3b4a142db4747923623e401081db12711cce42b891a8d7f1d84a0846a7823e0bc208cc35d023106062f585e523d902e639988f90172246c1ca8941030242441e08395113a0f641eb890d122e0cfc3e090b6830302e448d873311f20e540c0879d03b62274479893926a648bc4988917067e4b6a0c0c9410172246c39990f711f102e639988f912821f1448080b91272073c14483cd03021a9c35291628d4f0eac46986ab055224320c0c9410bd617942f783d1079e47b448689170e8e447a05cc7330f1602e43e28901075623e43b085e503e217bc0f986bf11e64c4448b87470e72365c1c683d10d4e060448646bf8f161f1448083ab0ec207c40f981cb271e33a4981891683030a0c4a085eb0bca1aac35f8e4b1efe3a4c0d081cb036e3b5447981811e4d1cce4a087610bd617942f7874f129e1ccc1e88917121a1afc35587e712721e2c3a3901c8fcf1f14480874f07a224343b08733122e315447687f512a61f9c47949538e9e0f444868c5511da21d447387c51202064c3b08733122e0ee4998891105763064484908925e624a24a7c91b1282253c480874f076e254c0d788f292a707441a4938f122e0f5448686c58d8a4bb24a7c91b22520edc3a789410bd617942f783d907ae243448b86bf0d561d1c19f87391fee4f349d081af06c125363cb92e4927b42244944935866e0aeca1d4925998631dc1458cdc85d70bac1b049218a2a1dca3e2c1990ec21f1248fc65127dd24562608782921f240449c81d5123524161ca858f034523f63cd88448043152401048f7877243ea469c1f103e6337466f838c913b0734480486583e607b4195c2f3225a0bc2010c8f910ca0f042f785e50e8a07bc0f9889d066a0d14197832b024a00841b983d70232266c4e781cd2536425c9fa411983e607b408c489d878222745028605253625e4477922f0f6a26d4460c1cd0be122761e0839503da1644433889d106e17a438a871b01ea273c1a782f6913b075c0e6896b245e26a2433c39525b52196432833f122d21961e0886525363a9c4ee4865878223e41ca884a90c307448d4411982320bc242fc397068a27dc893485791e6077449c48518b1249f241bd3bf07c52076850931c901b16944e548098742318a401c6b7019a4bba3f3c1d323411f662738ea48d9b1e0c36685b88f9f11148ea47c792921c6c48847c587a60eac87d402183de005c01081f302b24f540ae47c1a11a235a3cec91b03ae23e23cdc7e321421f9c8698f2c8ef707bc0f991bc8ee31dc43bd8eb9088e3aba3bdc43d08823ac23b8cda31b4210e46d240b9801e007405c82e928111d9648d81cd11f11d561cd81d728411d3e0cb8761076e43ea3a6c5dd0bde1d343b091ca8e9b065c2ee800f03e2005c0f9801d060a0e341db92088c2f185c1f3473f8b1216da399c1970e651cee1b983288e670f3c1d490fa8e4f134c93f470f89aa136455547098e722a4a37dd3b114be299433d8a668ddb136451146e58b5e13644288b388d97134455e40bb8026002405d406587a616a49bd88b7186206643b083ab18521e2c1fa8eeb00c91b1e09b833b0e7a0f1486246b9a72a06e2350c3d921f909fe394827f27e51a26096900a8cc7422415b46458d0617b2320c3d90b0118f62ed88d68c6703349a2461ba78a224a30cc3a90b32114c2f983e8850f428c9bd82868c2f464c2db46058782075c1a4929b211a17c22fcd301001a))) (q (ReplayFast.packedGroup 6 0x91c1de935083db19f409c418189b21ab406687c512a504e626c858911790466123829081ab02a48ef8b68811f36741308e0c80b7425484c805b0371022639c800480af1cdc00240219fea4b1200ec33b2489005e33d858d078217b2007c08f001e005c48d83eb07de046200bc00f066a023c02b83c1128225241cb83db07c2212443a801711f21d1c0108591210e24e200bc8b3002d003e047894100ae25240f680d512360e5c007801d027224441e0808907ca19f433d8845121224a43cd908911f104e60f981ed05e2219408f88f8803b07cc0f687470d4e1d1c0cb891b0bba17bc488872d0f8e005c1a28d2911ed005e4888949027250e42c6893d1211003e047894100ae252406a891b0bd6177400781f1002e00741b9837b03021a6c48482b70cfa07bc182891104b20a1448b83bb11150a16488891b12921dec44583dd0e9a1f1c7f9425983e20dec00e8373002e003c02b808f01aa06040f78305122225044a489090cfa0adc2ee85eb0d36246c0f98f4501120cdc1a183bf122e23cc91d890083df25044a489090cfa17742f5869b12361d1c01087991ef5060602b894901aa246c1cb81ed05460ecc1d6890d11f21d1c48888fd2301035604780d507e20fb408cc94100ae25242f585e50bba0aa4157890d0d36242433e80811e8643ea06ac08f1282015c4a485eb0bca17740f785ef02320e941fa8181079e0f4c1e889171202035448686ab03263f447498ff9050a0e8415789088233023c4a08057129217ac2ee82af0d36242433e85dd0bde1cb43e39072811f0ad404782ab1219023e02b8949011e1d1c48d83bd072e046447983490c7904664a48119027216242ab893882330ebc08c4139929224443e380b9868a438a047c91b00ae4acc4a4408991162442042c5890bd9015e05c82ab056a0ac448480851202243400e80570f0e23943b2803880af02e4155890d056a246c158890900fe245c0428901077a07bc48793dd1086426484a93f5114a04943978057065d021648d890d00fe245c1eb874f07ae246c48683bd002e00747d980d90d6e16a49ab89390e660a248b1407f87260cfc31e405ba562229202bc90f066a015c05c891b12020aac48680cd0525015e4a4891b1272240402ac3970b12229a019c7371f6e4a6a015c323063a0e32002c0331eea00ac7aa80050892371404780571e8e001421b802b1eaa00cc7ba843b1ec601fc2248dc500de42cc79d92a91d3e46943fe90bb1f4a015202bc0331eea00ac7aa800508920962002c02b1eaa00cc7ba80891b8a00bc0028f6f010a3d1c02b87bb227a32143388ba1090603747158f8304f61bd434f876f133d015e019802b0112016c00284751ede3d546e2802f1eea386473480750272016479d864700ad02160448dc5006600ac0428f551eea04e41bf87ba827300ac0448f5502723712002c02b1eaa02246e280331eea104c7b1862508b2213c42c913d21761eac45692230d923e0c2278f4704520fcc79d800504663cd2227c0891b8a104c7b1844f00663dd465087571d3e14647c0445980663dd40448dc5005609d47aa444f80663dd42098f630c4a00ac0448f551b8a00bc3dd9235227a22c4642922309061b245a08f828827115c02d425f92e6071202bc057229a14fc770408980563d540198f750bf6022406e844f1ede1b44242825f0f9e00ec047425f80663dd4313825e8113016c04484131efa1b8402d845f1ec612fc8ec8e68882700ac7aa82351e6a00cc7ba86230826113c7b78c591c563cbc2608e68889f11c402d441380663dd402d86cf011311c47b7405b811237140158f5500663dd402d837fa27a09d203fc0331eea189c03f408580b2021202dcf83115a1eec0158f5500663dd42fd805b0ca618943118f631efa1ba4209405b8f7600cc7ba86c900b63d8c2098f7d0d9e0dfa209c02b1eaa02246e2802f00663dd42098e691c320dfe7778f6e80b71eec0158f5501123714017805b01050226044825f84563cea108c2c926350226044808f846a3cd2044c0331eea02247b18211101608ec7a3808f00a90846015837f1ea902260158f55007600cc7ba85fb04763d1c044885d10c645bc40881ff0676430a044cfcb0a4200cc7ba802b1eaa08ec7a3803b0c4e022440590bb227a22ac6428ae92446120c7b786c909dd02260198f752186023c17e8ee1030617e2019c03304be00ac7aa808904221eec1bfd13d1f4508461168f3b00b200ac7aa8089027300bc041408980563d5421b84471ede1bf41bf402b8a2e00aa02ad4d11dc100ae02a8f470056268c7ba405580563dd4044808504663cd402a823b1b8a0844715813900b23a7c06091dd10090dfe7778f82842308cc79a802b1eea015411d8dc500b217f474f85151f0203043fe916f217622b4108865305061b247c183f3279a03743688f6f0b9220c202ac2331e6a015412cc23b1b89015621b802b1eea082c02c844308963d8c7b78055001600249b982590ffa42ec108828301b20dfa12cce9f018204e628a8f8080ab33946738c6f01ba015412a82611c56084c25285d527ee462c28782e70865015663780dd00563dd474f80370416339467387d30ffa200485d88b504220a0c09c8f7d06fe17dc02a848303f7175421041398dd618fc36092270bae14dc4c440898c4e02161148f3a80ff42cc79d4055889e) (q (ReplayFast.packedGroup 6 0xe0492c43fb848e09621fcc3f911f61d3436c8933092623d41fd87ac892724cc3e285890926240c3e4c5ab050d1f162c4849312661f140ee88b3134227249ac853b13b51f1693d891c8db30fe449987c50e9a23ec3e4894b0c4a240c31287cf0db20ddc4a184d90fbf530c95f46d98c4a1f3c49585870db11f3e48181d311e91f264a587c50e9a23ec48e87c909aa152c49147c98f9212bc2dd889f0f6a509c48947c983ba23d23e2c8fb07f215348428a068f5b240c3a7d35306e606ba31ec3970c7917be469882f0bdd12be27e859f0a961ca49f9811f1c5e12bc28f4387870e265236cc3ff07fa064c73b46258b563cfc1e99129265e159e00781c487f70fec2c4891d0752124c0d788f48a0b474489a449387fe0ff40c981d31ced0426282814d02121f221fdc58907f50fe647d83f90926252c2b385890c31159e2b393150f9d17961ec82db0381124e1fc93150925016e10b805a89270fe40b1874f0db10fe61fc856712e218642c389670b1225ec29087c512be0ddc4bb86ed0e6e1aa431243fb87fe0ff40c981d51ced0fe62f283f90926260c1fd86190bd6220c474882689270fe4290881287f3124c1fc874f123916c62c4852b8f5a449a1fcc3a923de049409683f910a6240a1fcc32700ea01a41fc83fb0b6205ac29545b187f20fec28b8dda8a57145c7a544938bca20cc1fd83ff0a56220c44b87df03ba16c448e83fb07fe14ac44188e909260ddc27a8942892724ac89480a3265e0edc2d283fb07fe14ac440886907f20ff42c384930d7b19cc35e45b18fee16c42d947f78b12252a2d8c5b10c311f7e2f288330fee0fec1ff852b1106225c2db858910b2252c48183b707f60ffc2958883112e16dc2c385bb10fe231c44487df10ba279445989c909b227b49e788638e2a1b1e39b86c690bb22cc99780f502f20cd4a56878909b20d1c4eb48598bca0fec1ff852b1106225c24d85b6906714844198813130520ce1fd83ff0a56220c4748619104f161c2c48987132e0ddc27a89928fef0fec1ff852b11121fdc0e993f4904706a48b445e587fe0fec41188e911061792411c7370ace1e041e083cb13d6271c156910914111f3e3a789ea850f0ea41e9828682bf0bbc0af474d8ace24ea18ec3d3063a22e2396c2471045186630c836d0e9918961ff83fb07fa131c44285288acf15242aa88270ace0ea431289ef262a22cc4b689d1068e1d64503871b248a277c5e6878d14060abc32889991379189641385670e5a4c54459862507fe0fec39b874d0a520f3443f8951133a231c1a3930a8c4b18943acc78b2655189631289b68acf1cb42b38549131618944be472d8ace1cb441346c7868e1d6a2f7c8e91149159e41385ef0f9e159c0c883fb0c321b1c32089a68d8f1f3c2f787590d8e21623acc1910b221862363c5ef0f9e1cdc2a4855507fe0fec3c5885506ee1c5442e93110e9200147728529111221fc41988c70eb226cc4f0848f0d8e275a3acc6510eb1217639b83ff07f614a444488830fee23a488489b312ee20861e6882090b31f3c0c883fb136e190430c4821839615ba2f7c7cf0322152445b81250bde16442ab806512951f3e2a489328acf06442c787cf0ace208430c885d0322163c42c87ce90bb15242aa89ef0b1e06441ff83fb07fa26ac4148871099e132406682a5138920862a4861913791f3e2a487cf0c32279a2b3c58f032215241ff83fd10b218644d5855712da159c0e5882090b3163c0c88549116e04942f78932909f169c3c684e90b9520c698384c127e1209e3e7891c90431fac5b445ef87fe0fec2f748138e9e262a408c7291145201600085828fab489c8ad85d5001210823e9c3b30fd202bc1f480b307dd1f3e2a4874f126507c617e81f08f8f1d2400247c58e9e25b23ddc04300de02423cfc6730e2a26523cdc4d3098d1dee42194268ecb16641d987e9001e0fa23a7c3c10e9907c63a481f08e9b0ffc1fd87371b9a4a6a3a3c3c1072e1cce1a492d907c517be2f788810a551cb61ee88fa8de316a42cc85ca830b1e2c1d583d3116e0fd40c2854f00c91bae33989948dd31aa443946e1869217c236cc95f210a260a368c39726d11b3e33991ac8d9b23b496246a78cf64e62338c39724fa1d4c9b446418c4617aa30cc3ff07f60ff441486188c4b0ffc1fd87370a52188e44188e92589186644085e48bfb0e948eb45f985b607222f9c2c312c917be1fe83ff105117ae2af85e58e6e14a22eec6d911764c1a2e6c33f06820cec58845c18b520bbc0e2458187260f8229dc5891c8d0dfe01d837e8a3b0dac12d85c08a1f0edca3d44658726524a22cc025024602bca23444f876606c21bec37d21fd02164248875108642541e085890d9a0212226c12f11b9003e007853a8827003c22643ef801e19021f6c00f0b010fae00785f2850f003c14343dd801e1862008c00f00210c9e007832685a7003c1694319801e0c62187c00f061d0c0e007830285df003c1774143801e050a16dc00f05b509de007827682a7003c0a9424b801e092a112c00f0449081600782048353003c0d44135801e04d2070c00f01c1037e00780de804b003c012437f9f4618247cc437b80c649a2191ca9b146a0734525431d8ad20712182c6b7104106de0db8a0e85e30e44a4942858b12135492b4259879642ba0f9c5710a3d07c639e800483df) (ReplayFast.packedGroup 6 0xe444778a830f6a4cc483f8a1e87ff0214526813d156e03dc0328a37090e0f64539804d153a4a744198a6080cb01941ff8a1e80cb0214526813d156e03dc0268a9d072a019455c922f15221aa419f90f487ff0214526813d156e03dc0268a9d072a019455c834921f10c661e0908f18a901960428a4d027a2adc07b804d153a16a43c3806514e60f6418c8a1f245e48dc8a48a90863303dc09e8ab7253a29843c38085149a013454e83950782165c3708349108e275487a87af155e1a94274868f0ee61c0438a875e80cb03dc09e8ab7253a29840428a4d009a20cc54e404d8b520f4c1d5878b009a019207bcabb010a293409e8ab701ee28dc1ee8a9d072e16641ff8a1f063229841d987e907d202cc05783ef07da29cc1eb8a91067a217218cc3ff143e0214526813d156e03dc51b83dd153a16a44198a7307b21a8417280d106310ffe0428a4d027a2adc07b8a3707ba2a7425b8aba86330214526813d156e03dc51b859906322a0c1ee8a9d07822aec48588452142208c9708aaf016a170420e40f795760ffc54e83a30f8a03dc530813d156e02145268293152248bc50f87ef01ee29842e88a83075a0e8c85286b711ce43d419a833d10f20b0c54840f7827a2adc0428a4d01ee287c25bd22f083b0a4c54840f787f216441e083a3032224bc2e882930dc20d2442188371a7a17a487a87190e2e19e428e80f70d6a4f421ffcabb027a2adc1ff841d054a29ca20ec085149a0f4c1598ab90d5216a461883a30506429436191d11f66239c7bf809f21424e646af8673155e16542e484b687ff2aec5308085149a04f455b8969155e0ffc55c86a92226135c2aa8aa687ff165427484e2827b10743d6813d07fe209c530484986925242413ca9d157216bc3e78587296a2aba1ffc13d153a1eb455c83ff109221d44c043ff87260f7c1ff8a90827b1eb455c813d083a021452684d90b4a22e407a9363076e22cc98a91f71506287c1a385bb1126225c84a87dd214a05e453987e7824a17923d6c13d083a209c54e88590f5a161c55787e71ad6287c54182a706920e44539885d8d6e43d23d6c41d027a216441387ad1539216609e841d104e2a745308833055629ca419c3c107264a42413c085149a1f5e3c481be883b107455d47ad8fde1ddc3d6441d8b1204f4459852b15050ffe0428a4d27ba0f9c1de8349068a29cc50f93fb150504f6144813d15721aa43e784d923122a741e583fd855229ca09ec3fd027a0a2451b8789153a16dc1e08395010a2934449889f212a1ed475392cd07c61b84a138a910e5e0cd450f91c315050ff655d8a37027a16bc3c983ff1126225484a87e321423a9c9c38f8721d62a4407a871507f904f609e841d15760ba455782890fae2ae45ec8893212a315453987cf054a2a723f7c2a714e51f5e20e8abb027a16748a0477789a21adca44441d8512107455c87c314e61ddc54e87cf89b21aa4a444777854a04f220ec7cf056604f609e8a9d0782298451b839f0512465209eca61027a1f5c55d83ab0eee19cc1bb8ab90512107209eca61027a28da3ebc7c314e61f2c55c82ad0f9f49ec54e47cb89b2463a3e1c28911b51eb68448aae815b1f8c85080ac8e9b0f2426c80cd22390216042803914e502b61fc83a30b224e1c0d28d5f01c600c4056430b879a064c84c9095061618aa17cc3a5058621e430c42c585860d3c3e54293872e3b4209ecaaf017e49c2074d3f5027a4fc2042c085055203a20fac2ab0f2d03a65418a9d072242441558ab8810b0f340748197075e021455b85992666287c1628abb0ec24e3c54883d50586486c935838d14c20914126874d153a19d41a483931086211414990f50d72425489c80c50d4a04943c0872f2202088c110830f040a0c0c33982f903ea4ffa3a6c78b27510b169998a1f079a1c1c54e93c7072e083c42188451522426484a90a107aa0b0c9fa8781024a1cbc19982211c5e0b142498aaf25c2357c3a68a608e0f047c790408581d2021455d82a905561a062d78797091d02163408ab90e0e2a7404293c68e0f0a9453083a11aaa318c46a90a1155e426430c85a31522432c8d08a1e8d030f341568a9d26da4f1c42185eda132425448a93f081d328dc3e78a61073e1f5c55b80e9157617b455c868121222a72340c3b107a21e2c3d683f48bdb03a455d83b10f9e29841e682ad0f0e48e43f740e98f9e2984167892f01d22a741569313157103a61fc8591073e0f340c993dd0bda4bfc42186810cf2147484c90950c564fd43c0878301d20c2c38386290f851f5e51b87d70fee2ae2409cd0d17b11fde2c590628fdf2abc8728a9c8faf28dc2c587cf14c20e7c15688a715391f3e1528a9d072a0a9c3e2d09115711eb61ad834d143e4e3c548474d854e2ae209ec3f90e360174a0590eb23ca237c07181010f6604f41c492670fad18663f788e7114a4fd4281c72f024a12a21ffc5910b6d0ff61fb8a8287f31d341fc858b0a060ffc1fe81911ced140e1fc874d03b6247428183d30a0618643d6935312651eb630c874d07fe0ff41fc935f11ce3a9c28181d912b64d644b6461987f21d342c586188a070fe43a681cf12050b1e28182c68db307348cf456781fa0d1c86d44b187a616ac2b38f3e839316ac0a981c880b74f7402d8842892702c405a8024870316ac27e859f032e070c85184b102a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438403481c2829b16ac1ec90a3038a053416d41878a7628ba059c0b30b5e061c227c2af16a1061e059818722b20a94a2b44159166290a140c5af0829061e45980b305020f0c8448381030e113c26f845994a2074c511444f816642241c0858703be1a3452843c39482074c509418781660a04844838109a202cc0c3832b05020b8484483810b0e077c92b8a52870328740e98a4a85c328540e98a4285034c540c342498b5e137c36541df8792033425b41ab8f3e34ba0c3c3b30166046e0d79456816706642d593590aa60ecc844818707b2092485181c501a21d7c0a980b3023606ac227804b0ada0a041c682a70bce077a0c3c553070216ac31283d3038a053479f8c070b5e0b840c383c285c30f4c9bd83b301b247440058459264d061e2d583d3038a05349bd81990236061c8e89133264e15b417043c3a51652b21c0c7ab0aa60f0c0ee8a1307020ef484484e314390f0e1c080c514da4d6454583c32112234a1c0c8af0701234e53684b7153522f603a80248f571d3c2a9476398aa137c7c54019876600622a9c55307b24d4c2d782a51645154e15785528ba71eac2e94553a6c24d5406293590aa628ac5188a2f067e3a9c47787b50ec60ac451d47638d561d8c46b4553a6c2076c9ac8a8b1d4e23b443a82890aa616cc45dc4d528d922c626a85b2851f1adc14790a4915b059c756466d892e13c2076c01b01da19b2455c6a9167922a63c38e2c853344041118298914f0884880489b87b2121a0fcc0b3004907de0fb81f90f49001e90f800690ef1e5c43b474b8f2e3dc218fc58b0b0e2dea087c31f0e221d2a050c3d904920ecc087825f0bca0b6c0a180a12145097e0a0810504bd1dee84c877a911717648b8488986e64742087c3b3021d2216909889a90e3124c89a47a58f4a21c243dc5890b7244dc97047d38e722f5a3b1c36704b10b2e3b182ca885f16643e943f987f210ba403c3f9100d001e1fc80068f530fe43d4487187f221ea432c3f92505174e1fc85d2907b0fe441e47a587f21e9242cc0c5024a49d240dc3b308a51dce9e488d48de33ec40ac46bd8ca21d722f4c5c91ead10761d7845287fb1a4c05b917a86130b2416d42f98d6a1df431784c685d70b6c92940b5816a208a0f6c3a103d90b7e89a884d23ee02c417785e4851b0d1c4654201869a0be20dfc8930b7504e609c8773037e013454e83c104024a7455c828d245e2a4419f90b511de1ed41f08395072228dc9988a82851b1dcc09c81bf009a2a74100929d15720ed40328a1f03ae28dc99784872736114c1ec8a910e920bac539833d0e721aac2f442018ee604e40df804d153a0f045308393040248bc5488739067e4ca2100c7730272013454e8065143e075c51b87c52162121a0dfc139156e06fc20e8a9c837f0abc55b813900ca06fc1008a9d03b628dc9988a83068a04e40328201153a076c51b932f01ea4cc45418a6107260f041f08843108a425441592cd0e5e0a3438a933f28022ae2146c3930ee624d416f8a91057205141eb83570659080653081390ee60ff43c48ab9055229cc10082470d560f2c12c80c526ae2a4419d89b1150619cc9f9420194c20a34541839902720ff43c48ab907e61dcc53986ab1a4a0802146c13907fa1e241f98a6102724cc451b839f03222ae43b982a914e6091c3558c550796171c12c88eb018a207c9ab828d15221d2418485e98d863fda1fec77302720f4c1d583ef86be0fd20dfcab700ca287c0ee8a9d14c20fbc541839905522adc0328a1f03ba2a7409c81d9146e06fc3c48ab92252028c2d283b7265e29cc35e881487df2adc0328a1f03b221620dfc139037e1dca09cc3fd027221943c841398bd22adc1fe8a9d00ca04e451b81d7103504e64328ab907fa2a7455d85e9156e0e5c09c8773076616643f486f121120fa405980af099a2abc1f791910d5629ca432c2b1027117a61fe8a9d0bd204e21fec2af02732aec5308139153a0ff455c87910ee619f433c8ab70b524b8c99a84cd16522aba33cc4d925b90ff654e8a6107fa2adc33c881b8aae287a33cc3c107420d241f08843212a1e0c15586b714e50ff654e8a6100ca07742c481db143e28dc1e08679150602e638d80b88273298455d8773056a2ae409c8c3107ba031451b90d711aa206c08c83fc8273298455d82b5157219f41d08ab70d5204e2413c0a91c991dce3b98a4d00ca219454e81d5104d219643293150ee521963b98a4d00ca28dc0e788278aae2ada3b9ca4d00ca287c0e881cb03a62a7451b8ab7104e2aec3c588650ee62a42432c78b07522f32413ca4d143e209c55c806503a62adc0e88a9d039628dc23080a310ca2a0c43882af14c121c61ce867d102a0ff2432ca4d143e01940e58859916628da423c4a9293615aa413c06503a22a7415682b314e629843f9c0cd0fdf1adc1fd47c58f0e4caa229c59908a60fa402287ad87ae170404b90fc8ee7056c095874925e11d7e997800f22511a866d784908cf33b9c10a8aae8bd301940ee8a1f03b6456451b44e3818a12de35b84d12221107603281dd143e076c8428a3687ff42942688f8a8657169475142018d56091c2e38259057603149ab8a90827b11e48cf80cd0d6e1fca07bc4e126c902161d6820105860caa032c085149a04f455b80f7009a2a740328a37090e0f5c1ec8a9114e60ffc55c831918aa) (ReplayFast.packedGroup 6 0x224c352872f018a42649fa8125133a04d4449909927ea049444f87b5212a1cbc4bd89ff12f904d61db85a5219209340cb83d522020b2c111933f044a094409a497ba83225ea4cec89f0f6a22543f18a1116d227fc56646718422161c46983cd0b7212ac4ce8895113e42843da867113fe2bf2406c1a9101926865c68683177924a64d7892908b2074c1088a3f0cfe137c0998587233216cc5298895225221a44d049bf842e090a4dec6a906b924a64d785af125226ee154800693730f049ee49b7a9322a8a4dac2ad28ad26ce1ea91d69363289c0548a3e935f0aac00349ad855a001a4d5c393170926a632a8b8e8f530e4c5a2435d818a0d720f6c6ad03d912de25b8ae7039e2b4225bc1d903a62d3a003c4b70f52001c1c08a1d0b5607641438a34932f033412c44b7896e265c3d480070786284c4c5821113322954312919914f1210695f8841092126969618d549343028c24844b7800e12dc4d289970f52084450889a108b1269600384b71349269e2c39250934b1ea40e98997042211644d1ca3f1343137c20c499983b228aa4cbc2b5000d03fe5128a1701fe28424c9c58707fd1df67c5877c9317137c53b49878d6e3daa26dc4db155925ce1e594488f531ea453880070f52236c2c58511146a189401c8a4a92ab1aac8b1487b93222d3a3d4c4d112aa261c3d4887b14f125564c3821114a9254e56092e114c912de79f80c5096d25163548b0a925b2bec9708b42924719ec33f8b8e92070434090802491874afc5a34849868e486241bca3b16d229923d4c4d10b5e1ea441b92e522f21ea47b848378422161c2dc88950fc6261c403c97314551eee3548a768f5316bc003878909e21b0c2dd861b0dd7389c53b46df87962b7235cc4df1445159e0b4892c896f0f2c25b44fb878e4a3a0c0c1d50301018e03184fa86bb134493f42ed8736159a171c2ed05c500661ae80188d23077442445fd879e17f22e0c3d70b8107c629081f08d13074c39f463183ba1b7a30bc2110271115622a87ba871707541c545e3872a20da2dac3bf0d7113ee318880688170d04a18413b83a61a2201bc03702750c1e0ed894485e30ed4348877884cb25845a741f98e2a1bac13241df8b12248a014c3490c2d001e014800703be077450e41df80520844003899714e104a62c583950f3903fe7ca92e081670e8c8be8894800f11fc003402989a2001e0ef85b50052001c0fc890301fe04a41df80b324f6264c5e142c18cf64b02094cb97173221ec0598b8281ff2c348cb8adc800f001c4cc8028800f001c01485b503be2c1c2c382f1095e2bfa003c52103be16d401480ff10920efc5838955158e161c46185b912a6224c44a889f21321f8c3da81b9210651f446080e300ba0c1c01880a7000d03fe01485b503f2077c4248adc805316d40ef8bdb00522f7443d85e2805316d458181f917260f340ef8bdb0b0e16e444990990372049c09488970fba225425591890c521fb44e185210e62262c5e8834710d2064c2c3847901921abc41482c109f61ea441e80ff081605ec01480c2931716d40ef8bdb131612bc5ae498b8b0e16e444a87e316d2178e0598bbe8b6b16d40ef884903f2077c2f1858700722e9a2f1c1df0bc516d64c581f903be00e42da8ae6933f2ffc9708bc8933b2c94596887b15e9266e2dd8893112a42543f1899b26b62ff24cdcea729422daa4c9c3930cd70d2433541f983f2077c059899313362124583499b83be265e4198a5e9327077c0fc80b31326161c4cb81f91333077c424499788ca2bba4c9c1f903be16d23bbc3bd27b916d62c3877683f32a6c2c381df0b6a224c84a935903f1262e5818b2503be261e2c385e38796178a4c1c39311ad077ea2b81df03ba4d642d58a13142e287419f83bd0e7212dc85280c511d223bc0e1882f0f6a049488341df93064d640ef81d317262e9c2c386cb87961adc9f641df964a2c0c0ef8ae283f307e4365498395162a6c4bfc587031525f639c8b1692f73a9c57949778e72230a4b9cb6914a925c64b881dd15362a8c8cc8a5a92e328945089199143911fe2688a9a84a311fc12840478412012c023880c92db00e4515496794f24c745344965a63a294a4a8c3c712a1257e35b8a6a92b70f3c91e4951879629aa0c4c6ab031122b64568efa92971d4482f4949879e0b2a4a1c5692491084615780b2829f053c1084941a7be16ac35181c48037006c006942f039124f69ef83d30b5606640e282d3013e14d249dc5d51cd924e60cd9160926b02ec9b849338b12161c59d49038b12161c5f2471392063dda059c2b101661c4c497c54b125716bc387942892531e5c2d784f111fa3dc2491c3970f3924762628f64923711e426884c8922f0d141e0879c922b1364543491389aa2922488c4d51465243e26a8a7e921b4d6450b49098b12162c5bb490388763d92480c043239123f626c84d1156523ee8cf8a6c91f3134455a48f7a8aa286247ac34928a523ce26f8a9a87670ecc1f445cd91ea173447948f58b9a0d241a28b0e91e72c5c1a38be891cb42d454548d389a228723d5c3cd0af6291a3cfc2c306651d7e2bd94b114d91b7e1e0890a85c7021c17146cb8f061adc7538bd48d1b1b7c4bc933d1ffd17e61e081f9879625fa0a4c3d90bf1007e0a4801e815f02bc0fc45e780de50aa2a9cc25132a1a443cb44e38122)) (q (ReplayFast.packedGroup 6 0x304c5fb82ad263a350c5f14065814a0c2c03281dd026a162c18f946f0782055ca4086250e65055e0ee912516cd04d603281dd014a0c2c09a840116f504d603280ff83ba2582032c0a500ca162c15a8b7080cb029407f8065044a0c2c09a848f0dea4fca09ac135044a2a6c2db8893212a06641e983a504ca2df461c87372682055c5b68b5f0e2a0b0c1a683f705e64b449fc810d05c6093401242658b6e2254449909521421f8c39b929b06c6068c07a8ab51f0e1c541fb87c6844b04d42db88950fc60892032c30b014a2dec0ec806481ff140c05284b701fe162c5e78b4e81ff0a1c28180a5096e03fc62e8264850f140c05284b728de099441b813b050d20de05284b728de03fc1d28837107a256a132c13b04c920f616185b7112a16bc3c983a5069a21e409d8bba906f04ec5a740ff8b6e224c84c82cd01fd140e18580a5096e0c7c5bd8c09061602945db83cd26b6264425d900b180a140c5fb481981fa4f62409c7f511da4f923d1c4f119a11d7e1a68e728be70b0c1a793da874f04c40968a4486db0d1c53e428d849a26ca059c7a310790296052830b0272161c0ee8400814b0db405282e1014a0c2c09c80b306da161c09d8a470dae2a2c1eb81970e6e0a3455187610b4a0edc894850f2192070423f80990efa264c01586a5054229b21b6c0b30b0e02942d78b230b6e22543f1824994b62da451840b38166161c18580a502720924170c8b314f9092639b85af068e0a3455185530e2a1d6c23f92c881670c2c05281390b0e16bc59185b71126425461c88950fc6497c059819914622a2c62083d70e6e29f486a875e8167161c09c813b148d029605280b30b4a1d842c3830b02720ea40cb836d0be644a428790c901320e9c17083d310a623f47cf802b049216cc15088930d4a500a170c587061604e409d83a7225216941d490c90132028c3b0819714a228fc26f867f134e23b440c8c39148a17f440982e08e1b1e2438645f3861604e4059836d0b4a1d841d48197074e17cc1e988b92252143c86488fd27ee523c4298099049214640ae802b132a0a843f6ce5322b917ce1858587027204ec05985b7074e224c84a886f112a1fb452843a78f124caa1b6c30b02720cac47e82a50493161c2d9889310de425444a899306da29da059c30b027217cc1d38587049216cc4498895212a21bc85080b2874f0ab4185813909a20e9a414c893112a42548508c3914b24b8454b43a78b0e0e9c2d945f3916617ca403c741259517ce1598587049216cc1528893212a17cc53c8c55158117ce44a90a1112642548528a77284629a2202c73711950e9e44a90a11126425447292e126822952059c36d12a5029642080a509a207642c385b31126225484a886f26822664156887a814b134442080a50b0e16dc4499095112a1f8c43780b306da20da059c5870b6e22543f18691055a201a052c8410566029426f8a3b0d0e224c84a82a50165029615985870b66224c84a80a503b228ec62a82a51331029642082b3014a161c15285b31126425461c88950fc60e9c4a6925d01661014534834d1052068c07a87290be502ce9a08a76814b0acc05284df158228ec0ec80b2814b0acc42085870b66224c44a909510de02940ec887b86da28ea052c8410b0e16cc449909518720acc05282a50b0e0e9e54a840514d5029642082b3074e0a942c385b31126425444a894d21422394052887a929b28ec2028a2a91cb4d0453c487ba682259a420c30b027120a61b1929a90270e64845929a8fdb137c1b6c4790d52442485484c70a460db4414474b8e6e0a3235ccc390d71015e3a4805682770f3409d46b9a6822e42059c0b30d0d1a4639b94b08a3b0f2409d430b800e1a4450e417f878250dc1cb817f061614749cc46918b5e26ec34881dd0d72204c3f69129129a3bb447e874a8fdb1a4400387ec90271a4435c80070fda4cbc28c933e8fdb077493d8ab48f3b077433546b9800e28d40038691026a2582348c9bb000e2a6a2b3c3950b160efc2db879d0ace402a312c393072a2d62132c265174d12ae07a872907ed03a687588d5213203a2232c81d11290a1e9ad8ba2844b28d46208a80826b076451a40ff90f62e7a003c28711a604d414380ff0b56001c1ec90a3018a4d6423c8a1714461aa41e3887281ff04d42d58007044a4d64108828707b2428c232850f01fd11962d782ad164508962c386b908ca1ae41128211050e161c4bb8af2850f13443488286853f0e4c1c88a56850f134409a8007053e05349ac85ab042212ac9b1828712e112ae0ec85870ce10a7e3f688fd026a1fb4420829f0c4a161c55085b91126425443788e5137a0dc214fc8410fda04d42c38007053e26ec518881315410a7e3b0821114ca296c2dc8893112a42543f184ab053e42d452c429f83320dc40aa85fd053e0c5a494c4f120a921063f685af0f1e3bca3f6c4d10d73161c11281350d72001c3f6862503162a2a3f6c2110b0e16e444a90a1055a062c4cf46b9842208940038587055a266a338c18b145d12ae5148c4114ad08969ac8135826a24a450741358956089409a8929042228440998a23225219fc05188408957089449482111422288c4d28a24844b04d44da8006826b04d449486b9125204d42c385b91126425495f8a22826b24a44d686710422001c46983cd0b0e16e48c484ab0fda) (q (ReplayFast.packedGroup 6 0x20de9ef91fa81af035c0ed883714522166108813903b60f6c9b082890d6e1cdc3be883d8ab2244241bc1db07b64d8440cc2470d6e01fc12c943f145d035e93d8289077a28f40ed80d6902716bc2ae48078b16035a3edc1dd142909a61cc81a705ae09a23adc71b0eb6231c464887f21424fa23e3c3c925311ad635786b510c91f161ba8e7081e70dd407947c180f205623acc33f0eb11ede1d8923e8ba70e6412385d28eb31ce4370473b848e1cdc498472186ea1cea083c2c9020e4a7a370d3cb11811b7e06287ee884f3a44370438181fa05e41c084268ccb25643c04645879a04dc3a091f327c90e061c087da8c270ec49d1401f8e5e007a163c721058d011e1db85a525ce011a2edc7371f9e4d022e9c6b7243916162ed898286230f2c2e941eb878250f20f4c1e903d618aa00bca210622005a209cc310ec20ab42cb893c8623152450e86130f1a191409c8413116e0acc2aa8301017e16141888a1a8827184c1598a0f079a104c09c80b91421104e209804d1449104e32286130f1a164c51282ad07564a7406d80bf0b0a04e41358a130e6e1adc70e84131c35191630982ad07ba04e445986df0566199432246df8c264bdc5124665879a1b7a309ca1d1446184c3ac8a250272283439b86648eb3184c512858d11660f7409c8a0f142a1c7e38d839d0041199635390e711a9184e50e804d0f16288c30982a50d52036c361826b1d25184e3ac88550e3e30a4309878b1ca61a7405f85850e8a19947268e4b0e6e22aa399c73720c1035635b80d48e5b165c3c585ca8d6303d482943658e6e0d92322d0750c89005e00b8a188623109471c40b992de4a6a00bc3111442005c50e80b905a20f0494d88e721424b841588a10817302e42d486b1144a1e1c94e92170a9202fc2c2813f0272109439b8e39229e3932358c8b30a9204e43e294bd162902e60c788b307821f14512858d01722852322c58d25c2449c57843678d6e033439643658e722c72188ca1d143228843228a230e660c4435883d914250c462698733077a1aac148831107ae285a188d0fd018a4442148c33f272223bc3da88eb103e23a4417873911ae0d9c1b2829110b20c42358c6b121f91cce50c8a1d141e288c26983bf0d5211e443982a304d51ac626980c5078242aa322ca1d1446286499b8a108ba71aac23c84d301a9132e35b8996876b4bb41c883450f810c1635885d281ab03344394017802e035415980d51442005c1568a1d0f1a0c141da4429927a01321f3d35900990c161ee8a0f060a00e45774305860a284a1e8c737167d035600b82b101a90b462a4813881ab005c15580d484ff19cc7054267a886415a06aca21002e09fc5098a1901aa099c50840d594220f442c28247077a289450685970f0e163c06a89d50ce60b4489f83b114290f463e28a2484ff2c9457b8833160d099e2c684ca845335e43558812802f288400b827f144608a41528266845308a451142678f16099a114ca1d0b2e0eac3c58c2910aa184c34e86650cd20ed413383d107ea429c11482a084ff005c13f83e716560f0457d8b390852439456b442987ce2bec2148b0b10662caa214c3e71656226c5758429213242549fa93f1260e229409280c50d4a1cbc39c9419163d10a61e0943715f50f9e15b8a190852226c1f3910315b50f9e1e089fd27ba509c1f38af1067e0b1457946258b1e51f2214d09122060e5456243b58b0a501213fca230546005c50c83b50c4a09fc5098a0f08a6285c214939084ff189450986c5066a0d1413f8a148c4b42441ca8a0c885323bc19f94ae84cf1b0c9c240179442287400b8429144a099c57d892d12d2235456b909507ba2bac96285491679099e51284290d3e19ec312846101460aa450883a125c2237440b82671425189633d80bf1c52161650680a9142110a650e8a23085216141ee8a0e8b0b28941528a13141a0e8ca254429854a28942148a1328960e74281c8b3142910a62148a0c87f3038c1fc44cb877a191200bc01716722cec9f38b24802f288c5128017143112de85c88d4893748a45904429a57e443c3534427903231021c0c55f0f6d0c7e39e88ca84cb109c21487a482af0f1c3a081570abe12ea032c0a500ca0c7c0ee8a9a844b0894884406584ca0f4c03280a510822acc47e87370d5244243be88e911d615842af88830f6214b42658125018a070218fc84100ca0294559873709b20a1ea61910884cb21040528381014a2f3c5254225a62e23b209dc4d9026b1aa42d6406580ca04ec1128065027604d418581390f4222cc3eb80a517de1cdc1a38265119e21d423f85ba826b019409d81350616029409c8585063e0a1c25b85f3179e126c0988ba2896f2f3c8928b9e863f0edc3c492f4850f2f3c5d34157987204c4403413b826a162405280650616304c459815717f104d609a80650276089605281dd044a1f5c54d4225814a0e0209dc065026a04ec2008840827702941858225027216dc4499095187204ec3eb85f317f904ee2db8893212a04ec5d39341055a2e5a112c0a5061608942db88970f5e029418581390fae2fbc39b834704cb1d6c38a933e844b0edc2d28139027616dc5d38b9f112e1e243d788630ee904d609a80a506160892126c7b50c6108960ee840124f6304a09ac1351166019209ac0a5026a2a0405281578e962ad209ac30b1812) (ReplayFast.packedGroup 6 0x31c4b7c54d0615216657e856716b5031e03f80c7127a21641e2807f018e25ba4b8c5890b162d4a4b7ca4712ce22cc456c3bd025222b24b3c68f27e525560328b3c929b2b0c56d90d715d9031ea2b8ee71be902b62c583c920164d142db805d018e225485090d7015924f601c83c492630f2431948ad8caa2d4a3a7c4d914a10f165348115822a01fc456874f0789235e2c48d5509c249523a7d3150fb10f1603f874f148216241e286171187215c2db43c580fe04543a788ad14aa29041ad83a511860e840c985890b6e22543f190a110f206943b682b90586096c53583c51049230e98a8a2a915b045403f88ad14da07540ed857d168d22b63a7927b14d90fe602e83f90345216630b82b68e9f045403f874f14f11f6652081cf14551d3e3a78a41039e4cc4515474f94f2153427f84008d77425446143c386ee019208aca6900fe0f0c08a46879f164b122f0c34d0f790f0e1e18a411166284c2f082890b6d17861e68893213242548d0878127ea1cbc09284a914d507b62c38862822b01fc08a4135876248e208ac11514da290402a8a78822b1d3c53641119f1630e203fc11100fe04d453481ed14da0f4c98685af275a17842c583d3261a1d843c4811514ee29ac53884df0315178635d8a2a83db29b41e9930d0b5e4eb41bb876103da162c08a8a6b031612ae26c8a76822b0e941618d7d26ae1f6408a942f10b107b67738a2a826b044453481ed115a0444255830b00ca2c1c5848b0b0b0e262c09a44ab94260e942559089133228ac14486870bc22254161834d10f2204453c44ab874a2954459899914560a24343839f0bc22254161834d0fc621e40d184ab14f122b608881ed14d222b40328a12915b0ddc53c8a13116616244cc85b7112a42843f18a2b270e3e1c07a871507ee17869ad8a6a83db044403f8a6c82eb1784a074111822205d403f82af14f905d608888ad150e07b403f8a7d180e04e452b824702ea1aac4748259110603149ab885314f604943a08f330ab229fa456c1ed022201fc53e8c070272295c1e59315051228b439b934111ce23b43f190a110ea16cc4568a8906ee1e241d58a81017e4e2c054898d1c9922b652b8a2d073e0a24603813901724e644568a810ce61c542bc890e83db04440f688d71146185c14486909223162c43148d7942a1b3e844806483db044436781ed11460f2c1448955150d07b60f683b70d9e044403f8a5714fa2a1c0ba82470fb61aac474813904b2220c39b84d90d9603142af92d510a507b608886cf14ae2a240f68a868d9f044436788a30f851b3e088807f0d9e1f5c53e46cf822201fc53e83d307521f6c09c8a1514ae2a241e5806525360e842c4913511ce474485085730d961db426686cf121d234e39b8d26915b52947c38b5482eb3154543416f915a05d40b78e9691574f7c82b415f82be4d9c42948a3942a0764516487b9b6e37640b48daa90db04847394859813a00922bdc4d516dd04462bd807f022221642c582b5180e04e49a0886591da21d42d985590e1d2166088858b10b2084443248598222162c42c886582724d0447688751162156454c485994b60f2c35b90a511d6207c9aa87d3818a4842088c7d3022120de43a886d212616ca3e9c6bb07a64c346038139106e1e249a088ed10ea156438787d2906f0f4c98685af27591aee1e990cb0ad2474a088ca3126623b9c60583cb0222084409c847f0d631cdc7d5411182221aec2b490c126623b9c9758c0b08fe20dc9aa81390b66224c44a9095214230e44cf8bfc8af715ec03f88590d6221940328377116628ec62a88ed10ea13643e9486594321ac42d7887300c91ac635888b314611ac63588859916628323edc4b113751f661e9834d28ca4d3a358c8b30d620acc03283d3214a239c47690a110ea1f4c2668911147a0a2451483a10eda19cc42c46b18b5e1e3c35847d3851216ca258c5a3117212c40d846b187a6452a2bcc59b0fb2105c8bd85790d62147a2bdc07f0b161f6c2bd858b033e0f2c35b90a511da21d48b181d926c20ddc3e9457b8b1615ec3edc06511a61b2a2bdc58b0fb61adc85288e711da428443a857b144a28641d1876d07a619cc2d984cd09aa286c42cd17b082e250c8e8457b879615ea3edc58b07961adc85288ed10ea15ec3e9c6ed0b6515ee2c581d922c503c61fb80f08a271aac33f92b488031d243e9800487a32da457c40d78b42035a0a3d27b07a252c2094c1db100d035e39493f309fa09748a1407f80fe29a403f80d70e9e4cc41448a2b03b604a4200813882534cc451581db05120f040a3857b02524d6c39783350a2629aa3a7c3b107b616bc509886500c9035e03f8a7924f6076c4598a2a80ff01fc06b874f210a42944768875051228b40ed85b68e9f28541a480650fb620cc52b86171156228a03fc0d710b2076c3ed8a2d0e9e04e403f915914ad01fe06b824700fe1cdc53d943f1261216606b8819a4f62a2206bc0d710f64cc440c885911ad22ae38a85da903321ec99888ab03b6206451448ab877a22aa43dc3db11ca21ec4598211119e04e243dc3db056e0f6c43d88e591664d8243dc3b110f6161c39493cf00ca287243dc3bd10f5235e10881392662233e144840091570a244039195112f0e4c514487ba32a00a41c98a1090e70ec4432c729280e123a431c5b725ae224a06bc8b301ad)))) (q (q (ReplayFast.packedGroup 6 0x20443cc4029804e0b3c02a82a702c20192013c029004e22cc0c44029821216bc0d880b30052035c3c982cf116608a42db8893212a01540d283d505864b143de83350406152c2db889321320f348b184bb27ea4fc4352872f024a031488090b3123906961e6935b12ae2c844bb8aca821316bc0d880b3004e00a456d8aed074216249ad82c10b6e2b841d2889505860d3485081a522e61daa059c37710e500a6459823700521a2444983cd0b1212ec8058127112a458c06b927b271e064c1678055058a42843f18bc916d602cc1c4825b273100a61e888b3046e159c5e783cd01ae16bc0148873021251a4335854b09aa2de2110c3d504421e7a1e8c0d70b5e21cc551437f84461e7a11bc23701ae0b06013927b148d08de45980d7004e16bc4398baf12e20f048ca89610f5102ce31490a11f0e1c1485083a327323e1c478862b0bfe198405940d781ae06c60138161046e019449985b7112a227c85087b507a20dfc50c81b113fe2bf41608af686ff058411b80651266009c1bf85b7112a4284449909907a235e41fb82c3059e01541ea85e087ef2c6c57992e116410f465738aed25c22b6a1bfc06506162cdc4aa8af910122cfa11bc1210d0102260d1874901122c720c4c06504ea16dc0328893112a42543f18189258a0c2c4bd83d115a506265738ac316d22b6a0b0c189059e0154141892f102610dc20b8f57060e085c1bf8f3d1e6e08d411b816087634714a2241898b5e04840c44307834604e213bc499093e1c0213ac58b0b0e2b42129c1c1038a482c30f42278c3e01244a1416f82de21ea101cad3060e2c9a013c027059e0aac02a41a38a42015a0c4c8730f25060678c8fed02d23b22013c02700ca06042d786e51de5009e0c080270a420b3c02a8283102610dc20b8f5706fe3cdc1138237046a3cf40b0cf771b8e09d48798160830316bc3cb8121859e0aa402a40d7859e0ab402a4027859e015401382ad108204e42d780d70c9e152c387853881af06642d582cf00aa009c79f80d101a61d8448180d6821325f45b94027827206042d782cf00aa0c2c084818924be1b240a680270b560f640e2821103321e4c29f8f6522ee166c090841f22863d5c38a872b0e4609dc7bf81a30b1216dc44a90a11f0e52944288b568347120c0d18f7b092e080a0d1c6010cc2221c3424189861616bc4394181859e015409c85af06160534013848307b206043cc85ab038a16bca3380050a7e3d9431781891ee2152c387418989e611bc231843708e23ddc7ab8dc7190a49349c141818b560b3c02a83d90b5e0c2c0e2935903321d841d885a10c261e5c3ba87150b5e1e5c29a866d1ee2136455093b3152904261ec810923d20b6c92981c8810f01fc0438054815b22c47724087916604ca02ac0ad00aa001c1e2807f030206241a682c3079e148412983f70f7a224c0d18087045216da1fbc8d315d9094e1a683cf277906261e7834d0586283c3de8188845316242c58ad8836324b459c41a595da21e4561418180fe0f140038055015a06940c0889318ba06c439f849a83631cfc5764181a13242540c086b8834b283c0c0909911261a5c45981b0834724cc2db418991261bb42dd41819af2285a0a3c41f0a3d031e1d2895a815b001c02a83c500fe02b2043cd6b010d02b65e78065015a0ddc45989710d2102b603283a50b5e02b41e7834d018e204499040c7815a0d341e78065074a14842d780c72641021e1a682c3074a065c717811f22d602c47398087044e17f42b582530bbe4982063c34d05860f3c1d2876127e61ca434583f705e6211c28d8227062e4814009946504a624942fe40ad818e22cc05640c782ae2e92056c1570312162c5a54055878a001c056818100fe068c2908055018e06940a340c78b5e08a4439858b0b0e031c2f98ad084530ef443141a58b1622cc56c41a3877a218c2c588b3158506061e280ad00fe2b8c00383c903022cb42c48632830316bc43981ed164902b60568007078a01fc0c081a3077a069428e856f0b124264421877711660ac442c41a5830222cc4b885b7113e1ed4158818103461ddc1de89a88347291c28e88b3121106064b38064815b001c1e2807f015a1a040c081a3116606941de8055100e2b620d2c3bd0caa2bb20d1cb2b15c61d34596418183461b3c456851d0ace16240c08b8083471b3c484851d0b6e2ebc5a6889507461f8c85081a3034a1db43b580f5014619cc38a871c815b001c1e2807f0d0222cc11480ad077a51a41f28843108a4264850919f129a2baa056cacd15c62cac4ae80ad165908a645982290b12162c4b8890916b60f24a3b949c845314742db8895113e42843da9459175a2e1c6aa8bae83632b5c1148aca818f48a458d40078272031c1e2807f036224f415a8885039e0f24241800704224c5451d85131451221610889a314a106c606383c50362221449e81cf131a4c5451a498d9dce073c10887f31451221644281b0927b24f40d84885910a0f1246dc4d515592216108803903a61fcc50841b18a9a031c1e2807f036201fc2d7888511663072442c3c500fe0c2c1bb8a530b12236a257c4d50d9506c60d88a5102660a240c441b184220c2c1d285a3095e06c40518a5314a228fc12388851aa9262e3a786ca92fb49ec5bf40c7818e04e24bdc065166d25de1d19345201616dc89d83f8818f) (ReplayFast.packedGroup 6 0x85402b88e705961d0415d8e151b2a411c60c844114dd015e10a88ed10ea16cc2b18589056d015602a805709a213542ac8aa480ab067404a80550b1602b408b92570316299c52c8789049102b602a8107012b015c05f819d00aa162c1cf80ad022e030c07c80a90e6e495c2d9877d128e224c44a8095105103e692b8ab4818706442ce82ad0f120eac98782790dee06c40548e40815b01541cf858b00ae001c0a381f301524e7c2c581db12321cdc2d9877d015a224c44a8095a6ae425443787e310d2031494d81a706d6040407c84790d5e246c061849126be025430084f904c907ce1408a9a80ab015c0ce81f3022e0154a3782c080ab14842ce878907564c3c13c86f700a907ce0f98a3083632a3c2e98a70828f162c5408a7d0152076c9a48624822f0ab403f4057833a001c144805714ae28a4083837714ce449c46a909526820aa452a4107800e295c1408a5a80af0a242cd819d00ae0f4c1bb8117099a20f40a382dd0e6e080c89388cb11aa237446f9095102e1ecc94d934106d60d540a290c1020e06c42b9867304d2028c25991a3083e17941adc4d514dd0d562ac82ca85bb001c2ac890e828f13542ac8aac822f001c0ce828900ae0ddc16e811724ae0ddc2d98893212a4d041568a78822f166c03f818b151229ec381814521821c5408385e50ae2045c0a342dd851228b4160d25714790ade54b85d314f1015e0038057056e0b0415b88ce8597135454642c194fa16c455142b780ae0adc26a855928d90ade144800703e629f492b8aa280af001c0ce82890b36148434782b7043a1a5c44a87e32946028c02b814507ae43040d8857309721bfc49042b78ab222ec34782890e6e16cc0568893028a0f5c9ab886f10fe06c406284e728da1094a0b84c883e70a241e086b0833b07cc99d80a3262a16bc8428795033a1bec15b8ab30d42254a15bd0850df61a7c98a85af056e137c49442b78cf22a6a0f9c19d11fa16bc27880bf0a420a2411381f302762acc53280a90e6e0ffc71f8559229e507498f41f3844e07cc47e85af09e202fc0ed8a9b1542296c054867f0d5238ec3f68e3c833b067498a80f3056d0876a608a2c83e7162c003813b150e4494550419d833a0f4c113858b0a4206642d781f3028a43049ab8573018a0aa49ef920b285a3bac160821d14ee1fbc53242c186aa1e3c44583ef06ea0cb48fc8328843b0d541d586950d160b2c06f821d065e1cbc11241f3844e162c0f9813b152906762d782c10f2e0672160c2270b16076c125c13b1541089e144813b147507ce0f985590b161c3c0c541f383e6001c1138a2c83e7001c0f98715145a1d044ac8c3883e7148417e8749000e16bc125807f058252fc1e983ab10a61d0472d81f312d6482c10482dd0b36156428b837885bb16bc2ac84f30e1e3b1c00182dd20b907ce2cd800b022e107c0f98fb28497166c2d783d9058207140e0857101a60344125851f083e0b6c90083750eea0aa43cb42c1824a0b04516431f89a2495a175c12505830cec15d84fa851b19cc891425b84b64d02140c1db224907ae1c881ea84bf429412dc81d11cd094e55a8a9709b6062a10ac9511872257c3c14141800e295c54082151511041635b87ba81e750d4079814105d6050a079c3d90bca0714082825f0ae203ca124c3ab04f104a61e08128846f0d5c99c41eb866e07aa114c13b0271061e51681871479089e29d8a3c803b1c5400e420386760c7a010d0a507260f0419b884a800f001c4598288800f001c010811191ca0622056c111015900864598020836307141138252815b2a2c0ed8a2e8043062400382cf1bea01fc1558007056e001c2d7879700424cc4773869f11fa13c437d90548043001c0c48df527f606240038df507b24d4c3a481390b5e1e5c39b85590e1e13cc8304007800e080a00fc7390eb9001e1d282cf06b6001c00f807f27160ab4140401f856a062400f800714a228fc46b81e8800f0d6c16785af000e4cc4010807f27d652b2010c007003e4cc45294007859e001c154807e800f00841d2801f059e294c05682ad0f120ddc0038279017e14843a48a2714961cdc41340ad803e29441ad82cf0fa20ae451382a903220e7c2e3811480430d6c167802100fe0ab49f0886514b242d45324021947e007e4598021031207540e785af036a2364167801f022a001c9a088ed10ea16cc2ac857a803f16bc0da818903aa073c46c801f11da21d42ac80ac803f3a9c96288a516d6007c5b940219166008205cca59152e02e45474021831206d409983a5036206240e782cf06b60aa408a80070792064c51e8a2925360e8412388e7104a008415c9322836322cc0d88189036a37d20d8c1b104070b3c1548086836306c40c49331039e06d496288ed10ea16cc62e8a3b09c207a62ac8ee483630b3c154800683471aa42ee418984060b3c0d1807f031207a44b881b0840715f401341e9804e15f414482cf034624c408a41b1859e068c0038691022906963f19099032606ec0f483f883470aac0c485af0f1e009c0cec55912550626013854d09fe0c1a0b0c493036504861df85ec82130fe49fa40d7833a0a32059c249153501563a48732804f00a41678055004e16bc05980d7054a497c90d82a70dca1e8a059c027059e01542d7812124be035c90d8ce9054e009c2d780b281af009c0d186168167)) (q (ReplayFast.packedGroup 6 0x6c61db9289279d06362d7879726562a8a094cbcf148d04561d482de814b0ab40114035854a03ca013c035014a009c13240a5806a008c07982a50502008c07980a10596144439b87ab10c500d601a824900460a8c0794035806a4c540528139061602e41bb8a0f0dda1f7c51140a5a62a04541bb87d70149045639b86ed050e288a01ac115050204e450c854b006a286a08ac2dd03e5040601182a701e5029650783cd03d901561528023814a008c0b180550229008e09480a50202008c05c813900ca0ea48fb85a32266124c02a818d08024d3c062818b89561eec0afc83711da466a094c02300fe015413441018252029402a802300fe04e4080839107821e742a5835a814b029402a812902be094c509415f82be015425582890f7616b20afc12902be094c02a802300fe1f5c0d8415f80aa16bc361815f128a1bb47b584f1211209d20afc6c300aa16bc16588fd09e21baa094c02300fe4494080c05514d9029602a8281142502560a7849280ab1f0c0528055012a063401183d300ca0f2c03f81990b4604a484483a9226604e42828e5b0aea4d0447388ed10ea16dc2dd85630b12133446d8a67235a30641389318812b025402a802300fe429447388ef0fc61ed4628863114610256011807f00aa029404a81390c36152c2dd90a509aa23bc1268a98812b186c03285b70b7616240618aa311b60d0c1fe88330129030e03283b7279e1c5410140a58f86008c06186c300aa058c05280650796168c09483a9117244cc35b884d23ee02c43c1849302be23b40298dc30a2e21d47a985bb09aa101a061c0550796008c03f86b70f0623b447788750f6a18c44c08aa080ab1f0c02a80230b6201fa02ac0230202015409c80b9980e062a02ac10100aa0b2c5128377214a1bb4a614055804604041e580b9018601540f640c38656030a080c0230202185c0e74101804601fc08082cb03e7449450c41cf80aa28444198a1882030f2c16e81ec81731b0c2d784f111fa261a011c0231482008c05c8101010e073c5138589141e290c9a58c50839f0bfc01180b90202021c1e58289144e294c5078a43031a1d54523410181e6185c05c802305fe1a442c58971219e52040e78b488173008c17f8101010e283c52180b90c2e28fc852883311ce291c850818d12c902e601183cb0172294c2c488a08173008c0808a0f010e290c1e580b903f228fa080c023079603cc05cc61710c6161c8448a4a8047008c0f9828900720f145158a1301723142011c023020209a41e2410183e60a2408041f3804600e41aa83c514f209e450941a7a1120192061c51110c5008e17f80230072030c30b80f3022b0f1451589911425030e06190cf06ee03cc0f940c3879a148448880c280470bfc01c8355022a0f145098bcf031a0d1c30b8a6d00460a7c0d384c121e90d561e280f3262a185c8928a6c83db01940f68a1c82030f2408041f9848e0f2c9a0834710c6239c2ed856303f10bfe17f8a511482315447688750e9e16ea18fc7f511da4a6a17fc03914ee12ac3ef42dda2b203ca165d08901e50b06069880c856f295c3e58a88850b03cc50842818c2e03ca13cc4650d1109961328a1484eb03cc50942698b6229e2132c5b11449094e15980f2821f043c1be4249804e285211bc0cd14f108562b284c684070d1c2ed41cfa24a2d32061c0c316b906be04381af039e2b220f9c145118506c62d88b0c835f021c03f8ade834f0efc0d341a5834a21120d3c345033b0754a2e419b8b0e1a1a087c545021d06360b183c283170ea43ed41478dca005a0a2c06504e904a61d484b08053058c0144087859e021a08ac2cf0229029624180a480cb058c032410f8706043a076c19b01d9041e231898881d34c9407440f38ab204a407981cf020d050e1548a76828342848938a2c81e705040799315146603cc02a8143262a28ec27085bb1126425498a8c5505521aea0a1d31502420a24154883f145504a60948141856a03ca094c55901e601545248a5109c204a42dd8893212a31540a0412980aa03cc98a812902830aa452041298242315435588eb117e03dc0f4412194a2073c51d40f986763d02079c05501f203cc0908559113a2a62090ca471126426484a93f5114a3a9c092872f151608dc47d4117a24a015a07cc54d01e603e409c8857022e1fd43664117877e06ec2db85bb097e1902089d125027103e60798055000e03e452140f381e6044c551800714fa01542ac82851dc903ce0ea805501e6001c521908514a616242ac891324ad044e84280f380aa37d40798a3100aa291c083c58b079a0406431805681e704a407940f98ab2244c01140f3945201546fa80f9000e28b414480f281f3015451340c381860f12079d4270716048442140c3a24a2d8205cc7e10fc6426484a8895106216e2056c391122d015602a80578a9a04e202ac05700aa42140038511015a297c52b831f14cd02b602a908500ae050498a85af0f264cec9fb81af06ea48041b981130a421564276915b015a05149ab82ff0bca48cc024818d066a02e420288f88173144407c93b523322ab2056c51104a602b41e08203017102b654d89b726ee2a2a02bc055035e0dd4900933b06e6044c98a90850a4250d407985590162124c0a1807f038210d4034818d066a015c04ac40514cd015e0c685af0f2614841ab87490bf2) (q (ReplayFast.packedGroup 6 0x2b405080a500ca044c05881390b56053405ac2e5016902c605280652112001c0588a7c815b011c00e80ad0186032405c807f01ef1d2c09c40c98046030c0e980870b12290406481390a9612bc77240c98046074c3a58a42818716240618d571425030e0438a14815b028403f8047003a286405680b18e960072056c13926b214ec54540a5808e2862050c04728ae008a023c0f3008e0a9400e804705ba028403f82cf0b1228ac852814111cd028607980a109b20acc51d40a1944e03cc10881390b121a1a023c2dd146100a60e282eb1145009e15287d8803b009c00e8a3d004e0074014837700ca094c5064029804e28c400ec01d0052028405c8139014a011c51280652112001c54486d7022a2a5a052c0a1017204e453c83cb00fe4c5451280650dae422489a85a301622a5c9a08a67117206a447586b7269e207c3e940a18046294c0e98253144900a6551801da65e1c3499780f5076e4d8c00e8029029a04e40238a1900ca42249e7811114b61c5453e8737068e0e64029c6c7118e232484a882b06d21e02023c0a101e500761db802900fe011c09c896f26b24f3c00e8a8a808f00a403f804715161b5c16e8a18808f29b4014807f01861adc8528a1911d60b2c9ab87b106ba2a6a014c023076e046a013c0270052008c1448a3b006a04cc26c867126b2089c09c4035855e03ca014ca31004f008c013818d07522b040148a2500ca074c8449135109a02c4529800705a62a2409c84d90dae1aa454b82ef10a603140af402995820b2c01a8511156a1d8c53c4027a6c60edc0138029017204e40238053000e029405680c901972a1c36b8a9481931cdc26c86a922121df4474855f23ee220c3f3852c815b02940298007008e4c541db9363142e28548fb82eb0bc902960298047017204e498a807f0d861d2405286d7152a29ac3558737068e41e41f98ff6814b1b0c5118a11142e1cdc50986a91b160dba029c047262a42240328147143a25fc50b404785524c5402380b902720edc89491f700a6124c9a780c503160f2c35b934111d623b440f80a524222992052c4d9106d015651181191421014e0328147143a288c50884191425011e84482a500ca28744c98a1280530aa40119315005204e41088007225225bc058845901464cbc0d48053008e23fc5218a41147e1d3c3548247079634bc62a83991316096433b88e711d6158c0659139183222fc13182bf057a19340fb40478046074c14287f3142500a61549315004600a48448459008e1bb40e9874e808f001c0238a431482283c0d58202808f008c0e983cd0d0e0a14509856106cd00a60328147143a066c507402780464d8c89482dd28ae286403290890162296c01381390b5605340a981c30dbe29b2013c02305ba2864032811114fa44a4058945715424d8c36b8a8b05de0f5c0e080c509b21aa40af40238312008c05280288047009c0238023049203fc53e4047820200a605680290ece008c5438055056d00a60118a890b3a1d84013858b00462a1c9ad8a7b0b6e224c014886f1486066409d813909fa0dc42d58583122a011a056c0270b16008c53e87cf150d00a601187f7150d009e01180271459008e0118029015a162c295858b0b6e22543f18c51144902b62d88027004628f2023c0c508ee4aaa011c023055200a402380ad0b1616dc44a87e318a2227c3da8a1113722862023c0290046011c0328027028a16dc44f87b5284e2862056c027051202b45184029804603cc01482a501e6008c1408697054e224c84a9125050213d45504029804603cc1528028808f0a9ca5b402985020874013c0c901ee011c0138029103103261db802700ca055c9e78715023a03dc1e080c900460a9c089804700524ecc0ce81390b56152c0a98149121e042c3ce814f07262f120cec0270f4203da0abc047004e00a40ce815714ad0676023802700522a1c88180f682af0a8c01140f78192011c013802900ca008c53e80b9022a04e40ab8a7a8193009c06480470052029453e927b004e0194023802903622a22064c02700ca0324844804700522a1c8818a568193011c013802900ca008c53e8a4307522f3c9c7813914f6032448a81be808f009c02383430782077c02380270c62210c84a80f707220f04967879d0272152c46d40f7804e01940d880f682c30f64177822322020c2419940f781ee05842d88ac082c3009c02389fd0c61044e068925281ef044c02383db004e01940cb80230b5e1d8408e8161008e009c03280f707b616bc3a7887682c30f642d591770f2e11f497281c9093e0b02089c113008d03de0b0802700ca011c1c88343077e06740629369108642542da812507b643d496686a50e5e06c401480230b5e1e4c07b4161804e011c1a1839126d2210c84a92cd0e5e43d43528023077e067406285b5024a0f6c01485af0f2e0f6c07bc1631e9250641b04047839e008c15680468193425484c85a327e24fd498388a5018a0494352872f24a6229c0d4814f02c1011e2d881cf004e01940118047017204541834047808e29443a785bb0d52224c44c9095117e466c09c854b01ee2922023c1a7004e00a42d781ed0272152c279870f0b76224c84c909527e24fd498388a500ba049c31487310d520324357893f158229940fb8047000507b65e78026834f069c01341cf8b622a8c0138065031a) (ReplayFast.packedGroup 6 0x2a1c0a49333144605240ec81db979e0b420e9c2c503a507660a48a87116628ec0e58557144507569998a3a83a700e453b41c983922a841008a95193a4fd40a48a9503c246842a88a2283930efc1d181c907ca21143f188432132164449f81cf0272527484e83f90371073e2a4814883930efc88541c1896e435a0dfc3bd052106be39b875a835706646be8583052a19bc73c41118e6e04420c3c199052a2cc416d415181c20aa40a740e1855203840c381511481061e15481a514f103860d282a914f20aa407082b5055e1e2c1d58bcd1852215472992a50d8629ac082901c81c30aa40da80db056a1b0c61486730b2e1e2c1d581870d162f345358105079a1ce4749912320f212fc0708643208105462cb876102a1069615482af034a29520d3c6a90daa466a0d2c2a9056a061c0d288d5212a04148cd82d0834b435c3b48a2b116629a20c3c2b5028505462148c3081df19f433d8bc081bf3c447f181691d8103664918b8b0cfa2eea057c9a1177101ce6458c8d185a059c653402b80564c54090402b80aa054c0038145031217ba003c7c9000e0f7409c80291166004609081530dae0152003c007055a0f7409c80290056001c3eb885307a607142b49133012e03640398317024201540a780650e36080a003c02b07ba004400380af2112214c062813b07f6053a008c02b10a60f4c0e285692266025c18e804505b60a5400840af8056214c1e981c50ad20ea415790a6813337e40b58f14805704e401483d307ba0ea40cb814b02a221c407793b90ad215d489988b9008a02bc1778099071a252401580ab06420fd40c38235047e4dc415482b50d86001c0d2825101be117c32440df81be1e3c392841a834b1a7c3b7873720ee3fdc3ab9066830f0ea41e98139005205440cb80ef277215d42b49133117201141778099071a02ac190802b029602bc438801707ba0ad40c38e5322ba0a840038737033b001470781771fed061e0a5815110e20f7407793b90ad244cc05788b9056a06740c38519132906761d483d30272065c07793b90aea15a489988b9008a0bbc04c838d06421be2077c151064d00461e983a9032e06749dc81c501de00441c6856d117106761e983a90ad215d449c88b88337422460e41958f4e065205cc01d01720cfc0a940b98336048405c88b3066a06940ce8145058a00e40a7419d858606720d2c2c3066a2d440ced35708d24fec062820b051e053a0cdc3490039042647388ed241e1f8c3fa8108831b0f543a1837e8317220c4748c38800f001c5f34017800e005a0c4c0070e11061e0038bca82bf001c8744157800e24da0a9c0071525053e0038a748293001c55e4147800e2ac20a2c007149d050600381e28277001c5314133800e28e2090c00714410446354842509ae044208dc0d105dd04666e381671d41039e1e080e6822b0f34354873702231e1447488eb11061ec410a8528821707341e081910b2250dc84c909527ea4fc445293070a4a130c41d4101839a0efc2c88395118216d40d2884281ff50cc47540f7839a4492079c67f174d032604d80bc80af00a402b40c3800e2aa205cc007150a0d1454f40a5814a0a9401481390aa2029484480290272301c1598007156229d45278311157902d60038a751f0a293a058c029015b154409c40a5805204e42a882a3000e2a1453a8a9f07220ef41a2928c805322cc01440a18d521912014c557000e00a454240878e6e0f3497c405b8782016a03fd3770ed501960038abe80ab001c5424047a4ea07141b990a6806b16642d4907d11120fa2014d4bd000e4c5454f40238f0e498a00eca9f000f0074011800703ba07541ed9361141e00a409c896f0b5600d4509814d022602d201ac023000e077400e83db005204e40888a1503aa283c9ac8a17066e08442c28a1080530074011800703ba00d40148a14806b0074011800707b62392014d4bd000d0076011800703b60b7400e80f3042204e41538226803b007403f800701e60844013d4bd02710076011800701e60f6c2d7915916a1001e00e819f004e008c099802903b200d409c821126b2001c50b853b114500d601a8027004600740cf936103b21cdc2c58225055a288a01ac027004600740ec8a13033e06bc099802904b614ec4868138804f03cc01382a7004e03cc15980270046007407980290746162c0cf8a6d214a00d447386930fc642847c387150af212bca364035803a162c23f86ca804f03cc01382a5003a03cc10881390b16092a013c0f3055e03cc10881390052009c03f825b14d9009e079801d033e008c2d78b51004e00740cf802302420074011858b107e07a2014c01d006a008c0ec819f26c2011c1568a230dda1aa4011819f26c204cc1e981d90b1616b409c821126b216ac0038029142d011e011819f26c20ad401181d91426067c5118c5511d6207c35593610266162c0238055018a3cfc1144047804607642c5821102721bb42d6403581e600d415280f315460a9c55086a9008d00d601a8aa301e629b415880f300ca52dc54d4065803a2a842c58762808f007455080f3042204e42c585af0f2e16b417488f2803b007402380650142021c01180a511460a9400340a5804604cc16780ad1419021e01180a5010e228c09980ad8ece061c9ac80f6814b008c563825f035d0286032804726c2008a032c0ad0552))))) (q (q (q (ReplayFast.packedGroup 6 0x19920d7d28702b61d241188f2a830f06d47729369284e0e4c5e34157a53a3de2091c0c3090606d47728123151a4e3c099c557002d048e0da8ee50186048c0938843026606d477281270fc2297453f8a9903d203d408f8905146504cea138a98824f425409341238186048c4738127a58a0b42091c0c3036a3b943f18b69146642849708483036a3b94556908503b6005a08bc057146504464d88a4a821306bc0848eb108963aca084c449088e3b02080ce211b3605ac70f40fb830e0a546be898481db1cdc1a480e081d316a40cc85970ec222dc0268c2908261e2c2e581f3092e045a073c1d103ae289a05cc749250e001205ac1fd04c2200445a85f6805700ac02e408da62a01760ab8133011a051407680b902a6017416780b50b220e8c0c48ea7271e042205ac05d0222123c032405d81720174076808d0266039c0c482a50169039e0a9805501ce4c9403240e7827605143b3822723b6054205cc0e70a42017408880ed011a0514099815701720154074806507562f32073c05d01da023409c873702a20a0c05a40b980ba0444063405d826600741ca808d028a0efc05c80ed02ae17c437090f50b6a210c42287310e6a42643f193f100ba048c032910b1a7a178c0738101270e198438c8093024e03ec3d24123811a051407680b9003a04cc2f8884321324fc40629095072a16d409290f50d4a1b84397875902a604442ce86d9280220c4262814f013a3dc47b29101228242cc273824a822304cc0768111017202340a2801d077e0e540919397029d048e0fa811182a202340a2803901db02345a88211011a0514076814f0fe604ea076c44f011b02340998011003a0e5405c9359019502361248011856a0042019c3a50ebd004604e80110242301c09c8151079604442ac80c280230544099801102a6078402a834701fa0e6c0b1809d07a606640c8828307961aac62a88e711d223ac85087af103e43ac032876107561674126935902721cdc36386bd00661c54061864b0ef20d4c12880ed0096023412182af0416513c09d40ed82461a8c1648939065a091433486dd104a03b416a827d1f210946754851b1d550936099801102a6078402a809d18aa239c85090eb00ca16741d588e90f5e1aac14180fd02c60f4c3ba86c30e2a3b54363813912820dc20f0c09d0332054462a88e7227207841a683a505861d849f9848f0e5217f4179824504de04ec1cf87b6802302740998739078e1e0447487af002204e4603812106821af42a580c280230bf404e85210e92054429083c70e721e0447487af105e0bf41e9819905061aac126812100220d044a7840b02620e941ac8ff71a560ae438a8ef9071a30f47cf84a6849b0f1c39c878111ce42840c882af06be04ec1cf90d712e6171c032805505721f42125cb51027604cc00e840d028d01a62cc907d07d24dc403481c6829316440a44227813a0ad4113812100ae092600e8133072a02e40a983bb03124ca2113c09d044a019400e822702660e540b18b2302a60cf4114c01d03120382113c01d02a60eec19e85a503124be4966871511de0bc43da85810275089615a809c844704c443e421d813e142a10dc6c31d0108461418150841b05ac6d442078bb253220bac17524c1080e3168410840329b40eb8a2a83f305c40b58e9683ef36ac0b28db683e7170c29a41f18b56066440241ed8726086c1f141e9869e27320f1c44d273107863c780c683bb1aa404e41d388be49920a1c1430d1a25e410641cf9dbe37040b38e9c83930eb4103886c835f36846d284451b4d06162aa8dc8829319ec81d86a682871a340a18447087237aa0a1cddf0882400208bc5a90e5a061427740eb8d6603a2070c3c1248d032e96d8138813b03840a4811714a202745608549009a2a8409c85571446075c51d83b71166114c06540e18292155c511811714a202745608549009a2a8409c80e1152a0f5c2438605147503860a4854903e204e204ec09d15421d9c0a480e101d62a1c1a2871b0aae152409c8143152a0d8439e8ffd0e163fea0a1c1490a9204e408b8a5101d62a1c04e8aa1068a16a41eb81c5024a06ba075c09d1542052445985570a9228ec51186050271038604e87670f21027604e8a870e36050c5118347022e29440038a3b01fa164407092a31529038604e8a870e36050c5118347022e29440038a3b26b24bec09c409d829202740758a94813b045c52883a507a6052461888b703320b0c1a693590272038438a92b927f20bcc177809d05c5038608b8a51000e28ec1d1859102921dac46a909526820382075c2d10286288c0a4811714a20d0417e83a5000e28ec1d18591116e30c4038852100fe507c0ae8715057203ac1ac82f48287155c0a441178292073c51181d3022e0724560411783ba04e408b8143022e05240e78a232622200c54a41c98b22077409c871f039107760e78a230aa205220e9c0b11475045e0e78a23039206d455081d3237e045a0e9c1cf00ae288a0e7c1cf027204b40e481d3158207661a381ae83ab0f5414c41d382920b440e98aa103a207243bd949c83a7073c09c81c9068e05241e6878b03a61fc40e5932b1475074e07a80fd265e28ea0e4c149150e077455081c903be2b020e4c1d3152a07645438149271e07240ea8a2283bf1e2c24741dd83ba28ec3ac8a9503a72a1c0ec81d283bb) (ReplayFast.packedGroup 6 0x8a2029c05d0056007402b805516664d640da8152809b00e4015805d00ae01344628b32809b13f402e859f00ca00ac00e83c1007204ec02a805702420d0c1c883e303da210c0a39095280243d404e92cd0d4a1cbc02683d90b564f04089854b0a8e034c0d481f122ca42cc3c981890f8a09dc0d9404d8056007402a805d00ae04841a1839107820f8c4219095259a1cbc87a86a5213200e40a2820f27e2054c06288a724a6208c0d48094807304ec0a7802b003a015402e805702420d0c2c24033805600741de805500ba015c0908343072205145999396805700cc0a7802b0276091c02e800709960512015c033029e00ac04e805d000e051402a808d0656019402691270b1a051c0cd8038809b00cc6a1814e806700ac156809c8057015402e931502420d1c364802b000e05141d481510506033435680db04360fcc5e64025878e1992011c3470e6e014a00cc0190186008c77280e9155a02f409c88b7024a30c42d480ed0e6e00040f08593074a009446a909510fe30e49a0852d151a29bc27b82a50355009601180ed1dca02f40748aad116e049409c81e10066009404e403387a616a49bd8c31116e1e3415680c710b500960118ee501d202c45198aad21ae0abc52e4023818615240618593004a30c445b85a907a6008c07680b1146600cc026938701ea02e41d28001019603ec72d40cb87a6066428480f0817329fc0588a33004601349c380ed01fa286a026c0c3004a03a45564033818600940748aad004602c45198389131e0acc04e8aa5054a1a9c3b98a6e804b030c08081db1491008e0618025004603a452440258fd623843f09095018600940268033004602c4519878d1766435c5c490a9054a2e52026c0c30a9200940268023173a040407680c7035d008e080804d0fc242643f180c3059a15240118bf280670094080804d0fc62fd40118bb4804b030c2d480cb004a164c2e5402581861524061859301861f84026878d02721cdc45b812510fe14b427b80b9000a0c6c1908207212a4d040a58001019616a41e9937b186206643f588e10162160c04f802501de396c23d841f054a1a6c25a83eb21a24904019817481df16a41e9937b116e052c618809f004a1e340cc80ef09020fc493540ef816228cc5e98be117be072407793988197030c2e480c3009a1524065410181da286a026c0bd0fca1ebc41687dd018603b40588a330216048c42a8715020201345469287026a0cec17692a1165d040606187e50fba02f4085812310aa1c543d787e1212a03b41f3813502024b145974101817a030c3f287dd0216048c07687af0202215438a83e7026a1f8484a9099059a4afc607413595ca1b1c5d84123818603b40588a33166a30444248125025a22dc5da4101816228cca0a80b114661f943ee80ed02460ddc00b834701fa03b41bb801701864a7442a851902f205ec092807d01da0ddc00b80b1131e02fc0804123818602c451987e50fba1f8484c80ed166a03f41a38123275622da091cbb501da2cd406182cd0a923042085c7eb11c202c48758a3281db155c06140cb94fe031c05c40b1818602c450d80cb0032030c0038ee503b5032e00c8007149102963c5932d0e59021609281d880474e3c30c8a8c80332a6400c80230782032c6ad4019810a1cbc01180190782032c0618a5d14921fcc0c98a6f014a28cc2c89437021605fc84c909502722a349f893f50f06169c06284c3024a1a94880883b21665132052ca49014a22cc53f40a58186015c0528a1a810b032c00c8a5d106629bc1ec80c30b52071439c8737151a055409c402380462ab202dc34f0109006601183c10196030c556801900b6286c2e8890b1466210c84a80a5149210bc09140a5881e0b4202dc019059e008c55683c1019602948858a32803303b4546833f018629fc02d93331466006404e80cb0be2210c84a82a70247429453740ed818629fc02d933314660eb40118aad072e0f0406582c306a221e4906405b9436016c05ec5490185016e0118aad072e032c07681388047006406180230726027494e8a5c8047016c01183db154a048c524405b8186165c02d8787026a13a496f80cb0272449453f40238782032c061813f113644a49b187ad151a02e41ef87391086001484a877f017a008c7bc40bd9136055c9b191290b5206642cb87610a1e02f493a809b0a8504fe06580c3027e061c05f898f1152016a0c3c0c3003207ca09fc019018604fc2748aaa827f030c2d48597242a016e55580198782006451992d300b5045e39b813880b70e541e080cb07c9006600c9089027e297200cc019151a032c92540198782032c00c805b002e4b4c33a405b818648bc52440198196045c546805b14de1b1418c83b514fe0d241ca83930586005c519801914b9016e151805a822f032c9c78759022e005a02dc3c101960f54162821700b6061c4219099212a506c0dc88a507064ab202dc0cb066a0d1402d8bc6827f440c065c0c303ea15440618ee503ea48bc546813f14660cfc1ca80ca83eb431c09fc0c31dca16a40cc813f0ec24cbc894850b0a320e1a0f9d29d155507a60eb8292827f3b9409f8a8d26b20f04459813900ae4a6c86680c311de114c3da838f07c1078650d81d914fd04fe06183db03c2155c09f41e1916607820dac739078206d20f0ca7f0e720eec55681b58e36)) (q (ReplayFast.packedGroup 6 0x182c30682291f6a092c123802d1bce37cc6ec8dcb1ba200ec7c987fd2176223c299824d1b6d00b610f8fd91f3640242f4802d045d087e128802f022601647f08fa91eca087c7c942298cb208f432d91b90c22183c30682530452091e1248e12845308a412c8fd91f3617a4742802d048d096601781131d0e3f847d48f65048f3e4c3ff855a8453379c6f98dd91b96367c6e8803b1f2608a412342538cb646e42a4865684a33f0c0898dd0849b0a0c7d3424b813e025c25c4249a04a044c82242479bb238447098de71b96017c01d91868307060c121c40321c108a63fe90bb0451086e10d900c84633efc0898fc083f307e480742298a660a0c90142278a6e489a10dd02b022637da108cdbd02263d62106c659013a196c09f420b8416042c0908de08417400c09b8dec8407082c1018137026a375a105cfd51baa00647f142039ba604247eb41f9822604dc81641f7869206aa0fad4bd13564b6a0d3d05b1c2241a40908657208103ce5d68ba901e6069a0f9c1f3021604846f341f39be604dc804417b82f640bc6fd8113202107c682481371c0107b609a80191bed06ae0d592da83c3371c7ab81131ec9076e706903d02264082079cb8701e62eb20e7c003295600ec6ee417b82f640140908de282f704dc0bd41c9869221720dac1231b7906ce0e781b302e205946d941b3841a3a520d7c4510a9210ca0d5c395112d06a61a683a5058651e415a9121045a15aa0d2cf571ee2042c7b2419f9eae3ddc09a8f7083370c5c218856a829b05340cd8f4f02163d6a0cdc135023a3d2a0cac1131bb1040e2cc801a81cb1ddc1238845074606443f190a1104a4e1c1c48f870062039408187170329061e7f1815f9faa043c7ed415583b20594011414d9eb23d340878f6681df37fc089903281d701948144011856a006c00888b7013a04e40a68a0e8023004409c40a382b63e7c1e985a91f65004600d855500ca0c0400880a30aba027409f8c310b921aa48ec902c8147027408a8a0e80230c04032801102b60c041ed80170906157405183b101d6031c7b28e8702aa03bc71c815f1d7d00460038011013a1aa482091d9186103ae00b908905d2066c152818719d233ac0758a1927ce2892075caeb16862cac56b89750eb203ac58f921b150d066e36180db04d6288c3548e9283131254286411b85f6046a0c3c0172112063a0bfc4eb0035021604281c48287404c81881131bf9026e04d814282f737bc0858dfa82f31c443a2414389321202041c08312c6050a0baca3500ae005c0e88a4a82c301942974127824e210a0acc16b1eed055e2aa801a82ab100ca4a86f082a73cc451440379e5641ec76b8fb901c6059401b41519c2212f46f9414f8c1e1b8a0a6c555022b019409f81148297006c2d381390b52291c2ab85551432019409686232965051e94d83630ed50516061809c81c31cdc0704083886e020a0a1c4370ca5050621b842a8033112400c413f89ae006209dc4cf003104de2238018826b111400c412388860062090c4410031047621f8018822710f400c410f88760062085c43900310426225801882030e1408740ff83f207da02fc05f040503d604a830e81e30e8c1fc40ef88061a8a06cc1a11419028e06c86a9002e03bc2728019099a028c07f90b481df03bc2a780d90146006426b891e81df028c09c8741000e0bf40ad8749141e04dc78b8c39026e23a447688830fea14bc25f94508147005c8448a1101460b3c06c86a90d92001c0cf83db05520d6406d826b0d863a04733834b106a1fe40a040a3942a036423080a3073203bc512867d102a0692077c0d908c2028c1d48c290f1619cc5e682a9102a2c0206cc09d002e16644278139000e0ab4135908914221cec50940af81b202ba03dc64700f6169c8a640ed86920db2073c3491535034e0cb819901a3039c52381cb1461032e0359301234e0562061c651003102f626e8018817337e47b581711d8902c600c8109119a1dc204ac5970035023600c87131ead0196212801880bb16a400d40558a9e006a029c4e9003501362ab801a80570f64013d0fd0035009647a88f6803b11d40a180188037006c459805c8037009c00d806500ba00742c69089028d0076013801b00ca009402a871b00ba22bc015801d24fa235484a90a507824a6c0a7814d02710096015805d003a015c02a81451666422442f858d028d006e02e802b003a015402b812106860e4400d809d004a051459989fd26d10096013802b00ba015402681530aa6062438a8024809b009c015801d00aa017402b812106864d6409c83c10aa600ce38a803880371d843b3805d0b3e009c015801d00aa015c09083430d920bc41138715078200e409c803325f21cbc00d4033804e00cc153814e803713f4457859f032e16ac15383d702aa0dc42a385830036027c45e40398e6e4be2013c02b003a0154013802b003a0f0401c813b00aa017402b812106860e440cb804d0ece1d842d2805309fa02342d590f501c2160c352872f2882089c0aa83710a8e152c06980d11f6a01dc08e8160811b00ac00e805500ba015c090834307220f0401c804d00a60f8c4219095213205144529307041e4fc49fa872f0d4a054c06281252831014e599936302990136032802b003a0f0402a805d00ae04841a18391009a049402983e3108642649fa814502aa) (q (ReplayFast.packedGroup 6 0x2a6c1178a35124e021455a859101422a3c75388e711da1f8c3fa80ad271e4dd407893f4815b00cc540807f153608bc51a80211496006c0e58132814300cc540807f018e2a6a042c033150201fc54d81df003501fe0108a4b014228d41ed80331502021455a8759151e01fc07384ff002d01fe0508a350042292c1ca807f0036049c9b44085814228d403f802114960efc1ed803315021d640428a8f01ce0b1402d8a7101ca297a050c0331502006c9998017032e01fc0108a4b06924e3c5478085156a1d84050884326d20e4c52f929d243602743628a70814300cc540801b2666005c1a48085156a1d840108a4b00fe4e3c54782c3179e04e41d78197213242549fa93f1259a4c1c09280c50e5e1a9416380a101ae26cc110824f031a07541818205248603d2050c021149601fc84c824d27e1021603f8021149606ac00d407f87b600cc54080211496006c19181d12666005a019c021149600cc54d807f039a05d203fc0331536008452580fb003500ce00d85490042292c00d807f002e0f341a38139025a076455a803310a901fe0108a4b00364c5451a802902721acc55a9311151e0ad415d833b01420272010c085151e4d6409c807f1502013400b801b00422a6c45b812501d2076455a408580fe2a04026801706720aec0108a9b000e28d407e801b01d24a4c55a407f80422a6c00d80c7151e0e9402680e9156a001c51a8591074630c445b807105a2164c290807f02ba1c54280810d28d6061428f4021803616a40568a8101c204e40428ab5037e005c9178a8f066e0aec01091f101f229c20dfc0ad150206fc1eb8245151d06fe0428ab501c204e400d84870c0a28d2042c0e1027202b4540801b0b5206fc00b8245151e0f5c04241bf81c204e40568a81003648bc0f58a8e81c302b45409359151e0cdc07082450436005a070d359151e02b4540801b004229c44f4889b002e28d40eb81be815b006c0708017015a006c0708017245e2a3c19f933310ce28d210dc9e90435038607088b3146903860eb83db01ce0e5400d854901c204e20dfc427002d008600d81bf0042027494e8a5e848b006c36b82d084633f8400b8f65044705dc0b9816d1be63afc0be8f0e83d30a8c0824087868e1c6c0a58087007207641188a468357049c36841538aa2006a07dc127284d03de014813880af006c01182d08053152400d40238052296c0118a5700ae28fc96288ed0fea01345088821116628a202bc057013a00a452d801b0aae006c0748a67000e28a42c883a31862031445b83d30332008c52b83a50a4203dc161855500020e3407d82452776295207bc01b0b524dec2908a59130a3e7c03f830d07da1c54198405780520ad452d402981ee299c0148a570036015c51f81531166296451481e90aae284202bd2cf11da1fd447387e301ee299c1e087370052241c2bf8a1100ae28a42c881cd037203c490740f78052295c07b8a59259e23b43fa8153147e527427f8a1082a7006c917841d1422181451440f7867e06ac01488b314ad00a6014804d142100a60148a670722006c07b8153044629641db845310c228fa0a9c82f11d24b3a07bc345145203dc0eb8a590e7a04c41c040f9824a10b2014c71b0046296c1a283c10071008e00d8251004628440148a29073603e453385910d6601fc51f922f14b103e60118a1100364c440748a5901f228fa011c34704a2006c0118a6701d2021c51f402384a2006c1ce834700464bec0a9425180361c5438d885514cd03de51480f70c0a284207bc01b245e03dc51f40cd819a29aa054cab5147a02a4533420d80d60832059c8fb24da02ca126c0cd14e1092e068801681ab0f3406a42499fe23f640878fe081ab11e406a41959fc206547ec423187724ada0d4c02d0dc5066e0c2801a818f0e9400d834d0586066c063854f0491031e00d819b0a9e066c00d80c70f160ad40d482af046214fc29e84a8846308c400d419b8036031c3c582b505860d341d281570352066c12482af04631a7c37d823084933724a5342318b92018a0cdc8d1033508be383801a843f500435488e284372ad431e8a708417082c10d40478b3216a402342198b92006a106c0910a9226120ffc5951f5907e6016865c80c7018c0fc9035021641220fcc135021e40aa031d01720060474806405fa04641040898e10805b08b4016403b83f237e2016c611041a00b4001823d0c1e182c30686590cb617540318fe5201a41447e2803b1f261ff485d81ff04323ed4744911b00bd07fe106802d0c16018c307865b047e086a031c6592236018a033cfd51fb608fc10f40638c2208340168003047a183c306865b0baa17d403382191f6a4a040e7806303fe017c73f8e8b13ea39520ffcfbb1f8e2244124405f80be37e47f3927711224162031c80b22de07fc4079235045e3fa47dd8fe71cfe3bdc330828b00c622447f5422f85b237ec746855b1ed9019e308820d047a183c306865b00ce202c8b7823f045d019e11e820d0c1e196c11f823100ce08a2118c2311b9d019e0338de9205a016493b862d1f5e050c7d282fd04963c1a033c067111e430c8f082fd028641c42a08db102263bfa125c54120e109263a98fc881df03bc80a422f8006073c0bd8f9304533f547ed821f82263752016c23f045a196c8dc85c90cb2175411e865b237213bc2ca86110c1e) (ReplayFast.packedGroup 6 0x86406781011ef63b4c0d091ce820349e410c8e48819f086470640818102038406782191c1a006410c9064819f038404081ed03e102060408101019e038444880dd21663f34a688f1b06f6203c91a851718923b2a067c081202e18e47da8e8325023c0c0ec81bf1ea2033c0db414380521f52060d0bd018104060408e0101c300a432b40818102378428a81011c11020608480e10286057c3ea808100a2145c761816729a23c4a0afc1430a7e145c0d941438212020409980510a2a4144080c89104e5014624a805081c304248068219204102ae05590171bc2048c80140ab815600640878dec819f3c0c7a8816b1bc100360d9800d02ae00a407080cf02023b2c12b846d1d7a042c75a4101826a047475a803b1d79038610c8ed2801b06cc0ab8029001a3b7c0b4823b1e8900360d981650202033c0708f1b04ae11b4006410184323c8a070c135023a3c0c01d8f0a819f3da40678f12807701bc021803a81af108c11f8ec101ae010c82b84bf1ca1035e06b811d026a3aba06bcebb02163aca01bc0d7006e03840b18135023a401a070c03701ae0864813810f208d00de07080d70a2a00dc821823b0eae3f7a01bc0e1006e035c08e8005020208ec7f54101808605b48708f16806f038428a804321c2001410c81850a2e00046cb80370c3a041a070c0d701c203be0778df1021240c2070c219208e08640918e1481af40dc06b8e030226406400281710a2e3b3206bd03701ae3c74002816d04763fba06bc0d7209a042c80c804321c1035e10c906c80ef125c03b40d3a04e411c0898e14817340e40848df2816308640ed405182ea06142838050815740d40898e0080e718e40fc404b809640e480480191be5012e025810f0246379a033c36101c10146073858280973814089901a808b3c140858f18807707ec0d7400d9e16042c781400380e65344001807321c21bd404291c904320074305912103f2050c49d876f02f6007411e875300cd000e37a800302820abc34f400380e6534410c8073001a1bd404282651eb201346de821102463d347b3819b0a2a1bbc0fc863b000600a47b682550c423ce4303898505fa15da006c04d02be005c37a8073043202140068d810096011400181e529a20074305912103521bbc0fc81430076095406b862112761dbc0bd82a30c0e1c140e38305040100360af801700121bd4039818d0202086400080b900a20034055801d040614fc0b980b081570004080818d002e034c12d4051a65e0ecc34f400d802e034c00480d1039e003402886150a0e00a42c189850156199c1eb869d0d3209b435f400d801200340cd801d295214fc9e98e5301560f5c13e41cf84f602fa05cc6f502be005c0d486ef0dea021410c81e90171057e11f807329a200fc48080170dea086411d80850346057c0b9826083473b040b98fe2810f2a8c0438a7c80e71bd403940f3823a3c0204cd169043a208a039c263031a040410c8001010a026407980730c16448437781f912761dbc0d1814302f61d4c11e8228838f073c91580028347472415193de80e701cc09940f381320214131818d043219cc480823f04d21a7c0a081c7053607141338145004202740a99335034603ca134c90104c6026411f808504320a8c0e3c0db1156054c0e381170e92058e818904d021e404a04cc08504c6086404c8edb02c60996480823f0299058e1088dbd1e9a145c74c8167026503ae0a280ea8133026400b8153027202140a2911501390266042821902c606a437782a3020a026478a824102da3f9a0b1c163031a070c131810104320004039826504d209ec06b4269855e0342132c69f2262050489480d080e7007428b91c900e6096e283800b04b5098e4488219005204e43ea92650cae1cdc07a4075833206fc0e28075086a0f6419282e684c33ae40878eb0827704ec010418f82924482068c0d1031d07760ee8065208107f630181fd04c21ff440090bb116a14cc355929684bf04fc04e425ba686160a04bc09d09a6008200dc097003507fe0ff801a835f06bc00d4047808e006a12ccb6500350836106801a8147028c00d42539036006a052c0a5003501ee03d801a826704cc00d40cb8196006a034c069003503a6074801a84a34b7c00d424f883a006a01ac03500350936396801a848b17a400d422f8f5a006a112c5c1003508863b2801a843722dc00d420590aa006a0f5d3c30035077e618801a83b34e9400d41d59852006a0e6d29d0035071e917801a837f49d400d41ab838e006a0c8c5a7003506362df801a830b16f400d41758b26006a0aec787003505263c6801a82831e2c00d412789ca006a086c5cb003504062e2801a81fb170c00d40fb8b2a006a07cc01b0b2a18d463490810d8103d607a80f91bfa04d470140f9803204dc82640f5a0323794084901281df04740918dfc81cf006c2aa800081cb3bfc783810f1e2103862e68248810b021401040d78fd2006a067c1651d85031e7069055024240f205ec8e9110614ba056c0650271029e6db8dc702da3762050d1bb0201027e03a915e812f027c04b9144810b02f404e407f805a4482030c1f301dd00ce11280210746357c46e88bf10d6235443790950cf6163c0c88479257e134c354814922120be48528727091a20ec36984c7014e043c2918061019e1f340a040218042292c0198a8100fe)))) (q (q (ReplayFast.packedGroup 6 0x11cc01d801c805f13340ab814e803b36dc01781370812133401084851e46015404b86c900923c7c00e85fb0cbe3bd431380590105012622e86db1e1e12f4793403b899a012401d8f05047e053a024c4cd1e1e011408e846d1e3d00fe6db8cbd08ae0064782803f00a204cc07f8ee2807f115c28b80191e0900d68d586a900bd00c60cb84a5031245a2009c035009a000400185170a0e04e400980d100620634032825f206500c68b48197095a0122009c0350062066c0c680128063333466a811d19a1004e02680350006000409c80cf0306010c0488013007e054c28b85150a0e12740b09057012201b48dd825f1eb23ce474c8e611c4a3dac071803101260a2c567403f82ea141c04284211ee233442eb818d1b0900d602680010006061410c803501a233a425084ee806b061428b8507032e12840244015801e0512001c015000601340088219001e012c046823b0492061c0b9816d007e05f40a28f1e802b000c10c81390096023411d822b002a00d201fceb7021e3b3a01ac04d01a20864007807b03b900560018219011a012c0738185009a065c01f88b30306019c0bd8721288e47bc24c850a800704e401a801d002a00f4056804d003a000c031806b007e24d40108071091612247ff406b809a005c0a6801d030603940b6823b018d00f605681ae802b0134047803d002a01f404088b3001e0134047937100d6053403e80b7036200fc07281390556015c0268099025a05b40fa808681332864509826b03dd023e007906b0ae606d2040c00f009a03440a6407d801e02b40a481ae80e338d471b81351c6501a606090c280a70cbc90387210141006e00d909e808f511c068403584be03aa019c69f0df60372015c71b073a0552011c4ef001f008c029817f009a005c007802100fa086415a802b0dfa1bdc040804b0a2a096401482b1027207dc0d4402b81fa039c019805d02fe534403a4023916600cc003817f009a014c00b800f00fa086404d80ed0056001c0df802729a20f5c011402b916600cc003817f009a014c00b800f01da026c10c80e700fa00ac02394d1016500ae003810300ba0134110825300ea008e1b08194801f00cc011800f055600d2007c02b0066008c073805d0332014c00782b1008d003e038800f013100ae026817f0066008c01f80070056009c01a83d70432047c1b085cd1bb100fe034803f02fa415c0df402382fe013401182ab115600cc02e804d02fe070c01383d70419008e37f82b500661bdc0268053002e05fc07380fd00464d6447a8dd904660ac46e580bf011e015a011c021010204e415582b1017e008c34180bb0152367205dc05d033244fc12c837303564e9c284401580ba415c04881c3002a032a019c2ab006502ce37e804a8137014c07381850a2e141c0244033809a014c00b84cd0042026c01982b503a203545364033806629040298021009a005c15a8a47214a239c47790a10f6a0d244c18a3f039a294c60b84148137026c05982b5148d02ce04d8a4110660ac451f409b80a6013400b805b979e03da019c053013600840e78033056a0f3405980bb019a016c4b640cd899a04f4536405b846e0e8c0268053002e174410780cd0222016c534411180a60084266813c8177026c0198053039e0ad41e680b3046e0084266896d12d204f452a40b38042013400b81cd0166015c1a489d512d900ce5138033148e0e5402680531482073c0e480168067014c0e7803300a60084513858f08f213340e681d5022209fc727409b80a601340e381d901b6014c0bf804d028639740ed8e17017624d48b3809b0032398a0edc17f00a6050c72e8021091639943798e6a83b3013415a80d101b605fc0588e5e839f013402981c7856a092a04dcc21184605fc8ab915b0bbe026c0f54193897e395a03dc6c3053a00aa03cc07b229a01e419940f18b220e8c0c98737079a1acc962920f11ce23b43f188f10fea03c40dc41b581f612d437a810c83532a8c3418a5a819f033c0d441b3a08e41840908e14835f40cc81c81352011033e067812102123d6a0d4cf59036a3d9a0cdcf711eee04747b2418784463f820a7cf19026a3c7a079c05d293d0396072814f01e63bf20bdc017049208c40b68f05021e3c7a0b8c04309c5058e112822f03fd058600281530a4e097c7ac41539db23b7408e8eda808b0114787414f826a042c78440f381e60392091c1051e4903be077904d1c06048481b41018f82056c164930881931d74463909510fe1e0496292cd07722b8c02e81c5024a0582024c175032e45a41d9858300920322067cdbf023a36ea05cc1010172033c0908e048203413c81981231bfd033e08e80b8818f061c063810b026a3f72063cfd7023a3f4a040c081016300a4056408181620204055820b2056145c014804d1d7a04e47ae81710022286412f8737259a031c47388e902ba42844418a250bd64b02058c0810156082c0588ded1bee38340a784bd1c0d02c60558081016237b46fb811d1c0102c60588109024240d2058d049024640aa055c081019e02c4055817b0266145c080817b02c6014c25285cf02a602740cd812301b2390a0cdc0c32069054e0a9813900ca051481a417b82c605c428b810082c73d740918f7282033b2c0918ebc8163020408080b082bf28640ea8a248067294c0198a268203013493c851722d2) (q (ReplayFast.packedGroup 6 0x4c026801b143200a445980870271006e026801700320f0401481392536239c47490a11106055c45980ad0bd6449c50a857f148500660028013056a4d641eb81c5024a04e40138017009a006450c8087069e093c518859102ae02b4a59888111064284474814726821c5408d8a6c8033001400c4017800a003c0098a97056a2a8c00b8a5300330f5c9ac81c50272049496788e902ae220c05694b2802f004c0268a25056a2a8c0e8805a801f0ad40028019067e0bf4009800f009a006c00b8157144a03ec000873927661c6c50a8029116604e404480ad0e92034496780c911d2192c441852f024a10b40df8075115603ba00dc019005204e4098873d0272055c96780ad01790066014804d143204e4098873d02ae02b40c5852e80270014007809502ba0432002c013013a0014354818d030a416c0ab813e800b1efc0024013856a0012004c71504090016026800505560074019801d032204e496288ed0fea06f4092818d02ae0022002c19100261d2409c873700460012009c013004600d400d802f003a0f3400c88a511da1fd40dc81250061008e00e8191027201740688023029652f42814035803a00ce0c8813900ba09ac0118bce8027007400d934d005e00741e68019037606f40118125002600c610b819100a500be02e80db052e00bc0c8805d0762031400e801902720cbc018802306ca229447687f528a2285a018c191018a00741e68139063e4fc2017c19100ba0ec4a2180db018a007400c872f0e92081c1ea802f240e1c849be81790c6e0a8c10489bf23ce011c907402f80ba0a5c06d402383a2052a00ec023032204e400e814a8047064409c805d0296283c1e0834900721c54011818d1849008e1e083490072294c38d8414803b01745078605144d006600c819100ba06340ab81830039006600c818d02ae007200dc191022d006602e819102b60c54189831b0032006c09c8157031a061439b81b28037064431c8078803306340c2815729a202e2009c09d002e017406d86c30d5209ac0098e668017002c00883a70271002e026815b0e920ad400d8019054a00cc0a0800a80330064005401b8d86048a00cc01107e63be40028177043236d478b823f03a63c3401b846b0036064a00ac64302f1004e33180d0801b11e43cd40098032003401180130012006400a800f013a116c01a4015802a004a00ec23b0011006611f800880270034004804d0026005c07d825103a608fc01e401380120134006800b003205940b6801d0482008c03792a90025008e0148002803b3ab47ec8fed254e042c0378186803306940cf806f04824aa47a481691d41004e75b8ec9026a3b3a006c04d001208ec01485170012010c048806d20ae1154009800d0016022c28a82f7027200640c08131003a3afc08e80d6803b05a47f08ffb00d23ef200cc0ad1d7e3f8416b8a14802708d4004400d8012119c00780430016013428a818508aa145c12c8171003200a400b87fb0272004c006812d055e02ba00cc04d030a145c000800b094a00c400c8c73194633a40d08165141900660c284a08013002c004800f005e175400c85170426008c04e801d007641bc039807f0c761aa476a8fd1208241e441c8e108077003c026809d01fa145c0d6803f1eed007600a80088033002407e8185009a00040058019003a192c0258075008210d46a6809f03d50076004800f013a00bc00e804b0c7e00d63549068803b0024007809d00e600d200cc02f0012003c005802300320114039807f235618ec0f080d300be05ac6f380a71ba208e428c81e706f6372c123880b0c121c1435a40198012008c017800b0c96006402586430a32007470a402f8012003c0fc803b005e012a00cc01902d60912022c1591c090106007809d01863ddc0db8e8e8077002400781f9030a013400085170046005c04e84a5006200ec01fc0c31d9e0364722403b99d20142011c00b01fe0462004c0090046192c05c802f8052489a011c0090c9602e432180230032042480a90610a2a252a011c64b0172190c6ff8e15026a379c28a801d8ea2384a004c0091bfe381400e8009004604ec6ff4023801238140178dff004607cc28b823d02dd008e07d8022805f0024702804d002e03ec01780b1004637ca017cdff003b18d431c81508013002482780e1016240ca004c01d001201840398639026e3ed474284c10dce408a004c00b04be048400486e72082145c75f822d1f8618b411e8c491fc21ee485d8fa4801301340908517001203ec31c8023844e0432004c7fb002e00240148167119a3afa00ec0b9005210d48768e8f0982069a008c04d0021002e00e8f19001e008c093800b1e3e00bc0398f0e805f002c78f801d1e32008c0938483001e32f465f802f1b6e044c0168f05030a49e444684a32356041c711863b01563c9c0278ef503fa3bc2017c00b047e3c7a005c01d1e32008c0938cbd197e06140058f0f021e1284782400b809a007478c8023024e120c65e8cbf007e116c03785e724ca3c9c9b8800b008207ac7118ef100ee02d4791402382ae00740118f18803b055c00e80b11e1d007600e815701c100760ab801d1e0a3c7c084811d1b6e3c3c28a8e751e521d44795401d803a00bc20484cd026e01147c78db6803b00bc22e8f0f097a3c9c00e8409099a12fc72c86e7053a03e200ec01d005e) (ReplayFast.packedGroup 4 0x9740b1400b86a600441e7804d0202090c0048003019e145c00e81a28013003c1a9807f23560aa4082819c800f0064004800b001e001c074809d002e2a5c51786a902ae030c12f81e30cfa0abc02b401782ae077c10d804d0332005c15480a2802f003c00083c7018a03ec04e801708ee14d200bc00f04be1ba2005c04d001e2a2c0ab809d216a23a43d7800f1516007c04e40098012002c00b8a8a803f0094061801e802f003c536809d148e4bb447687f50f8e04ac0268a18801700a400540098012013400b401b801e097c03282150a61005e84482a501a10026007809d009a005c06886a90016015c02a8009079a4c1c47588bf0036030c00e86d30ce619f40af81cb14790076007825e8037001412681d5099a0a32004c00f013a283c5138a4503820f1c1a0873914a6002497c4017800a003c026809d00ae005c5238a45014a002c85a86a914a60154475867d04be030c0974017800a005c0528a1915161ce42f782e0802f001400780fb002e049c02a810d00161e4200bc00f013a045407b400b822e002a009c02d031d003e007804d002e004c50b801b145e00a44598139060e00ac53d401b801e004c15a8a8b009a285c0eb801980520c1a009c019009a0ad400980d1002e00a409c801b0e8e28340788a0e803704a450c4013856a))) (q (ReplayFast.packedGroup 2 0x3c01481390e6e027406192bd001e027401481390e6e0d4c00080c3002200240058003065e08b401b4003800a003c07d810d013a030c00880130006145c12f80de80170f3c4688329002a0cba004c00f0016005c00481d300e6525c32180f48013077c008804d0006002415488aa802f00140cc841f0a0e) (q (ReplayFast.packedGroup 1 0x55c0324001801e055c04e80c30002097c10f400182ae003c0038001005204e439b809d0d52442408a88e911d6291c44187b101e6049400d400182ae) (ReplayFast.packedGroup 0 0x7b800f0002008404e87370d52442447587b1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35474 : (runProg 6 (evenMask 217) (s35474,get4 s35474 0) p35474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7735,(R u1 Z3 1)⟩,⟨(R u84 Z920 84),Z4676,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1146,(R (R Z4829 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z6140,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,Z7124,Z2752,Z2752⟩⟩,⟨⟨Z476,(R (R Z3982 u8 8) u72 72),Z476,Z476⟩,⟨Z1365,Z4967,Z1365,Z1365⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6400 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2887,Z7356,Z2887,Z2887⟩⟩,⟨⟨(R u108 Z595 108),Z4140,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1492 93),Z5188,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6681,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7486 u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7762 u64 64),(R u65 Z31 65)⟩,⟨Z979,(R (R Z4746 u8 8) u72 72),Z979,Z979⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨Z2575,(R Z6902 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨Z1200,(R (R Z4855 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1961,Z6228,Z1961,Z1961⟩,⟨Z2785,(R (R Z7201 u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4010 u8 8) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,Z5000,Z1402,Z1402⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨Z2979,Z7390,Z2979,Z2979⟩⟩,⟨⟨Z682,Z4211,Z682,Z682⟩,⟨(R u29 Z1509 29),Z5248,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6754,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7793 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),(R (R Z4770 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z7015 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1278,(R (R Z4899 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u39 Z1987 39),(R Z6296 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2836 u103 103),Z7266,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z539,(R (R Z4034 u8 8) u72 72),Z539,Z539⟩,⟨(R u60 Z1423 60),Z5047,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2225 108),Z6564,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3018 63),(R Z7435 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z771 u80 80),Z4364,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5422,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2469,(R Z6788 u80 80),Z2469,Z2469⟩,⟨Z3359,Z7597,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7817 u64 64),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4807 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z7074 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1336,Z4925,Z1336,Z1336⟩,⟨Z2047,(R Z6340 u80 80),Z2047,Z2047⟩,⟨(R u88 Z2870 88),(R Z7305 u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,⟨(R Z1462 u124 124),Z5109,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),Z6612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7458 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z799 u8 8),Z4499,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5549,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,(R Z7704 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7740 u64 64),(R u65 Z19 65)⟩,⟨Z934,Z4695,Z934,Z934⟩,⟨Z1712,Z5719,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6875,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3724,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1165,(R (R Z4836 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1940,(R Z6168 u64 64),Z1940,Z1940⟩,⟨Z2762,Z7147,Z2762,Z2762⟩⟩,⟨⟨Z491,(R (R Z3990 u8 8) u72 72),Z491,Z491⟩,⟨Z1375,Z4973,Z1375,Z1375⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6420,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2908 49),Z7364,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u108 Z607 108),Z4156,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1496 93),Z5212,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6692,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3305,Z7495,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,Z7770,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4753 u8 8) u72 72),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u39 Z1783 39),Z5966,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),(R Z6941 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z4863 u8 8) u72 72),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1966,(R Z6236 u80 80),Z1966,Z1966⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7244,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z517,(R (R Z4014 u8 8) u72 72),Z517,Z517⟩,⟨Z1407,Z5007,Z1407,Z1407⟩,⟨(R (R Z2210 u44 44) u47 47),Z6524,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u106 Z2991 106),(R Z7396 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z714,Z4230,Z714,Z714⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6759,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R Z7538 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,Z7803,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z4774 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨Z2626,(R Z7030 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z315 39),Z3859,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1292 93),Z4908,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6310 u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2840,(R Z7271 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z548,(R (R Z4042 u8 8) u72 72),Z548,Z548⟩,⟨(R u60 Z1432 60),Z5060,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6578,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4427,Z776,Z776⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2478 108),Z6798,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3376,Z7610,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7839 u64 64),(R u65 Z115 65)⟩,⟨Z1120,(R (R Z4813 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u108 Z1858 108),Z6062,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),(R Z7080 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2070,(R (R Z6346 u64 64) u80 80),Z2070,Z2070⟩,⟨(R u88 Z2875 88),Z7311,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z568,Z4088,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5123,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z6628 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7463 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5587,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6848,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,Z7709,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7745,(R u65 Z23 65)⟩,⟨(R Z959 u20 20),(R (R Z4736 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6880 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3756,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1172 u24 24),(R (R Z4843 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z6180,Z1948,Z1948⟩,⟨Z2775,Z7165,Z2775,Z2775⟩⟩,⟨⟨Z497,(R (R Z3998 u8 8) u72 72),Z497,Z497⟩,⟨Z1383,Z4980,Z1383,Z1383⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6436,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2934 113),Z7371,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4174,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z6706 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7518,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7774,(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1814 u103 103),Z5974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6953,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4871 u8 8) u72 72),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨(R u63 Z2802 63),Z7249,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z522,(R (R Z4026 u8 8) u72 72),Z522,Z522⟩,⟨Z1411,Z5016,Z1411,Z1411⟩,⟨(R Z2215 u47 47),Z6536,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7403 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1533 93),Z5271,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2450,Z6771,Z2450,Z2450⟩,⟨Z3335,Z7543,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z7809,Z87⟩,⟨(R u93 Z1088 93),(R (R Z4780 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u108 Z1846 108),Z6014,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u60 Z2645 60),Z7047,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨Z1309,Z4912,Z1309,Z1309⟩,⟨(R u39 Z2032 39),(R Z6318 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2852,Z7285,Z2852,Z2852⟩⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,⟨Z1442,Z5068,Z1442,Z1442⟩,⟨(R u108 Z2275 108),Z6588,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3054 60),(R Z7448 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z783,Z4447,Z783,Z783⟩,⟨(R u93 Z1581 93),Z5510,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z6817 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3417,(R Z7629 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,Z7846,(R u65 Z125 65)⟩,⟨Z1131,(R (R Z4817 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u108 Z1862 108),Z6096,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,Z7085,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3938,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z4953,Z1354,Z1354⟩,⟨(R (R Z2080 u72 72) u103 103),Z6362,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2879 88),(R Z7319 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z576,Z4103,Z576,Z576⟩,⟨(R (R u29 Z1483 29) u61 61),Z5139,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6664,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R (R Z7467 u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),Z5608,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2520 113),Z6854,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,(R Z7722 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,Z7757,(R u65 Z27 65)⟩,⟨(R u84 Z968 84),(R (R Z4740 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,Z5864,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6887,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),(R (R Z4849 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,Z6204,Z1954,Z1954⟩,⟨Z2781,(R Z7194 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4005 u8 8) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1395,Z4992,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6496,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u60 Z2957 60),(R Z7376 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4184,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5233,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z6712 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3316 u124 124),Z7525,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7786 u64 64),(R u1 Z44 1)⟩,⟨(R u84 Z1030 84),(R (R Z4763 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7008 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3823,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,(R (R Z4890 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1975,Z6286,Z1975,Z1975⟩,⟨Z2817,Z7257,Z2817,Z2817⟩⟩,⟨⟨Z533,(R (R Z4030 u8 8) u72 72),Z533,Z533⟩,⟨Z1416,Z5025,Z1416,Z1416⟩,⟨(R u108 Z2221 108),Z6548,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7415 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z747 u47 47),Z4248,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1553,Z5281,Z1553,Z1553⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z6783 u80 80),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3351,(R Z7566 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7813,(R u1 Z91 1)⟩,⟨Z1102,(R (R Z4801 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1850,Z6022,Z1850,Z1850⟩,⟨(R u84 Z2667 84),(R Z7067 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z4919,Z1322,Z1322⟩,⟨(R u39 Z2038 39),(R Z6330 u80 80),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7298 u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,⟨(R u84 Z1450 84),Z5093,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6600 u64 64),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7453 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z790,Z4464,Z790,Z790⟩,⟨(R u93 Z1593 93),Z5528,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6838 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R Z7696 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R Z7851 u64 64),(R u65 Z129 65)⟩,⟨(R u88 Z1135 88),(R (R Z4824 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6112 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2743,Z7091,Z2743,Z2743⟩⟩,⟨⟨Z465,(R (R Z3978 u8 8) u72 72),Z465,Z465⟩,⟨Z1358,Z4960,Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z6384,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2883,Z7351,Z2883,Z2883⟩⟩,⟨⟨(R Z588 u44 44),Z4114,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1487 93),Z5155,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,(R Z7481 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z901,Z4600,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5623,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6859,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3471,(R Z7729 u64 64),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7736,(R u1 Z5 1)⟩,⟨(R u84 Z923 84),Z4679,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6872,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3719,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1148,(R (R Z4832 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z2754,Z7132,Z2754,Z2754⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z3983 u8 8) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,Z4968,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6408,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z7357,Z2893,Z2893⟩⟩,⟨⟨(R u108 Z600 108),Z4147,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1493 93),Z5208,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7488 u64 64) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7765 u64 64),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4747 u8 8) u72 72),Z980,Z980⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z6931 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4857 u8 8) u72 72),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1962,(R Z6230 u64 64),Z1962,Z1962⟩,⟨Z2786,Z7206,Z2786,Z2786⟩⟩,⟨⟨Z506,(R (R Z4011 u8 8) u72 72),Z506,Z506⟩,⟨Z1403,Z5002,Z1403,Z1403⟩,⟨Z2203,Z6516,Z2203,Z2203⟩,⟨(R u106 Z2982 106),(R Z7391 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z694,Z4212,Z694,Z694⟩,⟨(R u29 Z1510 29),Z5249,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6755,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3323,Z7535,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7794,(R u65 Z65 65)⟩,⟨(R u84 Z1039 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,Z5996,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7022,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3847,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),Z4904,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1993 39),(R Z6298 u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7267,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4035 u8 8) u72 72),Z543,Z543⟩,⟨Z1425,Z5052,Z1425,Z1425⟩,⟨Z2231,(R Z6566 u64 64),Z2231,Z2231⟩,⟨Z3045,(R Z7438 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z772 u80 80),Z4377,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5429,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),(R Z6789 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3361,(R Z7604 u64 64),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z7835,(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z4808 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),Z6046,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2694 49),(R Z7076 u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z4926,Z1341,Z1341⟩,⟨(R Z2056 u8 8),(R Z6341 u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2871,(R (R Z7306 u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5115,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),Z6616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7459 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z803 u8 8),Z4508,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1629 u64 64),Z5553,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2513 113),Z6845,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7706,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7742,(R u65 Z20 65)⟩,⟨Z936,Z4716,Z936,Z936⟩,⟨Z1731,Z5723,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6876,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3733,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1167,(R (R Z4838 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1943,Z6170,Z1943,Z1943⟩,⟨Z2768,Z7148,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3992 u8 8) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,Z4975,Z1376,Z1376⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6428,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2921 113),Z7365,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z611 108),Z4167,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1498 93),Z5213,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6693,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,Z7513,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7771,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4754 u8 8) u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6944 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3793,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4864 u8 8) u72 72),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1967,Z6244,Z1967,Z1967⟩,⟨(R u63 Z2796 63),Z7246,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z518,(R (R Z4015 u8 8) u72 72),Z518,Z518⟩,⟨Z1408,Z5008,Z1408,Z1408⟩,⟨(R (R Z2211 u44 44) u47 47),Z6528,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u106 Z2992 106),(R Z7397 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z718 u80 80),Z4231,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1530 93),Z5263,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R Z6763 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,Z7540,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7804,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z4775 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨Z2628,(R Z7033 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z316 39),Z3860,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1293 93),Z4909,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6312 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2841,Z7278,Z2841,Z2841⟩⟩,⟨⟨Z550,(R (R Z4043 u8 8) u72 72),Z550,Z550⟩,⟨(R Z1434 u20 20),Z5061,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6580,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3049 u124 124),(R Z7444 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z778,Z4432,Z778,Z778⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5476,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2485 u80 80),(R Z6805 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3382,(R Z7611 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7841 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1122 88),(R (R Z4814 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1859 108),Z6072,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z4933,Z1349,Z1349⟩,⟨Z2073,(R (R Z6348 u64 64) u80 80),Z2073,Z2073⟩,⟨(R u88 Z2876 88),Z7312,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z570,Z4098,Z570,Z570⟩,⟨(R u29 Z1474 29),Z5127,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),Z5594,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2517 113),Z6850,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,Z7710,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z7746,(R u65 Z24 65)⟩,⟨(R Z960 u20 20),(R (R Z4737 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1736 u42 42),Z5805,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),(R Z6882 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),(R (R Z4844 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨Z2776,(R Z7169 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z3999 u8 8) u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1389,Z4981,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6440,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2942,Z7372,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4175,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6708 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7521 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7775 u64 64),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4758 u8 8) u72 72),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1815,Z5976,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,⟨(R u88 Z1242 88),(R (R Z4872 u8 8) u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1972,Z6272,Z1972,Z1972⟩,⟨(R u39 Z2803 39),Z7251,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z524,(R (R Z4027 u8 8) u72 72),Z524,Z524⟩,⟨Z1412,Z5017,Z1412,Z1412⟩,⟨(R u108 Z2217 108),Z6538,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3003 60),(R Z7405 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z722,Z4239,Z722,Z722⟩,⟨(R u93 Z1534 93),Z5273,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6774,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3337,Z7544,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7810,Z88⟩,⟨Z1091,(R (R Z4782 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z7054,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1310,Z4915,Z1310,Z1310⟩,⟨(R u39 Z2033 39),(R Z6320 u80 80),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2861 u64 64),(R Z7286 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,⟨(R u84 Z1444 84),Z5071,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2277 108),Z6592,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z3056 60),(R Z7449 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z784,Z4448,Z784,Z784⟩,⟨(R u93 Z1582 93),Z5511,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6829,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),(R (R Z4820 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1864 108),(R Z6098 u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z3974 u8 8) u72 72),Z455,Z455⟩,⟨Z1355,Z4954,Z1355,Z1355⟩,⟨(R (R Z2081 u72 72) u103 103),Z6368,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2880,Z7323,Z2880,Z2880⟩⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,⟨(R u93 Z1484 93),Z5142,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z7474 u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),Z5611,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2521 113),(R Z6855 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7724,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7758 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),(R (R Z4741 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u106 Z1752 106),Z5874,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2557 113),Z6897,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,Z6212,Z1956,Z1956⟩,⟨Z2782,(R Z7196 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z502,(R (R Z4006 u8 8) u72 72),Z502,Z502⟩,⟨Z1396,Z4993,Z1396,Z1396⟩,⟨(R u106 Z2180 106),Z6500,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z2959 60),Z7383,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5235,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6714,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3317,(R Z7530 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7789,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4764 u8 8) u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,Z5988,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7011,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3826,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6288,Z1976,Z1976⟩,⟨Z2820,Z7259,Z2820,Z2820⟩⟩,⟨⟨Z534,(R (R Z4031 u8 8) u72 72),Z534,Z534⟩,⟨(R u60 Z1417 60),Z5027,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2222 108),Z6550,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u60 Z3007 60),(R Z7421 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z748 u47 47),Z4336,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1554 29),Z5283,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z6784 u80 80),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3352,Z7580,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z7814 u64 64),(R u1 Z92 1)⟩,⟨Z1105,(R (R Z4802 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1851,Z6024,Z1851,Z1851⟩,⟨(R u84 Z2670 84),(R Z7068 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z4922,Z1323,Z1323⟩,⟨Z2041,(R Z6332 u80 80),Z2041,Z2041⟩,⟨Z2867,(R Z7299 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z561,Z4075,Z561,Z561⟩,⟨Z1451,Z5100,Z1451,Z1451⟩,⟨(R u108 Z2286 108),Z6606,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7455 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z793,Z4471,Z793,Z793⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6839,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,Z7697,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7852 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),(R (R Z4826 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),Z6120,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z7092,Z2748,Z2748⟩⟩,⟨⟨Z470,(R (R Z3979 u8 8) u72 72),Z470,Z470⟩,⟨Z1359,Z4962,Z1359,Z1359⟩,⟨(R Z2107 u42 42),Z6388,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2884 88),(R Z7352 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z591 u44 44),Z4115,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1488 93),Z5159,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3229 63),(R (R Z7482 u64 64) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z904 u20 20),Z4604,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5653,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6860,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3472,(R Z7731 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7738,(R u1 Z11 1)⟩,⟨(R u84 Z924 84),Z4686,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3721,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1160,(R (R Z4833 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1936,Z6150,Z1936,Z1936⟩,⟨Z2755,(R Z7136 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z486,(R (R Z3984 u8 8) u72 72),Z486,Z486⟩,⟨Z1369,Z4969,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6412,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7361 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z601 108),Z4152,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7492,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R Z7767 u64 64),(R u65 Z34 65)⟩,⟨Z988,(R (R Z4749 u8 8) u72 72),Z988,Z988⟩,⟨(R u39 Z1770 39),Z5962,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z6938 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3771,Z255,Z255⟩,⟨(R u88 Z1229 88),(R (R Z4859 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1963,(R Z6232 u64 64),Z1963,Z1963⟩,⟨Z2787,Z7207,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4012 u8 8) u72 72),Z512,Z512⟩,⟨Z1404,Z5003,Z1404,Z1404⟩,⟨Z2205,Z6517,Z2205,Z2205⟩,⟨(R u106 Z2989 106),Z7393,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z695,Z4216,Z695,Z695⟩,⟨(R u93 Z1527 93),Z5254,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6756,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7795 u64 64),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z4772 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1830,Z5998,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z7026 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u93 Z1286 93),Z4906,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1996 39),(R Z6300 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7268,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4036 u8 8) u72 72),Z544,Z544⟩,⟨(R u60 Z1426 60),Z5058,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7439 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4399,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2473 108),(R Z6791 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,(R Z7836 u64 64),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z4809 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z6052,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z7077 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z4927,Z1343,Z1343⟩,⟨Z2067,(R Z6342 u80 80),Z2067,Z2067⟩,⟨Z2872,Z7309,Z2872,Z2872⟩⟩,⟨⟨Z566,Z4084,Z566,Z566⟩,⟨(R u29 Z1469 29),Z5117,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7460 u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4519,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5557,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6846,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z7707,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7743,(R u65 Z21 65)⟩,⟨(R Z957 u20 20),(R (R Z4733 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1733 u42 42),Z5759,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2550 113),(R Z6877 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1170 u24 24),(R (R Z4839 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,(R Z6174 u80 80),Z1945,Z1945⟩,⟨Z2771,Z7149,Z2771,Z2771⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3994 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1378,Z4977,Z1378,Z1378⟩,⟨(R u106 Z2171 106),Z6430,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2928 113),Z7368,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4168,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5218,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z6700 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3310,Z7514,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7772,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4755 u8 8) u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1812 u103 103),(R Z5970 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1236 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1968,Z6252,Z1968,Z1968⟩,⟨(R u39 Z2797 39),(R Z7247 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z519,(R (R Z4016 u8 8) u72 72),Z519,Z519⟩,⟨Z1409,Z5010,Z1409,Z1409⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6532 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z2994 u124 124),(R Z7400 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4232,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),Z5264,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6766,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3331,Z7541,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7806,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4778 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1842 u44 44),Z6010,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u60 Z2633 60),(R Z7036 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u39 Z320 39),Z3861,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1304,Z4910,Z1304,Z1304⟩,⟨Z2030,(R Z6314 u80 80),Z2030,Z2030⟩,⟨Z2843,Z7281,Z2843,Z2843⟩⟩,⟨⟨Z551,(R (R Z4044 u8 8) u72 72),Z551,Z551⟩,⟨Z1440,Z5062,Z1440,Z1440⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6582,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7445 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z780,Z4436,Z780,Z780⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5499,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z6809,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7618,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R Z7842 u64 64),(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),(R (R Z4815 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z6080,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7082,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z4935,Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),Z6352,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2877,Z7314,Z2877,Z2877⟩⟩,⟨⟨Z571,Z4099,Z571,Z571⟩,⟨(R u29 Z1475 29),Z5129,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6656,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7465 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),Z5596,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),Z6851,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7711 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R Z7747 u64 64),(R u65 Z25 65)⟩,⟨Z962,(R (R Z4738 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1737 u42 42),Z5807,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R Z6883 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,Z3759,Z218,Z218⟩,⟨(R u88 Z1177 88),(R (R Z4845 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,Z6192,Z1951,Z1951⟩,⟨Z2777,Z7183,Z2777,Z2777⟩⟩,⟨⟨Z499,(R (R Z4000 u8 8) u72 72),Z499,Z499⟩,⟨Z1392,Z4989,Z1392,Z1392⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6444,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2946,Z7373,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4176,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),Z5225,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z6709 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u127 127),Z7522,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3583,Z7782,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4759 u8 8) u72 72),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1817 u103 103),Z5978,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z7001,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3813,Z291,Z291⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4874 u8 8) u72 72),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1973,Z6274,Z1973,Z1973⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7252,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z528,(R (R Z4028 u8 8) u72 72),Z528,Z528⟩,⟨Z1413,Z5019,Z1413,Z1413⟩,⟨(R u108 Z2219 108),Z6540,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7409 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u93 Z1535 93),Z5275,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u44 44) u47 47),Z6777,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3339,(R Z7545 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7811 u64 64),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4799 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨Z2660,Z7060,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u72 72),Z3873,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1316,Z4916,Z1316,Z1316⟩,⟨(R u39 Z2035 39),(R Z6326 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7289 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,⟨Z1445,Z5089,Z1445,Z1445⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6596,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u60 Z3061 60),(R Z7451 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z787,Z4454,Z787,Z787⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6831,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,Z7689,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),(R (R Z4821 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,(R Z6100 u64 64),Z1867,Z1867⟩,⟨Z2737,Z7087,Z2737,Z2737⟩⟩,⟨⟨Z459,(R (R Z3975 u8 8) u72 72),Z459,Z459⟩,⟨Z1356,Z4955,Z1356,Z1356⟩,⟨(R Z2082 u72 72),Z6380,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2881 88),(R Z7331 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z579,Z4105,Z579,Z579⟩,⟨(R u93 Z1485 93),Z5143,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6670 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,(R Z7477 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R Z1655 u80 80),Z5615,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,Z6857,Z2522,Z2522⟩,⟨Z3465,Z7725,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,Z7760,(R u65 Z29 65)⟩,⟨(R u84 Z971 84),(R (R Z4742 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u106 Z1755 106),Z5954,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2558 113),Z6899,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1184 88),(R (R Z4853 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,Z6214,Z1957,Z1957⟩,⟨Z2783,(R Z7197 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4007 u8 8) u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨(R u106 Z2182 106),Z6504,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2971 u42 42),Z7386,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4203,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5237,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6730 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R Z7790 u64 64),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4766 u8 8) u72 72),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,Z5990,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7012,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3827,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1260 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1983 39),(R Z6290 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7260,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z536,(R (R Z4032 u8 8) u72 72),Z536,Z536⟩,⟨Z1419,Z5043,Z1419,Z1419⟩,⟨(R u108 Z2223 108),Z6552,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3009 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z750 u47 47),Z4347,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1555 29),Z5308,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2466 108),(R Z6785 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3353,(R Z7587 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,Z7815,(R u1 Z99 1)⟩,⟨Z1112,(R (R Z4803 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u108 Z1852 108),(R Z6026 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2675 u124 124),(R Z7072 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3877,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z4923,Z1327,Z1327⟩,⟨Z2042,(R Z6334 u80 80),Z2042,Z2042⟩,⟨Z2868,(R Z7301 u80 80),Z2868,Z2868⟩⟩,⟨⟨Z562,Z4077,Z562,Z562⟩,⟨(R u84 Z1453 84),Z5104,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6608,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7456 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z796,Z4490,Z796,Z796⟩,⟨Z1612,Z5540,Z1612,Z1612⟩,⟨(R u113 Z2510 113),Z6840,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,Z7699,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z1139,(R (R Z4827 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z6128,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z7093,Z2749,Z2749⟩⟩,⟨⟨Z471,(R (R Z3980 u8 8) u72 72),Z471,Z471⟩,⟨Z1360,Z4964,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6392,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u88 Z2885 88),Z7353,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z593,Z4123,Z593,Z593⟩,⟨(R u93 Z1489 93),Z5163,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7484 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4608,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6861,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7732 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7739,(R u1 Z18 1)⟩,⟨Z926,Z4687,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6874,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3722,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1161,(R (R Z4834 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨Z2757,(R Z7144 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3989 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1370,Z4970,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6416,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2902 49),Z7362,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u108 Z606 108),Z4155,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1495 93),Z5211,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6688 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,Z7493,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R Z7768 u64 64),Z35⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4751 u8 8) u72 72),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u39 Z1782 39),Z5964,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),(R Z6940 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨(R u88 Z1231 88),(R (R Z4862 u8 8) u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1965,(R Z6234 u80 80),Z1965,Z1965⟩,⟨Z2794,Z7209,Z2794,Z2794⟩⟩,⟨⟨Z513,(R (R Z4013 u8 8) u72 72),Z513,Z513⟩,⟨Z1406,Z5006,Z1406,Z1406⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨Z2990,(R Z7394 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z696,Z4219,Z696,Z696⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6758,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,Z7537,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R Z7796 u64 64),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z7029,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z3858,Z314,Z314⟩,⟨(R u93 Z1287 93),Z4907,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6308 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7270,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4041 u8 8) u72 72),Z545,Z545⟩,⟨(R u60 Z1429 60),Z5059,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7442 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4403,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5433,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2475,(R (R Z6792 u64 64) u80 80),Z2475,Z2475⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,Z7838,(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R (R Z4811 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z6060,Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z7078 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,Z4928,Z1345,Z1345⟩,⟨Z2068,(R Z6344 u80 80),Z2068,Z2068⟩,⟨(R u88 Z2873 88),Z7310,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z567,Z4087,Z567,Z567⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6624,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3158,(R Z7462 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5577,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,Z7708,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7744,(R u65 Z22 65)⟩,⟨(R Z958 u20 20),(R (R Z4734 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1734 u42 42),Z5775,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2551 113),Z6879,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3741,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1171 u24 24),(R (R Z4840 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1946,(R Z6176 u80 80),Z1946,Z1946⟩,⟨Z2774,(R Z7162 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z496,(R (R Z3996 u8 8) u72 72),Z496,Z496⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6432,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2933 113),(R Z7369 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6704,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7516,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7773,(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),(R (R Z4756 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1813 u103 103),(R Z5972 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6950,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3795,Z281,Z281⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4870 u8 8) u72 72),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7248,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z521,(R (R Z4025 u8 8) u72 72),Z521,Z521⟩,⟨Z1410,Z5015,Z1410,Z1410⟩,⟨(R (R Z2214 u44 44) u47 47),Z6534,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z2999,(R Z7402 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z720 u80 80),Z4236,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5266,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,⟨Z3333,Z7542,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R Z7807 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6012,Z1845,Z1845⟩,⟨(R u60 Z2639 60),Z7039,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨(R u39 Z2031 39),(R Z6316 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2846,(R Z7282 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,⟨(R u84 Z1441 84),Z5064,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2273 108),Z6584,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3051 u127 127),(R Z7447 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z781,Z4446,Z781,Z781⟩,⟨(R u93 Z1580 93),Z5501,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6810,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,Z7625,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7844,(R u65 Z118 65)⟩,⟨Z1128,(R (R Z4816 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u108 Z1861 108),Z6082,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2726 113),Z7084,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z4952,Z1353,Z1353⟩,⟨(R (R Z2079 u72 72) u103 103),Z6360,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2878,Z7318,Z2878,Z2878⟩⟩,⟨⟨Z573,Z4100,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7466 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),Z5599,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),Z6853,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z7721,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7754,(R u65 Z26 65)⟩,⟨(R u84 Z967 84),(R (R Z4739 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u106 Z1749 106),Z5809,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2555 113),(R Z6886 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1953,Z6200,Z1953,Z1953⟩,⟨Z2780,(R Z7187 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4002 u8 8) u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1394,Z4991,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6448 u64 64),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u60 Z2947 60),Z7375,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4183,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5226,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z6710 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7523,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7785,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4762 u8 8) u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7003,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3816,Z293,Z293⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4889 u8 8) u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1974,Z6284,Z1974,Z1974⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7256 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z531,(R (R Z4029 u8 8) u72 72),Z531,Z531⟩,⟨Z1414,Z5023,Z1414,Z1414⟩,⟨(R u108 Z2220 108),Z6546,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7410 u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z729,Z4247,Z729,Z729⟩,⟨(R u93 Z1536 93),Z5279,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z6778 u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3341,Z7559,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7812,(R u1 Z90 1)⟩,⟨Z1101,(R (R Z4800 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u108 Z1849 108),Z6020,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2661 84),Z7066,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3874,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z4917,Z1321,Z1321⟩,⟨(R u39 Z2036 39),(R Z6328 u80 80),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7292 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,⟨(R u84 Z1447 84),Z5091,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6598 u64 64),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u60 Z3067 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z789,Z4455,Z789,Z789⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,Z7691,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,Z7849,(R u65 Z128 65)⟩,⟨(R u88 Z1134 88),(R (R Z4822 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,(R Z6110 u80 80),Z1871,Z1871⟩,⟨Z2738,Z7089,Z2738,Z2738⟩⟩,⟨⟨Z460,(R (R Z3976 u8 8) u72 72),Z460,Z460⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,⟨(R u88 Z2882 88),Z7345,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z582,Z4107,Z582,Z582⟩,⟨(R u93 Z1486 93),Z5146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z6672 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,(R (R Z7478 u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z900,Z4584,Z900,Z900⟩,⟨Z1659,Z5619,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6858,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7728,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z7761,(R u65 Z30 65)⟩,⟨(R u84 Z972 84),(R (R Z4745 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u106 Z1756 106),Z5956,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2574,Z6901,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z4854 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨Z2784,(R Z7200 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4008 u8 8) u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1401,Z4998,Z1401,Z1401⟩,⟨(R u106 Z2187 106),Z6512,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2978 106),(R Z7387 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5238,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6747 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7792,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4769 u8 8) u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1824,Z5992,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z7014,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3829,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1261 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1984 39),(R Z6292 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2835 u127 127),(R Z7264 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z537,(R (R Z4033 u8 8) u72 72),Z537,Z537⟩,⟨(R u60 Z1420 60),Z5045,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2224 108),Z6556,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3012 63),(R Z7434 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z767,Z4356,Z767,Z767⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2467 108),(R Z6787 u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3357,Z7589,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7816 u64 64),(R u1 Z100 1)⟩,⟨Z1113,(R (R Z4804 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u108 Z1853 108),(R Z6028 u64 64),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2681,(R Z7073 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z352 u103 103),Z3878,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z4924,Z1330,Z1330⟩,⟨Z2044,(R Z6336 u80 80),Z2044,Z2044⟩,⟨Z2869,(R Z7302 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,⟨(R u84 Z1456 84),Z5106,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2298 45),Z6610,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7457 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z798 u8 8),Z4491,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1627 u24 24),Z5547,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,Z7703,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3716,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1140,(R (R Z4828 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z6136,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,Z7120,Z2750,Z2750⟩⟩,⟨⟨Z473,(R (R Z3981 u8 8) u72 72),Z473,Z473⟩,⟨Z1362,Z4966,Z1362,Z1362⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6396,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u88 Z2886 88),Z7354,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z594,Z4124,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5181,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6680,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7485 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4616,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6862 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z7733,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35474 ok35474)
