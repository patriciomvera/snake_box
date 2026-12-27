import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s11056 : Store4 := (node (node (node (node (node (lf 155653) (lf 64327403610133) (lf 783720902826508332) (lf 155653)) (node (lf 43433863667727) (lf 15638257863) (lf 1062934733606715404) (lf 43433863667727)) (node (lf 11745452171) (lf 9372058511608756486326) (lf 8559955857719852957704) (lf 11745452171)) (node (lf 1597507) (lf 3244397) (lf 1044942872669519940) (lf 1597507))) (node (node (lf 2483101701) (lf 1827027) (lf 98967589650476) (lf 2483101701)) (node (lf 936828446616682632) (lf 16980484331) (lf 738675561106538518) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 1153060609606975724) (lf 7305793435686459179020) (lf 855780147877691534)) (node (lf 5973270597) (lf 107214061830190) (lf 1107999865461997648) (lf 5973270597))) (node (node (lf 2617319431) (lf 15101321425) (lf 918828887218683948) (lf 2617319431)) (node (lf 1286299) (lf 17248936173) (lf 1062940781927301158) (lf 1286299)) (node (lf 31339772698647) (lf 3178761) (lf 8560172037099036901396) (lf 31339772698647)) (node (lf 5973352457) (lf 14362894422) (lf 5973352457) (lf 5973352457))) (node (node (lf 1122313) (lf 15638241477) (lf 936833943771676680) (lf 1122313)) (node (lf 1351843) (lf 9224480056519836713138) (lf 1044949473161969744) (lf 1351843)) (node (lf 1466523) (lf 3162407) (lf 1153035864822644772) (lf 1466523)) (node (lf 1062963875027697804) (lf 954858784151855150) (lf 1062963875027697804) (lf 1062963875027697804)))) (node (node (node (lf 1138821) (lf 134154714382484) (lf 117657408553038) (lf 1138821)) (node (lf 6420178585566483398790) (lf 16040911015) (lf 882790748645785614) (lf 6420178585566483398790)) (node (lf 7315234853) (lf 141303956283625) (lf 882780299661443080) (lf 7315234853)) (node (lf 1728707) (lf 3277175) (lf 936857580050448454) (lf 1728707))) (node (node (lf 4630814725) (lf 1728667) (lf 123156845821996) (lf 4630814725)) (node (lf 14295408787) (lf 16980484269) (lf 1130512369127571492) (lf 14295408787)) (node (lf 1071961176664227982) (lf 1139548161054703804) (lf 7674737324360576057356) (lf 1071961176664227982)) (node (lf 7047094343) (lf 13087506460) (lf 7047094343) (lf 7047094343))) (node (node (lf 2617434119) (lf 1925351) (lf 963865983540903982) (lf 2617434119)) (node (lf 846763051944411276) (lf 17248936145) (lf 936856485035114564) (lf 846763051944411276)) (node (lf 9076653869361651925158) (lf 3244301) (lf 7674593222366639472676) (lf 9076653869361651925158)) (node (lf 15772246155) (lf 16913031292) (lf 15772246155) (lf 15772246155))) (node (node (lf 79174032212100) (lf 15906676901) (lf 1071941932593037320) (lf 79174032212100)) (node (lf 10773132750418740527108) (lf 139104933028053) (lf 127553751547992) (lf 10773132750418740527108)) (node (lf 16980123837) (lf 3326247) (lf 936849883469054008) (lf 16980123837)) (node (lf 44535523106831) (lf 1008918479804039244) (lf 44535523106831) (lf 44535523106831)))) (node (node (node (lf 1204359) (lf 65426915254295) (lf 123155772080156) (lf 1204359)) (node (lf 783713206178758790) (lf 197919140266084) (lf 1044920335231418382) (lf 783713206178758790)) (node (lf 1062952877763674276) (lf 1153058410315186360) (lf 891787498916200456) (lf 1062952877763674276)) (node (lf 1630279) (lf 3359103) (lf 1044943972181147718) (lf 1630279))) (node (node (lf 13221568645) (lf 794701) (lf 123156980039726) (lf 13221568645)) (node (lf 14429905047) (lf 1957999) (lf 1044925283906158628) (lf 14429905047)) (node (lf 1482805) (lf 17249067261) (lf 8781388847497343172622) (lf 1482805)) (node (lf 7047012361) (lf 11544059948) (lf 7047012361) (lf 7047012361))) (node (node (lf 11208302727) (lf 8929278100447367282850) (lf 698136016694919176) (lf 11208302727)) (node (lf 1286289) (lf 17248886993) (lf 1071964473856475204) (lf 1286289)) (node (lf 16711622839) (lf 3277079) (lf 7674737337554715590692) (lf 16711622839)) (node (lf 59928820162573) (lf 878297596391964716) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 9887797121270128132100) (lf 7449944167) (lf 698139315498287116) (lf 9887797121270128132100)) (node (lf 1026919682161262724) (lf 140204444672243) (lf 1071984265065775208) (lf 1026919682161262724)) (node (lf 16980091037) (lf 3309873) (lf 8707755023276515573828) (lf 16980091037)) (node (lf 6510223437) (lf 11678122030) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 1335443) (lf 1108007568553951430) (lf 8265060165114212745244) (lf 1335443)) (node (lf 14026940559) (lf 7449976939) (lf 738675560972320788) (lf 14026940559)) (node (lf 1433647) (lf 2056435) (lf 8560226073697495678984) (lf 1433647)) (node (lf 126457193447558) (lf 1335440) (lf 1044949469739286608) (lf 126457193447558))) (node (node (lf 13221798021) (lf 630813) (lf 138553498501216) (lf 13221798021)) (node (lf 1515669) (lf 16040943791) (lf 882796796832153638) (lf 1515669)) (node (lf 134702591025317) (lf 141304224555201) (lf 891790797451083790) (lf 134702591025317)) (node (lf 7047159877) (lf 12080930868) (lf 7047159877) (lf 7047159877))) (node (node (lf 13355835527) (lf 7852564517) (lf 747682759421771784) (lf 13355835527)) (node (lf 1843393) (lf 140753462165712) (lf 1044943975603830854) (lf 1843393)) (node (lf 1548459) (lf 3195173) (lf 8707800041680603316260) (lf 1548459)) (node (lf 130306155323589) (lf 107213927071788) (lf 130306155323589) (lf 130306155323589))) (node (node (lf 7527046286980976582794) (lf 7986798631) (lf 891797947766325260) (lf 7527046286980976582794)) (node (lf 88859811120685952352403462) (lf 140204444672215) (lf 630578720528236552) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 3514795) (lf 8560226106682844512324) (lf 12819226783)) (node (lf 14430150867) (lf 14228258900) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 90119) (lf 134154714497220) (lf 810742500590780460) (lf 90119)) (node (lf 9961593105863866925062) (lf 15638257831) (lf 1071941932861472780) (lf 9961593105863866925062)) (node (lf 15771984011) (lf 136905775554793) (lf 7674584199774221926408) (lf 15771984011)) (node (lf 1614019) (lf 3285391) (lf 1062957271447437380) (lf 1614019))) (node (node (lf 1409392645) (lf 1827019) (lf 112161729380396) (lf 1409392645)) (node (lf 1543675923) (lf 15906726093) (lf 747687708499165220) (lf 1543675923)) (node (lf 1071961176664260774) (lf 9445872513900345131196) (lf 7674728317161321299980) (lf 1071961176664260774)) (node (lf 7047012421) (lf 112163273441356) (lf 140751447720016) (lf 7047012421))) (node (node (lf 4764803079) (lf 140752589668560) (lf 7822338316140471222316) (lf 4764803079)) (node (lf 1302683) (lf 16040960209) (lf 1071947981182058534) (lf 1302683)) (node (lf 65424767508519) (lf 3211529) (lf 7674737328758622568468) (lf 65424767508519)) (node (lf 7047094281) (lf 15033983072) (lf 7047094281) (lf 7047094281))) (node (node (lf 145136138895364) (lf 15638241445) (lf 85221278679048) (lf 145136138895364)) (node (lf 1368227) (lf 139104933028083) (lf 1062963871671484496) (lf 1368227)) (node (lf 1400987) (lf 3227943) (lf 882796792335859750) (lf 1400987)) (node (lf 1062962225558880396) (lf 112163272900684) (lf 1062962225558880396) (lf 1062962225558880396)))) (node (node (node (lf 1335429) (lf 1761367) (lf 94568469331996) (lf 1335429)) (node (lf 711647915559436422) (lf 16577781959) (lf 891797947900542990) (lf 711647915559436422)) (node (lf 7315234829) (lf 136905641238713) (lf 8560172030501967134728) (lf 7315234829)) (node (lf 1026937276964839618) (lf 3342711) (lf 8560226107782356140102) (lf 1026937276964839618))) (node (node (lf 9463472261) (lf 1663131) (lf 100067235512366) (lf 9463472261)) (node (lf 14295474325) (lf 15906480301) (lf 936838892849070116) (lf 14295474325)) (node (lf 4362461229) (lf 210015244632126) (lf 891789697939456012) (lf 4362461229)) (node (lf 5436399625) (lf 10940039198) (lf 5436399625) (lf 5436399625))) (node (node (lf 4765048839) (lf 1990887) (lf 8265096220299510841420) (lf 4765048839)) (node (lf 157234323775502) (lf 17248919785) (lf 107762542116932) (lf 157234323775502)) (node (lf 9076653869361651925142) (lf 3244303) (lf 7674674287159932289060) (lf 9076653869361651925142)) (node (lf 1053954476615417994) (lf 17046986878) (lf 1053954476615417994) (lf 1053954476615417994))) (node (node (lf 1006739467) (lf 16443547845) (lf 1098963530357309448) (lf 1006739467)) (node (lf 10773348923200854310916) (lf 139104933028021) (lf 129752774836312) (lf 10773348923200854310916)) (node (lf 16980091061) (lf 3178801) (lf 7674737355146901635140) (lf 16980091061)) (node (lf 61028331806735) (lf 10470162460) (lf 61028331806735) (lf 61028331806735)))) (node (node (node (lf 1335431) (lf 135804116164807) (lf 16644276252) (lf 1335431)) (node (lf 79724190736521) (lf 16712016103) (lf 1062934733740933134) (lf 79724190736521)) (node (lf 1062944631225090188) (lf 1153058410180968632) (lf 8560181037701221892104) (lf 1062944631225090188)) (node (lf 5839118407) (lf 3383707) (lf 1062958370959065158) (lf 5839118407))) (node (node (lf 13221601413) (lf 1024097) (lf 123158187999296) (lf 13221601413)) (node (lf 1237129) (lf 69826438094895) (lf 1062939682415673380) (lf 1237129)) (node (lf 31339638464533) (lf 17249050873) (lf 7305793436785970806798) (lf 31339638464533)) (node (lf 5973352517) (lf 13087637548) (lf 5973352517) (lf 5973352517))) (node (node (lf 13355786375) (lf 7047258149) (lf 698139315229851656) (lf 13355786375)) (node (lf 1843357) (lf 140753462198504) (lf 140750642962500) (lf 1843357)) (node (lf 16711688377) (lf 3359007) (lf 891802892078989348) (lf 16711688377)) (node (lf 59928551661581) (lf 918828892922937388) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 112709673787531) (lf 7047274535) (lf 738675560435449868) (lf 112709673787531)) (node (lf 10846928735012479320070) (lf 136905775538391) (lf 1071986464089030764) (lf 10846928735012479320070)) (node (lf 4362592287) (lf 3350935) (lf 8781541999571487998020) (lf 4362592287)) (node (lf 15101206733) (lf 12886081600) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 7158066364012550996100) (lf 999917328870719638) (lf 7527046288075924013086) (lf 7158066364012550996100)) (node (lf 9731940489) (lf 16040960235) (lf 891797948303196180) (lf 9731940489)) (node (lf 3154436111) (lf 2056427) (lf 1044909887320686600) (lf 3154436111)) (node (lf 1035945575395639430) (lf 1597584) (lf 1062963868517204048) (lf 1035945575395639430))) (node (node (lf 1105927) (lf 1024029) (lf 7527055302971760164908) (lf 1105927)) (node (lf 12416360585) (lf 16040911023) (lf 891803996086911014) (lf 12416360585)) (node (lf 6936804533563976614036) (lf 17249018081) (lf 1071934784022446094) (lf 6936804533563976614036)) (node (lf 5973254153) (lf 12215148598) (lf 5973254153) (lf 5973254153))) (node (node (lf 11208417415) (lf 6778560549) (lf 828747552714588168) (lf 11208417415)) (node (lf 1008911880251736208) (lf 140753327947984) (lf 1062958374113345606) (lf 1008911880251736208)) (node (lf 1548443) (lf 3227941) (lf 8781587017975575740452) (lf 1548443)) (node (lf 130305886822541) (lf 918841538044854318) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 7527046286980976582788) (lf 6912794663) (lf 936833944040112140) (lf 7527046286980976582788)) (node (lf 1035923583015338118) (lf 136905775440087) (lf 8559919828922833928200) (lf 1035923583015338118)) (node (lf 17114325167) (lf 3342691) (lf 8707800059272789360708) (lf 17114325167)) (node (lf 14295916691) (lf 15033565280) (lf 14295916691) (lf 14295916691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117112082825364) (lf 918828891647868972) (lf 77978150488493595035746308)) (node (lf 96216999387275) (lf 16577847527) (lf 738675560569667598) (lf 96216999387275)) (node (lf 1417261) (lf 141303956300009) (lf 7305793433487435923464) (lf 1417261)) (node (lf 1630403) (lf 3342703) (lf 1071964470836396100) (lf 1630403))) (node (node (lf 2483134469) (lf 1826971) (lf 11543363628) (lf 2483134469)) (node (lf 46732801187861) (lf 16980484325) (lf 882795697320525860) (lf 46732801187861)) (node (lf 1071952929991475342) (lf 1153060609606975676) (lf 882782498684698636) (lf 1071952929991475342)) (node (lf 4765294601) (lf 138549405024380) (lf 4765294601) (lf 4765294601))) (node (node (lf 2617368583) (lf 106994141370981130044981282) (lf 9371864818334892130348) (lf 2617368583)) (node (lf 1269907) (lf 17248936169) (lf 1062950677531951160) (lf 1269907)) (node (lf 65424633159703) (lf 3227913) (lf 1044916484390453268) (lf 65424633159703)) (node (lf 7047159817) (lf 2031779) (lf 7047159817) (lf 7047159817))) (node (node (lf 9731907719) (lf 16443613413) (lf 1044920334828765192) (lf 9731907719)) (node (lf 1400995) (lf 136905641320661) (lf 1071971070926241872) (lf 1400995)) (node (lf 4362575917) (lf 3260711) (lf 891803991590617126) (lf 4362575917)) (node (lf 1062963875027648652) (lf 954875284275494988) (lf 1062963875027648652) (lf 1062963875027648652)))) (node (node (node (lf 1597573) (lf 65426915254343) (lf 112160655638556) (lf 1597573)) (node (lf 783713206245908618) (lf 16577781927) (lf 936833944174329870) (lf 783713206245908618)) (node (lf 59926403915789) (lf 141303956185273) (lf 1153029265873731592) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 3187075) (lf 8707800060372300988486) (lf 1026932878448541828))) (node (node (lf 10000343173) (lf 1126021966727823514) (lf 112161863598126) (lf 10000343173)) (node (lf 7822230220957683957892) (lf 139104127590605) (lf 1130517866685792292) (lf 7822230220957683957892)) (node (lf 20401471532) (lf 9445881521099197104318) (lf 1044912086343942156) (lf 20401471532)) (node (lf 7047159879) (lf 774708756708950046) (lf 7047159879) (lf 7047159879))) (node (node (lf 9597689991) (lf 1892547) (lf 1117015866581188684) (lf 9597689991)) (node (lf 10671546511) (lf 15906709713) (lf 1044942876092203076) (lf 10671546511)) (node (lf 1515577) (lf 3326223) (lf 7674728330355460833316) (lf 1515577)) (node (lf 59928820162629) (lf 17047249022) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 7453250302387237781643) (lf 16443547813) (lf 140747891343368) (lf 7453250302387237781643)) (node (lf 10773348927598900822020) (lf 139104664330421) (lf 130852286480472) (lf 10773348927598900822020)) (node (lf 12684992669) (lf 3211569) (lf 891820484265033796) (lf 12684992669)) (node (lf 61028197523471) (lf 10604380190) (lf 61028197523471) (lf 61028197523471)))) (node (node (node (lf 1597575) (lf 135804653068487) (lf 138548935098396) (lf 1597575)) (node (lf 9731956873) (lf 16712016101) (lf 1071941932995690510) (lf 9731956873)) (node (lf 1062952877763674252) (lf 2072827) (lf 1153030365385375752) (lf 1062952877763674252)) (node (lf 126458200121538) (lf 3506559) (lf 1071965570348023878) (lf 126458200121538))) (node (node (lf 11074183301) (lf 794653) (lf 123158993305676) (lf 11074183301)) (node (lf 12416376969) (lf 13503516619794991923246) (lf 1071946881670430756) (lf 12416376969)) (node (lf 64325255864357) (lf 141304224751841) (lf 7674728318260832927758) (lf 64325255864357)) (node (lf 7047094341) (lf 11678277678) (lf 7047094341) (lf 7047094341))) (node (node (lf 10134610055) (lf 7315693637) (lf 698140414741495816) (lf 10134610055)) (node (lf 1581201) (lf 130857723298000) (lf 936857584546742342) (lf 1581201)) (node (lf 1564861) (lf 3490079) (lf 936838888352776228) (lf 1564861)) (node (lf 130305886871749) (lf 918841537910636588) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 95118293082253) (lf 7449927751) (lf 747682759690207244) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 136905775538359) (lf 1099008061853302892) (lf 10847144907794593103878)) (node (lf 8523341855) (lf 3375425) (lf 1153030369411907652) (lf 8523341855)) (node (lf 14027432081) (lf 13691387980) (lf 14027432081) (lf 14027432081)))) (node (node (node (lf 1089541) (lf 1108003719927611542) (lf 7895981169550786134046) (lf 1089541)) (node (lf 114908697043081) (lf 9224444023324234301610) (lf 85222083985428) (lf 114908697043081)) (node (lf 7449468967) (lf 2072701) (lf 140746615881736) (lf 7449468967)) (node (lf 1035945575395639430) (lf 107213927612460) (lf 1071971067906162768) (lf 1035945575395639430))) (node (node (lf 1006706695) (lf 15101321431) (lf 783720898397323308) (lf 1006706695)) (node (lf 1515657) (lf 17114718383) (lf 936839992360697894) (lf 1515657)) (node (lf 9002857885867424759972) (lf 3260675) (lf 7674584206371291693076) (lf 9002857885867424759972)) (node (lf 7046995977) (lf 12886237248) (lf 7046995977) (lf 7046995977))) (node (node (lf 13355901063) (lf 15906709733) (lf 882790748243132424) (lf 13355901063)) (node (lf 303139) (lf 7986913395) (lf 1071965573368102982) (lf 303139)) (node (lf 1564843) (lf 3309861) (lf 9002947946860493013028) (lf 1564843)) (node (lf 1062963875027697860) (lf 95668451000366) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 1171471) (lf 16040927463) (lf 85221547114508) (lf 1171471)) (node (lf 1035927981061849222) (lf 136905775440055) (lf 7231790284410349322248) (lf 1035927981061849222)) (node (lf 1581121) (lf 3211625) (lf 8781587035567761784900) (lf 1581121)) (node (lf 8929188018558074372242) (lf 2031760) (lf 8929188018558074372242) (lf 8929188018558074372242))))) (node (node (node (node (lf 1106053) (lf 134154714497172) (lf 918833289694380084) (lf 1106053)) (node (lf 96217938927759) (lf 16040911047) (lf 747682759824424974) (lf 96217938927759)) (node (lf 3020201997) (lf 136905775456441) (lf 7674728314962298044424) (lf 3020201997)) (node (lf 1663171) (lf 3252619) (lf 140750642413636) (lf 1663171))) (node (node (lf 4630618117) (lf 1728715) (lf 116559775957036) (lf 4630618117)) (node (lf 10182981059645083369476) (lf 16980484301) (lf 891802896575283236) (lf 10182981059645083369476)) (node (lf 1071961176664260750) (lf 1153060609606910140) (lf 8560172032700990390284) (lf 1071961176664260750)) (node (lf 5973352519) (lf 10940022812) (lf 5973352519) (lf 5973352519))) (node (node (lf 4764852231) (lf 1876163) (lf 963864884029276204) (lf 4764852231)) (node (lf 1269899) (lf 16040927441) (lf 891820488761327684) (lf 1269899)) (node (lf 7010591510958326464662) (lf 3293449) (lf 7674584207470803320854) (lf 7010591510958326464662)) (node (lf 13758980235) (lf 16912769148) (lf 13758980235) (lf 13758980235))) (node (node (lf 9731907717) (lf 15906676933) (lf 1062934733338279944) (lf 9731907717)) (node (lf 1466531) (lf 139104933028069) (lf 140751448268880) (lf 1466531)) (node (lf 4362575901) (lf 3309863) (lf 1071947978161979430) (lf 4362575901)) (node (lf 61028331806791) (lf 1008918477656555596) (lf 61028331806791) (lf 61028331806791)))) (node (node (node (lf 1138823) (lf 48934106488855) (lf 116558702215196) (lf 1138823)) (node (lf 783713206245908614) (lf 15503777959) (lf 85221681332238) (lf 783713206245908614)) (node (lf 846771849111306380) (lf 1153058410315284664) (lf 7674737322161552801800) (lf 846771849111306380)) (node (lf 1026937276495052932) (lf 3219847) (lf 1153035867104346182) (lf 1026937276495052932))) (node (node (lf 11074084997) (lf 794709) (lf 11677581358) (lf 11074084997)) (node (lf 10256777044238822162438) (lf 139104127393965) (lf 90170356072484) (lf 10256777044238822162438)) (node (lf 16308953267) (lf 9408965512754617893054) (lf 7674584203072756809742) (lf 16308953267)) (node (lf 5973270537) (lf 878296495940796446) (lf 5973270537) (lf 5973270537))) (node (node (lf 10134560903) (lf 1892515) (lf 698134917183275016) (lf 10134560903)) (node (lf 1843359) (lf 17248919761) (lf 1062957274601717828) (lf 1843359)) (node (lf 35737953558581) (lf 3277077) (lf 882795692824231972) (lf 35737953558581)) (node (lf 44535388872717) (lf 783720904101576748) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 42334217805837) (lf 15369543845) (lf 698136016963354636) (lf 42334217805837)) (node (lf 1026915284114751620) (lf 13798700558169410289718) (lf 1062977065811017832) (lf 1026915284114751620)) (node (lf 16980091053) (lf 3244337) (lf 8560181070686570725444) (lf 16980091053)) (node (lf 5436465229) (lf 11543904300) (lf 5436465229) (lf 5436465229)))) (node (node (node (lf 1335435) (lf 135804116066455) (lf 7527046286976412385308) (lf 1335435)) (node (lf 114908697059465) (lf 136355080093924) (lf 1130534357884059662) (lf 114908697059465)) (node (lf 1062952877763625100) (lf 2089211) (lf 936823495189987336) (lf 1062952877763625100)) (node (lf 117661100425350) (lf 1597475) (lf 140750776631366) (lf 117661100425350))) (node (node (lf 13221666949) (lf 696349) (lf 16644833376) (lf 13221666949)) (node (lf 1220745) (lf 17114718443) (lf 140748495478820) (lf 1220745)) (node (lf 101716973625493) (lf 17249050849) (lf 882783598196326414) (lf 101716973625493)) (node (lf 5436383241) (lf 13087653934) (lf 5436383241) (lf 5436383241))) (node (node (lf 11208351879) (lf 7315693605) (lf 738675560167014408) (lf 11208351879)) (node (lf 1843345) (lf 140753462198480) (lf 108862053744710) (lf 1843345)) (node (lf 1548467) (lf 3178789) (lf 8560226089090658467876) (lf 1548467)) (node (lf 112713566560397) (lf 94568939372588) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 112711552868493) (lf 7449927719) (lf 882790748511567884) (lf 112711552868493)) (node (lf 10847144912192639614982) (lf 140204444672231) (lf 7231754255613330292744) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 3318163) (lf 936856480538820676) (lf 12819292335)) (node (lf 15101206673) (lf 1179726) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 872488965) (lf 1108007568553853078) (lf 95669054717996) (lf 872488965)) (node (lf 14026940553) (lf 13429720636300764741676) (lf 1062934734143586324) (lf 14026940553)) (node (lf 7449468943) (lf 139104664527037) (lf 7674584201973245181964) (lf 7449468943)) (node (lf 5436399685) (lf 95668451541038) (lf 1098992666073038928) (lf 5436399685))) (node (node (lf 1543577607) (lf 17114587351) (lf 7527082324569524437036) (lf 1543577607)) (node (lf 101165137297544) (lf 16040960233) (lf 1044926383417786406) (lf 101165137297544)) (node (lf 9002857885867424759956) (lf 3350935) (lf 882786896731209748) (lf 9002857885867424759956)) (node (lf 7047159889) (lf 1597518) (lf 7047159889) (lf 7047159889))) (node (node (lf 13356032135) (lf 16443580645) (lf 891797947497889800) (lf 13356032135)) (node (lf 319523) (lf 16577896691) (lf 114359611883600) (lf 319523)) (node (lf 1564827) (lf 3326245) (lf 9076734923155465437220) (lf 1564827)) (node (lf 936861435992506508) (lf 107214061289518) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 25840603750411) (lf 16577798375) (lf 1044920335097200652) (lf 25840603750411)) (node (lf 8486322024707295297670) (lf 136905775308983) (lf 666607517547266056) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 3195245) (lf 1153035866970128452) (lf 1441187619047702584)) (node (lf 48933972254741) (lf 16912613500) (lf 48933972254741) (lf 48933972254741))))))
set_option maxRecDepth 524288 in
private def p11056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x74c264428b812a0e52140c163018a057c06380c3024209b4143801b07ae0eb414083d2850f030c1ec83d5075e0a06040848903a611ba054c15b02c6045406380c503060ec400d408f812e0e52013c15b02c6045406280c70902009c00d80e10966041c1d8402782b6058c08a826f0982120406380c30306061426784db004e09ec02580a90966041c12d807b011e0d5a054c24701dd023e04780a901ea16dc249427f812e0222137c0c5018e038c00d824704de120413980ef096509ce08383b284df08ac0c181e3030a09bc08483d504e611dc23c827f034611fa13fc22b0306078c08483d504e611dc0e6827d858e11ea139c18303a6074413984c884f30b1c266427383060b24269426f848e060c137810b07aa074c07784a484df03bc239426d818a031c1e883cf003509ae084847284c7031c06285ad08ee00bc0de844e82bb0394071812082530a941508250824b04a40ae812484c305d4195424584d203ba116c3390b49087e19a82eb0201085e0b78216843b088c0f04217866e0aa42d2421586aa032a109c28b0b65045e08b822c8423096c012420d807a018a099c0590175037609980dc819b09bc0664135806a04d2105c253004904de1b7812c819b00e42e3405580aa0264066413584c604dc07840ed826a03b20fec5b500c507ee140810c81db096407641db8502097a0ebc28f01f50096012810700f5075613680f0839701dc0f2419b83d21022074c11b01d1011625384a90459007e022801e83330c4c16f8310832b099c028418f83d2079c29840e981060d2c07a4005869e001206ec0dd01d103b606e80ec81eb037c07a418d86e60d320c5c37b0489001619e8004830f0a1c2d9410d830a0432075c25701d5051618c82e082870c5c19640fb81c603ea08bc1870395032606080c881e3038407840ef81c203ba089c31b0539040618a832481f30c5419140f7862a0c82057c18903f901b618a832880a3060c0c6404f8306062a000c04f0166013c0008051038e01b2024c11302b2045a000c0af009e151c2a4804900da0004139854b0aaa09ac0c2804f041608441c3855e80a7014c2d540bb850e16aa05ac26703b502be05e804e80db154400081ad0aa9013e2818555038a000200fc273015100062ab804f0502061400080bb0a0500062ab804f05020614057800100da01042ab804f0502061425684ab028a157c2aa81bb0a9a098405a800700b20634297811b003e16cc10a8212803f075c0ea851f003e1564079c06302160d1c096837706e100062ab804f05020614079855f0aaa0004057c3930a8d000603680df008209e407b836507060d441b0838d06820844057800100c503ce2ab804f050201b402080df0202151c05a80590a5e046c079836106ca0e341c1834106a203e2080c18500ba085c0cd40f980da01042ab804f050206140318001015e082c0ca406d8aae013c140818500da152205dc053033102d6027835f0aad01b602f8198809f155c2a8806d007602d405d8503009e014402685470a9214bc06f827b0202152c183830b0aaa157c2ae820f028a0b74177838907060d9408d80f8820302ec281855500da01442a4804f0a8e0bfc2a840fd85320ad205dc551035e1552039c38f06fd01b62a8806d0aaa06bc2e4406d816a15442ab8555035e140c2a5806d050616c42a4406d8aaa06842a68557035e140c2a584ab00da1524025827b00e6157c10681430b5e0da41b9838b05de0b742b04073843e155a036c18304c200c40c7818d01c603ec07e806900da02ec080830f040e0b2c11381fb03c201cc00d410186120b9412882b905460b5a05dc0e306060bd41038251044e026c15181e0816b15442ab821d0aaa06bc0d081010a0615342a485bb01be012c13d827d04fe02d405d855b0abe151c29e820d01460514057835107060d9408e80f88b73042c12a81d30b8108762a885550a9608742a481af0a0616c62e282ff84f6012c107826b8b6209aa10ec5550203155c0d085c30a9902a606f85b8810b0bfc10e406d830609840c6818f0152006c0808073010a01b22e4c0bd0a05171e0c1818e8b8b02cc2a3436b86d60d822e1c2830b75076e0c181da8b5f037c2d745c185320a7a066c0cd011516fe126824f0035076e01981db0319084e109822c85e30bc412845bd81c603f22b0c55d061215822ddc261052d16be13c85ae8b73046c07a45b78232024210fc3050ac1077611181dc843b0874110821e84d702dc29e4021830609aa00fc021003e147a2dac377068d0e1e14580530335097e12f830b052d0d2e1b18387069516ce0c281948b63037c051814101ee02bc1b2838306a1043602c819881d70374012810d01d516be0a180f686df0e1c1b7436b871a0daa03dc0dd01d501e603c800900f50c9e18a82e90651099618a8325064e0b7c1328250833b01740c2821705160672197c317065d16b60c180e10072006a24bc497092a08b21acc38f06b10d7e14085aa867f0cfc1af4197830a065a2d5c185033116a61478122838f0614147819881ff038c07f406d838e01b22d3c185051e06721a4c38706910d3e1c1834e87030e1c1c045a5862a0c9a1cac0c3018e022a157c31502de0abc194439380ba0662135c26b031d023e1c68360811b0234007808e86f307e4103435387260d4a1aac39506f20d521c8c3930721) (ReplayFast.packedGroup 6 0x43c2588107083d0376021806708ca02ee26681bb09d101fe021806709b2010c0338465035e13a2033c2cd0005011616180028087000c02182c30089010e0218045808a11840df8462808b07140e184de8087019c02181c5036211f402284ed00a212bc2478107041605fc14e404584560894114804509ba094c105827106b20df414840438086000a033c0030086031c06285ad000606f416784d280a3058c0af80c7018602442d4810c80870b3c236403f84ce00f60ec8050804f031406385be803b0cfc0c54003804e000c00e84cf007a136c0d084ea807b02ec0018027007a119c01784b304d60074267848109e608441ad836f06be13bc0da84e3053a023c249403d8006009c00e84cf007a06f4277403d899e0d7c0d284da803b007401c8031006e09ac2598467093e00f4275820d035e071424984db03f613ba01ec48106860d6403d820b01ba096427784c509ea13ac0d781db09b5000e013815b02c6045401f8003008608a4018802d040a08ac0f1802f007a042c03381d3088601fc24e81a10176126a03fc0c1082e056c0b080a5087e01c605e813a80cf00c408584cb00e2073403340718176131c0d682788087056c0b18115004e00fc001803d08c6010c05d845f00c70b1c0d684648087118c085815b02c6045411581e108c2074420280a10266069c22f4041858a11b201ec22b089e00c4017802d03c611dc135802508fe0b1c0e6847108ee08a423e820503fe110a012c1b908f9000e01f8003004a02ec23c4025800600fc0d8847f035609f2001c03f004e000c0128043003a06c40d284cd007212c407581fd06b9009600e80bb02161364012834306da04b408c8281041a122a012c22b018a089411480c706b203ac02285ad037a131a001c03f004e00740208257004a0d742da8255026e095c012835d0b6a0d6c1a4810b003a018c001803d00e2074403f4255858e00fa09bc04300c503ce07984d50382135a079c1ab035e137a03fc48d02661352020c10b007e056c0b181150456031406380410b5a078c21182c503a6134a020c2c5096d00fe0b1803f0232009c0ad81150082007403f8137089e00c4017847704d611cc12a80f282ff0d641b64137821604b41b6807306b216e407580ff81fe00e4018845681ff117401784a480ff08ac241846902160a1a020c16302be00fc09181270232009c00e807f04d6010412b80f380f6022609b835a80ff058c0af803f0246049c01380c7018a16b408c801d00fe03cc23b81a501fd01fe06380c50b5a010c07f808900fe137207fc07f08f10226085812d06da01cc2dc84c700ff0a3c0864041803a08ac112822904d60ad409683710b6a018c02182c8807f009c0ad8163022a05fc135807f04ee022422b803f0082128a01fc17f04ee022422b815b02c60454013807f04d6031c06182b501fe00fc1a2836f053a0a7a01fc01d045608941148063008600fc02284a10162169a164c10d00890ad61478283094e06c4258429f81221212044c257056a09dc0ad8163022a009c0bf807f053209ac06380c301d60d6c1c0836f053e0a740e882c908c2022422842c9856a056c0b18115004e05fc03f829904d6095c075835b07020a7c0e8836f053a0d74096811d059216d406380c30122009c00e80630086071c24542c9818e030c24384bd0113026404442b582b6058c08a802702fe01fc135815b02c6045406380c3056a107a13bc15b02c60454013817f00fe09ac13b847304ae00c414c801d00f60d6c1c0829f039a09fc237811f083d09fe06380c304fd09de11580270062078c0ad8163022a05fc03f829904d6031c061827704ae03ac1ad838106de16e414f81cd053a09fc244429d823e04b213bc03104ee1292033c067080901fe135822b090612d403f8469050f00c40f1827709a101fe241801d07de03ac1ad835d069201fa13bc1d3084501fe2da807f0132083424a407f890608ac0f084e503a208ac1128229018e030c21d841b00e201fc048849682ff056c0b181150456031406385ad03c605fc268848303a6042c2114263850603ea0bfc22b018e03142d681e3004e00bc00e815b02c6045413b844f02fe11d407d828304c611fa13bc0c70186042c13b81d308760a1c04882a2850f10ec112815f01f60a3419784450566110213bc10b08ba09cc25c80fb051e0a0c26381b1099909ce08e841e8083047413b8041025a0dac07a426d838a132a0bfc0c70186047413b804101ea0d9c2da8091041a11ba013c15b02c60454054802702b6058c08a80c502be031c0bf826b053a09b4093812301c6006c0c18273039a02641ce4273890209cc259426d84d60314063826d050e13cc08e84c101c6006c12680fa850f09b406380c30122031406382a301c6006c0c18286856b047c048846e84d70ad4135848082ff009c0ad8163022a08ac062815f018e078c0c1801b01c6048c14082a304da0ad40bf8480856b041c08584b285470a8c08f811b09850a8e11582250452121c08e84968503031c061809084df12e408d848882ff11d423784730236042413640a9818a031c0bf4027804e056c0b18115018a031c0548109021611cc0bfc0ef01c2091c00d40a982b6058c08a826f004e02a411581e305020e5414e8099039905ce0b9817e853b031406383d307aa006a0e6c29d03a2073423b429d88f6)) (q (ReplayFast.packedGroup 6 0x1760ba80ca80b70ac403e812480b309840ba821480a3049c09082890b79006e1f383e9003500d609e8269006900ae19982a900550136155804880970134034404380b603ea01ac13d027e00d407740418246049c02b85bc807b0bd417e825080770ae415d8250805705ac015403183da09d408f80fc805f05a4116402d83e6090a015c2eb01f1009e17b82f080470ba4080401f880601bc2034005813a00ac0344003800a00b40b1815f0186000c02b8123003e00140138002800b008c0018007059a0304061802f01b607cc05e8004805f008c0018007059a027c0fa8005800a065405d81bd04d9008e0168003017a0284011402d805a0b0416180c1044a030c12180db00060194050402d80060b0c013c04d00b203cc002402381860fb41158163044a057c114812707ee0fc4040848d092e0a8c0f3805f09150016001816302b6113c002845100ae008c013811508ce042c020845902c6057c234812304e5009e03f802380060014228805908be119401181a908c1008e001800508a2113c0118119004d008e228805708b200ec02c845f04f603d41b1836f005e119c0038022804f030c00fc099011900162278003000e009c22f805f08b2046c0028465003e0d8c1b7802f08ce008e016812c800b000c013845f00be01740af807d02c6048422c811b0046037c22a844f00d600ec003815b006200b412e841f021e0014078402388aa11640af816108b6051c0a0842a800b04c411481350272118c229820708d60804051802307c2001405340318006009c22f805f08b2046c0af807d02c60484227815b022a119c085841e805f042c0964027804e118a016c105005d009e0c8807d00060894114802708b2016c22a821b041e00b423080a1033500b6001802708b2016c22a820f044a08a40c8821b089e058c0ad80c3005a047c23482c3022a119c085841d0102111a016c02708b201f40b1815f005a018c093402f820e091422b402d8006016c22a820f044a08a40c8821b00c611a40f68448804f000c13d844f00d600ec07481e903da11840318468804b0be410c40038006010c025802504ce00c401e4025804e012c021816302b60094070810f076201440168107011e038c23a815f02ba11bc08d83b4805b093c07085ab011100960ad81630086019c017810f004e012c030802d013e0094238810707dd0096114802d040a00bc0388051020e0092038c15b01820584213840b014a01c42104061805a00bc030822901fe126404f84af040a07fc1fc4067818a031c033801a8113068c25340678096010c022c09f0735009e01380450095009e033804b00860224047806709e2058c0af81270922047c03384f108fe012c021816302b609fc0eb80fb0922136401381ed005e043c258810708790226278816302be12fc091811d013e0fc2033c0670097012c044810d0005012e021804b01c6062c04880a9035206d426340a98096022414485aa8123000c025804301c6062c04482bf099a06cc27440898266010c02580e3018a031c04880a908f6138406e818503ae006c08c802f0002022410540dd826602a427080430096038c0c584c903461352054c0430096058c0af80c7018602a4017802701b902a6021804b02660244071818b02c6056c08781c7084a02a40cf81b509b102a626381e709a1024608280a9026e0242054c02f015104de071818b00a206d423f8107096104ce021804b02c6057c06380c30506037607d8127012a022a048c47b020e0002028c13b08ed012e025839500960254021404b82b6058c09b810f0096010c001817f00a20a8c15f80dd020e04cc04881b504dd024601880908267124408d84be81bb128c08d848480a305fc0af8163024203740ad8137021e014412783cf020e16ac25340518096057c0b1812101ba010c11580c5018e062c0ef80510266006a0c5c0c5018e060c018801a82ff057c0b1812101ba012c021847908ea11bc08d8185018a031c09983b5003504ce115803103be10bc0f7842c81bb012c0b1815f01ba0484099847508de07a408d842e8267057c0b180dd024204cc0ad8137021e012c0218003018a031c0cf818b0062006c0bf82bf05460f3c1ee8107031d062e25284890972041c0f4811b087905fe0d481a709d104ce06e81328277041c252413382c6000c115818303be012c0af8132826f012c02180030456058c062815f018e03842d6802f03be006c02880dd02670484099813705460afc09d81a9097d04ee08d819f091104de1ed83df039e07a4244413388ea11bc0f4811b07bd0376145804280a306140218479098e073c1d18095030a12ec0b1815f0242122c08d83da8097010c06280c7009613540c2805101c200bc00d405180a212f423d804302c6056c0af810f0002041c04a8121091a046c20f404b897a010c02880dd08f6012c0014091818a031c1d883b30035012e13d804b018e030c048848d00d603a40f684e5021b0b0427340dd82c6057c04a812080a30e5425e847b0086058c062815b02be031c090848d02360e841cf801b005e043c00081070801010e0218051021a03ca021c10d0086014406e846509c206ac26c410d80a2010c1af846509c2070427440eb85c6051206ec00300ff0b2c236405180fe010c033847f008a13c40b180c502b6057c0638051024e124408f80dd0b5a) (ReplayFast.packedGroup 6 0x146404481ad0a1d00ae0518516802b00ac154803f002a07d40e5803900be033201cc02b007e005415481f5039600e40ea82ae807f0164015803f01a2015c20c82370895016602b844c805710a421b805d0056035402c843280bb015c21a402b86660a9c0fa8065005603da02cc12b0861015e0688239082101362bc85990376146201ac099011600d2021c311029605241498042803b0cd400e403385ea00ca025c1c9013901260e281b90a0d011e1f5823b07fd01162d5806f017d00fe15480a6807b044c009403b851a0c02019c12f01d500c617d82f30025006615b801880570b5c013c2e30055008601980208017002c013400180160002015c00b007500a6005803c802f002c0184013801600a2006c157063e0512005c00b008a011c01f400b801601141de400b802e0e641d580e301ce05f400980490796002c0958105076a015c006814d02ee0f1405d833300550126005812b00960ed2009c0e501c205940b380130761005e00b80d10731011e082800a807f0ec41de812b0732011c1da401b866a03da002c231000a028406883f4800b08bc11a8005081e03441fc40058036001406883fc806f06bc0634019866200da002c019000a006e11a80190152104a002c2e902e202ac1938209016a001200cc23307fe08cc11a80d10829005603b804c80170ec40708015011e01240b7816d074e00fc00c80770015006602c83a4802b0ec41cc82a901c2039400a801780b20f1a009c015074d002e00580130032005c11c8235003500560b6801480af015c0b9400d81c60394091812105620032025c0e301ca012a02dc0af022d012e0bd804a80b308ec1d3405786ea0d4c1c8805d00b60982025c2bd0245011e07180e502f2021c090404581aa0e6201fc0d7073100de15080370286088c2d28159022500de0aa85a4806b031c282401d847a090c03082e906f2007401b803e805705ac1758034804f0a142d2829b0055000600080268077000401d403d800200f2018c001025100ae0008264805300041284025812e012a00ec1f90405005603a810e801b01f402c400582e20322000c01d000200940d3802b005200140c1808d058a0b2c2be857b001a025404d85350a46011c01881ed023e01ac1c2818d010500360468015001a01a2012c08d002a0034012802b011a00740008005002a00340348183030a0b2c2b882c50ae615ac04a809b0a6614840f281eb01b500ae00e8001011a09341238185002a00340c181a1037206cc014858b00d20a5c04d80b705960c2429485430b1a079410481ff03a60f92014c045011900760468015001a00940c28183016100160c28183000a15bc0df856a800b06b40d38578800302341268247002a0034034800101e203bc0688005052e00ac1d4823b07910016046800d002a01a40c1801d001a00540c18185011a01a42b680570b2100060c2800100fe16442a9800d002a023403480050b1200a408381090a56164c04982bf0a7216540f583be805306142a981830ada096c014824d002a0ecc03d835b06de04b408c80fb0aca047408d85950a720afc0498048800b0614000807f0b22154c0c1856d001a00540468069000a0b340fa852b0092164c083807280ff061400081830ada003400a808d00d2015e0da809f0b1100060c281830002015c16682cb0161015e0068015011a01a40c1801c8003003400a808d00d2060c000801d813e015a000c01d001a00540468069058e02140cf800100fe166a042c00d002a023403481830a9e160c03fc1090766026c024407383a60f5202bc0570aee068c2cc40578352067c2c04025813e01a200ec00d002a0234034801d013e0b5200ec397049a091c0c08183052e009416b833b06120c3418283c300fe00742a7858300ae15dc12b8109025a07c42e0807306d9007613a819f0002166c2cf85690b4200a412d829901da0b7400e407f8b3a067c2c24025801a00540468069049a061404b83bf03260f040128085079a16f409283b700fe0acc29d408d83060614046808b018a0b44060408b811606bc0e281bb0add023606280df05a2037404640df8306061406040dd830a060c06e80c7834206b428540c5818a031a046c18503060232012c23f0049037628280cb8372144a063c1850306031c2848511033e145a063c1850306031c0c281830aee06942c440c5818a06140c180ca81b707441f140cb819614140d38506819706cc0d0850e818f06dc0d5856c818b06ec0624025830a062401240c5830a060c0e081af0ad5015e08c811f023a14dc02b8562818705ac10f40c18182030c28a40b18162163c2ba81b30b2d030e2ba81bb0b2d0306060851d034a161a060c1a1035e1432058c0b10b0e067c2d140b18322069c05840bb87760ef40a783b8816315fc0d0858e815b088412140a9854e029e199806080af015c13140a38a1206d428d408581620212050c2350462103204ec10302250266045808d8a12023428d408f81c2023a048c1bd0aed017e154805e8117022c2c081a50b21023e0728110811b068c288408b836206f42b640898b1216640d885168103099c027407180e20fca03fc11f0236159a038c3f102560fba037c011000e02b2004c009000e022a036c0bd0621019e15380f680cb0ab417380f680c70ba4189406185d203da01ac03501f1017e0b582ed00d9))) (q (q (ReplayFast.packedGroup 4 0x12419980c3001600c417d82a10b4a056408982270436014c022400180320002013c33300160b62008c011004e07140dd8540804f14040dc84fc8023151427f81bd0a7d003e0cb800f0022016a009c00500160ccc16682930b4a055401b400580260a841528333005200140098333059a0a4c00b80ad0065004e002800b06660b4c149829505ae006c2d282e306160c0c0ab815502b2004c0a58043024e012c02a400b863a0124013805900ba061c01c802f004e0ccc005831f007d002e0138333001601b2017c02700b20ccc16d4027842e0afc00d802f004e035c038405985860c7402481f7042e0164017802700e10166161831d00360122013c2e7004d015e173801a809b034402c404980be00160028056807300e4026804900ca144202ec23d00b9019602681a90a35013601c8049037e069c2894049838607040244039807202240e281af0b150056068804c800b001400a405f800a10e202ec3350485013606b805d01ae08ec026405d800a005421c404d800a1042010c2a700ce0774010821c807f02f4189402b805600fc02e804d036e160202ec1c3012101660698057800a0fea014c15100520c42006c221001900de0ac8040806b026401a808b006e032a024c1ab0b2100ae015803f807e0124026403f836606fc0e0850a8073) (ReplayFast.packedGroup 3 0x3c174802300c208240aa8159032a001c004805100e1003e18a800b005600d412085b304960924007400382b6000c2d2400b809e020402b4001863a012406c800100260c74002804901ae085c0008293052a0364199800b0486088c00c801705c604040aa8159008201c2010c31d00920ccc05481f3004200b200cc01b0b4a0b8c0ac803c80270c7402480d7042e004c0384001863a0124199806306260c44173802703e6013c000819d016600d2000c333063a0014024831106260b9c0008063004e07cc027824101a6085c0cc80d901ae033c0058019042600ec01480bf00e204940048024805302dc01a4019863a)) (q (ReplayFast.packedGroup 2 0x124000800305260c1c12f801b02020b3400b800d0485000e0008021063a012406b82170186034c05e80b900f2000c00e800b002200141fc83eb014a007a002c005000e149c0dd84fa800f06e40e284f6800b13e429681bd0a49000e199831d000a0124000815301ae008410b80d300f2000c05c80bd019e) (ReplayFast.packedGroup 0 0x1804d000200540234003802a0ff2000c31d0666))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11056 : (runProg 5 (evenMask 217) (s11056,get4 s11056 0) p11056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h46 h60 h64 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s11056 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2152,(R Z4799 u8 8),(R u1 Z5 1)⟩,⟨Z320,(R u113 Z2604 113),Z6082,Z320⟩,⟨(R u93 Z1082 93),Z3051,Z6758,(R u93 Z1082 93)⟩,⟨Z1659,Z3813,(R Z7748 u108 108),Z1659⟩⟩,⟨⟨(R u1 Z38 1),(R u109 Z2318 109),(R (R Z5314 u20 20) u84 84),(R u1 Z38 1)⟩,⟨(R Z402 u88 88),(R u120 Z2762 120),Z6238,(R Z402 u88 88)⟩,⟨(R Z1195 u88 88),(R Z3205 u110 110),Z6992,(R Z1195 u88 88)⟩,⟨(R u36 Z1820 36),(R Z3996 u8 8),(R Z7801 u108 108),(R u36 Z1820 36)⟩⟩,⟨⟨(R u1 Z91 1),(R u80 Z2470 80),(R Z5473 u103 103),(R u1 Z91 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u120 Z2868 120),Z6430,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1368,Z3351,Z7251,Z1368⟩,⟨(R u36 Z1836 36),(R (R Z4292 u20 20) u84 84),(R u36 Z1836 36),(R u36 Z1836 36)⟩⟩,⟨⟨Z141,(R u113 Z2551 113),Z5998,Z141⟩,⟨(R u113 (R u65 Z866 65) 113),Z2942,Z6606,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),Z3498,(R Z7545 u64 64),(R u93 Z1494 93)⟩,⟨(R Z1974 u110 110),Z4395,(R Z1974 u110 110),(R Z1974 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R Z2188 u108 108) u110 110),(R (R Z4877 u8 8) u103 103),(R u65 Z20 65)⟩,⟨Z347,(R u113 Z2614 113),Z6130,Z347⟩,⟨(R u24 Z1108 24),Z3089,(R Z6841 u108 108),(R u24 Z1108 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3855,(R Z7769 u108 108),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u1 Z45 1),(R u109 Z2324 109),(R (R Z5322 u20 20) u84 84),(R u1 Z45 1)⟩,⟨(R u76 Z489 76),(R u120 Z2775 120),Z6368,(R u76 Z489 76)⟩,⟨(R Z1199 u88 88),(R Z3209 u110 110),Z7001,(R Z1199 u88 88)⟩,⟨(R u36 Z1824 36),(R (R Z4128 u20 20) u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 Z2511 113),(R Z5560 u103 103),(R u1 Z102 1)⟩,⟨(R Z722 u110 110),(R u120 Z2874 120),Z6538,(R Z722 u110 110)⟩,⟨Z1408,Z3375,Z7493,Z1408⟩,⟨(R u109 Z1917 109),(R (R Z4308 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u113 Z2555 113),Z6014,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z904 u20 20),Z2984,(R Z6630 u108 108),(R Z904 u20 20)⟩,⟨(R u93 Z1530 93),Z3506,(R Z7705 u108 108),(R u93 Z1530 93)⟩,⟨Z1984,Z4604,Z1984,Z1984⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2199,(R (R Z5083 u20 20) u84 84),(R u65 Z25 65)⟩,⟨(R Z352 u103 103),(R (R (R Z2650 u20 20) u56 56) u60 60),Z6146,(R Z352 u103 103)⟩,⟨(R Z1143 u88 88),(R Z3103 u108 108),(R Z6849 u108 108),(R Z1143 u88 88)⟩,⟨Z1765,Z3880,(R Z7776 u108 108),Z1765⟩⟩,⟨⟨(R u65 Z65 65),(R u46 (R u45 Z2331 45) 46),(R (R Z5335 u20 20) u84 84),(R u65 Z65 65)⟩,⟨(R u76 Z548 76),Z2787,Z6378,(R u76 Z548 76)⟩,⟨Z1307,(R u120 Z3292 120),Z7091,Z1307⟩,⟨(R u36 Z1828 36),(R (R Z4254 u20 20) u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩⟩,⟨⟨(R u65 Z117 65),(R u113 Z2521 113),Z5958,(R u65 Z117 65)⟩,⟨(R u80 (R u76 Z814 76) 80),(R u120 Z2883 120),Z6554,(R u80 (R u76 Z814 76) 80)⟩,⟨(R u76 Z1449 76),Z3427,Z7531,(R u76 Z1449 76)⟩,⟨Z1940,Z4316,Z1940,Z1940⟩⟩,⟨⟨(R Z270 u8 8),(R u49 Z2576 49),Z6034,(R Z270 u8 8)⟩,⟨(R Z933 u84 84),Z3026,Z6658,(R Z933 u84 84)⟩,⟨(R u93 Z1536 93),Z3550,Z7736,(R u93 Z1536 93)⟩,⟨(R u36 Z2041 36),(R (R (R Z4785 u8 8) u20 20) u84 84),(R u36 Z2041 36),(R u36 Z2041 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2236 u108 108),Z5160,(R u65 Z31 65)⟩,⟨(R u80 Z388 80),(R u49 Z2682 49),Z6178,(R u80 Z388 80)⟩,⟨Z1148,(R u109 (R u93 Z3150 93) 109),Z6857,Z1148⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z3986 u8 8) u20 20) u84 84),(R Z7797 u108 108),(R (R Z1814 u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z71 65),(R u46 (R u45 Z2338 45) 46),(R (R Z5410 u20 20) u84 84),(R u65 Z71 65)⟩,⟨(R u80 (R u76 Z603 76) 80),(R u120 Z2817 120),Z6410,(R u80 (R u76 Z603 76) 80)⟩,⟨Z1348,Z3306,(R Z7138 u108 108),Z1348⟩,⟨(R u36 Z1832 36),(R (R Z4262 u20 20) u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩⟩,⟨⟨(R u65 Z127 65),(R u49 Z2531 49),Z5978,(R u65 Z127 65)⟩,⟨(R u80 (R u76 Z822 76) 80),(R u120 (R Z2891 u88 88) 120),Z6578,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1486 93),Z3489,Z7541,(R u93 Z1486 93)⟩,⟨Z1962,(R Z4340 u103 103),Z1962,Z1962⟩⟩,⟨⟨Z297,(R u49 Z2590 49),Z6066,Z297⟩,⟨Z962,Z3031,(R Z6724 u108 108),Z962⟩,⟨(R u93 Z1593 93),Z3763,Z7742,(R u93 Z1593 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z4792 u8 8) u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2183 u108 108) u110 110),(R Z4800 u8 8),(R u1 Z8 1)⟩,⟨(R Z323 u8 8),(R u113 Z2605 113),Z6086,(R Z323 u8 8)⟩,⟨(R u93 Z1088 93),Z3080,Z6798,(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3823,(R Z7749 u108 108),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u1 Z40 1),(R u109 Z2319 109),(R (R Z5318 u20 20) u84 84),(R u1 Z40 1)⟩,⟨(R u1 Z408 1),(R u120 Z2763 120),Z6350,(R u1 Z408 1)⟩,⟨(R Z1196 u88 88),Z3206,Z6993,(R Z1196 u88 88)⟩,⟨(R u36 Z1821 36),(R Z4016 u8 8),(R (R Z7802 u64 64) u108 108),(R u36 Z1821 36)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z2482 u108 108) u110 110),Z5474,(R u1 Z92 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u120 Z2869 120),Z6434,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1369,Z3352,Z7257,Z1369⟩,⟨(R u36 Z1837 36),(R (R Z4296 u20 20) u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u113 Z2552 113),(R Z6002 u108 108),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2973,Z6610,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z3501,(R Z7590 u108 108),(R u93 Z1496 93)⟩,⟨(R Z1975 u110 110),(R Z4592 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2189,(R (R Z5073 u20 20) u84 84),(R u65 Z22 65)⟩,⟨(R Z348 u103 103),(R u113 Z2615 113),Z6134,(R Z348 u103 103)⟩,⟨(R u24 Z1111 24),Z3093,Z6842,(R u24 Z1111 24)⟩,⟨(R Z1759 u100 100),Z3857,Z7770,(R Z1759 u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R u109 Z2326 109),(R (R Z5328 u20 20) u84 84),(R u65 Z62 65)⟩,⟨(R u76 Z498 76),(R u120 Z2776 120),Z6370,(R u76 Z498 76)⟩,⟨(R u24 Z1203 24),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7002 u108 108),(R u24 Z1203 24)⟩,⟨(R u36 Z1825 36),(R (R Z4190 u20 20) u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨(R u1 Z104 1),(R u113 Z2512 113),Z5797,(R u1 Z104 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R u120 Z2877 120),(R Z6542 u108 108),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1409,Z3385,Z7514,Z1409⟩,⟨(R Z1920 u103 103),(R (R Z4310 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R u113 Z2556 113),Z6018,(R u1 Z195 1)⟩,⟨(R Z906 u20 20),Z2985,(R Z6634 u108 108),(R Z906 u20 20)⟩,⟨(R u93 Z1533 93),Z3545,Z7733,(R u93 Z1533 93)⟩,⟨Z1987,(R (R (R Z4752 u8 8) u20 20) u84 84),Z1987,Z1987⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2229,(R (R (R Z5085 u20 20) u60 60) u84 84),(R u65 Z26 65)⟩,⟨Z380,(R u120 Z2659 120),Z6150,Z380⟩,⟨(R Z1144 u88 88),(R Z3104 u108 108),Z6850,(R Z1144 u88 88)⟩,⟨(R u36 Z1770 36),Z3881,(R Z7777 u108 108),(R u36 Z1770 36)⟩⟩,⟨⟨(R u65 Z68 65),(R u46 (R u45 Z2332 45) 46),(R (R Z5368 u20 20) u84 84),(R u65 Z68 65)⟩,⟨(R u80 (R u76 Z596 76) 80),Z2807,Z6382,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1321,(R u120 Z3301 120),Z7128,Z1321⟩,⟨(R u36 Z1829 36),(R (R Z4256 u20 20) u84 84),(R u36 Z1829 36),(R u36 Z1829 36)⟩⟩,⟨⟨(R u65 Z118 65),(R u49 Z2526 49),Z5962,(R u65 Z118 65)⟩,⟨(R u80 (R u76 Z816 76) 80),(R u120 (R Z2888 u88 88) 120),(R Z6566 u64 64),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u76 Z1458 76),Z3460,(R Z7532 u108 108),(R u76 Z1458 76)⟩,⟨Z1943,Z4334,Z1943,Z1943⟩⟩,⟨⟨Z277,(R u49 Z2579 49),Z6046,Z277⟩,⟨(R Z957 u20 20),Z3028,Z6674,(R Z957 u20 20)⟩,⟨(R u29 Z1556 29),Z3613,Z7737,(R u29 Z1556 29)⟩,⟨(R u120 Z2070 120),(R (R (R Z4788 u8 8) u20 20) u84 84),(R u120 Z2070 120),(R u120 Z2070 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2237 u108 108),Z5213,(R u65 Z34 65)⟩,⟨(R u80 Z390 80),(R u113 Z2708 113),Z6198,(R u80 Z390 80)⟩,⟨(R u24 Z1154 24),(R u109 (R u93 Z3151 93) 109),(R Z6863 u108 108),(R u24 Z1154 24)⟩,⟨(R Z1815 u100 100),(R (R (R Z3988 u8 8) u20 20) u84 84),(R Z7798 u108 108),(R Z1815 u100 100)⟩⟩,⟨⟨Z88,(R u46 (R u45 Z2339 45) 46),Z5422,Z88⟩,⟨(R u76 Z605 76),(R u120 Z2820 120),Z6414,(R u76 Z605 76)⟩,⟨Z1354,(R u120 Z3307 120),(R Z7154 u108 108),Z1354⟩,⟨(R u36 Z1833 36),(R (R Z4266 u20 20) u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩⟩,⟨⟨(R u65 Z128 65),(R u49 Z2532 49),Z5986,(R u65 Z128 65)⟩,⟨(R u80 Z827 80),(R u120 (R Z2892 u88 88) 120),Z6582,(R u80 Z827 80)⟩,⟨(R u93 Z1487 93),Z3491,Z7542,(R u93 Z1487 93)⟩,⟨Z1969,Z4388,Z1969,Z1969⟩⟩,⟨⟨Z299,(R u49 Z2591 49),Z6070,Z299⟩,⟨(R Z985 u84 84),Z3033,Z6725,(R Z985 u84 84)⟩,⟨(R u93 Z1594 93),Z3774,Z7743,(R u93 Z1594 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2184 u108 108) u110 110),(R Z4804 u8 8),(R u1 Z18 1)⟩,⟨Z329,(R u113 Z2612 113),Z6114,Z329⟩,⟨Z1095,Z3083,Z6839,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3825,(R Z7750 u108 108),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u1 Z41 1),(R u109 Z2321 109),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u1 Z41 1)⟩,⟨Z478,(R u120 Z2771 120),Z6362,Z478⟩,⟨(R Z1197 u88 88),(R Z3207 u110 110),(R Z6994 u108 108),(R Z1197 u88 88)⟩,⟨(R u36 Z1822 36),(R Z4042 u8 8),(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u1 Z100 1),(R u49 Z2505 49),Z5480,(R u1 Z100 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u120 Z2871 120),Z6514,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1380,Z3353,(R Z7272 u108 108),Z1380⟩,⟨(R u36 Z1838 36),(R (R (R Z4302 u20 20) u60 60) u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩⟩,⟨⟨(R u76 Z172 76),(R u113 Z2553 113),Z6006,(R u76 Z172 76)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2975,Z6614,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z3503,(R Z7598 u108 108),(R u29 Z1502 29)⟩,⟨(R Z1976 u110 110),Z4596,(R Z1976 u110 110),(R Z1976 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2197,(R (R Z5079 u20 20) u84 84),(R u65 Z23 65)⟩,⟨(R Z350 u103 103),(R u113 Z2616 113),Z6138,(R Z350 u103 103)⟩,⟨Z1114,Z3096,(R Z6847 u64 64),Z1114⟩,⟨(R Z1761 u100 100),Z3866,Z7771,(R Z1761 u100 100)⟩⟩,⟨⟨(R u65 Z63 65),(R (R u109 Z2328 109) u110 110),(R (R Z5331 u20 20) u84 84),(R u65 Z63 65)⟩,⟨Z510,Z2777,Z6372,Z510⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z3261,(R Z7016 u108 108),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u36 Z1826 36),Z4194,(R u36 Z1826 36),(R u36 Z1826 36)⟩⟩,⟨⟨(R u65 Z115 65),(R u113 Z2513 113),(R Z5808 u60 60),(R u65 Z115 65)⟩,⟨(R u80 Z755 80),(R u120 Z2878 120),Z6546,(R u80 Z755 80)⟩,⟨Z1413,Z3390,Z7523,Z1413⟩,⟨Z1936,(R (R Z4312 u20 20) u84 84),Z1936,Z1936⟩⟩,⟨⟨Z244,(R u113 Z2557 113),(R Z6026 u64 64),Z244⟩,⟨(R Z907 u20 20),Z2991,(R Z6638 u108 108),(R Z907 u20 20)⟩,⟨(R u93 Z1534 93),Z3546,(R Z7734 u108 108),(R u93 Z1534 93)⟩,⟨Z1996,(R (R (R Z4768 u8 8) u20 20) u84 84),Z1996,Z1996⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2232,(R (R Z5086 u20 20) u84 84),(R u65 Z27 65)⟩,⟨(R u80 Z384 80),(R u120 Z2665 120),Z6154,(R u80 Z384 80)⟩,⟨(R Z1145 u88 88),(R u109 (R u93 Z3141 93) 109),(R Z6855 u64 64),(R Z1145 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),Z3885,(R Z7778 u108 108),(R (R Z1812 u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z69 65),(R u46 (R u45 Z2333 45) 46),(R (R Z5385 u20 20) u84 84),(R u65 Z69 65)⟩,⟨(R u76 Z599 76),(R Z2810 u56 56),Z6386,(R u76 Z599 76)⟩,⟨Z1322,Z3302,Z7129,Z1322⟩,⟨(R u36 Z1830 36),(R (R Z4258 u20 20) u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩⟩,⟨⟨(R u65 Z125 65),(R u49 Z2528 49),Z5966,(R u65 Z125 65)⟩,⟨(R u80 (R u76 Z820 76) 80),(R u120 (R Z2889 u88 88) 120),Z6570,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1484 93),Z3465,(R Z7539 u108 108),(R u93 Z1484 93)⟩,⟨Z1956,Z4336,Z1956,Z1956⟩⟩,⟨⟨Z287,(R u49 Z2587 49),Z6050,Z287⟩,⟨(R Z959 u20 20),Z3029,Z6678,(R Z959 u20 20)⟩,⟨(R u29 Z1569 29),Z3614,(R Z7740 u64 64),(R u29 Z1569 29)⟩,⟨(R u120 Z2072 120),(R (R (R Z4790 u8 8) u20 20) u84 84),(R u120 Z2072 120),(R u120 Z2072 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z2239 u108 108),Z5216,Z35⟩,⟨Z392,Z2731,(R Z6206 u108 108),Z392⟩,⟨(R u24 Z1155 24),Z3158,(R (R Z6868 u64 64) u108 108),(R u24 Z1155 24)⟩,⟨(R Z1817 u103 103),(R Z3992 u8 8),(R Z7799 u108 108),(R Z1817 u103 103)⟩⟩,⟨⟨(R u1 Z89 1),(R u109 Z2409 109),(R Z5423 u103 103),(R u1 Z89 1)⟩,⟨(R u80 (R u76 Z608 76) 80),(R u120 Z2822 120),Z6418,(R u80 (R u76 Z608 76) 80)⟩,⟨Z1355,Z3323,Z7207,Z1355⟩,⟨(R u36 Z1834 36),(R (R Z4270 u20 20) u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 Z2549 113),Z5990,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2895 49),Z6586,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z3495,Z7543,(R u93 Z1490 93)⟩,⟨(R Z1971 u110 110),(R Z4390 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩⟩,⟨⟨Z300,(R u113 Z2602 113),(R Z6074 u108 108),Z300⟩,⟨(R Z986 u84 84),Z3034,Z6754,(R Z986 u84 84)⟩,⟨Z1606,Z3794,Z7744,Z1606⟩,⟨Z2133,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u84 84),Z2133,Z2133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2185 u108 108) u110 110),(R Z4829 u8 8),(R u65 Z19 65)⟩,⟨Z334,(R u113 Z2613 113),Z6118,Z334⟩,⟨(R u24 Z1107 24),Z3087,Z6840,(R u24 Z1107 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3854,(R (R Z7753 u64 64) u108 108),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u1 Z42 1),(R u109 Z2322 109),(R (R Z5320 u20 20) u84 84),(R u1 Z42 1)⟩,⟨(R Z483 u12 12),(R u120 Z2774 120),Z6366,(R Z483 u12 12)⟩,⟨(R Z1198 u88 88),(R Z3208 u110 110),Z6995,(R Z1198 u88 88)⟩,⟨(R u36 Z1823 36),(R (R Z4126 u20 20) u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩⟩,⟨⟨(R u1 Z101 1),(R u113 Z2509 113),(R Z5482 u103 103),(R u1 Z101 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u120 Z2872 120),Z6534,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,Z3357,Z7312,Z1407⟩,⟨(R u109 Z1906 109),(R (R Z4306 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩⟩,⟨⟨(R u76 Z178 76),(R u113 Z2554 113),Z6010,(R u76 Z178 76)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2983,(R Z6626 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z3505,(R Z7614 u108 108),(R u29 Z1503 29)⟩,⟨Z1983,Z4602,Z1983,Z1983⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2198,(R (R Z5081 u20 20) u84 84),(R u65 Z24 65)⟩,⟨(R Z351 u103 103),(R u113 Z2617 113),(R Z6142 u108 108),(R Z351 u103 103)⟩,⟨(R Z1142 u88 88),(R Z3101 u108 108),Z6848,(R Z1142 u88 88)⟩,⟨(R Z1762 u100 100),Z3868,(R Z7775 u64 64),(R Z1762 u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R u46 (R u45 Z2330 45) 46),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u65 Z64 65)⟩,⟨(R Z536 u12 12),Z2780,(R Z6374 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1293 93),Z3263,Z7087,(R u93 Z1293 93)⟩,⟨(R u36 Z1827 36),Z4196,(R u36 Z1827 36),(R u36 Z1827 36)⟩⟩,⟨⟨(R u65 Z116 65),(R u113 Z2514 113),Z5954,(R u65 Z116 65)⟩,⟨(R u80 (R u76 Z810 76) 80),(R u120 Z2880 120),Z6550,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1414,Z3417,(R Z7524 u108 108),Z1414⟩,⟨Z1937,Z4314,Z1937,Z1937⟩⟩,⟨⟨Z267,(R u113 Z2558 113),Z6030,Z267⟩,⟨(R Z932 u84 84),(R Z3023 u60 60),Z6654,(R Z932 u84 84)⟩,⟨(R u93 Z1535 93),Z3547,Z7735,(R u93 Z1535 93)⟩,⟨(R u36 Z2031 36),(R (R (R Z4784 u8 8) u20 20) u84 84),(R u36 Z2031 36),(R u36 Z2031 36)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2235,Z5093,(R u65 Z29 65)⟩,⟨Z386,(R (R Z2678 u84 84) u100 100),Z6156,Z386⟩,⟨(R Z1147 u88 88),(R u109 (R u93 Z3147 93) 109),(R Z6856 u108 108),(R Z1147 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z3910 u20 20) u84 84),(R (R Z7781 u64 64) u108 108),(R (R Z1813 u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z70 65),(R u46 (R u45 Z2336 45) 46),(R (R (R Z5409 u20 20) u60 60) u84 84),(R u65 Z70 65)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u120 Z2815 120),(R Z6398 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1347,(R u120 Z3304 120),(R Z7130 u108 108),Z1347⟩,⟨(R u36 Z1831 36),(R (R Z4260 u20 20) u84 84),(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨(R u65 Z126 65),(R u49 Z2529 49),Z5974,(R u65 Z126 65)⟩,⟨(R u80 (R u76 Z821 76) 80),(R u120 (R Z2890 u88 88) 120),(R Z6574 u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1485 93),Z3488,Z7540,(R u93 Z1485 93)⟩,⟨Z1957,(R Z4338 u103 103),Z1957,Z1957⟩⟩,⟨⟨Z289,(R u49 Z2588 49),Z6062,Z289⟩,⟨(R Z960 u20 20),Z3030,Z6721,(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z3756,(R Z7741 u108 108),(R u93 Z1590 93)⟩,⟨(R u120 Z2076 120),(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2240 u108 108),(R (R Z5313 u20 20) u84 84),(R u1 Z36 1)⟩,⟨(R u80 Z397 80),(R Z2757 u56 56),Z6214,(R u80 Z397 80)⟩,⟨(R u24 Z1158 24),Z3202,Z6951,(R u24 Z1158 24)⟩,⟨(R u36 Z1819 36),(R Z3994 u8 8),(R Z7800 u108 108),(R u36 Z1819 36)⟩⟩,⟨⟨(R u1 Z90 1),(R u109 Z2420 109),Z5434,(R u1 Z90 1)⟩,⟨(R (R u76 Z615 76) u108 108),(R u120 Z2867 120),Z6426,(R (R u76 Z615 76) u108 108)⟩,⟨Z1356,Z3328,(R Z7250 u108 108),Z1356⟩,⟨(R u36 Z1835 36),(R (R (R Z4284 u20 20) u84 84) u103 103),(R u36 Z1835 36),(R u36 Z1835 36)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 Z2550 113),Z5994,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2921 113),(R Z6602 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z3496,Z7544,(R u93 Z1491 93)⟩,⟨(R Z1972 u110 110),(R Z4392 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩⟩,⟨⟨Z314,(R u113 Z2603 113),Z6078,Z314⟩,⟨Z988,Z3035,(R Z6757 u108 108),Z988⟩,⟨(R (R Z1629 u16 16) u64 64),Z3811,(R Z7747 u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2151,(R (R (R Z4797 u8 8) u20 20) u84 84),Z2151,Z2151⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11056 ok11056)
