import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s22886 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1008900880973979692) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 1135001672419491884) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (lf 17248936169)) (node (node (lf 900812293645844612) (lf 1135012667535679552) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337364) (lf 918833285265195060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 107764488110136) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527037)) (node (node (lf 954862087049461892) (lf 7527055295275178770462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 8265096220299510841420) (lf 1548443) (lf 1548443)) (lf 6510338079) (lf 3391797)) (node (node (lf 99517413531813) (lf 7527136365566029725736) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 1152998479547695112) (lf 125907571875973) (lf 125907571875973)) (lf 7047274535) (lf 3391869))) (node (node (node (lf 1597579) (lf 1135002774548742190) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 7379517380278345973806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 7674674278363839266836) (lf 130306960629901) (lf 130306960629901)) (lf 1108019665060905138)) (node (node (lf 112711552835717) (lf 1008918479804039244) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 9298023804341949300790) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 17181376568) (lf 135804116164759) (lf 135804116164759)) (lf 2105537)) (node (node (lf 100615985488007) (lf 7379562407478526738462) (lf 100615985488007) (lf 100615985488007)) (node (lf 1024061) (lf 10402988040) (lf 1024061) (lf 1024061)) (lf 193520556802128) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 8265096200508301541416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 7674674271766769500168) (lf 118210990497927) (lf 118210990497927)) (lf 13282128667113555558440) (lf 819741998096760862))) (node (node (node (lf 11074117765) (lf 1008913530995081268) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 918829986730311726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 134150485868566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041812513980596)) (node (node (lf 86871016292486) (lf 1135023665269669972) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 7527172407557188288576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 129755660517446) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 156136825651220) (lf 9298122870339612098590) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953575599) (lf 140747891392526) (lf 12953575599) (lf 12953575599)) (lf 1990887) (lf 3424599)) (node (node (lf 22542605918217) (lf 7084360466799689891884) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 7674521151578461880332) (lf 57729796874249) (lf 57729796874249)) (lf 68726792233005) (lf 774711505823563816))) (node (node (node (lf 11208302727) (lf 900827140743299136) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 7527091336166825705524) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 7674674288259443916838) (lf 14430150867) (lf 14430150867)) (lf 7986913385)) (node (node (lf 12013707411) (lf 9297915704756752678942) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 8265096213702441074752) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 17181818990) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 1335331) (lf 7822203205952626606120) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 936857584546742342) (lf 614467) (lf 614467)) (lf 7852564549) (lf 3195245)) (node (node (lf 92919941079177) (lf 864785691690139692) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 9002893890470824935436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127393965) (lf 1135014319756378152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864786796906020910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 9298122878036193493036) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 7674728318260832927758) (lf 114912724082885) (lf 114912724082885)) (lf 15906709713)) (node (node (lf 11476770955) (lf 109956397858883) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 954862082686828596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 7674737348549831868472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060608667254972)) (node (node (lf 10256777044238822162438) (lf 8264925058224903012382) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 1008922871206674510) (lf 1466539) (lf 1466539)) (lf 15101321431) (lf 3424567)) (node (node (lf 125906229469349) (lf 8265006128515753967656) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 7305550239107557474312) (lf 125908377182341) (lf 125908377182341)) (lf 16040927463) (lf 3506557))) (node (node (node (lf 1089541) (lf 864790088797028387) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 9297978763947629002798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 108861583835156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549)) (node (node (lf 112161729912970) (lf 116553870327875) (lf 112161729912970) (lf 112161729912970)) (node (lf 101717107957927) (lf 7896125297933001785398) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 8707800059272789360708) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162371)) (node (node (lf 1237141) (lf 8265006123018195828766) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 936833944040112140) (lf 12685058221) (lf 12685058221)) (lf 17248821469) (lf 3375437)) (node (node (lf 127005338443943) (lf 9298167911833444024360) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 108860778528776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241449) (lf 918821190502998046))) (node (node (node (lf 13221798021) (lf 864791194952532022) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 9298077843139431333934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 8560036937906308562980) (lf 53331750412361) (lf 53331750412361)) (lf 1135041811574325428)) (node (node (lf 783713206178758790) (lf 1135024762163740739) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 8265042170506912530496) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 127557308317776) (lf 1827027) (lf 1827027)) (lf 3178773)) (node (node (lf 1288081172555022350) (lf 7084324435803647606824) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564855) (lf 1044925283906158628) (lf 1564855) (lf 1564855)) (lf 1925315) (lf 3539291)) (node (node (lf 7046766631) (lf 7822230229749414133804) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077006856) (lf 9002749775282748817420) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 15906726061) (lf 810740302842593320))) (node (node (node (lf 13355835527) (lf 105558351306816) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 9297978767246163886132) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 108862791794726) (lf 14430134419) (lf 14430134419)) (lf 206716105818216)) (node (node (lf 1220629) (lf 7084324430306089467934) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (lf 761933) (lf 3227941)) (node (node (lf 417827) (lf 6715425583125804515368) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 13959913552) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3244399)) (node (node (lf 128104447402121) (lf 9298023798844391161900) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9002902897670079692812) (lf 1663051) (lf 1663051)) (lf 1648378493627318318) (lf 819749701120606252)))) (node (node (node (node (lf 1335429) (lf 918829992434565166) (lf 1335429) (lf 1335429)) (node (lf 3020251149) (lf 7379508373079091216430) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871693) (lf 1153035863346249742) (lf 130305886871693) (lf 130305886871693)) (lf 130857723298000)) (node (node (lf 7453250302387237781643) (lf 1135017068199903304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 7896161325630509187124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 114361557975096) (lf 47834326425623) (lf 47834326425623)) (lf 140753999085758)) (node (node (lf 10671546503) (lf 7527082316872943042590) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 1135030259721961550) (lf 4362575925) (lf 4362575925)) (lf 14967038111) (lf 3350935)) (node (node (lf 125906229436549) (lf 918826688195428392) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1152999579059339272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577847527) (lf 756694358199435294))) (node (node (node (lf 2483134469) (lf 918833290969448500) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 7822284274044454305838) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556295) (lf 1153055654958497812) (lf 61028197556295) (lf 61028197556295)) (lf 139104664576213)) (node (node (lf 3154370575) (lf 117660831105102) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418967) (lf 963870381587415094) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479)) (node (node (lf 1515669) (lf 918821190637289502) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 747682759824424974) (lf 1564735) (lf 1564735)) (lf 942147) (lf 3539277)) (node (node (lf 6715398561535624495238) (lf 7379481350381815316524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 127552476479496) (lf 57729259987013) (lf 57729259987013)) (lf 7315742763) (lf 107212987547678))) (node (node (node (lf 4764803079) (lf 954863182198366262) (lf 4764803079) (lf 4764803079)) (node (lf 4362461225) (lf 1135002771931119662) (lf 4362461225) (lf 4362461225)) (node (lf 6510223437) (lf 108862657576996) (lf 6510223437) (lf 6510223437)) (lf 16577880279)) (node (node (lf 122889) (lf 1135030264486920288) (lf 122889) (lf 122889)) (node (lf 35737953542185) (lf 7896125303430559924288) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 135253889826896) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 10671546511) (lf 7895981175048344272936) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 936839992360697894) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3440993)) (node (node (lf 2751766537) (lf 7379517379178834346028) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035271) (lf 8707610877302113878028) (lf 128107132035271) (lf 128107132035271)) (lf 16980484325) (lf 900827139132686376))) (node (node (node (lf 1122313) (lf 954870336271843392) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 7822284277342989189172) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 129753513033766) (lf 64327135043605) (lf 64327135043605)) (lf 1024123)) (node (node (lf 10182981059645083369476) (lf 7822194193255813709854) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 954873077803106376) (lf 516157) (lf 516157)) (lf 16980386013) (lf 3162407)) (node (node (lf 1466531) (lf 7822230227550390878248) (lf 1466531) (lf 1466531)) (node (lf 42336097181701) (lf 15570526312) (lf 42336097181701) (lf 42336097181701)) (lf 15906676933) (lf 3252619)) (node (node (lf 828755251310133384) (lf 918828887218683948) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 1153035863212032012) (lf 13758980235) (lf 13758980235)) (lf 1958119) (lf 900827139401121836)))) (node (node (node (node (lf 1335431) (lf 107214061289518) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7896017207143898185774) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 135249460641806) (lf 130306155323533) (lf 130306155323533)) (lf 16577896691)) (node (node (lf 630797) (lf 954875284275494988) (lf 630797) (lf 630797)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1153035866164822072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105597)) (node (node (lf 14429642887) (lf 9297969747952281223198) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 738675560167014408) (lf 499765) (lf 499765)) (lf 1585320401457348688) (lf 3506497)) (node (node (lf 8412526037914533249156) (lf 954855485617061928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 43435608825863) (lf 91268592222216) (lf 43435608825863) (lf 43435608825863)) (lf 16577781927) (lf 878297595452440606))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 7527172397661583638574) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 7674728322658879438870) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664461493)) (node (node (lf 43433863667727) (lf 963886879429279828) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 9298113876334496874550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 17181474884) (lf 778315) (lf 778315)) (lf 3547567)) (node (node (lf 1302683) (lf 1134993975838097438) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 936833944174329870) (lf 4228309039) (lf 4228309039)) (lf 1990885) (lf 3391829)) (node (node (lf 8486322024707295297670) (lf 7895990184446622285868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1152999579327774732) (lf 57729259986953) (lf 57729259986953)) (lf 16040943819) (lf 1008893184392585246))) (node (node (node (lf 2617434119) (lf 1135007169977540662) (lf 2617434119) (lf 2617434119)) (node (lf 368681) (lf 9298122879135705120814) (lf 368681) (lf 368681)) (node (lf 15101206733) (lf 134151425392676) (lf 15101206733) (lf 15101206733)) (lf 16577781943)) (node (node (lf 663561) (lf 7084306415907579953182) (lf 663561) (lf 663561)) (node (lf 11511056563710617616424) (lf 963875879145553984) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321749) (lf 134155988795496) (lf 6510321749) (lf 6510321749)) (lf 3522845)) (node (node (lf 1581215) (lf 7084333443002902364200) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 891820488761327684) (lf 17248559293) (lf 17248559293)) (lf 7047258149) (lf 3539297)) (node (node (lf 3825541129) (lf 8264961094718503436332) (lf 3825541129) (lf 3825541129)) (node (lf 128106595131529) (lf 8560117989505461846028) (lf 128106595131529) (lf 128106595131529)) (lf 16980484269) (lf 1008898686447255592))) (node (node (node (lf 13490004103) (lf 1008911876090257472) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 900818886755680308) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 17181229094) (lf 134704470319301) (lf 134704470319301)) (lf 14020088513050138345532)) (node (node (lf 12147925125) (lf 6641611579735509680158) (lf 12147925125) (lf 12147925125)) (node (lf 11585104751533025017898) (lf 9298167929425630068808) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1135030266232471756) (lf 3260715)) (node (node (lf 88255274414894044227608610) (lf 7084369471799921393704) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 5239505895649074839560) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3449251)) (node (node (lf 1044936279962468488) (lf 9298077842039919706156) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710789) (lf 134149814779916) (lf 59928551710789) (lf 59928551710789)) (lf 16040911023) (lf 954857689941966892))))) (node (node (node (node (node (lf 548871) (lf 1008913530458210348) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 8265096202707324796972) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 91268994875406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040927441)) (node (node (lf 1138699) (lf 1135014321366990912) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 7822338320538517733428) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 8560172056890246201400) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153060609204256988)) (node (node (lf 1237015) (lf 783713201815928862) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 9298113888429124780108) (lf 1564851) (lf 1564851)) (lf 6376054863) (lf 3424565)) (node (node (lf 95119098552453) (lf 864783492666884136) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 6051171642093026263048) (lf 125908377247941) (lf 125908377247941)) (lf 7449927751) (lf 3416479))) (node (node (node (lf 1335443) (lf 1135014320159031342) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 7527091332868290822190) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 101165002326036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157)) (node (node (lf 94567463469188) (lf 1135019267223158860) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424633159703) (lf 8265042165009354391606) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1153055657374416952) (lf 122609976533143) (lf 122609976533143)) (lf 17249050849)) (node (node (lf 118208171532423) (lf 7527136360068471586846) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (lf 15101321425) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 9298113868637915480104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 8560117987306438590472) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257865) (lf 864780749256523806))) (node (node (node (lf 13221601413) (lf 1135006073083625524) (lf 13221601413) (lf 13221601413)) (node (lf 1071952929991475342) (lf 7822338317239982850094) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 135249997512726) (lf 1712209) (lf 1712209)) (lf 1135041812513849524)) (node (node (lf 95667109314694) (lf 1135023667417153620) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 900825483825446976) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 130855172161606) (lf 1810643) (lf 1810643)) (lf 3375377)) (node (node (lf 156136825651212) (lf 9298167906335885885470) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581247) (lf 882795697320525860) (lf 1581247) (lf 1581247)) (lf 1892547) (lf 3359067)) (node (node (lf 57727112241189) (lf 7379508371979579588652) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077023300) (lf 8707538819708075819020) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 13429720636300764741676) (lf 878296496611885096))) (node (node (node (lf 13355786375) (lf 918839888039215168) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 819754093462863924) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 101166210285606) (lf 16309199059) (lf 16309199059)) (lf 7986913337)) (node (node (lf 12013723795) (lf 6420241643651337650206) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 9298113881832055013440) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 135256305746036) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 303139) (lf 7895990182247599030312) (lf 303139) (lf 303139)) (node (lf 680003) (lf 13288824902) (lf 680003) (lf 680003)) (lf 7852564517) (lf 3244397)) (node (node (lf 128104447402149) (lf 7822284272944942678060) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 1153029266142167052) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298226494919463764140) (lf 783720904101576748)))) (node (node (node (node (lf 1106053) (lf 864786790463569966) (lf 1106053) (lf 1106053)) (node (lf 15771984011) (lf 9298167914032467279916) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082829) (lf 107761669537806) (lf 114912724082829) (lf 114912724082829)) (lf 17248919761)) (node (node (lf 13624254603) (lf 109964249645128) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 963869282075787316) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 108863999754296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139544861982818492)) (node (node (lf 10671546515) (lf 9297942726354516951070) (lf 10671546515) (lf 10671546515)) (node (lf 1400987) (lf 1135023662652096590) (lf 1400987) (lf 1400987)) (lf 1843423) (lf 3211577)) (node (node (lf 125905424130181) (lf 9298023796645367906344) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172896167502018) (lf 7674485120582419595272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3539325))) (node (node (node (lf 2483101701) (lf 864790095440904244) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 7379562416274619760686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 114359142055956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517)) (node (node (lf 918828891447050372) (lf 116561319460942) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669491) (lf 8265060179407863906358) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 9002947964452679057476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260675)) (node (node (lf 1237129) (lf 9298023791147809767454) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 10403020812) (lf 16980091061) (lf 16980091061)) (lf 17248821457) (lf 3391821)) (node (node (lf 100616656707719) (lf 6641611587432091074604) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 9002902895471056437256) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638012073) (lf 918841536971112478))) (node (node (node (lf 7231862348606289805445) (lf 918841538581725238) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485289) (lf 954858784151945262) (lf 3154485289) (lf 3154485289)) (node (lf 5436465225) (lf 1153012775078117412) (lf 5436465225) (lf 5436465225)) (lf 2023543)) (node (node (lf 1006739465) (lf 1135024766928781398) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558569) (lf 9298059838636526469184) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 129756331606096) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 1288081174635470870) (lf 7379472340983537303592) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819226783) (lf 1071946881670430756) (lf 12819226783) (lf 12819226783)) (lf 1990851) (lf 3318163)) (node (node (lf 57728185999399) (lf 7896017206044386557996) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1153011673955860492) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639757) (lf 819747502097350696))) (node (node (node (lf 11208417415) (lf 107215269249088) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 7379562419573154644020) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 114360350015526) (lf 16309182611) (lf 16309182611)) (lf 1693418338862825528)) (node (node (lf 3556941843) (lf 7379472335485979164702) (lf 3556941843) (lf 3556941843)) (node (lf 12416622761) (lf 918844280381472840) (lf 12416622761) (lf 12416622761)) (lf 1024093) (lf 3260709)) (node (node (lf 1351843) (lf 7084360464600666636328) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1044949473161969744) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3285391)) (node (node (lf 101716168319113) (lf 900814488709169196) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 114358605185036) (lf 5302231115) (lf 5302231115)) (lf 13503516619794991923246) (lf 864785697394393132)))) (node (node (node (node (lf 1597573) (lf 918841538044854318) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 7527082325669036064814) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 127552879132686) (lf 121510062301381) (lf 121510062301381)) (lf 140753462198480)) (node (node (lf 1155085) (lf 1135017070347386952) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 8560226100085774745656) (lf 65426780905495) (lf 65426780905495)) (lf 140753998954686)) (node (node (lf 12282224791) (lf 810734799580200990) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 9298167936022699835476) (lf 4362575917) (lf 4362575917)) (lf 1826975) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 7896125290236420390952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047) (lf 878294296917508126))) (node (node (node (lf 2483200005) (lf 918841538447507508) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 7896071250339426730030) (lf 7449468967) (lf 7449468967)) (node (lf 61029271330887) (lf 91269531746326) (lf 61029271330887) (lf 61029271330887)) (lf 139104664576181)) (node (node (lf 5301854223) (lf 123151745400899) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322663) (lf 1008906378532208694) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 130855037943876) (lf 778333) (lf 778333)) (lf 3449251)) (node (node (lf 12416360585) (lf 954849988058923038) (lf 12416360585) (lf 12416360585)) (node (lf 4362592311) (lf 828747553117241358) (lf 4362592311) (lf 4362592311)) (lf 106994141370981130044981282) (lf 3359055)) (node (node (lf 8486322024707362447522) (lf 7527055302971760164908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 17180983304) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235) (lf 954852741804097566))) (node (node (node (lf 1543626759) (lf 1008906378532118582) (lf 1543626759) (lf 1543626759)) (node (lf 385065) (lf 8265096203806836424750) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 114360215797796) (lf 6510223433) (lf 6510223433)) (lf 16577880247)) (node (node (lf 663567) (lf 6346436652957855711262) (lf 663567) (lf 663567)) (node (lf 4362543157) (lf 8265060184905422045248) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 17181573200) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 12819095695) (lf 8264916056523206393896) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 11141341222) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1876069) (lf 3473761)) (node (node (lf 7046766629) (lf 819749695416352812) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614601) (lf 7231952416195958210572) (lf 114912455614601) (lf 114912455614601)) (lf 15906676941) (lf 918841537642201128))) (node (node (node (lf 4899282953) (lf 963875884313002048) (lf 4899282953) (lf 4899282953)) (node (lf 8929043885775664726162) (lf 7896071253637961613364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 130853024677926) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072701)) (node (node (lf 12147925139) (lf 7895981169550786134046) (lf 12147925139) (lf 12147925139)) (node (lf 1007677) (lf 1008916274136858696) (lf 1007677) (lf 1007677)) (lf 14832804045) (lf 3211559)) (node (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 15838961772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 3375481)) (node (node (lf 1044936279962468516) (lf 7822338316140471222316) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 127552744914956) (lf 15772246155) (lf 15772246155)) (lf 16040911023) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 1008901984982138926) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 8264952088618760306734) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 17181032462) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515)) (node (node (lf 5167751181) (lf 963882483530252364) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 7527136373262611120182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 127555697705016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050849)) (node (node (lf 14429905047) (lf 7527091324072197799966) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 882790748243132424) (lf 8389107765) (lf 8389107765)) (lf 193520556818524) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 963862685006020648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8560036922513145774088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 810737553727979550))) (node (node (node (lf 11074084997) (lf 963869287243235380) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 900815588220796974) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 107762206408726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 1008922875703066708) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 114362497499206) (lf 1007711) (lf 1007711)) (lf 3383707)) (node (node (lf 1269907) (lf 8265096195010743402526) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 10403037198) (lf 4228309023) (lf 4228309023)) (lf 1876163) (lf 3424597)) (node (node (lf 1384489) (lf 8264925065921484406828) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 6051198665889813790732) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787) (lf 1134996726899245086))) (node (node (node (lf 4765048839) (lf 1135014320695902262) (lf 4765048839) (lf 4765048839)) (node (lf 532525) (lf 9298167915131978907694) (lf 532525) (lf 532525)) (node (lf 15101206729) (lf 17181212708) (lf 15101206729) (lf 15101206729)) (lf 16577650871)) (node (node (lf 1225023080049508360) (lf 756691604051656734) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 106115288719541) (lf 1008911876090347584) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 135255500439656) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 1843359) (lf 7379481348182792060968) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 936856485035114564) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852630117) (lf 3228003)) (node (node (lf 7046897705) (lf 9297978762848117375020) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035209) (lf 8707691942095406694412) (lf 128107132035209) (lf 128107132035209)) (lf 15906480301) (lf 1008898681950724136))) (node (node (node (lf 11342520453) (lf 1008913531800387648) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1153049059096592422) (lf 117112149942421) (lf 117112149942421)) (lf 114852565098911132447113276)) (node (node (lf 14295408773) (lf 6715398556030482104350) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 954875276826361932) (lf 1564861) (lf 1564861)) (lf 1826911) (lf 3326251)) (node (node (lf 88255274378863047984037892) (lf 7527091329569755938856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 6789032397843495747592) (lf 125907840344261) (lf 125907840344261)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 1044936279962452104) (lf 954857684640317484) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 17181016076) (lf 59928820162629) (lf 59928820162629)) (lf 16040960233) (lf 954870334929666092))))) (node (node (node (node (node (lf 548875) (lf 1135001675037114412) (lf 548875) (lf 548875)) (node (lf 15772000427) (lf 9298113870836938735660) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 8560036925811680657422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17248936145)) (node (node (lf 1006739467) (lf 918844280247222339) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 7896125296833490157620) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 8707746009480191049784) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153060609204256956)) (node (node (lf 47830836371463) (lf 7822203200455068467230) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 8265105227498765598796) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3522869)) (node (node (lf 125905692598437) (lf 7822284270745919422504) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 6124958618387998687240) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3441021))) (node (node (node (lf 1597587) (lf 819754099167117364) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 819750794927980590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 7674728321559367811092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566579)) (node (node (lf 112159649513604) (lf 1135019264605519939) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 918834384776822838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 108864805060676) (lf 135804116066455) (lf 135804116066455)) (lf 17249050817)) (node (node (lf 118209782210711) (lf 864777995108745246) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (lf 17248821471) (lf 3342663)) (node (node (lf 100617059377319) (lf 8265105207707556298792) (lf 100617059377319) (lf 100617059377319)) (node (lf 963880284776317062) (lf 9002839845076273135624) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257833) (lf 864777994370547742))) (node (node (node (lf 11074183301) (lf 1135006070465912884) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 7896125293534955274286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 6789149506826970382372) (lf 53331750412365) (lf 53331750412365)) (lf 1103514964915290292)) (node (node (lf 95668115988618) (lf 1008923970718318659) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737953558581) (lf 7822320312737077985344) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 134153707094086) (lf 1810635) (lf 1810635)) (lf 3408145)) (node (node (lf 1302559) (lf 6420241649148895789096) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 891802896575283236) (lf 12819292335) (lf 12819292335)) (lf 1892515) (lf 3391835)) (node (node (lf 3825541159) (lf 7527082324569524437036) (lf 3825541159) (lf 3825541159)) (node (lf 12101424440460528091144) (lf 90169349013516) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16980484331) (lf 783718705078321192))) (node (node (node (lf 10134610055) (lf 918841539252813888) (lf 10134610055) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 7822239241346715402292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 8560118003799113007142) (lf 14295916691) (lf 14295916691)) (lf 7986815033)) (node (node (lf 14161436819) (lf 6641602572536254922782) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 8265105220901695832128) (lf 12416639145) (lf 12416639145)) (node (lf 761941) (lf 17181868148) (lf 761941) (lf 761941)) (lf 3178789)) (node (node (lf 319523) (lf 8264925063722461151272) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1071965573368102982) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3342701)) (node (node (lf 101716168335497) (lf 7896071249239915102252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249747592) (lf 7674737324360576057356) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1957999) (lf 878297596391964716)))) (node (node (node (node (lf 1138821) (lf 878307492130979886) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 6715425586424339398702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 108861181181966) (lf 130305886871749) (lf 130305886871749)) (lf 17248886993)) (node (node (lf 11476787339) (lf 954873085252239432) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 1008905279020580916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 8560181064089500958776) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249001711)) (node (node (lf 12282159251) (lf 6715425577628246376478) (lf 12282159251) (lf 12282159251)) (node (lf 855787295240175770) (lf 1008923970718318670) (lf 855787295240175770) (lf 855787295240175770)) (lf 15101321375) (lf 3359035)) (node (node (lf 99517413499013) (lf 900812289685913640) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 78074452492296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 3383707))) (node (node (node (lf 4630585349) (lf 900818892459933748) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 7527136368864564609070) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9002947938064399990804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852433461)) (node (node (lf 112161729912964) (lf 117658683621454) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802102669479) (lf 9298077847537477845046) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1153035866970128452) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326211)) (node (node (lf 1515671) (lf 900806792127774750) (lf 1515671) (lf 1515671)) (node (lf 16980091053) (lf 698139315632504846) (lf 16980091053) (lf 16980091053)) (lf 1153045214564942032) (lf 3457357)) (node (node (lf 127005875314855) (lf 6715398563727063498796) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (lf 1049465172316979368) (lf 89620801503262))) (node (node (node (lf 1006706695) (lf 100060793167926) (lf 1006706695) (lf 1006706695)) (node (lf 4362461229) (lf 963865983540903982) (lf 4362461229) (lf 4362461229)) (node (lf 6510223439) (lf 8560118002699601379364) (lf 6510223439) (lf 6510223439)) (lf 7986798679)) (node (node (lf 122893) (lf 1135030262339436640) (lf 122893) (lf 122893)) (node (lf 4362543159) (lf 918839882334961728) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 130855843250256) (lf 1826971) (lf 1826971)) (lf 3162391)) (node (node (lf 1288081174635470862) (lf 7527046293573482151976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564847) (lf 140748495478820) (lf 1564847) (lf 1564847)) (lf 1990819) (lf 3375457)) (node (node (lf 57727112241161) (lf 8264952087519248678956) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 7674593209172499939340) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639725) (lf 864783498371137576))) (node (node (node (lf 13355901063) (lf 954868685058244672) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 7527136372163099492404) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8560226090190170095654) (lf 1744981) (lf 1744981)) (lf 206716105818168)) (node (node (lf 3556941829) (lf 7527046288075924013086) (lf 3556941829) (lf 3556941829)) (node (lf 12953526441) (lf 8265060189303468556360) (lf 12953526441) (lf 12953526441)) (lf 15101305045) (lf 3309861)) (node (node (lf 1368227) (lf 7527082322370501181480) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1071971070926241872) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3342703)) (node (node (lf 128104447385737) (lf 8265042159511796252716) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 8560226075896518934540) (lf 7181295691) (lf 7181295691)) (lf 1958123) (lf 878307491996762156)))) (node (node (node (node (lf 1138823) (lf 95668451000366) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 810743595673223214) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 129751902421006) (lf 114912724033677) (lf 114912724033677)) (lf 140753462165712)) (node (node (lf 106507) (lf 112155421147203) (lf 106507) (lf 106507)) (node (lf 9002857885867424759956) (lf 8265105214304626065460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 8707800052675719594040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140753462083774)) (node (node (lf 14429708439) (lf 7822230222052832739358) (lf 14429708439) (lf 14429708439)) (node (lf 532541) (lf 9298167937122211463254) (lf 532541) (lf 532541)) (lf 1843297) (lf 3408193)) (node (node (lf 8412526040113757855906) (lf 8265060171711282511912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 90169080578056) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 774708756708950046))) (node (node (node (lf 4630683653) (lf 98961281540148) (lf 4630683653) (lf 4630683653)) (node (lf 7449468943) (lf 8265006131814288850990) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 7674674279463350894614) (lf 61028197523471) (lf 61028197523471)) (lf 134706483601589)) (node (node (lf 5301985295) (lf 138546787237955) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 1135007169977630774) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 134153572876356) (lf 761939) (lf 761939)) (lf 3482023)) (node (node (lf 1515657) (lf 963857187447881758) (lf 1515657) (lf 1515657)) (node (lf 4362592303) (lf 882790748645785614) (lf 4362592303) (lf 4362592303)) (lf 1892581) (lf 3408207)) (node (node (lf 8486285992611741450374) (lf 783720898397323308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 7674485122781442850828) (lf 57729796874311) (lf 57729796874311)) (lf 15906726091) (lf 954849988058832926))) (node (node (node (lf 2617368583) (lf 1008913531129298998) (lf 2617368583) (lf 2617368583)) (node (lf 532527) (lf 9298113871936450363438) (lf 532527) (lf 532527)) (node (lf 123709085556937) (lf 127554355527716) (lf 123709085556937) (lf 123709085556937)) (lf 135805995245751)) (node (node (lf 106505) (lf 6420223629252828135454) (lf 106505) (lf 106505)) (node (lf 3825639465) (lf 9298077853035035983936) (lf 3825639465) (lf 3825639465)) (node (lf 999920077649821850) (lf 129757942218856) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473693)) (node (node (lf 14966579343) (lf 9297933724652820332584) (lf 14966579343) (lf 14966579343)) (node (lf 12953575609) (lf 1044926383417786406) (lf 12953575609) (lf 12953575609)) (lf 7315726437) (lf 3490145)) (node (node (lf 57728185999397) (lf 7822239236948668891180) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 7305739392490930634764) (lf 128106595147913) (lf 128106595147913)) (lf 15906676909) (lf 107213658636328))) (node (node (node (lf 9740205152082650513412) (lf 963875879145463872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 134151559610406) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14020088513050675347516)) (node (node (lf 14295408787) (lf 8264916051025648255006) (lf 14295408787) (lf 14295408787)) (node (lf 516147) (lf 1135017065582280776) (lf 516147) (lf 516147)) (lf 16980353237) (lf 3227943)) (node (node (lf 29140078370853) (lf 8264952085320225423400) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 2097307) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 3408249)) (node (node (lf 1044928033423917192) (lf 7896125292435443646508) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1053954476615417994) (lf 129751768203276) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1958063) (lf 94568939372588)))) (node (node (node (node (lf 1204363) (lf 1008901980485607470) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 9297969756748374245422) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9002749779680795328532) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275)) (node (node (lf 5167751181) (lf 1008918477656555596) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 7822284278442500816950) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 134152767569976) (lf 135804116164807) (lf 135804116164807)) (lf 17249050817)) (node (node (lf 100615985488019) (lf 8264961087021922041886) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 891797947497889800) (lf 499757) (lf 499757)) (lf 1585320401457348688) (lf 3547567)) (node (node (lf 1368103) (lf 1008898681950814248) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7231952413996934955016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 810734798842003486))) (node (node (node (lf 13221568645) (lf 1008905283517022260) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 8265042160611307880494) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 108861718052886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 1008922871206674499) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 9298122883533751631926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 9002947965552190685254) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 1269899) (lf 9298113863140357341214) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 1044920335231418382) (lf 4228243487) (lf 4228243487)) (lf 1876131) (lf 3539285)) (node (node (lf 2751782949) (lf 9297942734051098345516) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 7674512144379207122956) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458493610) (lf 1134993975838007326))) (node (node (node (lf 9597689991) (lf 900825489529700416) (lf 9597689991) (lf 9597689991)) (node (lf 532521) (lf 7084369478396991160372) (lf 532521) (lf 532521)) (node (lf 123159329734856) (lf 1153049058962374692) (lf 123159329734856) (lf 123159329734856)) (lf 135805189939383)) (node (node (lf 1204243) (lf 7895963155152276619294) (lf 1204243) (lf 1204243)) (node (lf 101717107974313) (lf 1135012667535769664) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 17181769832) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 1843393) (lf 7527055300772736909352) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 13154607172) (lf 565315) (lf 565315)) (lf 7315693637) (lf 3178857)) (node (node (lf 7046766601) (lf 7379562415175108132908) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249747652) (lf 7674728317161321299980) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104127590605) (lf 1008913530189774888))) (node (node (node (lf 13490004101) (lf 1135012667535654947) (lf 13490004101) (lf 13490004101)) (node (lf 93089501971846011145191444) (lf 8265042163909842763828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 7305793459875714990136) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085)) (node (node (lf 14295670933) (lf 7084333437505344225310) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 963882476215320652) (lf 1548467) (lf 1548467)) (lf 6510338135) (lf 3326257)) (node (node (lf 88255274414891845003001860) (lf 8264961092519480180776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 7674476113383164837896) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3219847)) (node (node (lf 1400875) (lf 963864884029276204) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 82472901722126) (lf 44535388872717) (lf 44535388872717)) (lf 17248936173) (lf 963864889196724268))))) (node (node (node (node (node (lf 548883) (lf 1135014320024813612) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 7674674275065304383502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248919785)) (node (node (lf 9597722763) (lf 918844288233209928) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 8265060178308352278580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 1153029269094957112) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153060609204125884)) (node (node (lf 47832447049751) (lf 7895990176750040891422) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 9298167931624653324364) (lf 1564827) (lf 1564827)) (lf 6375989279) (lf 3359031)) (node (node (lf 99517145063557) (lf 7896071247040891846696) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 6789041405042750504968) (lf 125907840311429) (lf 125907840311429)) (lf 6912794663) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 819754092724666420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 8264961095818015064110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 107762072190996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566565)) (node (node (lf 918828891447050372) (lf 1135019269370642508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 7822338321638029361206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 114362363281476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17248821441)) (node (node (lf 7896026205551422750854) (lf 7822284265248361283614) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 882790748511567884) (lf 16980123837) (lf 16980123837)) (lf 15101305041) (lf 3457353)) (node (node (lf 96218610196615) (lf 9298122875837170237480) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035937878814244998) (lf 107761266884616) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638241481) (lf 900827138461597726))) (node (node (node (lf 13221666949) (lf 1135014320561684532) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 8265060175009817395246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 91270471270436) (lf 5436465229) (lf 5436465229)) (lf 9298262528114529304756)) (node (node (lf 95668115988614) (lf 1135024764781297750) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772813353) (lf 7896107289032050409536) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 17181491270) (lf 1810587) (lf 1810587)) (lf 3457297)) (node (node (lf 1288063580368977934) (lf 6715389554328785485864) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292319) (lf 11007123492) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3473755)) (node (node (lf 2751782921) (lf 810742496161595436) (lf 2751782921) (lf 2751782921)) (node (lf 12101532530700077023240) (lf 8707601870102859120652) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 15906726093) (lf 878297596123529256))) (node (node (node (lf 11208351879) (lf 105558351282211) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 107763280150566) (lf 16309215443) (lf 16309215443)) (lf 7852597305)) (node (node (lf 7748434236364146507923) (lf 6715389548831227346974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 9298122889031309770816) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 17181884534) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 352291) (lf 9297942731852075089960) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 140750776918086) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3211631)) (node (node (lf 128105521160359) (lf 8265006130714777223212) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249731208) (lf 108861046964236) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 61029808201775) (lf 810742501865848876)))) (node (node (node (node (lf 1204357) (lf 900827139535339566) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7084360467899201519662) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 114358739402766) (lf 112713566560397) (lf 112713566560397)) (lf 140753462198504)) (node (node (lf 13624270987) (lf 1008916280780783688) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 1135006070466002996) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 1153030368606601272) (lf 65426781003847) (lf 65426781003847)) (lf 140753999085790)) (node (node (lf 14429642899) (lf 7084360459103108497438) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1135024762163740750) (lf 1548349) (lf 1548349)) (lf 1827031) (lf 3522875)) (node (node (lf 125906229502117) (lf 8265042157312772997160) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8559928836122088685576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 98966985793588))) (node (node (node (lf 1409392645) (lf 900827139937992756) (lf 1409392645) (lf 1409392645)) (node (lf 3154468879) (lf 864786791201767470) (lf 3154468879) (lf 3154468879)) (node (lf 61028331806791) (lf 134150351650836) (lf 61028331806791) (lf 61028331806791)) (lf 68727329169461)) (node (node (lf 1171471) (lf 117653516173379) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 954863182198456374) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 127556503011396) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935)) (node (node (lf 1220745) (lf 8265042151815214858270) (lf 1220745) (lf 1220745)) (node (lf 1135012671898681516) (lf 738675560569667598) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 876611) (lf 3490125)) (node (node (lf 100617059360903) (lf 7084333445201925619756) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1153035862943596552) (lf 44535120453701) (lf 44535120453701)) (lf 7449976939) (lf 86866653634590))) (node (node (node (lf 2617319431) (lf 954863187500105782) (lf 2617319431) (lf 2617319431)) (node (lf 385069) (lf 1008901980485697582) (lf 385069) (lf 385069)) (node (lf 5436448841) (lf 107763145932836) (lf 5436448841) (lf 5436448841)) (lf 7986667575)) (node (node (lf 5435940877) (lf 1135030259721961539) (lf 5435940877) (lf 5435940877)) (node (lf 3825655849) (lf 7822338327135587500096) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 134154378182736) (lf 1728715) (lf 1728715)) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 7822194198753371848744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564831) (lf 891803996086911014) (lf 1564831) (lf 1564831)) (lf 1597603) (lf 3408225)) (node (node (lf 3825541157) (lf 9297969755648862617644) (lf 3825541157) (lf 3825541157)) (node (lf 110514274869385) (lf 91268860657676) (lf 110514274869385) (lf 110514274869385)) (lf 130307900154029) (lf 878307491728326696))) (node (node (node (lf 13356032135) (lf 954868679756505152) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 864790089736650804) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 127554489745446) (lf 46734814781461) (lf 46734814781461)) (lf 206716105719864)) (node (node (lf 5704687637) (lf 774706002561171486) (lf 5704687637) (lf 5704687637)) (node (lf 864792845495992488) (lf 9298077857433082495048) (lf 864792845495992488) (lf 864792845495992488)) (lf 15101305037) (lf 3326245)) (node (node (lf 1400995) (lf 810740297138339880) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 140751448268880) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3482023)) (node (node (lf 128105521160329) (lf 9298059827641410191404) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 8707800028486463782924) (lf 15772262603) (lf 15772262603)) (lf 16040943791) (lf 900814494413422636)))) (node (node (node (node (lf 1204359) (lf 95662746656814) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 7822230230848925761582) (lf 7315234829) (lf 7315234829)) (node (lf 121510062301325) (lf 130851414065166) (lf 121510062301325) (lf 121510062301325)) (lf 140753327947984)) (node (node (lf 368653) (lf 112163272900684) (lf 368653) (lf 368653)) (node (lf 9002839869819446395028) (lf 9298167918430513791028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 9002947957855609290808) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 135255903944894)) (node (node (lf 12282159239) (lf 8264952079822667284510) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 85221681618958) (lf 8389140541) (lf 8389140541)) (lf 1585320401457348688) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 9298077839840896450600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 6789149491433807593480) (lf 47834058006599) (lf 47834058006599)) (lf 16577781959) (lf 783715955963707422))) (node (node (node (lf 4630814725) (lf 954862087988478004) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 9298023799943902789678) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 101165136543766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664461525)) (node (node (lf 43432789794823) (lf 138551552344142) (lf 43432789794823) (lf 43432789794823)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 135253084520516) (lf 778323) (lf 778323)) (lf 3514795)) (node (node (lf 101165137297544) (lf 1008893184392675358) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592287) (lf 891797947900542990) (lf 4362592287) (lf 4362592287)) (lf 1925349) (lf 3457359)) (node (node (lf 8486322021408760414342) (lf 7822203208151649861676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (lf 15906726059) (lf 963857187447791646))) (node (node (node (lf 4764852231) (lf 1135007172595253302) (lf 4764852231) (lf 4764852231)) (node (lf 4362444841) (lf 8265105211006091182126) (lf 4362444841) (lf 4362444841)) (node (lf 14027432137) (lf 129753378816036) (lf 14027432137) (lf 14027432137)) (lf 16577781975)) (node (node (lf 663565) (lf 6641584558137745408030) (lf 663565) (lf 663565)) (node (lf 4362543145) (lf 954868679756595264) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 130857453863016) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 6715398561528040243240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 12349300792) (lf 12953559225) (lf 12953559225)) (lf 7047258181) (lf 3514795)) (node (node (lf 57727112224777) (lf 7896026213243641315372) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 7674674273965792755724) (lf 128107132035269) (lf 128107132035269)) (lf 16980484301) (lf 954870334661230632))) (node (node (node (lf 11342520455) (lf 1008911880586788928) (lf 11342520455) (lf 11342520455)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 135251071254566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14020088513050675216444)) (node (node (lf 117110136283283) (lf 9297933719155262193694) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007679) (lf 9298113886230101524552) (lf 1007679) (lf 1007679)) (lf 16980353229) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 9297969753449839362088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 2097275) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 3424633)) (node (node (lf 8560118005452542083208) (lf 8265060173910305767468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 130851279847436) (lf 1679437) (lf 1679437)) (lf 16040943791) (lf 94563235029036)))) (node (node (node (node (lf 1335435) (lf 1008913530592428078) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 7084369475098456277038) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9002758786880050085908) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 112711552835723) (lf 1008918473160097859) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 8265006136212335362102) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 135252279214136) (lf 118211661586583) (lf 118211661586583)) (lf 2105569)) (node (node (lf 118208171532435) (lf 9297978755151535980574) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 936833943771676680) (lf 8389107757) (lf 8389107757)) (lf 193520556818512) (lf 3195205)) (node (node (lf 30239724216359) (lf 1134999473396236328) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 7305739390291907379208) (lf 127008023060679) (lf 127008023060679)) (lf 7047028777) (lf 819744752982736926))) (node (node (node (lf 10000375941) (lf 1008905279020490804) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 9298059828740921819182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 114359276273686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041812513980628)) (node (node (lf 783713206178758790) (lf 1008922877850550356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 9298167919530025418806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 127556637229126) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3211529)) (node (node (lf 156136825323532) (lf 8265105202209998159902) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575607) (lf 1071941932995690510) (lf 12953575607) (lf 12953575607)) (lf 1925351) (lf 3359063)) (node (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 8707529812508821061644) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 1135014319085289502))) (node (node (node (lf 10134560903) (lf 900825483422752832) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474180087848) (lf 7379517383576880857140) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167571) (lf 1153055656032239652) (lf 5839167571) (lf 5839167571)) (lf 1112522164304265398)) (node (node (lf 1543675923) (lf 8264898036627138740254) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7896161332227578953792) (lf 12416639157) (lf 12416639157)) (node (lf 794717) (lf 17181802604) (lf 794717) (lf 794717)) (lf 3440927)) (node (node (lf 15033958558) (lf 783718699374067752) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 140750642962500) (lf 581699) (lf 581699)) (lf 7315693605) (lf 3211625)) (node (node (lf 101716168335525) (lf 7527136367765052981292) (lf 101716168335525) (lf 101716168335525)) (node (lf 936859236700815496) (lf 107761535320076) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104127590573) (lf 1134999476013858856))) (node (node (node (lf 13490266249) (lf 1135012670153392192) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337380) (lf 9298059832039456702516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 7674728341350577111096) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719069)) (node (node (lf 117110136283269) (lf 7379481342685233922078) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 1135019264605536332) (lf 1548459) (lf 1548459)) (lf 6510338127) (lf 3162419)) (node (node (lf 88255274414894044026257412) (lf 7379562412976084877352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 76974940848136) (lf 117111478853765) (lf 117111478853765)) (lf 7047274567) (lf 3375485)) (node (node (lf 90068884478223274941366282) (lf 1008900880974069804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 6125057700878335901710) (lf 59928820162573) (lf 59928820162573)) (lf 16040960209) (lf 1008900885470511148))))))
set_option maxRecDepth 524288 in
private def p22886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fe37c81fe8d571bec0ff40098d560022354c6a900111ab635680089a6f164c1d1405780ae34da6e8c3671bb1157e0b58dd082f7157c0bd4dad80b636b26cfc1391b3d36662838d989b4b07546d24d8b86ca362a6b9c3651ae5360e1b28d829afb019c6be40e78276039a106c16f041906d60b681b4836705b40d943f586d20fd20cdc16b033506660b58198832b05ac0ca419782d6065a0d8c16d03610e361b2838c87270d941c943a986ce0ea2139c17104e5064e0b5819282af04e40ab4cf7864233da1c7c365071d0e2e1b2838a856b01ac15a4d9b8692366a6a0c06f1a8135a61b28d689a3713dc68d4e05882a0e3a701c309060a0ae2115c10b004d089611282ff045538061e78d609bff018c6b04da9839236a26f7c5931ac110762b8841c9a070d1468146f78e221bda0e5c1cb1bdd37f61f884289b5305941198da89aa716442d98550856b05b415a8d529bcf05b46f347398f061ce2156c599055a359a23dc47f08f50dd61ae8374834705940d14def82ca16046f74dfb86560c320dcc06b02da0ad40dc4ddd82ca37726fcc0691a8d15f62ab857d0b41379e2cc8de69a8701bc6a1477d89e6121a3b8c5af0bd51d863be87608ed31dc43b44df7842e15742008dec8e1b17ac37b87110ed90be63c6870d05f137d61d680809bc70ca414c4d378b0610d41cd43d5853a378a1d3c3670b1a0f541d3448d82da34da244c489098612321c8c365072137ce26784cb094d37c62c781e907b237a2366c77b0d9937be14e81a2883b0d94021841c9bdb16bc2e146bf8d7e01d220ec41f071d103e20e840f09a90ace15782b3061906de0b681b69bd716341e68de98ad616b26f3c2ad036d379636886dc9bc705942c381a29bc316bc2f44ddf808e04da6eec233034112be2d583e4895b12b426484ae9aab01bc6aa4ddb88c212aa67ac6190aea15423a5c36519e91b0601f8db8857f01d43a586c0857b0af418182be9b4b058c6d243a386ce0e8a6ecc069074d0a6e0c380ff052f0a6c17e82969a6f01bc69b4dd7822a14442554313862629dc18f89c086270c5c1888313139d3756260864986921a4a321c6490a72190a6e9c62b0c5a2b8a6e8c579033511ee23d84d49b9f021c0514dcd8c3219026e5c6190aea19026e4c345056d371e2a680269b8b3714664421997f2199c5f9417b82c600c410c817a9b8b333c3338c909b8718643224dc182da06e62cc81b89b7f030c1018087045136f61b284ed09de0e4a387c2f90e3a1c3a384c7790e1136ee111822b040602926dcc087014936de09e80a49b6b118c3104db3810e03026d8c16f0406009a6d7c0190aa136b62c3839b86be0e6a671cce30cce327a331c663193536ae0b685950aa136a62d081a1018e1d723c0c4730f0a1cee3bc873a8d631e04358874f0a351dde3c2866d0d671acc3bb437386ba0dca391c77b0e45369e0b1817a8ceb19c433a4da584ee1564019817c9b4718ec3434da187d6136c2014d9f822a14440ab40ad8a260d3c34a40a9815200340564d9d89e60de42124d9b8a1e196c3494d99867a02e40a64d978c6e18c42a84d95863e170433c4d938eaa1d5c38c4d9186861a523a0c4990e821b7a6c7c4f70d11363634386890c3215bc2a84d8b808e0e326c4c469004a005c25584a90b2e0e9a6c3c01d002e144406043ab80da0d9c2528597075536161a686969b0715ac1c54d818ab205ea23ec3490d2111e623c847d09a935fe28a815e9afb023411b80be9af713cc2144d79992233243328cd08e171b9c3854d7786ca05ac02480269aeb118426a4d738ae2106c1c54d718646057a6b7cb3f09a935b6373875e9ad70f2c6b04d698af201241c746e78efa1b9a6b3c6190cbd35961e886ef8b1a3582357c6af0ddd024609e80909ac7023c06043a586ce0e926b0c367074d357e2cd82409aab0d9c6aa4d4f8306009a36dcd4f0db535762f282449ab710e46acc6b50dc11aee35d86da9aaf06e42ca85990d2d35562cd83a69aa716640db4d5182da06e2399c7331a9f1e343a64d4d81ea03ec0134d4b89e612126a4c4ff09be10e435d87329a8f0d9c1d54d459a6a14726a1c3670b360eaa6a0c16d0b3606e269fc6991a7b1a845744d3b8d3e1a84569476b8f1a1cca365c76b0d951d8e3b887628e0b186431f46b98d721c1269cc4f106561a2238fc77d0e3d34de2cd81b68e7f1e3439f47378da21d3a35ac6b50e6d1aee35d874d0a3934d6678874e8e831acc3a04d33864a3482698c7030ef21b4a697c139027a0302696c62b063619da695c7030ef21e12694c2010481349e35b87889a4b024c2df8d209a2b0c6468a4d2382de05c41864d218402089a68fc3f109a9347617f82409a370cb42f0868a99ef19c467b4d1980ba020400680c09a2f01940604d158ce213ac31586769a270ccc67c4d1199fa0d4a687c7150da31e0c3684d0d83020ca411047018f061c02685c36906d61352684c0a1031a08a2683c2831a0134160748623090d340e1338d0184020ca41864cff89d6050267eccf10e2933ee19a8333144133e613182a699ef13ac33b4cf58aea0e42378c6e5018f1dec37840c5818a0054063471b8d721c6a679c461090d33c63c1878099df1c4c676c78d0db533ae04982268daf0ca411146b78d6e1b5a674c4df062a0502290c501066e052a28fc3ef084512ce29084b30a3d) (q (ReplayFast.packedGroup 6 0x36da2b1c5db014505f62b1827b02f93c1602184151b6d3c0e1858301027a0294054804104453c0601c80809dff04ec09e816d00de009a77ec4eb064219e2677ccef06a5068e03781a29df713ac33c4ef98272057a5aac1c703ba2d5277bc6d90f1619e26afc2e906b5002600480f096572cac6af80d51641357e779805d1abe2caa49ac907016a24d277acd2f165d3bce59580cd1a5e2cea778cb5d16e20ec45b14eef8132253258ec30b060e2c725b7c60716dd3b8e17581f0964b181c5924b1d84823b8a123c045048d2c6e1d68def16360efc5ae4b1b963a0ec458d4eed81a22ce258fcb1f077e0f045ad4b1f963e0eec58d4d5f819a2cea064c30b060e04f409c80c91abe3742775c5470bc500c60e980309b5716cc6d54ee986ca0d9c1f14dc7827604f42a58dc69dcf04f409c8ee5847a0322757c5011d5d3b8e09e813901913b8619b8352879b0f3c1e681f48b4316843a44da389ea0cac6d14e318b3601bc7184edf813a050a76ec1a505ca07e276dc0fd05d604da76cc5c70ba6154276bc36b06ce12a276ac5710ade120a769c4dd1a2219e2768c7090e2d3ace2dc84d486fb05bc0b6823e8247115c1be83e6823f047c09180268a3f115c2eb84f708c20de475984830a3e365a147c4610909091e14782469d9f081c1224ecd86ca0da42114ecb89b63a12764c5d10b8a1542763c6330c721542762c5410a6a1912761c3e707be16346a34ec18bae10aa75fc4df1d553af626f8eab0e6e146a75dc44d09fe3ae626f8eab1d6f1cdc28e4eb5816611340a686db09653ace2d1839f07b93ac626784cb09553abe0a68ead8db6146a755c31d012e050a754c3af077a2e7a753c1a504853a962da83f49d4701a425842478aee066a121c247060a090a750c1a505793a7e34f8e998bea3a62746c65b1d19297e16982cd14bd3a760d28e039c06090272cc2d31cb13a6e2ce86689d330d3434a4e9784c602cc0a74e9584c6053a0d9c59903653a4e23480e69d230c9c3444e8f898612aa0d8c06703613a3608d82ba9d17143c6c84e5781d2395a070c61f01c13a263bb8cf69abb02bc6ae41958ae60652743c1a504811d1e27387468c5f18bc6954e8587d61012741c1af1b913a0632986591cff17542e485509cfb1e2c7234e7b863618bc33b4e63865a398a73cc201069a091273bc181052139d626584289ce715c41c846b985021ae439e4e7183560ada737c4cf085134ae18d8d2b0ced053e19d8505020e193c0a782a70dbf1c2436f4e6389e2398a736c575071d39ae2ca81b29cd317d41a6824100ce0912733c46501cd399636c873c9cc71a8c7294e618ae6066272fc32109d616fc33c4e5d83020a4a72dc46109513966316866c9caf188c14a4e55833e0a9253dc6290c5629ea729c5d90d1135666ac843c9ca3165c1d14d2b9a560a02727ccf10e39393614c8e4b8612088a724c4e30c5219da723c62919ed126e1cb849a9c8b100c39686d49bff165c6ff47118e221e22721c577032939061fa84d49c7f069411f4e3d8ada0652036c06d074938ee2b68e398076065a6fdc6450c7e099c6fd40e181c209ca705c0671c1538de0348dee9c6b180c1ef478380ce1e0a0bbc27702ed383e2bc8e0e9c670c3430d82729c6315e40248e169c5f06d468181b69c5b010c1c64e2b8946351a018c559006138a62bc80490725389e38a83528b7716ec1064e258a8e14dc3224e0f80920e420bece0f02f91d5e1e584e086eb155c1ba43d78ad60f5c2704481808e1202270c0430ead0dd61ba837309c2117c202872d0dfd37762c28ddc87a316341e84e2387de16f2710c2670575383e70780f087a30f446e841a38b3606d2018c0310426369a01ac03504ee05f202cc059053a068a70fc5770331387626084aa9c370ca46904e1981fa33ca087c10f01cd1686373875f0b41385e0db81b50332340c0cb4e158af20662709c579032d0e9e03183a69c2300ec0c94e0f8d961baa216c03d07b20202213c427098a10b237bc58700b608cc21786f69c1b176c3084e0b847a16546a84783847a1e0a704c46b0c3e039a703c6d90285381628d86f90e9d376613382909b6b09bc6da4dad841215426d4c089041936861a4830c9b2b164c6a341cb80b2072a6c0c4ed090903de07b80e69aaf08c40b24d3f807a34b62b5838e989b162c2d64c019802034c6294c4583d20184040478d8f1a31340e48c448e9712142678424890312043a54d1380c60e9267ac51302ad31261f880908def1bdc6d647258ae20e3a37bc7250dee05923c6c1db038a31223c1c59503691dee62883af189d002636580088ef316bc38643a98b360ea23b7c5811b511d6e0b68d568eaf0d94702475586ca33d21eac05b07a9198e33086628e93058c6c047478ce236523a2c4451b411d0e34f8d3e8cf719c433d417982c605e20bfc16302fd05de0b1817682fb058c0be437786ba0dda1cec2c51a2506861af839c82cb05940d0471d8ce234b233bc6710ced19e633886788dc71c7437146d98e3a1b62397c7570ea91c463ab872e8d571c4435546ad8e221ab237ec7110df91cb63b7872c8e4f1dbc39346c78ede1b1a381c7790e051be63c186f88e571e0c39546fb8f1a1bea383c78d0e0d09963bd82648d531dec35445338eb614ca25fc749097d1bfe3a384be8df71d0c25f46f98e8a12fa132c6ff04c9) (ReplayFast.packedGroup 6 0x1a5a72ec3eb016a111c281843c9caf010c1c94e4b84ba09544b24e3f8c3a154271dc2eb1311384e02e83729b5f0f9c1ee80631a8d341e10083290052341c1104d7786f2108a6b7c08d041935b605985070299354e1bc84889a8b088c141830c970b17945b5c513069e1a5a268ca9714ea13445c285bf062e176c54384e70cf21e2c38d8b6b069a17d46948d451aa5355e329855089a329d454b8b6b170a17d41a683171a5235146a987150da233c47248a9308362a1c22b8379084e024c2684d4585ae0b346a24d5386a60ccc12e8d4594ce06944ba4d3f834a01fc0fc4d1d813633d62238e8499c708147114c05866634425c7ccf701d2188c2444b8584b627325c1c5f50b5618425b9c50502992dbe368841a96db17dc7114b6b84aa286a5b2c34706192d8e0c086bd05212d8610285bc969716ac5a54b5d820e14140a54b5586f22d525acc4cf08452d5607e848896a706a40f94b5189d63aaa5a7c5ef0c1d2d361848228969701fc5a4c18103f52d1e194818f168b080411145ef8bde17cc2a8471f86821c7a5a1c3171da52cfe27f8eb4967b0d247464b3b888a3b2a355c4f71d8109961948e5c82ef00cc0bb405580aa355a0b4c16904c9059e0b386aa83ff059c0ff4b25863a2c9259cc32109a12cde2718e7a8ee310d42c182350ee1199667186610cca327259ac3671dfd2cce0248e12966307b471d43d987b234fa1d4c06f0751157e024855e965f0d0c6c88d530d252cb61a6875c964b13a476f4b2389d20d4c6878ede963f06ac02e81f4963b0c8427586d119e2050472b8cf6963706946e446498a16192258bc4ef08b214b23b7c4e51d55106e274841a8ebf1d742a8826b1a011d760d485f31a511d5e3508d908e8313f426f851a8e471d040a54085860a0bec1114009810a00bc004471f9a3a0d6a37bc3451c7d1bb6289834f0d251afe0898347056d1af618482fd0b430604111457d8652392c1494557862e3922268c4eb028510c61a78343069a28ac49084d115922b0c6cc86dd0da2155c26b84ef09e210c22abc343069e24841a68a2b1586366436e86d109a22b24285869f0aae14b422c8ac1049e13a44ee81431cc60c8456545578126155a2acc30505f6176c113455786860d3c490834d14562b0c6cc86dd0e021344564834915320c1417d8253049e25fc4ee8d0d1cc608845358acb02e6098c18d82c90c5609fa269c099158113461a783431afd10ce2f08d8e88632b2c5608321083702640a1439b869a17d4348437584a628aa1b9c34f19e90afe206841b09a9079e0ef8de68347068c0ee81c71809068e5c281c9171d06865c281bd1705065e0058d6080a31e9c059888a805300a40288b2081930bb40f8407596c62d741d78b6880a32cac5b9803900a1015e01b85651b4d014609e80a3009b176c052402980522dcc5958f070099013e0338db2805b006c6d7402980163bcc0208043005200b40cb8b7306160c1c02781a10b1e0dd40648373048a06d40f3839b00a210cc0d1843100ea0afc35e872300ad068e0058ef3007e068a219c0d116650afe01a82bf0dd90e6e0688b3686eb00b42fd8b72834306845b9802d0bf6002c58e80d1166106860278b73005a065c06486090bf606740058b1d01a22cdc59c86f7167d03260058ef30086182406483b3077a2d82064cb59076e2d6a027c02d00163594026c02d16e603645b740358aca00d2016c07116e62cac01683ad083a01341dc83bf163e2d64027800b16360324218404f9e0e2dca016c02d009b2cac09c804d001603446d98b3c809b2dcc06c8f0716d500b606c8b2b009a0dd40d08b2b005a0364026837506ce013c77f80430865013e595802d01b201341ba8b73027604f42198d770736314c5b68b510ab2013a219cd2f0863034459a439b8ae21d5a1bacb73165e002c6db404d81b200b45958b73009a002c0348f071dd9013606c804d03432c8c6978eec809b06842ab8d2f01a22cc4026804f809e1dba0d0c02d06ce2cac77f804106ea01bc038830b060e34bc0d0437580de3b9c0688b3a8347034459641a1848a068c6a082e503f5013626984cd098e13446978d6e805b2cac0d0804d005200b401580d916e604f459780ab043e2d1a026c19716e604f402680d9014a3c1c051839b041e087c390837518a50e6e1fb8b25165d01365b9819700160e6c05483f7009a1c7c59280d9165d0e6e020800b032e083c02686e70e92034477a404d8d7e04f409c8051009e01345a78ee5166d0dd6357874883432cac5b984d3099a131c26880d101b22d140d08d6f16da3c1c1b9c00b1a5d06862bf819716e606845978db7015200a40218041041e2d0c2ac85a0834315fc0288093032e04e4016857d0aae1d7c3ae871f0e460dcc1cd81a107ee10cc2188db706ea002c6d98b16968b065c5b98b6516c210647838f05015200a40208b59041e2d142be8d6d0e912cbe20c841f16b52c962ab837280af2cbc02b8b4a964717fc5b944b18cb612c258ccd450cf1065e5b981bb164a2c6459181971de62d540338b4c964707740e88b4896332c945a981bb16562c8c0cb81d316312d3659281dd01a22cf2592cb2503762cac0cbc041032d2c965a98b2503a2181c5a64b578cb60b020cbc573043e065a5a9cf09026a2d5c5a98061027a3bcc2b18db696a707145a94f09801600e47794f078832))) (q (ReplayFast.packedGroup 6 0x3c5a7aec12505753d6e27383ff0cf13c6667f8cf701d23c620dcc513069e06e27acc3170ced3d5e32d86969eab176435e45c78b8e388a79dc0fd052d3b9e0c082248bf317e46c245f78bf217dc7734f318bb60892796c3450272044c35f830d046e0dca787cde5083539ee6858d8c960f37946b6481b869a17e412085a18b322daa0dcc1b91e5a2daa0b3c5a105be059c7aa8f0d065216841338f3a82cf16840b38e7b10362c1a48ec1a50d7d206e77c8d028b43059c40d85a1157e0cac18a85f50d3202b46c78f0f1e62379448e45a1903616847aacf4502bd1686199881b02ce0c5416683530e2a1b4420d85a1160f1a6412d8a0a8b43080412e869906522c1c4d485db0b413d4e19581810bb236ec35e80f90521363e2eb8d8e9037206c7864f51862a106a40dc167065239ec0af82551036207c52d80ad0bb21a142f685f11d8d39ee0b382550d32296a683c34b02bd059e0b382eb1ab2059c1758e7b03cf17d40f38f511cf216fc6834f51869608042fa8e6916d6379c6944e7b9cf6059a7a6c3371ad9046608c83a109593c1e7078ecf8986133c21546278696367a0b3c1671e9a189c13381a50d7e057a313c1671e9a189c12d815f13b20ccc3ff88030bea0d3418b81a7059a3c1c1a9871519e233dc311829b85363d3c2688ecf004d3d3e07e82691e813d363138d589e9704ac1b94f4982560dcc0af4f4784020d342fa839b1e2e16646944f458bea02b2746c4eb1d193cde35b8b389e67100463f4f1181263a3633c8d27167139d62608e748c4f059c1008317069a17d473c8f1d1a5205b412e8f330c4e3a343c483331e1e1adc42a897d1e6213440508d0c9d1b080418b86270f121e2c35b871b06a63cdc68680931671189e3138e8c8d83176c6dc46278bea0d346948e79040204e45b58d010b323c5c3138d0d0d7a176c36047118c4633da0b3cf0d02ce099c18b825509d6392c788826501d2188c3884f43840a0c320b3c1671e1908ae088822a9e230604194862705221e2435e86b70bb63c42793c05d0101189e19481810c4d3bfe135829082cf3bfc12a8a2709d60c5c16683530e2a059c7934f418216399a79fc3b9192519d622583970871189e14882970d7a188c33a45b1830207ca0b3c71519e21b44194820f19ee2ce420d8f3f0c4e02542d881670eca170a79fc7150e2619c458e826105f13cf619e814c9e4f33c433c4f1d827609a46804d1d89d60c84388c9290281134605e8f268313063407c8296829f1d1c3888d1c813706240a7809b09a108a678e89e6829f08a4268814f1e663cf25b9c0b1067a2dca797c6bf02263cbc0da4f3d84ce0ca479dc15f069204e435f8113061a0dcc1018b4b80ce030a0a7c1890452053c26849299a4e33da0a7cadb153e2d2c4c482cf1e7a24a40598ef5069a17d41008f3b1cf239a46c28d2f0a1e34045728261029d3cf6289834f1e7a17d479d8d849e7b2d2c77a4f3984a628d20c4c22909a206247868b4b1c953cde16b8f389e63106c5554f118836291a784c18d1b71062679b822909a206240af491d923a2acc283891d1e2205320c4c5f516d60d3412d8f3b1ab227642d5807f03120b340fc8f091e0e16641fb8b550c323cc279dc2011a5216645a58f169d1b17d41008e791cd236cc70d8d0d0b7e176c4ca8e8d133a13ac36a80990e5a33d279cc2cd12f93cde11484d11e66356469fc5ab1a7d3cd61bc84269e67099c2fa834d0402340473c8e691a5d19d62df86749a3b139c2e08d1c9e630d343ff880313ee3c8476c8f2b16d906e60dc875b1e5f019c1b94f2d9c161d6c03581569e570c2417f830b1b593ca618482ff05253c9e05d802683130624792c07f03f53c8e13586209e431ffc40185509dcf0ca46808d2304d61542114c4d104523b9c04dc09b1ded3c7e279837916b2120a77bc9e7049e28d2202c4050d9d026e4f3809b0b7e0c7c2758ef716a11e1e67a8ada8137279c18f809b15a613ac5a886d90f1619dc724862316aa2b82202cced0299026e18f84e70b82026c33c87870e5a10145c18f1d84b22622202c443080a0fac56d4f1b811e021c2124f198c460a626abc6591aad069e0d380bd04853c5e1208e8504893c561f783f104193c4e10382489b5b348c6d6830c9e232acc059891c9e1f0cdc199891c9e1b095412d89ba9e1701046e74eff866a3bfa773c4d105d63b9a784c31713b227dc1998b6f1c4d3c1e18b89d914060ccc68885569dcf13441148d589dcb019c6f34e8580ce06da6acc25d04b6254a114ce851e1216fc11485fd1dca3562114c5bf045202b46accd071cf23c1a114c5db15a62b6c22383eb0bca17d451a80b51dce24a46cc85071ab107f60fe82289e133a140f38f07946a094c71d4f05830207d277aca3504a62622742cef51d093bfe1998a269deb16fc77a8ee51a0e0bac73c8e4a9dcb3bb405686070c160ca42df8029069e348c2898697026a3b942cb83e49a0f03141a682011a0e39a46d94ef58bea39ea773cee71ddb04b41b94ee7865216fc014834f1a4617f437685f10bfe17ec772c1351dd20f9473f80690ca2351a76fc26b06192c0620d8b009da714e429a865e969b2d3414c4ecb8ec61ba2760c30d1a4608142a84d458652351275ac06b0eb53a3620d89949d0b079c73dc2eb1c95079e194834d0bea08046948e6904460a0c0f38d01099a) (q (ReplayFast.packedGroup 6 0x3ebe2df82249f5b03a42454fab8cb6376a7d4c5d90c661a127d3cfa714ea0b345334fa785a60b2454f42b984de0ae27d2c1a5068a34a2608cfa501ae03645c04baf982203445d74fa597e203545d74fa3803a003c0524d2788c21df259bcf6b1a4e2cda0c1c18300f607ea7d0cd2703b93e7e0b5816d03e510f61f584470879343e0778d0e9f3b060c05082249f37030c0ab4f99807202927cbc2d306a51aae1b283691ef61aaa7cac2ff009d3e4e2d586169f23044c1b94f8f85da0d6a67ac4e919e93e361768d069eaf0d247ab4f8b8b560de41f34f898016030a69ec3471a791bde37b830916351ab61368b1a8b7711942318272847308e42dd40ed897a1252075c0eb01da1ab27c3c6a11e893e160278d209f0715b41124f3588ae3cd27c0c6d90f1634527b5c31909ca03bc0a0462f89d603bc3174e1586660d4a36fc32109d61b4467886de96bb0cec5ae4d5f8c5624a2698c6291251349629a86408dbf2ce4692867885a31b440a042cb8092385213ec6d30e0609f2153c1070a0a0a9c36f814a858f0b1c53382d1153d0b1e16382cb14e934ae1a0835a9a1f34c41404d0184c62d3e2758d2a8e232ce436c8710960313ac1908d01167118ce11382230082387a14dc01f00220292143c36b06ca120a0d3c6991e89059e175829a805b357c0b381a70ce61d0c6878f6b1abe00b40b389e7012e057c0d3832b1b46363c5708ad31602139436a872d0c660a1c34246338656363c5698da315c221ec1a581391a4618cc31c8adb07d6111c67a84030b7e0dbc5a785ab15913dae6af802d1ed53dfe6078beb01962eb27bec1551a1613427bdc0210026028a7bcc32b0c7613d43454d5f9a1e0d040d3832b0d4a357a7bbc38501fe352a7bac4f30856133c2454499896a12627b8c39f07c93db62b68569052d3dae6ac8228834f3dac0d3802d02ce0bac1144f6b85d2069a2a3c5470a7e197a7b4c4611ec70de46a5414f829e2b6a7b0c191052d053e0a78ad29ebb05bc0b68240809f0914027824086fb03041be4f538352090a090c46109e60de4241411d82420474013491d8b2a01ac11f41a79ea6069c0af429b84ce24720d3c02d02ce279c5748259131221dc43d8d0f069624a431186290bea2b840d3829a9eab0cec6b64f53864639ac6874595848a08fc2ca81b69aeb13cc6ba45bb811a16ea687c02d1dee0ba46874f3988d2135244ec89d1142009a786ccf11c912d961338b649def3c3477b4f1583e607ec0308d509e233c541864ef589ee175c3454e7b8086373a687cd0f1cf53a0e67e8cf69cf700b40b38ef69ce3099c7ae4e4b89e6108a69ec511024a055a580c31d0ede2c0268cc2671679343e1918d06925324a45a84d0786863d8a680c6d91e212d166b7830c8b8f17b42e34b0786762c1a3c3c5d916891c8e2898d0a8bef16247b4457d9a1e0d4a143c5bf0f0d0626327845f01371414391402d8312060404d8329050e17845a2809b050e34640af816710f606242f082eb03020ca47aa8ee70522088c01680a101e60c147384287813606241758f52831315f468c8189013608042ec8d071a7905fe765817e822f045c74141899a32059c43b887b0afa392c78e8201050e06240af8ef909a217dc12242878afa392c68c820101360ca477c8d01050e17641114e4b869a15f271dc309050e088a717c6ed015a144c2c88e7a8d7b392c77a457d9a32059c77a402d83020ca435e82230afa0a4410286330c7204bc0f881fb0b1e00b46a84d3d8652351411184c705161a2a68cc2e91a3133fe1a08cfe9a33026c194834319ff1a741ad475f865218e42ef86848cf7026409f41dd8642106a04dc67b069a026a0ecc1d903ba071c632467b8cf60bac3af467b81360c0c194875f0302099414886231ec2026c1a183051a7a0ca407e81af15c21b6427183210f1619ec2df82228ebf3d8404d834313123d8404d83431e711c463c5867687f306bc36c878b0e21079e1fc8472835f03a40d6c32119fd026e7b081ad1c76026c43d88770ebe079a04dcf6d1ec238ec43b887b035a06bc0d685f5035a08041228e3b1ec22a7c69e8f6d1c5e21dc43d827501361d7c56489891e2e01cc2cf8d190b1e0b3c5d14e2f9ed638ba7b6ce3b02be3d8471d887b035a34a409c85f68ebf08041948181044616fc014875e9ecb166478b4e2f8272080440d8d031c5e3a1403583729c770ba47b24e1384ce0ada0d6cf611eda28d41298f611eda38ec0d6405f80be384a78cc3211e313db617481ac9e6f024c79b4e8d86423a32788c78b0cf501360268220835b3d847b28f711dea3dd40d6815f0652099c09c8f4304ca06047b0887710f63c4408981fb1eda0aea7bacf6502be06e47b84f73825607c27b8cf71030207c4788c1811a7a0ca40978f1105213dc67b08f651de93dbe31f82929edb18642b485509ed7060419483211e220994148862301d233dc6938cfe9e2313ac19083090d7a34342df8f109ed3162c34b4f038b32019c0da4e7d864233fc36c8e7c850b0a141864d3d9ec22ba41748d3c835f06bc6818f1d027a00a459580270b7e02847814e6b86823d8a0d9ce6b03661a427b3c061036d17de5a385f69ecb0ca47b1c6a106b534f67b18f611a793d8e7b08ae906520d0c1ad475f968e17243af4f6186a2059a738cdb1024239c25a3c5d5168d3d7e1a585f51036) (ReplayFast.packedGroup 6 0x39245f0c7890d6e035c59c4b27802600842218ecd014a0d9444c809920be2f8c593852520c5227622183651dae19cc29d80250036004c2a5802120d622fc725889d20be41a40528099005a18ac3208be0a0d72cdc8344ecd89de3b32834c02d1081418e1b2906317c5419e29290638a52342a76bc44306ca3b5c832874f0da233c45c79063167233dc77e80930b7e109c31488989daf110c1b2836707be13ec76b84ff09fa22c2832c4eb0a353b5e0958ed6a0c70c843688cf11eb62ce25c7c6d119e22e3c0d6488d8a223fe2443c887111e2234226888a911b221c44784b306420d943a786d119e206b467b80e90c461224446505f87fa0fec746505b8da233c40d6847119ed40fe1b2836b09da40fc1fc8484910f417c44384ef1d9a14ac82d506181d2347282dc4ef1d9a2dd482d505f8642106c36c878b19ee188c81f888d9c92223281fc36506d640fa766c36906ca3b3421285bf20bb024c7464b5f86ca2d7c82dc5231a15392e1b4836506d613cc2418e4b084a188c2df8093160120be449888d166e20ba82cc4cf1c950dde23883769c6b38d42d6467d8ade19f46e64e6d890a39b42435057839e324a82ac215039e369a829c5970ea938c60248b351c6134461908d111df9297e52f8a99059229aa828c58d03f11bc62c381bd00aa1bc402b504f88b202a43028bfa978b08545e2406180c200ec0f08080a09b15d467950218a024082825c2cd1c29411e8238cc6a0930a744125045a08a331a618c27704f230c2823cbb3076632e2822ccb9075e334a821c21500ad41066298c9704f709ec610503f89da120a81ec0e9091140ee26784c5090540e6264852ca06f4054780503586423adc0a1503389e6120a818c3270d0933ce2768cf2a05f0ca40c08b4ca05b13ac28b8d3519ed1dde3bb8f58a0570c9c3528d8e9c4716341d145cb8b96388a814c5dd0c6e1a2a813c3111f2d409627e851aa0470c640a0467b89d219ea69fc2e51a7d404618a90108d5b0b943564f4181ea3d025b6c20916d9408626e8b188afb0c542be501f974e0eec5d84c7398e6300c1198c16a0230c74808457d8afa050a087c0f3021d3f9e0588fe699d72c7459c830919d53cf60588f3ca03b034406680d316f92de606c80d716f1405600a800b01452ede28086cf0da233b43a7814d01a614725c6d015171a03545db4e57883e395a80cc20b0b793fd67fa901901b22e3280dcb9d07622e7a641cc830766323280ccff5181d405e64f8e3b974e38ec5d85015819a03445bf5013899e1314243500b82d6402a784c32904463c2411343e187c20d941bd8550a0230c844f440f788ca03da807c3bf194d2d9609c8b6496470c74591500d862a050a64fcc9f195e0ecc65f500b82de088a775cc9f174e38ee1d88ba8993f0ee41df8ca498c7136c26c8ace821f11a40874c4784aa26ca61bc11b1c252fbe10a821317dd2e6e8008610973315a42b68292972f15ac1c842a3986e327c1518c6296f72dec06b8ba08f9b0ca471d41db8f82096c3e641d986563b1c34541c583b207140e481db172d07160ec8b9b038a2e8a29cc5391dd52e566238b99037a2e52623c1d1038e311a804c1031b4140160b59004a00f140435d814884d3096c12a87e281ef09a407b45738ae638e2087c269021d3ab62808ead0291256e01e838e817f003400580be86eb256c12e837492b7256c12a897e9d830ca47604fdf88ce19442554f339e6632527edcfdf1fb540160b681f0a00732ec66483b9175939361948e4ca00315c41c54e578ae2395a7ffc30305f60a6215cc3490ca60ae26d0c5011d5a052a0ebc2671b4107360a88136838307040e681c303ae2e620e6cb95039a311a0e0cc55176207046374ffd8aea18fa7f9cfed1fe53fee18482ff05313fe608a84a89fe3093c5194fe39fc63fc27fbc4dd09b62b521e3c59f078d16c617585b09feb03440698bac9fe723a412788fc9fe33fc4129824f12913fc64d7825912b131ce11a823118e53dbe2a085350c7d01960b581711edd0176032805d026d3b8e0c08ee291b3236412a825d11a9236647e825311b13dbe2a6853d1edd3fbe2ab83171a213fb612d825511c53fae28083371fd3147436d814c9fcf0cf47574e55867239527f2c72f09653f8e12d825504ba25127f0c4fd09293f7e4c5831f12913f762a585430cbd3f6e4c28e4913153f666f28b5c9faf005c00581008933126438e42c782720b1c0ab406b80d612a27d7c4f51b2e1a1a77dc3210da233c459c8efb01263eba7eac62d1a1d0aa618682a9047d2c4e2bb864095272a4c5898a96952718ac5494d7d9afa0aca163c0e306190ac6163897d12ea0b144c440e38562038a7c4c00d1f113f4e006800b018138fe6858e3f09a9370e6e186929fa30b8c1ad40e381c609ce30f8272854f0cec15346ad821a1ab27e7c5111bb52a4e3148a929f9b390c0ca86849f97098c687428186220a027e4c3170cf13f1e23384d49f8b1b74380828088670cb42194ed184c60ccc70a8ed105493c3e7878d6c86fb007c00c837c9f870cb41864fc1834a0b9435f4fbf830a089265ec3971979343e18c8d0e83fb05cc0fe4d0f9a1e3daa7decd1b0bc21a3432b8ce31b2d3eee6f28b729f73023c1fa4fb3869e04e46918fb30d113ede00e801701853ed61928f8e9f6717347174fb19b96121a589c62d1625)))) (q (q (ReplayFast.packedGroup 6 0x1c840f483af18d607bc01b81ed0ef606ec82186e5018e0f540958c3e806f32041d78c90806b01544198075006e07b462d8031014e016c02a8833006e00d40dd83651972337c82186e5018e37743018ce0814f015403a8833006e07a463c40558c1a00de01a8031106606ec03a8365006e01546578c1319aa15740b2860519ae160c2d78435046a1dc402c80a70ece31bc1b886e703ca078464d905518a9059666e8055806e00d401883650762302c658816506ca00c41d8883300ea15fc01b8c0b006a32c42aa8179189e05ec02a8c6703ca32043748da50395015641981bb00ea0d9402a86f30dce369c01981cb825e309a0bdc03107620d9403a8833006e302c01a8cb102f2085462741798afe06ec0f08c6700aa1bd40b2c7690ee2072c6594037803601d401a8031106606ec1b28021006e0fdc061822d02f60ec46588555039632cc0b281e503c2320462782151bda1d9435786fd02f20b4c12f4165996616bc2bf822d0376319c02d81650dea1da42f441cb8c0a32e20bdc0210036030c018817b0b06161c66b823d18dd05ee01a8021003600dc06180c102f6181466e417b86ca32bc66a855d045a0d2c1fb8013075a01d401888330376335c053839902f601846378d2902ca1bcc3b08dcf1bee2fca0bdccd50aba31543eb817b00ad029e66a85af037601642f58c6f0ece07843b087d71bd901662c18376806f0eb41b283671de2148c22e40358c12182c66e836500620ec465c403186ce0d946528075106600d463481e9197e0eec65d81e118a2159401b81e5191606ec009802100b200c43a4905517ce083c053405986ce01d41b28ca5106600d463481e51916078462881e9197e1bac36586e90ec60eec65d8565006e331c302860b025604bc6618cc1187a30a410a8ded04ee037c1b780f0806b0d9c03a8035026a322a01ac1cb106601d4161836718a206741b28ca5037607cc01a825b198e015c300812b0dca330c61e80c70b0a016201ac12b025e30f4614829d006a09dc38582d8814f029c20c8cc083970d9c1b28ca5106601d40f68cbf077632ec2c081eb191604ac61e81cb0dea1da466386050c16330c66082331bc1226630390448ef70d9c1b2877b18a520ce009801b1bea01d23ebcc55042a33523bcc21317e91c863908ca707623322390c3b5075e32ba2b0cccd075e32ca03ac36506ce158464f80750c1a411a2b0c0750e4218342b0472186ca0d9c823470d8a1e13522b0c36706ca38ea291c36906d6148a03ac36706ca01d45d38ba9075e2eb203ac36706ca01d41db83bd194901d61b38365194e0ecc65d402f965200bc1b383650ac2226403a456186ce0da41b2836b20ce4114291c5270a4613521bbc05b04661c346ee417b9d9637b2017cb29005e114c0d7402f8ef21f5c455802f02f6024c59c86d90f1613ac61b417ba0d61f5c4558b290a92150c29d83670a962c9c0bd86d90f163bf43a385bf08023c845f283b3076208945be81ed17d905ee3eb81dd164d00be0dd836509661d3c3688cf11cfa06b459c8cf71dfa00bc04985610b7e109c1bb87210d5e05ec629862b1066060410b87f28ef31f5c1b28779194d2dd636880d516711de61b38365194a22ac3eb8b29076a0edc0dd836706ca41145d38caf03d2319c02d85870c02181c6598cb1085e08cc3bc8ddc91571f5c59483ad0a8614ec1b383651156329c65283b50b5a32ba455c3ad0a8614ec1b388ab075e0eec2d68cbe91570eb42a1853b06ce32ec1d885ad19911f5e5ba87d7117e32ac45588a099571f5c2758fa1186f1c748344be384ea41a241cc267065239da3fdc2df186d1f5e2218b7517c632ac3a786d11672024c6788efd0b7e06b4074836519ee188c7ba8b510ff62ca41d685430a76006c009883901021f5c03985ad0b3e2ec241ccefd0b7e13ac773871d10712f8e59483ad08b92dd6221832120d612cc786874e96531ec45af888720d622fa44ec46f0df5221e44e88870a4e14a466948879c8a221a44cc52b16e9221e0098021110e2f8c0528b5f113a226404c845b16522fc42928d0a9c8b152c3398b5f0a7618fc44e862919ca14ac6674b5fa07e1ec40d748ab86ca0dac6a583f9050d1ec644e84eb0f6222ac5af888706ca1d3c3688cf116723bf404985bf08ae109a455c8ab1c8a1d3c73ec6d119e22ce42008efc9c8b2274655c4eb0f63147427d850109fa13fc1b3836b0f612d7e44e84b311560d943a7905b16bd2e3e04c8e4496b71cb4201428789e60a1a455c89d16b606bc4558b3911631b443a784b29157024c458889d110e19cc29d83690a960d9404c8b8f112e367431f8cab11552e3e44e8b5b035e22c4049809906ca0c8427584ff0a3a1d3c6788efd1c9216fc2138b5f971e2262458cb5f113a2d6c0d784eb06ce0dac59c86d10e9e147427d850109fa13fc3d8c7b11ff222c2656c62920592d7e0498b5f0c1602644438457113a2d6c0d78cad0ce60d9427c84b3171e1d3a656c36906ca10ac65680e91cfa06b444c86d90f1633dc3118286995b32b4725cfe50f1132b6190836506d633dc7248623091622625afc36519712d6e5ad852b0a4e2d7a5adc365195a2d6c83341af89d619cc29d854b06ca41a40168b370e3a190445f878909121adc0d74cab8c5232aa5f1c4551d99227644e8886964f22fc72588a0913b227481f8b270642) (q (ReplayFast.packedGroup 6 0x1a41d246eb8b66164c2a146e989b2146a373c77f0f1233b435b814d001306b40048b388d5f075c32f46ab8b6a022c1fa401380263b020ecc01303b119fe0098fae8bdf004c7de411d80260472115c0130455134600984d08bd7004c6d6458780263caa2c2c0131aad160e0098e808b03004c6d5457f802639fa2b2c0130bdd158e0098b2e823f004c08f4561802635322aec0131d91147e009851e8aab004c76c455180263b1a2a7c0131b61152e0098d968a93004c6c6454380261542013c013004d14ee6b0853f07e9148e0318e00807f00fc6e7451792fe096c4a544b1807a0e32245c2c51c29120e3218dcb090911d62c781e91ecd11164b482cd12d510be19b831509be2edc0a1441988c2120a1eac013044e088c0438d4e87330c2417f829086d32e7c5d183b517410d9e1b3836917d60fec5ef436987fe1004653436799962fd41fe8cb086cb03a467442a78e36095e18a904a846b0d1c08982df1c410796285868e839f0d2434a41c981d20502028c69d1b2100963c681cf03a606f4632401380260144012413f992631fc1d88c88815708545e5403198ba0724625402f833607ea010c0e9012604fa00dc34d0469004e1ea8367005e1a6420c801309823a6440988971b320a9c3d540138d321064009802100621a242ec80ab003500c644b8301065a00c43f9401b912e006c2ec87f31de600c627f80311a161c8c28787ab11360cdc0a68d9916ba02bc409884b04ae17d40f242e19b260d4a0f2cea70fa500be1b38031062a00bc26f836906ca229c170874f0da2050c04981e50856176c75f880683cb00bc018831506ce229c17087590e36412c42d874f0da233a407485430a76006c009854b098e13cc31f88c307323dac1a98ee1108e0cd40f2826705be208c35f82971f82385a1ccc02f116e00bc01882d3108e0c541b388a705c21d6438d904b10b61d3c3688ce901d20f5426384f3085e230c3b7880685c3137c170837789fe146a1b3c031062a00bc26f844506ee0d9c82587190e5e0e64170444580620c5426f9025086b2dbc3a7442f8a860ca413382df1a060a4441181811b323cbc0f2441988661aaa1eacced0e9a1c4c01884df005e0c54812904b06ce0dde34c8376873313fc1b5c4450a390d9e1b3836b1196216c287811b09610dde01883510a2a057c153c6ed054e04540898fdc85c300bc45b41eb86460ba468341e183a6415a0dac51700eb393c3a74031803600840f0807501820b84018879306ee094c3cc40318042006c06083770062206412987d48063006c01080c10166006c1bb836706ca00c40da87c70fa2366436e86d11d7e1f0c1928d07026a0b8c77483df0c0607aa1bbc6a1068617d41cd82350486379c17f8d06836b150c29d836700360d940da83771a0e04d417181eb1c6a068a1bbc32504b2094c3f242e180ea008400d80c103c21f3c129880d0bea1f3c73c82590fd901d60ac813900ea1c8a0f0c1e105c200c443042e18b5601fc77442a780360084289834f034e3e6a0f0c53b00263e3419283230336078417082a70b563c92153cf8d06460c9c018882f16be224a143cf73056d07867c683250646004c29d819b0a86006c0f585f51aa20bb40f985ab006207820f5c6a106861d5c348850f1fb9079601787be83c31fc4127880e835f0cb42ec8684806b0cb47294025806a1a64012419f8d3210ca0cccf6b02f7399423a4025804a21ec01a85490a8614ec009854b0042095412d881f1e420804219832d0bb20294113413383d6320c5d14025854e0c940d78be30a760d9c012801306ca05ec080813305da00c41bb8199111e0a1c1f183df0c1236ea0bdc2a7035e078440f8be3108205ec2a1801b073221546a882ed06ee1f740f2819f183d0e66420817b0a8614ec00d801305c21f740cc81b503ca0ddc60f81bd18390dde29d854b0c82191416dc4f505b31a942ec8e90854f06bc0f082ed054d07961b2836b0c4618ac31688d103ca22fa153c803103e092c3ee41af835e234412fc3271a0d08d62fa824483c300d40f08341064e08d47c787dc846b0c9c0f08be3108205ec29d8013004206ec0cc902b1a5622843c38803015605d404e8131177508ce67e8ee082f30c8c0bc41eba0360ee41df8c7c83cb13d424541e18d4a00d20e5c2630592193c153417b81d214ec2a5836520d200b407788bf091219041b2836b09ea12120bcc26705b60a520b2c33f056d031e21e876b0d9d01d6028887b00621ec444184f510e213dc432801306ca00840528451013212cc5fd8bdf0e9e19fc3688bf908e219ea028c05108b6004c1b48365004201d427784230ac6109203ac05100ea057422d801300420294432809917d6111c435407580a2116c34f850b014e01d42d58031110e3a643f082511045029e278850b0d3614b203ac07500a300c405380c70a4604e402840c7814e031c2958b410a45031e293854f004a006c0098021018634bc7be80c0814f00c405388871126398c351852d0a1a1e9c3f8888b003600840608f7b0166025c5dc40a789e200bc449407586ce0d9422d83dc806f14242544035805e2342018c07506ce0d9441981bb006200d439081e9006e319c8228ca70e4218043038561196210bc2d7805880b713c402ac5090a5900de01883af006a00dc66583650e420d9c44c4037806200d403a883306ca) (ReplayFast.packedGroup 6 0x8c109833704d1008e26f878f062a058468e866b0efe1e243c58ced0e5e1c6c812904b107620941a3879b066e14040a6852100a6037c3734011803e0c540648011107a210c41b84df0cd61e243c5872f0e364094374904b1076140441283470f35004601180110202007c1198251119908ce064853d0a9a191c1ac82d309be0c544608d15046615143c487b306661cbc4279025068e22e21acc0ef185d094659b88ba82cb188c1ac40659d1e14b200fc01f00ca0b0c0b282df05d60df41ed87690c460c542a2825087b7007c032816505be0df416183150a7a153431f83db118213ac1a987150da2050407487a30f210f6e29e854d0c7e007c032816505be0df4161831509ca0d4c38a86d1028203a43d183db04b620121edc01f00ca059416182df1fde0df60ad83da84a31f7c3e3825110410596161853d0a9a19043e080c9062a05944608545066e10120b2c31502ca210c7b58fd50da20bd47134165862a151459b83370fad01960328165003d09a6275831502d60d4c2a28d110afa1c5410b8efb0fa105961be84eb04d20c540b8879f167a1e5c2a2857d013205923cbc2d3059a20921bec53d0a9a190442182d304d20c541a987150da23dac4608cf301d2408c274879f114509a63e387ba80cb019417d815b06f9007e00f826902b61f1c3dd816b0f9e1e5c3d6881516e622b23cbc2551ada1e5a3e7cefb0db909a63e382688f973eec5a847bb866e0cd40ad87968f4705c40b58de2803f1e7c00f414b88be066200fc14b1086007c0ad87ba803f0b4c18a801f1ea2228a0a5c8c70f960ca41ab87bb066e14143cf87cf0d9e33b45ae814b10ae040c3d147cf914613a418a816f02d6050c04982208f97201412687c710410df6194837d04d101960b8816b00c91e7e285879e8f8f142c74f47c5858a1f0e18b8c050ced1dde27186290eed1f060988cf28f4705b40b8816b05be384c17d80648467137418b82d304661c723cfc69f162d1e5669a90248cd713747ac45459d060d4a1abc13906ad06260838188868f0d1c0b68171024a2d5a1edc33706661e7a1e6c5f504810d660748cf2803f1b443f14019803e0bac00c4357869e348a00cc357003e0b0c012812d02620d643f5882b1092098c7ea886d079a057c43b8ebf09be1b4436c874f0f16345443f85130032409443943cd909220ac29e854d02b613b43d181cb10e614242308cf31cb6121432087e5014d0d660b6816b003e0d5c09a81f5026204b416183590b3a0f341ed82570e2a1c5c36886b30a8a1e44230825b0ffe142467984ab0c46192c335479184b61fe22a2cf6b0ede1f9a1e6c3cd07b510160ad87b287b7096c3f443cd84ae1c5c35983cd04b61ff21e6c64f0cdd0d661ab825b06b1006627a854502da00640b58e5b08c235841e6848486b31fa412b84df0e321cbc1bb87f486af0b9400fc1711f3e4014095807f003e0d5c58d826886af096c3f787e9059a0d5c3ff815b0f2a0ccc12b87cf0e250d5e2298c910c1a328200fd00500fe3e7c01287eb10ba0d5c00f834d06f9007e01287eb002205bc011815b06961e4c00f88770c06025c2298bea86af093c404428796d61804376402586860092109c62b0f35059631588308157115c6bb4065852203f4032402582de05c4012832702c90096012816f003205c41ab80aa804b084c0128323100a14f42a686410fa20c8c3f3816b06b234746518c5f01d230c2012c025042502ae186801f1de500961ac8025003e05ac10b80aa803f004400f80a2842705bc0b881658fe20c32064c0c9108618b446040c98c5618a441b40258052348c01280c902ca05643e340c982da05ac06441658f82093c3e2815906f90096191816d02d6084c1ab8165004a1f0c3e487df0c562c020b2c0110032020400f80a307b604bc095815d02b205943e387c30fbe1f2c3ec87910fe62ce419d850101a61012109c21306ae3e7a109c80306460c3c0b5828701ae314c109815d02b2201a143c011003e028c0f7816d02e205ac03f828702ba04ac09787f30fa623343f68b008fa7114c44887d316011fce0b6816b18a62f345eb8bc10fe62ef2401c011003e028c191830f02da05c40b5844310060d5c095812f050e05740ac880d178e2f445ed8bc30fe62efa406c097100f20143ff90210f29200e30482ed1f3d1fce13b90488fe3004400c801f01463bca3f6c83d0c562332026c325002205bc0b5801f009a402a0b2c16d02e205923f2c545003235aa3f1c7151dc11f8622a852c8fbb09643f547d782b61e6a3eac16d02e20d2415b47d3905a18ac44847d18fce18ac40247cf99da35b43fa47c784b2097412987eb0fc60d041be47c3812e1f023dfc5c50f7e1a5426084cb0d120bfc2de47bf85f60c1434484c50b7911f62c2847c8f63195c39047ab858a3f2a34bc5f50d2d1e9e31d8e188f3340745bc8b8b01aa2ed22c0c2450b0208fa3c9c2451eba13423c6c015001602923bdc1070592193c19d8cf88ee333bc0a5476981fa33ca3b3c4e9013215f2063c0c70835172e281844b072e10fa104c2090b951d962b487048ec316cc349475789fa1ba23a4c6570ca2150a391c5011e791c86287868e8e171b4467881ad1a0a19da0bdc17b02811bf628584f10d2616cc34a46f58c560b4c3bb419989ca03bc0cc407980fa01e401345b38b221a242d985488de7))) (q (ReplayFast.packedGroup 6 0x1b8c43c865b10a60ccc3ec84f508c2195c09c837309aa1d9c44f879b07de01a46b08549024107fe000874b10f207fc000802d107e13ac169862b04ba095412d87c30fb620744008fa510a507fe000874b03fe21e23a5c0010e962314275867106c60d840ac87b90a0a1bec3bf802d0e3a20fa23bc35d06c603bc23b474b80021f9445e835710a605643dc833b005a20fc68a874b0efd1f960008b37000d1f8e03d86ad00ee009a0abc511023e055a3f0c205040639022d9c68d0b651f7e1b9879b00d2023c26880c28fbb13fc3d7417182e222ca3ecc00105860b3416988531a3220fa3d8c5f10f611f5e08f8fce8fab0b0c16682d310b2346442247d38d32366a3e8c4ff10d11f3e1a7865b1ce11f2632d840483ff17d40ff47c189fe22ba3dfc36306c2140470247bb8d3a2ddc70247b3869e367a3d1c4ff087103c645a844d01e11e5612d88008e9733b46b688b28dff0d8c1b0851b0dfe1d3417986fa8e1f13743ca871c8dff0d8c1b0801f05ee3812371c4f5037907fe12a881c82d317d47d24007805a20fa000c00102ba05a4000815d000e217c434844b03fe1f1c40546c986ba0d8404c84e9080507fe19e81fe82cb0fbc0e8410999e21b440d6816519ed0006003800102121e7c442400182b60002002d0150749000600081090f3e1ea2000c6c90dc6000445a86a30866096c3fb40018f0213ac454800500011be62848dda8dc7042436488948197158401383850909001618b867106ba0d8c1af8361066e141400286ff0df61be439386cf0dba0f1459c80cb02991b2622586c88d9b198424a46cb87460e9429a800b071d14be1c783da8213001c08444bf8d3e0e8c728852e8213042425f888881e31ef407888b48d930cdc078453d8b2e3742078c0b301e114c632584948213113c084452f8be207920ffc0b901e1001e22d81ff000e056c05387bc89c7049432d8fce897f111c08441998c5a0662117c26705be2cf20ffc1ff000e056c117850b09da14f222ac3790e96188c78f903b0b7e41746ce422f8f021ed2108c4470f5d07fe0ae800702d3056c3d2400788b6029c003410986ba0d847a884e9171d03c61af83610a0e356c6b64007800e042407883370ce20d8c1b084eb0df61be436786dd201a03340a641098a0a141c27d80f1066e1a7c0848fef059a22bc6cd884c821319d445440f1821203c20a3c4ef0fc104260ae84e30ce20d8c1b08e470efe1bec283886881e31e8c276869f08b6142c2964007916a142c0ae8881066e0c5478788a509de115429e400586c60d8425f86e30db20534067814280070a7463440018002188c31588af0ed220d2000c337062e19c42988007000a000c000852f19ee34742a2877f0f121e2c16682d319da1adc0788b390d921b2c366816902121c3c0a38211045e07fa3d6c3f10ac11e8e0ae886e8f030d741b1862909c61e042ab409b8c9e0cec083809a8f37144472d4797830a16a40fd479189a2055a3c7c73700451e1e1a28e9c8e9713cc68e8cf701d21e2479b874a8ee308f40438b4a8ec3176c699401186860c9c27b80108eab00b453e4749807236e20b5c56f0b6a0742008c01102d506f600881bc83b700440ed42138022084a104c011041111f6008847c80f3004403c46eb80221baa37ec0110e9116ce00885b28033004400c43d580220f52373c01120a5076600881d887c300441f046ab802238fa33fc0110cfd0b1600882c4823b004408e422b802208aa268c01109a1161600885848b0700442c1457f802215fa2b2c0110ac9158e0088562823f004408f4561802215822aec0110ab9147e008851e8aab00442aa4551802215422a5c0110ea91526008854a8a8700442a441d18022150a013c011004d071e05584cf1ec506860d081c703a22ffa354c5091a8d112626e84ff089206d234bc5bf1d19133618384cd0d2919d6276845b0a59191e26e83768c7f33b4391404596660114244462188363afc4fc45ef89ee1a2a2e7c0df00a61aa22c3c3cb1ba115362b485670d0514f634f852c8a430b2c2798ecf1f5907860f08c5289cf0b4c00f43578a1e139a14dc311053509a61ab8268815713cc055418986760622273c11b1f550156276805488331a643df4405869a1a5a1edc4ed08310f3627b902886fb15a46e64359860a161a1a3c4110d550b862e78ce285530d1415442c58bde10ca14dc2c51da109a609c8e2e84a3140c33a4233865a3eca104c50f1b0a08243a442138a1e1d2434941db8a1e06f6193834302d505be137862082d71a743b0805081931a646c7404d88ca121200fc2e10a35006634d86fc80230064026801f003205bc0b580c92016089436b832d012600440ed81bd10fd076e008809304aa06f441040c9803e006406485bf0bb2176c0ed82551021076e12a882103a7026474640c9819200620dec4eb16721b643c5871c819305bc0b585bf0bb6218c064829b04410326064887f09ce0c3c7d0867882e3141c3b8416d837a074c63d401f82da05bc00f4161865a1e1a064c019065a1764805402582621212011c3190835006600c802503b609743ee4011802220aa00fc34d0799004642180110f2e209419982688023004417287c902da05ac09a8b94802300440b681710d7d0046008846d003e20f4421802309be084c19b80c9058640243ea40c9803e20f4008846d1086) (q (ReplayFast.packedGroup 6 0x1e2c1ce435f89ba0d7c28e44fb89f616ce3508e988ac7137423b8ad914e601d603a83768a670ddc36d8f548a0f137428e8d350e8d0d7626e853306ba141a266c6d119d50d76226835d13fa133439145338a020d72283c51d1d721d3431f88f284130604104442b859610aa239c473126913366f28ebe8977140435d872289431d8c25044a58b0a1bb2000c0010b9d0026000800881d7000407544a1800214ca24bc37f091111de1a581390bb60ca41008b471c363b7c05085651e3a1e4a239c0b101662932220c3dd0b2e36ba217c52b19710ace100834b0272144c20285f510360c34694861f0566197a20ccb491e0a0b740dc44078e9e191a1e6cedf0d5d0eae38e89ca873b1c745454363885e033406b8fea86c3096c7f8435f8dbe1d3a1aec907049e23ca17cc25311b90bde2838b0c854f1c744b942098e3a28620fecda906190066196801883b312ec17c81fd04fd0726358871c8327392469a86e881e317d4266834d1a5239e41cd83251f6a35f47a340358326390c022401f870a3dd2008c6990069001e2cb80068003082407880110002137c1b1836103b2381428d867105ee0bcc3a68881116a007c0e487d51191076610480f10022000426f84ff03b222d443483210f0222a41d5884d20960b3419987150e322d0c3e1857d0da233c439785bf0c46024c0d684b301d2110c7ad88951eea35ec1c1838507de0fc437e87d684130d74153800106be13fc104435f81e21a640d381af102e09343fb435d802200043e882098002137c1b1836104123812153c0f1069e004400084df06be0d84153851b0e9a0d7443481c910ea367c057844d1a910d76311800109be0d8c1ae82a70a361d3c39c847306c2381417987590e360bdc078835f04ae3e5c1ce8699015a1bb45b38d9b0b22001a153c011000213fc434800109fe13f4078851302720a9c45488af09ea18dc31d811506ae118441a8fcf109a135416986fd06660fbc3b38894875703c432d81251f9e22a21cec8510c76209a153c3150002188c26f835d06c611cc39e87390db21d3c0a180010543035c25941d983b20002108c0af1a91076627e87c081e303c400084df06c60d8410887b703b21ef433887dd1c09084607880110f4a0c5400084df06c60d7c1b084fd0e82381437f874d0eb20bdc161873f0e36125c7f081030c960a843d083491c423e5c3ce41d981e2000426f81d904221f7428d421181e200443d287590e36095c1ab87a083b31a6407887b5000207643ee86e883b303c400887a51b361e841538758802303c4000839d02b21ef41d5850f00221ea410884b303b21d3a1d5c39d01e205643de800109be0d8c1b087b709fa1eea1cec1590002137c1b183610ce2381427f80f10f5d076639586c881e3076400084df0f7e19c417b814501e1082634c8b7683ff143c17d83010d2a3acc10941d98d32000426f8b770f7d06f62ba838a813b13d42a48682800f351c1d5806906e50006000809d117a001c1b1819882e30c9c34e8686813b00040ff88cf09ea076443c83270d3a1a1c6d18631107e00040ff88cf037a144c3dc869d064e1a1c748856f0b7e05c4462835d06c240ac16c85c50aba227c40085f109d2027423e840710a61ca4383877a83b300040ff88cf09ea00040ff88cf0d3200d43ca41c98a060d8c1af83610ed61cfc24b810306e61254057864b170a11020b8c00103fe233c34c81710a1e0004349872106860d3443c881d03b217b40e441d9800207fc467824d035e20020e4c001039222f40b8850f0d260d0c43c8d9b10a61c840ff88cf0c461eac41f85f10aa1072600081710a1e1a4c18382fb0e4207fc467846109ea1a1c34484d50c6e18c43758df282e3000432d88530c9607640818171107e07fc467850f08ee22f43718879073a1c2438b825682e30764250850f000207fc467832b039205c445e84f51ef216cc76a82090dfa1ee42da813909a9072600081ff119e0cac32886570a1e0c5418e88791002076c1a1869d098e1d7c2b180130f9a1a120b8c4e5000207fc467832b03b2129432d88530cae05c437e8551079a1a142f7869d113e21e43ec83330afa385459180930e2a200436881c9083105c60ec81030002196c429850f03fe233c2f6805110f21f6435c8333000205c235cc1150f710f361ae835f0ae232920ecc0010cb6214c32b81ff119e0d741b083cd117a13940ec868d0bda1bf423b883f06561d7c2a885b310021a1427b831d0b7e227c04e84071c0e1cc223bc4e50632098c31682c901de1ae423b45dd84c60b247ea41d980020f3445e84e50cb6214c28781ff119e014443c83150fb20ccc0ec84c509ee227c12b857d16461c5404988010da23dac0a0883f01d2106410285cd0b79106619686570dfa15442ef818f16990766000850f03fe233c02888790fb20f3445e865b10a6195c20c86fd0666000412b87150da23dac41f81d90bba177c3ed4419800207fc20c88ce8fb72004591889e8e9717b420c43cd8002196c42981ff119e143c371887906661f6427a84610cae1d2c3dc82090b661a34180832d1d6620042a486fd16461a0c2ee889e84130004287864b0cb6214c0ff88cf0dc621e43ec83151dc21c4c676833309ea22cc2838d99029a2074057834d0f4e39e441f880105362c8c0ce889f0492082417f83cc8e9700040ff88cf0a1e) (ReplayFast.packedGroup 6 0x19123ebc7d71616177455a47d7966e18ac3e28aae8fab01743ea8a8f065a12cc3a786d11ea2032454047d589be1f4454483f909c62a04531809906660b342be47d19c96391a3e6c7b3015e02b43e0888c846713d434c8232887b179421e47c984aa29021fcc12107f23da23e0c5e5072a10fa3dec50f0f911ede26f83628f5f249c7b5890e80bb145402e815e8f5b02c4517475f97c21c7202ec05d08c214f43d9474789ea004202ec05d089a1a5c2298a7915e22cdc0cf8af48bbf2e840688c0680bb01743d986990bbe14f22dec7470f6d0d4e39081150a22196c7ab8b3d057a0bf43af405d8c8614541a987370f5a01746674353822a190c28a85bd08ba1ef41a9805d88ba1ef42ed81150f661e4c3e0853d1f6e3e2424e810100ba1eec04f8415004e017c823405d8bb6183430287bb05c2027c20a86fd004e15ec02e818505dd0d4e3e0831514be33ec1a98fe50e3116f608a85bd022a1c843d987930f8214f47c4864b0986133c3d78423072215ac30b868d1c1916f61a58d9f0a7a1a4c26784ad04021c843e085f51ebe16f43dc86fc8f83196c3c947bf9c1e08923dec1150bb614441a58d9f0a7a36243dd80a10dc51eee78382248bbf0cb426184670d0e177c344453d822a14446eb853d09511ee62d486108f6b01046dc44b78a3612dc0cc40ef8046408c0778ace8f5f137c3d7845309661d3c3a8875919e21acc38d87b50aae39643dbc25714d11ed63a3825715711d1e3a38f588f5f297c18a8cfb06a61c543688cf10f5e29ec7ac47af95de008c53f47ad958a29ac59b8aca8f57094c4c247a986fe0f8a3d2c03d0e4904ee09d8f388d771aec04f80268f43060478a479d8a023fa23cac0b10166292a3c9c4ad16d638dc1b9479184e23a4a3c0cbad01aa2faa070c34f0a1e054404785b91f9e0fd47ab80e11e8516e62dc8fb88ef72fec06a8bb28ee3060436b47639766034460d476194a202cc485475f86121dc411347478e3a0c5c314904b14c91cf627f81928e731e0c160411f844e0894101818f031a074408f854f02ae119c75147379ba629dc3148a708e430d3c2e485d50dfa084c38bc5fd16d51c262f685bc8dff130c70e42c184ce0b0235dc6bb004d10ae730842a8dc70d2c3c8453b8a761352364ceb305c11aee2a78c488d2f114c226845115d51a4e6aa8e371a511a0e28880bb09a211a4720464584ba257a245c311091518fe12a8a148bbf177c32246138bb234822f7c2010441173e2268451159917361678e548b8b0804287834d0bea101432886570c7d0cfe19f8fd080a308240e382d9098211cc0d7834304be014434985f105c6359a2b1c3191e1d13ee0ac81c688e7082435281c6875715941204361934a0964503435f818a1e621aac35505ce38ca1aec5850735071e10481c71cc60d7a0e3c1c715ca08241b0869908660d721b0c1c715ca08245828b0d1ea21b3c676825514ae069c1d5435d84b6281a0e3c35d02bd02ae79a80ab038e40543d6435d86c208240d3835c86c308240cf836088df346c0b08577065a175c6908041040204e423b834b1c3e3f0c3ae861b0aca0e7617081d086c30d84104839d06ba069c0af439d84120cb42ec839d02c2080469080411b72006a1cec4df04aa29143648a4c86c308241b08ad10d3210cc1ce43ab9e9a24fa1b0c20915b2137c1bb874d0e9e1b4439584ff09be026420d80230cf62cec3a283eb05e629cc2df86fb1ef211bc56f42f98bbe17340e842818c4603a4140420984120d8417c8a090756093c52c8259134e0bb475f86cf19da1a847c385f5161e250438f8f55034a2af217cc20906c203c452c825305f2269a1d5c15d16290d861048ae704aa29643e3820915ce2c5412d8a0904aa296412e89a702d22af426f86bb04ad0d7e3e3835d86c21b8a153c2cd0ecd082615387c704110a9e104869f054e03142398c1a854f056c104c2a70412281c0168d5f1529082610482a706ba17d435083ab0886035c34b861286bb0d74503824f14ad0d762e7815906b90a9e10482a706be03c452b435f864a094c7c689a4854f13741048325054e07ac27d85c506bd0a9e104815905f20a9c2808473018a137419286a11a0e04d45c880d901aa40d217cc3251f190a9e17c89068413057c10482a70ac6096c12e8a0712a227f4323874f0eb233c438d8d1504ae272c0b385ee8ac72b941cec9e51d762b62153c56304ba0d2c2fa8d29033a0acc19482fd0a26101432582a7152a269414d8fc115750a9e1a585f51a520674100801b01760acc19482fd0a261014325881b09ba0e7438485db0d060a9c37f899a8d0708041a58fc11f3a197c3c9822b1e82382434190608e132a144c9829b1f822aa21cec4dd1ea2101c1ce46ff9a6a0dda2b1cae515b213741bb874f0da207742b18ad084130d8410486e3937209544f242098dc6095412e8a5712c613ac52683770e9e33c41048efa8dc728cc129898715ca2b6426e83770e9e33c477d81811a2a29ca203c1dd0da2101a36dc31902851b261bb87371ea11aee38c872f06ee2c3a35cc78d1b651ac62df8ece8d5f0e1424446838c5618a4548463f8afe3e1231bc5a90fc63b722f7cab11d76275a2e7c9b91d762932250c4a11bd903c60ac86a101e10eae26e84fb0a3a1d3c3688cf103d613745a883aa8b8b11342288afd0ec2024c59c839d8db2))))) (q (q (q (ReplayFast.packedGroup 6 0x130437f8dff095105be32a816e8387120c243406b8a1e1d6c6a0806a837f34cc3da822282af00740078fb702ad05fe629817f03aa06fc636417f9926070c63040ef86f60f72070c159002503460c08f291a19027e6a08dc10959017602e8b9101aa2ee202ec0d1019a2e02009c51502be017404f84770bb6004c0708329040a02b437687b3069e084c2f88651031e36fc02f806901de110c08f85a707c103be1a7820504260d940c780ad08ee176c66986030832089466e8375082a3baa04fc51502be004c27c801300ba145415086ec8057144408a86e28027004c100805d0652143c5a384050b8a006c05280ee802701740098515058a057a009c05d0a2a004c015815f0bb61ecc04f83e9014900ae070811f0026176c02e822f065214540af87b3037202bc29e8363093a1a340528553031e36fc02f802a823f11342298ac28057176c1fb8275041e12cc3a986c70056183477187bb0382024c20a897f193e036a015cccb18a633345d685af0b8600ac0bf40138a2a01740af8013023d152e27a87a68a3f147c3d689248a3f02cc05a88fc89f3143c74c44b789862d6208cc6350afd027e08a86ff1d62176c22b81190852027c08783291b3e1aec1828d08840b08142e343e988ae0ca40c7837b0b4e36fc02f83e686c71c8408a87930dfe3ac408c84570852027e04f80c286a70ca45b1411f80ba1454087815f0f662dac7c48db90be2047a150c15f00271c8477c815f06521ecc1a786510cae3e247848dbb0612063c009411f8e420d3c288832916d617b408f41d99bde1bbc30840e180ba145407082a103b1029634680a4854313cc23082a102bd076628a815f00ba03842308329027214440ec8201168e0d2c76f8565048a0904784857f0b32166c25342c588c2375c08a879b0b2e043c19487b30e4219447c480691b7e153c3ef818f0e120742150c1390a221b2423080fd022a375c6a5877d0dce1e6a140cedb00fe37fa070c51502be137c02e83290a2a04e407083770e9e1b44806809303b208041a58edf08ee2d1c69086130bde17242c084f9031a1a0a0ecc31509be03841bb87590e361d3c368900d0126017412a8721045e3b9c12e904b12ad038609c805d06520384100834b08ee2d1c76f8565048a03be3908f0881c30c5402e822f01c209548258a2481c3137c38a87190da21cbc150900c814b0b8437e405d80ba029414080ef01c2076426f83770e9a1d3c67686d10046408c0748f6912463d541ab8a9a83b3249428084df03b21b443a7851d0b9e0fe428f8adc83b3008c8118acd01d23da2070c05d01de118414080a502721444070844d09be0ddc3a786d119e2008c81180e91ed222341ca8d1515aa13d426a83e91a9202bc3d940e181de0a04052805d03b22b74070851f0b9d0386052805d050203bc0ec8add09be11846eb81390a2213d426a83e9065a1ecc1628acd01c2008c04c828f0daa0db45ad41d99a2a0fe43c487d7159903be14080a501de0d4c27f844d09be0ddc3a6874f19da1dac3688f6b0f5e02cc7aa900703b22a721a9cad7124a0be67b585010da21d3c37440ef8502029402e82f909be0c641bb874f0da233c47b580ef0286024c68a81150a962b8a17ccad705e713647b586d10e9e12da140c0a500ba29bc22684ff09be14743a6874f19da1dac36882f9050229dc27a835308c229bc09c851109aa0fa423087b3015e0bca17cc0a505f229c21a9c90f01663d540a48a5d03b3040c0ec42f9814a29bc22687d114ee0cb426f84ff0a3a1d343a786d10e56067c0648a6c85e71e8c1ca888c85030fe40ee8a6c83b3143c0ec419f89be13fc20d809907d619ec179889d0e890296052844d08a2137c14083631262244c3af819f12710a0602e80a509be0be41a982d30ebe16f436986d10e061c54245902705ea178409082811ed11786228844d09c62a922dec451089a33a40748f690e8e2bfa1a9c4df08a21134169875f06a61b4438a902705ea0cd47ea8a4b15f611bc585435389be40347b5809315f62c2c08a854a85f30174052844d08a20c5426f8a810bb60d4c38a82f90da22a2480680931e690d4e052844d062a412c5318d3d06a60b9412e896e85f31c546788e49033e2a3a052c51502be137c05283770eb21c6c3a6874f0da23d4417c805d19d203a47b485bd09161184678876b09fe138c3e68d150d322ab22dec25709c6298217cc0a505f2137c1bb87590e36122c3a786d11ed604547a88cf10e9a1dac27f85110f6602bc2de832d03b2032455345bd89163454813825d15720cd44d1816914a9152e2f084f71a363b1471284570852109c2a58eb086cb115c66942f989be02941bb874f0da23d443ac871b0e9a1dac27f85110f6602bc17c832d04ae04540ec80c914c10be63d980af09be0ddc3a787590e3633c43a6876b09fe144408a85bd03b3196c7ab87c109590296288813900ba1ecc1b2832d03b2118427a84d5011e22346eb859707420b1432880c30ac20be4147837f014a34820ecc3650faa1f4c0ec8aaf11623daa0ecc2d3065a0c5426f83330bba098c12b87670afa1c4c38a871915f6024c380872f0bc2346c28e862303b10d963d987d509be017432284e305a61f1455a833304ae1d9c38a8aff0da20d947b447c59a2a18ac1fc87890f8a2a943ebc6b70045191628887d71eae17d41a982e504aa) (q (ReplayFast.packedGroup 6 0x40b40d68efd14e229b4311855b0c4a03a46a98a6b0b96179c25041d7804204740ac824f138106e675e89ce8233001c6ca8b6a8043056401040ed933e391c4cc4021823a0a040e382350652075c0dc8021069e144c08c82030bde02d412984df09fa146c3a78cf10da21d3439f876b131625e42038b391dfa193c4c080930b7e3cd44bf839701da09422f7c2531305046607e82eb030216c41a98f3b0bee04621e2c3970b9609442f284bd0789008619481d70372080c14081c709be094c27e851b0e9e1d443688cf10d6617bc35f844d0c9e191c17580210b62188c74d46bf9542391c54e4647930a1f444c545ef95ba391c56b43c58a622daa11ac1590789075e09c826705be044c11a81d70d7e0dcc0468f030356030a1e2c11d0502071c2f786b10c8e044c1e283728d631a646d14647823a06e414081c70bde13f428a86470d620f167c48dcf2022137c07e84fd049e27844f4851b089a101c3a78753205a277c3688cf10e4e188c0a18efd16aa03542df89dd1eea0e5c1b683c48d630dcc7a48c73025a3f8c0fc86011835191e05a8ebd13c117be28a83cd0c890a060ac87b3015e045408780130a2604e431c8f890c8a0a043cd87df072a35d42e785ef1a920fac12989808c8b404432286b109fe064c32346b193c234c456e468396723bf404986b08c8f093c4f445519c16184207bc15101ed0f0e22b845486cb0b342a84351859a2982160c32b06a104961a78d3d06ca1f3c32d812505820b743c1411d84aa047432389ab00a20f0c19683150e821d3c368841b0192284a1e1c255023a287426e83170c8e26ac02884fd204a064c3a6874f0ea61d6450b876b0e7e1b4467887270e361a0c335904b0b7e188c506811306e602bc20d8ce9201a284c07480931aa63dd4508836d08a628541cb8251078612f4366464784aa047431dcebb14290d4631d8ef4823b047410183510a2a0f36195869901920f3208ec2550c8e014427e8777062e41943a787590e3609748258cf10cd6188c34185bf0da2137408e8ce9201a255c0748093205d1dde19483150e821d3c3ac86d10e3633a412e904b01d2259c514818105ba3762323c68509ba0c5412d89b5089a191c3e8874f0ea626dc3688cf10e4e03f420d900d0d0619ac12e89b3012616fc31189451eea2d541b689b101aa0a041e2839704111a164de8ebb14a115463278776879b1bb4056834f01520cac09c874b0c7217c41e685511ade1a147a485ff0f311dd601c8dce8503118408a879b0502375a3b9cebf14011cce1bb87330b9512862d784a08e3f1a842fa871e893318ac33687730eea1cfc67884988e171964329855502c9032e27980ca8de70df46e6856f0c1d06560ca8e3d0c1d05962138d7b07060592345c32f0619164680f8bac8b03011c1c7402582623ec401242b7860a0c2417282b68aef13d43454227844a089c2bb83051b85086e10d8d6084db09b407a8e668a931a643a586ed015a164404e44e58d321d2c0c68548852725d4131897c82f713941338dd9052603a4311817a8853109c214838507e2009a17bc50505ed0c0e16986f284d70c0c184826b0b01150e3a5839b1d3213042a146bb8abe04ca2a4c74b0d3202742a485d10e16157231cc6990f621aea23ec74b0d3218e46ea865908f903ce07980f9004d1c2e2c28db48333117c0cc46f385ae25d2324c4ed090d164e190870a8b070d2432486950b06194c32c85ed0b7a185a2a9c5e5039d131e2c2864886ab116c7c942d98b260e8a154d0011b06185a0dfc20106820c9435282d90bb2184c0d78d2b098e06fc2a98fa30c660aa41aa4485890a3a2a345c32d0d163de431945938de6086e2c98d550485037e10d83988013037c00447938c560b4c2a2468389ba3f2231cc6990e961a0c0c6c535031911f632985850aba18e20c6c5f108f90476133811d065206323afc44d15f51d6e10380268e8f0c94683473985e2106a101c699035e1d2c37680ad0b2215420c6ccf10da23c6208ec18106522d94101834904ce04e47a1818f031a161408e8b6b0e720dca068c30905fe0a52010c18101a2008414b474586660cdc48d43df86da0f7a2f9c5f31ea51c8632a851a8e33157c0fa47018a1e16ca374c6a11b3510f605a843c81ff18f407f8f608dcf11745f8436b89fe136c1b544858d421212146c5d50f710a1614682848c270cb43094051802601422a2c3150a8905f6019817c8a33137c28c46c9865a176434546bb8d321d2c19586830aa2130c34285d10aba1bf47914687964a2782341c32b0aa21a1a33dc4ff1205195627f85011249191612789e28c730cac31c86848c5b0dfc0254507946e28bc4d78507145917be12789e08a0f13fc28343f387e64062189c3190625105603f85ab082917863a782a199e20a822e4c321032513363328cd88543397c2664013854213e400944858bda084a070c46109e60e0c242401381c2004c2e2c325026a341a070c0e1018a0a843b1428f9b960a3a2e1cf891b7116f62d481d08aa70c946a2835a84270d0c1094477975e03640698b9088331a2434284f51d8909ee13c827a882b0bb40fc41bf84020c940df43e98c5a24f21f0c0b511b50f762b38f8286f70e7c2c584ac86eb0c24073854e86cb143c7ab436388ce0afa162c44d08a62632048c203012105be233816e85431a8400941d58986) (ReplayFast.packedGroup 6 0x240ac89c11d7629ba029c2e51d4100ae75d8932801309d40158009028209d401580210322059c26f800911ee40943a78cf119ee188c0298fed11d1014e0b3827500560084004902500a61d34383810701fa0c8c1748179052a239c130864f0b9a047446941918d62041e13a802b001213f40c881671d7a09d40158021020d064619582750056002401081670e821d343a786d10e56032475f88f111da067c477416784ea00ac0f58052828313f475e412584ae276a08fc9e903ba277a08bc4dd09b22812083c8f111ee0c84283819281ff24a405c40f78e9e0ddc477409b8132025c476405f8676041c04d84b51b4100ae01582e900bd03ce22680b30f39039e246847d036d00ae28a802b1ae239ac02fc5150056057a022c1410a3100ee5cc85ac805701140ac85151e92069c022805f026a02ec07980e7024a00ac03d803b0bcd039e022805f017603cc2d0813501ce059c03d8ed3045613442ad8e090e0a197c068881a81cf011402f80bb01e6168409a80e71da638e414b83990c321782073c159038e13f4022805f017603cc28a85a1069604d409c8267022637242ca86530cb208dc11e830f01ce3d3c07b8079007603fc2c285ad0b8e137c22e86110b7e045c34b81e0822f0b1458c80ec81cf071c27e864b09be039c03082970c46146c3a7875119e21acc33b80ed022e167c334411789be146c3a786d115ee1dbc4f740ed933e3aec4aa40e789be099c27e807d00f2373c07380ed052e188c6fd87650ade15d476786110886147407cc2a10e9d03b626f84fd166215cc5998ecf0c22110c28e874d01da1d3a022c1a701f23bb407c82eb02b2168408b834b017602f477280f3023e3d3c268804503220b0423080a90c5a14f20c8c5131da6001c0b685f7189a359c24b416d83821ea428a82c50a2e405c801838508b901161458044823f02f405d80f301f20bac2d08117023e00ac3288657032205b43b285ee82db03e408f802b02b216843288657032202f405d80f305d63b9408b82831ac2070428b90170cae3d147af816d0aea3fea141c5a10cae3d1409180a900960e040b64191869604e41448283032217aa08fcf45017a02ec07980f905d6168408b8ed30e0a047c626860d1d8612b47af411f8b42045c769870501f202f405d80f305d6047c2f7cffb1ebd047e0ac85a101f2001c1758b33202e0f8c28b85ef04ba047a2f7c25d15961f4456240f98b42045c07c85ef06e604a431285f30036359c06846258bde0dcc09480f90b42045c769834b056a247406886190aca090a2f7c0bb017a03cc0e6411784ce044c16f811706e6073405d80f285431b4467886770c4103b6368872b19e203b427e825d0c42106c15040ed9fb603b412d894f033e25322f3c3991ebd178640d865e8b43144c202459584ce3cb207cc11501f200ae087802a8ab73d3c115802700ee3b6a160cf4f058200aa2a5c07d026d08d6228844d046915062e78451089a096c4f845199292095c4a3450789fe23ba256cb331ff511f62cc84ac82db0d34346865108f900c60b68030884713cc819903b0846118c2aa42d185a21d3a07bc0f709a112ee1db8cbe8943130c737447d86b23c5a21ec75b0b29101e61f84931975050618e84df02810f3665b849318750b9e11e85a11d090b062308f76850302a404c8bfa846b3af44f841eb89be3f9a004c1eb001102e605c88f6823b0c8c08e40b99d7624e2004c1c70172002414082350406152c7fb85cf09750a060048203050208d2150c5c9159d0a066318fe6846b00840098ff2801300240e340b984aa080a004c20304aa08d410186390502014423684df067a1404757851b1b4202e43a78add10ce1b448088008850318e40288644846b00840e382350c7224ac26e828108c213cc2c9874f0e410a0619089270caa064a11ac0131fd9080e029802111f2080c4d58051046a283c26f82810e9a33b45ae8a0d05c61d1a11ac053004223e419b82e68407014c31d40f981f204da029c20300a608d402884dd204a1d3c1748323054108d6010820300a60f341748323046a101c19080fd0a02137428d874d0e9e33b43688cf1163a106c33b82671366188c69382c0880f0f3418fc5011d7908d628082350b9226da11ac501063e064c11a43cd85d20c8c26e83cd0cf63af21e6c8e300a217848124053804235fa004c05300120502101c1eb04050b062808ebd13722d744d6420380420f3420382030f6e28cc21e874d204a1d5c26d8a31058228b221ecced16ba11f450f440791fa242c48384fd080e146c3ac871b08fa095c47d440789b6136448082c112090f3601083cd0c72080e1018a36879b23f4009825b11c5080e19b8202878f0b7c08d865d057a166c25642e7967e2852101cb3f14a104761738d068043008408e820302b2283a140c3771429080e0ac8281145a11441e3805109fa14643a786d103ba080c51b43c7945a114428a83cd0a0d0a060ac8281146e0c8426f8407135e014427e902503261d3c3a98a310da233c439380fd167233dc77e80930c4616fc5aa902f145e047c515895900e60e5c1e344079d7628ba140c32b019108d675d8a4a83af1504692402182b200840eb8051023a29bc26f90250e9a1dac27e820f046a29dc34c8433015a10f45364235889a02d426f90250e9e33c4368874d0ed620a427e8cad03ba))) (q (ReplayFast.packedGroup 6 0x110c22a8a0081ff03dc03a802b008a00d447b83c311d501d626f802b09e6011401a807501ee082423080ff0a020d5c28d874d0e9e33b42c98a011eaa276a07fc00911ca23dc22488ee80eb1d043a78cf10da21d3439f876b19da137c01580b7008a00d400480f701fe2d740a08321167206b433c8677012603a42df86231eea0e0c350871d001205e403a89be828313f45008b7301660e5c350868504a20e6c08bc4bd0a6103fe472870f11ed03de81580b6806b0c7c01a40dd9aa63d8c231864081730b241318fc51ea901f6341859280eb2db41ae406b97de314a01ac02b016e002403e8343006a0bb420a85ab00fe07ec2af83e31a86118438086e900d500d60228075006a05d475d88da806b011405b802b00fa050405c8009006a1a841e180a9012e2f2a03ec0b7008a01d403e902b017218ac07f407d808a02dc03e86a10a2a02a404b84530dcd01f675d892c80eb011403e402b805603dc06e8117140a00244e4807513f50376015804501ee23c42808009139202dc81589f309b6037207bc02b01ee059400482f302cd059605b902b01ee136405482f9016e05940bccfe70405059e28085c9139d03de01580450012239426c8f6b0da203da015c167016e0114004802b02f23aec5858d5f151105e68158501020e3ae20b3c14105e601146988009123214040dc41658d4a0c9c67f81350ef5050605b902b01521a9404b8bfa824b049410b8bc4824b1de462b411f990232742388c22823b1404168851a82333fdc4918a6d15aa14040e4410d8ade1902085c4fd09cd041617d8f9480bf29cc02f8a5c81f30bcc57140ed8e3a247a073c10d04d9038e28080dd88a2050205bc0451afd01f600488e51d76244a03cc0b7020a3ab2029c13d02cd012e325819d053501160ac8045069e144c02981390012012c3d9811506ae118425481571f123f3c03487df04e6030c386808d09ea1a2a025c0e309f613f411a80e309f6012c26f8009062613f402280210a3a1d3c3688cf10c4218ac33b404b81c6144c029813909ea1d2c34c8549015a1bb413486810ba217c435585b9202604a41b9404581c61504289810b017a014c05d856101c6069c26f80090626012c08a835708c212a429e807d026a01fc1d383cf07a6039c708817f0912314c07686230cee01e43c4878b088a1adc38d8277008901f6025810b00a6118429e8513022a12a4202865706ae02f405d8561034e038c054846d0012073416182ef037601e431184890abe161c1bf8c53004e03740be8b9301aa2ef203cc4df00120c4c03c851d09fe03e403e87150da233c433b877281f32b7449489e080fb385412d89d280f3137c004831301f1012e085805301760024025811900fa01fc03c822b1e8209b41848f5e823302f408c80bb0ac2073408e8ec307ca0dfc2d5822b004e09b4177411d9e8a144c202860d0f5208ac0138f4104da09c418485e0809717d42898405021602f402980bb0ac2038c0d38009065e0d3c0258135023a3b4c7968309055e090208ecdcd12b61222025c51501c6117427d8513080a042c05e8053017615840d38009065e02a41a78139039a054408e826d0cb2194c15584d10bd60e242448b130095047627e84df0a3a1d6438d874f0da20b0c00483130152151c76985e31b9a12242af8c5317de047c70a8125036a26fa085c0e3034e0024197834f0a26014c28a87b31e920dcc0898129080a0b1c7698dcd040e1224115837f0d2e145422e80a91efd03ee3438acc81c7056402980e3023a1eca071c4fb069e144c029800901f60cbc071844308a611340b2802102160de405585d302da11046e685f7084505b638b86ec82cb110c279834f0a2616840bc81e11e89042e3878af481c7002407d832f09f613f41a7851300a604e40b6802102ca038c1b98fb71f12373c0cf86590ca6155408581b71d9e04c4097903302ce0df41238067163e071426f81b501d9042e0298f891b9e1c2c004855f070616142e385ed041602b4061860d163e3f8a071c00900a603ec197816d02ca13cc1a7851302721454089810b01c63ad42a38ed3033e3c441868f490d56083409685f7001a066c0fb8fe282cb0d3c28981390dda2dac30285f10bda17f430081c106e63e246e7823902ca35ec186861b202604c46bc416d801203ec197834f0a26014c2d080071e8a05e41b980bb017a15840c8837d0c32372c6e68b130cfa3b4c31b80ab036e40dc6e781cd055a05b20f0c373017602f42b081911b9619f482c8482838313cc09c81130222042c0b384290b7607f20dbcecf1a95067e2a38273168906462798487091211941c286e282f304e4089811101c63b4c1868dcd040e1584357822a81f705e402940f5825203ec07a86e282f3175c2a4416789e613541f880ca823b04742308511022a12a4279853d00d2030c1bc84571e3504762308511022a12a41a58d9f0a7a01a405d811c82831e3c28e411d8ac23d8a083c4510ebd014e083816700a6041c08e8255136d047675d824d1495014e0838053023a05644f1411d820e014c0ac811c80a7041c0048141022a137c12d89c913f60ddc3ac871b091609744ea8053129d0506083800909f605044e4870f034e2812083c17905e6041a0bcc17905e600820bcc2f3062a00240d3825b138e1cf44e740538cb6014a0b3c15913c6047675d8ad6820f) (q (ReplayFast.packedGroup 6 0x2454b427380122762136c009141509a600488f484af00244ff424d801227da123c00913cd09160048a02847300244ba423580122592115c00912a508a600488de843b00244be4217801226a2108c009134108360048994841700244c7420380122c420fec009161107de0048ab283d7002456d41e1801226720edc009148d07260048a56838b002452741c1801228d20dfc009126d06e60048a8c836b00244a141b180122be20cfc00915e5064e0048aec831b002451e4185801227b20bec5d51f7d05d634f8d9a82e3195c2fc41698aca0d6412241659fb207720a7c0971ddd050e3b886c11a190486248848f0931047608e89150c52246208ec62b07d10466266810b8c46198c3328cda820f00244f3814f15d103e607680091ab103ce2c880f319920ef465740f38782403a076c009045103ae5d280d9192d0376004830314ea0b544c440cd80123bda05bc5df01a603645c3409580122b241698a7c80f3002435e405f96c20742028c5f5069a069417287870572090432c82070c6e0d62016c00904aa29d2015c0090059008612a892a802740ac0af400980f200ac00483290026033415980208057025403c805f004217d40158013040239e415984df1cd20bf418780dd016e176c015805109fa008426f902503261d3c3ac8cf10e3619ac8258623003e299412e8fa512e102de015805109fa40943ac871b209603ac05b8a6081d700ac02884fd00423e9412e80b712d90376015801300f2017c01082b3061e069c26f8095151e0ddc3ac871b04ba412c4bb816914d1025603c817d00be00840d38a7709ba17d401580510026080473c82b309fa39a453782fd061e02dc0c9844d14da29c481685db0c46007a02fc0790056014427e809501ba0d342fa82011cf239a402f84df0f6e246418b80b7204a064c488874f0eb224542798efb0e36013c7e98d63209610ac0b4890c80bf037401585f51cf202bc04a805109fa004c03c817d09be243c53b805f204a05a4757874f05e233c40c986790cee29c42df8623016e3bec36f811d14da087429040dd80f2080c12a807902fa137c487833d01e629ba04ac05109fa01e434c874b002217640d7832d083219fc06584c109ae080c28d874d0e9e33b4368809502e2403204ac07902fa1c8c487407980f2025427a80dc812b025403c802b0d3210cc1798106812b06d404a80cd00f212cc3a787510eb21b44359871b204e0cd434c81a70dda192c12d8e59136e3d442198174812b01e404a817d00560cb406485ce812b01e40be84b30e9e1b44015832d0192025206ec011005503360be8d7e812b0bcc0118ace80f305f40158013038e1c3c01584df012a03340be80130b42192c0e3807905a6144c188902502161d3c3a883330da21acc337859d01ba09740cf81b102260b940c186ad0dc5037604a80cd00f20b4c0be8013038e40942d0864b0ea21acc33686231cb20c44085833304ba080400982b30bb6006c73482fd003e2ae40b4818c803f02ec7a0856109a2028400f40cd89be05f400981c700f202541888275204a042c0b2874f06661b44514814305e6008c12e809314aa29244b380cd01ba176c1028225147e29440c287330b0a2e1204ac07902fa004c0e3809509be05f400981c706224094085874f066e0ccc67880ed04ba05a4470409589be0c440858165066e242a03cc17d0026071c13a84df204a1d343a7873f0da206e451b80790b422b74325844d01f2008c56a80dd15960e5c0908fe1020612f4108837280f305f4009892b0372071c26f90250e9e1b4413a8319028603e40118095023203745658add204a1d3c368902302fa1d3439f876b10fa13f40598079072e172c12880eb097a0fb43b684950c9a17a20dcc17d09be004c0e3817d1fce24ac812874f0da21d3439f876b09fa09d407c802315aa03745658add016a0f120dac051005506c60118aac833f008c4cb418d85e6268a0bfc761016a02c449c417d82b205f4078802a82fb1a8401585c5018a1d8a0bcc09913bd059e18c827502e60b2c81e816682eb066452140ef8b4e115c07741718126089a0b3c27d204500be2d5802e82cb0cd40854141872a0f7a071c357158d032e19685d90d321064071405380a6032a090c503093503fe1a28e0281ef0b9c0d840e38d32150a05cc32719fd01f628082f680eb14fc0c64045a05606fa01ac203143500c61968fa8805700d402284df005600c403a807d0a0202de2288eb703b901f600480b911c901d600488f701c6273a018c035005601d426f800913f2271438e87890e5e0ddc4f8402b805613d403a80b7006a00240ed803113ea272c03e89fc806302dc193802b09ea1a7434481710c620d0c07b8035001203fc272855d0be2168c3488599082a3f3401884430c2900c628084df0a3a1d34676803116ba251a07fc0b7064e00ac27a869d0d1205c4318834300ea145422e855d0be21a442c5861481ef01d402280350012239447680b991de01f618c843506d501d607b807d041203fc03a84df005600d4004835702820fe40908f69139e28044ed862301d20c6405c414193d614cc4e8407d81fe140407b84df005613cc01a800902ca0de40a0874f0da233c406e807d139d03761bc90230db603a404980dd1aa615bc0db414189be05020b2c0f700ea00d400489c30e1e27ba0a0c51d06ee) (ReplayFast.packedGroup 6 0x38412a81610296056c47f41658d3e142c2c141618f8e052e12d8185029606c40b082550319058601580ca829719cc0a58333066a0cdc05a818d0542039c7c8414b8f260c5a0a4cce519ba19846734117958205944904107898640e2032c50900c9040e0dc814b03f9038618a833701c103c612a8a3881c33c3c12a8a3a816b02d454c815d059502d616582550f8e2882056c38f209a0e32055cc8f190e0ebc64c4069869617cc0b4402380fa0704169862b063601a417b84eb1a2a15143c2878905ea1c0c35b827f201a008c0b980931e62076a03ec07d05d2010417b81c509d605641798b071d5501f60ac82f3068618ac35086e9038a041c0e4807d00820b8c19f82f705fa025c5a8819916021b3c15785bf0b8233b43b5873f03b605240558103031a0aec1cb811704a101a60158d5f006901063508325067e00443398159005613ac02080690686341c07885c51f6a0b0c05a80c5006a0bcc0b081b3046a098c0e581a1034608240b38569090901a6192833f01e20ba2020c343064a0cfc0ac8fb51a0e04c400886730082094c10e4041845a02d41928d0705860d0c7da802b0672094c114823900823a542ee820504120844070821280b70c9c19f40458baa063c31e8e4c808308e40f08563041900c6351805a802701a46ca4011833a0044009802b015a0cb42ec80410d4a0b6c02290310062188c182835b0586058412982390526343c108416185d20d5c01a4041833a0044009802b015a176419682b100f2184c0b0820101261e347d180410aee18cc6dc843d0d920cc426b857d069103b618c831504f902b607c802b015a0934144827302b209a419d856304ad02b612c802b04560834076821d04720564114833b0ac60782009c19d0022004c81580f9205611bc03c4011833a02b40df81a70021089e6aa8d4308ae15446cf401189ee004481580cc837f067400980ac816b041c05a82f2815b0674056815f05da097a05ac0b5037d06be34c832d0bb200440d784c109ea089a101c269049e0bca090c121049e09cc164828882430ba41648034815b06740ac8203015a0a540f5837d0132048436a872d19ea16fc2a440ad8d3202b42f881a70e96092c12a82e884970954066832d0bba19fc157420382b2002401582e7050609f41998766833b080c0ce802b04e9067614b82c5049606740da424188ae01fc7c5404b869e08042d085f50095067614b82630666002412d825504da0bc41a58201091617d438982410e0e0674152864b0b41092e16281cb0556143c12d826d04aa0bc41a684050bea0804025c04b0481080e10182c505da05640da86a1005609d40e582ab09f20bc43a3824f04d9080e0158275058a0d1410b82cf04060dac136837f0556092c1788f871d2e06d21bfc6a109f2092c178436b842e03c412982f0868b085c12e8296858f09f412d8288848f07ac05a81c0836f0b1c12d8272820f02c405981c481cf056401587bd041202f405d85a106d61964329837f068a09f408380e70ac218ac2aa84d112520e1412380a1036d0dfe2d0836b00560dfc028825d04710dfe32584eb0de90486015802304f9041e0f58295088e0fac281829709d60d2c33880091a2a041c3bf82010ed61bec09084371aba10e21bec02b06910dde1f5844708050dd614b837509e60a1c14a437580560d12143c3210056106c7c0827c8357400c0d5828717510dae14b85f504b609741368fa5042d03b6107825b01d90d966c18b9a808f011c2974179812e05e2023c3db008e33ca1b0cbe719821004652435d8b4a16f21accc7f19120ecc5d0402d805a00d21abc5dd055d0d2613e82c70bba0aca1a2c27d05662cdc14b432f807a377a188cd8b071a00f409b430b990232441dd8c9a85bb3d4416842ad85ba20e2143c3b5176106ae1e084ba82db0edc79f411398d231dc2498c328217321464a83fd17b503be18587e081bb010c69640c7a0021efa057ca23149228b41b28a42812b1df4707406780ce0302004c02b056e025400480510621025615b802b04fa057c06e832f055a066415983190216194c32c80af0d1a025439a84e50bda1b4414b84a508362d4459c8295048e024c2aa8fbe815f0adc085802b04fa057c06e80ad06320c343158cf712521e2412386b708362ce414a8093040a05f42c24095856e00ac0af8f91065e0ab41a280af04fa0c642f2868d0bda07ac00384a50b96031c04a80ef0529042e15b802b04fa057c16180dd1f220cbc15681990566039c08983490dda0af415d81ab05fa0c24143816d061a0f540858929048d0d1615b802b068a0cbc0e343458a0607aa19ecd5f048d0cbe13e83571b360acc59b830c862309541698034856f00ac188426f868a06940898fc10dee0adc13780bb1d0e18dc2b2432b88d23a4c1ba82fd04450c8e1d183a920a10c0e6cc825680130024181429380120a4a18fc00906c10c5e004875485630024158431380122a4a188c0091f4d0c36004874285f3002469d42f7801226ea179c00912110bc60048a5a85d3002451342e78012299a168c00915550b2e0048aa2858f002454f42c580122afa160c00912750ae60048ab68567002457042af8012294a156c00915c90aae0048b1485430024497429b8012245a14bc00915d10a560048ad285170024564428980122732141c009150d09f60048a7484eb)))) (q (q (ReplayFast.packedGroup 6 0x333c07b8cb4831713b47364185879a32920b8c7ab146100661e4801882db0efc00c407380e600620b4c44f0031059e225801882ab0ef400c41538776006209fc371003104ee1dc801882670edc00c4117876a0062088c3b30031040e1d8801881ef0ebc00c40f387820062063ce2d018d035634f81e48187344c71180e4815710fc25c843a811f35540f8408d88e6071c7488208810f021c1f088d4810f02c4059895e80df3a9426a4049893e128c15f4013809235541e58e3103be15e42cd852300261e640438393011a2cd42cd806f018602ac09b847f0ac2023c3868d46815704a40a880ab09da01040af40ab890e38ac05540c388c237e2046c0870af201241c98b350b36148c6aa83cb1c62004c3cc806f0abe3b6c015815101ee0234055cd6308f102363b48df8810f15e40248b350b36148c6aa83cb00261e6403780870abe00ac6de80f7011a13546a383ef07e2358c0e880270186054c0a88791046e0a12046c0491aaa0f2c2bc859b0a46004c043855f005636f407b8799099e023409d8df8811b021c2af80490b36148c6aa83cb00261e6471881df00de009c046815302a202ec6a38d41093a3882046c049166a166c2918d550796004c3cc806f004e0234043855f1c62077c055828504760312055c799026e127c6fc408780922cd46aa83790b36148c1e58e3103be004c06a8799030202ac00e808d011e040404385db0941021e1e587990b3601bc04380f3094604da079c2bf09aa0f542778325039a057a055c59b0a460f2c3cc806f0182030c0d280aa810f0f2c6fc87988027012459a859b00de15e40798087004e36e47858013081e361c6a3401388d211ac009839c81ef166c03786a881e7166c2918d5507963fd2075c25b188d039607983e7003102f66898322816f0ffc79940b589e200aa04ac397003101f603e82f0804b0ccc19a82e701ce00d200bc607162d001e0ac802b004a006422b8513080a3b4c00b8007001200443398dcd012a02d428980091e92054409781910626327205ac0110ce6115c7618379062603aa04ac135095e0bba01fc093007e16fc04a850d1d1a004204ac095007e107c2ed80250032115c00b8ec30eea3d2a04ac03f0822108401280190272144403485a3073e0252034cfc70aa900fe012801908ae0d2c0348d9f02b2056c08a802b0bea2e0c07b8d2905de02d401f854a80d3001c03440b58696028c6e78f12802f005c00581110dc5001e2898007080901a6034815b02b23d7c10080f8812b009400c809508ae042204ac511007204ac3718469111901a6012801908ae16ac03f8108804b056c012406186c61552012c06100d202f41d68139002219cc2898f87080a00ac177802502e2194408a853d1ac2155472d84c3099e11a45b686430d5613441ae8387031615ea012c51300c23e1c01582ef080a3d14008867300d202f41d683a504123b4c2a38dcd012a18341ae861d004a13cc05a4025804a02d61898103089632f204ac34b026a04e404a90170812104c355875d03521c62030c0610157056c0ac82b680c301a41d6806105b23744288817080c302d40308069017a0eb405580b701020c2c05e80bb004e039411e81a90c2239cc2aa82711e8103961a581f31c1e15e40728f40816f00f401c80b6815702d403480bd075a045c793842d007202aa08bc0b508ea01a405d80bd075a0d2c03d85a9004e03947a0839101561dd42fa8d2881cb0c2413883aa815701842138607015502de09f80d717b20ed45ea40b582b601a40aa8061075a0d2c09c8011005619cc05b80e5016a15ac7a284050bee181c2d68b6d06ba187420780d596f6036406a8bd68143176c11280a10656009a072c0bd0dde37442cb81d7023102de1d6811705b205c46e8406180c23d14305860d0c0a1164034834b02aa00ac7c38b6d016e10141d6834b027234a434980f70b3204cc3cb840908261aaa05bc0f903f207ec11386ba80c311641d68069017a04bc0aa81511e8a182c306860501763e1c2028b6d016e018401583ad025e05540a880e500f603e2072c0bd0dc602047048d891da6197c0cd8b52816f04e420b80391e02102c37180a3165a135435580e51d263b4a030c34b1a52018411240b586d205b405a8c88812b04d40d5406982b6189c0ac83ad05b20adc2898f450bea0dcc2028f49048604a40968ed3016e166415a80690c1a359c30e8133012a07ea08bc3591d522e741db8c7c82130f940d5801881e30b9413740e382162f4c1fd8bd681c30dbc00c40b587820edc646401981e2038408b8ac700322b2c5618109016a038c5628b37045e29aa071c0e101e22b0c08480b5022e038a084c0f101c20064565828b0642056c4908f550dba33c40848e491589042607880e1022e2b1c00c8acb02120a2a08bc0f101c20a2c28581170d3e154c0b480f101c20064565832108361b3c3b5828b0f8e2b0c72e8a2a822f02d40b483f701e2038400c8acb02ce045a0b4c0e101e205a4560401981c203c4145869b030a142c053843109a600648278694830b038407881698f3e0a2a0b3c0e101e2056c1454161813233d2078c15d01e2025c18e81610dba1b4459c841b036240ac0c9416182ba058410581590542067c7aa8d99016a01440c6416182ba0964078414b832a2f22078c04103090386070879f029503860b080f102c2) (q (ReplayFast.packedGroup 6 0x4202ac0550021029e053801082af413c008415199e600420a6cb170021052e7318010828b1424008413b89da004209cc50b002104863538010823714b400841158a560042088c5290021042e2938010820b149400840fd89e2004207cc4ef002100ee008852b007502f605e801081eb002c69640f3834a3eec59c4013802607ea078c12506ce0332015c0111b3614ac01540ed996a33140818cd880772ecc217816d19b900ae08d80cb00360044284805500ca00dc296865d1bfe13bc0158d610076002c7eb80ad01c903a6351801081b7180430383f306b9032e34f8010816737447fa409781962c8203ec01f02b6026a022c099012e27c200fc0730176006c00f81c7008a025400884bf016605140628c0c808b006c00f81c70022116403e87c90022116400d801f038e01f419b85050a161a7c12a80991ea21b3c36c8ced0f162d740a68a25007e073c8278e6314a21e4c2ab8a15008a1e5203eca2f159a2dcc36e824f0da227840ee8e6315b9007e00d81450022031422c80bb088605d403e80e9145e147c566809909d2093c4f08e6315ba077436786d519da1b1c3968f3d01b612e4038840306da007c3c68b8c81d30cdc3e48255054e289203ec0b300220514062807c808b03f402240d9997203645d940e789de37f2071ccb118ae330460a86f118e103660888cc681a7329c5d68111197503360d389de8193160423d80158a6a032400a8d6081972da40798b70816f042c05b80e2819314dc1c183f48077032426184ed0076057a064cd83016b32e46698155176500ee29e8d3c8057130c08d84c10952355401584ed0986046c26084ab016a149c27782df0622032407287650a520f1c13387fb05f600ec132802c819300ac08d819e817b04242958bb3198e04ec66e405f8afe017a05dc45b002102e623c8ffc815713b41478cf28143028406980a5880e3342050cc1917fa124c606402f800e00bc03980c4810f09dc616402f8022001c039802f00fb1a7c60d40758f3e0042039c7c70021016e06c80d716fd014622c80108083303c6068117182500d66058c0d0206304a017c08704ba147a00fcc0b02da044460986ef1819006e0ae8011806a01d43508131006a014400f805b002201d4003802b0ce60104695812f02520bfc27c839b003601cc7698fd3005d016e1a086a11a0e0e6c38f85f505fe3d9200fc051002201d40748035008200ac339801f0242093c14482730c563402028c07d049e00d4015805b0142014400f40a180fa093c12c803500b60b8c11a8701014101f601a802b000e016c03a80e9008209a41368289035a1b3c676830305ee014411582571ada18ac16a82f5169d01d601a804100fa00ac05c80bd002219cc00f8075014a096411c821d03961c0418f40a5802219cc02080ba80eb00d4015807d017a0044339801f008202ec01a86a1006a0bb4015807d017a0044339801f037602e4003809716a21b3c67687010b6617d41cd8209099213043798b5d014a121c03a80aa817b01f4015803500b6007c0288035005601f402d801f008202ec12c82391abe085a05dc02b05121c0435085b30bea0e6c10484c909821bcc0cc8487048902e601580350082001c13482f30536096411482ed0172357c0da407d806a0104003822d0406093c18186dd049e00d4020802b05120c643688cf1083609348158d1504d901d60cc8211034a34fc0e582b880b71a9402d4073808201f4104802b000e02ec1448269039618ac13986a11a0e0d0c03a82fd04ae0e8c15d8095016601cc17b80c516e62e245ba86dc80e701442fa822b0de601cc5d540bb808201f4104802b000e093c00f80a116a21b3c36c8ced0f16345405240ab841200ac10e862b0d42341c1cd85f503ee02f408286f3012a2fa2052c29b16ba0b9a050c259008201f4015800700a208e4315809716021a84683839b0bea085408286f3029501f6104802b000e09d413681b50396093c12c82c505e2014410b40799fa61e62025c3291dfd00fe26385ed039d00d6003815e805b02a460840258a9e088a011c2070402028a004c17104aa09744b0400782b6001c0ac802b019a00b4004802305e2004419681af1f2203242e14009800e0564015802d00f2033412a8025038e06641598233052e0a1c14a824102b20a5c3158009048e07ac04a81671a2a3a243bf864b0ed62dac2f280aa804b00241a787b302ae3e2401284e31b360b9459e82b3061a09843174025822a00ac09c8011069219cc23083750fbe1c3200fc07d0069001e0ad802b02b2032c0788011000e06dc163833d06661e4a003c15901e200442898f45080a007c14382f9000e00fc0be80a4803f080401581590022006c7348673001203b402582e7004a13ac70a87c30ece344438a8623062606a42df86df05fa007a025c02b02b20044100801b017605447348513001203b4315804b0356151468a80f505ea1e143c487030d6e09fc16e81730142001a065c159005603e410080cb0036039c7af41ab85ce2cdc15c4037820e00da0d4c2d100560ccc3c98282834f09343e380ea834b069c0d28926834f0b0412a87c7120906960ae82c08347235c4b6819b12dd068604c8922833f130c37f8dff006d06763e38a5083370264059844701b61b0c3628ced0da2065639c8d6c8327090c7f14191807a062c1c6418d998a) (ReplayFast.packedGroup 6 0x5c3c683a4802f176c0008d371c461842000c0750002005c0238073018e00ac00d8fe28057000400b8047037a360c06584b1071a01cc005802b029237046b481f4808f0154023801b00ba0264044817880bb0154023808680ab045403c40478276118400080171ad20514077805502da011c09485350952376c6b0807f0f1a0c041104055828a118409d80ef00aa35a42ba84e103fe0882000c01700ba000401d809680bb000404b80170c1a036404b80511aca1e341e8860d00b9025e00b8097000200dc2c680b2812f0004072408f95ba24ac0cd8ad4802f006c00b85ab005d005e05d80170196185a046c0510136055a044c25b0199021e0548bfa806700cc82040679bfa019c3cc408381fa03a42a6407f8b2e394403f8d61001602b203fc0c91b1501ee10480fd011901960328bea80df334c5d98133198d01ae3038cd280d32fac5ef80f717cd005600a860700d1005608a806b002a00046894015802a0392035c115002e388a034c11500fa1e9405e406597ce045c5f94063824a08940664015802a03d4377401580c61b2c23081450276025c26a8015071e1604005806e80c7360c1c584b1071a14d40cb810880c3264416b8acc80af03e421384250c0e132c08d403781a600dc5d380f71751012600d81c6806f034c0998155194900ce13d80868007000c61e4031807a018c1e7808080030004032402985460a7414f8c42804b304c1d38c0c80230894078400180ea000408a8025029602a40088bfa804b04bc03f807b015a01240128643000204540038ce5003e0472012c001025e01fc03d80ad026a0094014815d022a337c2008bfb06a602a2014c02500020454097807f00f600ac03b812b026a18240148280804b01dc03d810f00020454097807f015a0124015812b026a006c0a280250bfe182401480a900221a3c31c806104323282014c5d501be060419481430b620a44135809e804b02b40248191004a2b3c56a862912520d4c0664025832200a465082cd155a18a44948025019900a655382cd1941000603f8031025e01ec05680490002005c0158077025604d4003801b005200dc0ec807c8053190c01487370e8a00cc08f8b030f262a0a019c2d306a100a60148c9d185e31040f681e918b231d413b829d14c100960c083290049000603f83f7096201ec0dd801702d201a40f681ef03d2314c0b18033027e0384035820f010a089402b8fa31f321d24044819d0dca020c11f8101011e301c610812b000230d2047cc0f18d630ac13b8231142d01ae03f8017037601ec1fb84b102d201a40f681ef0066038401580a900d602dc4ea801b059a278a019c3f718fe00cc04c8bdc806732a4629821502c63e8c7cc8749033a020c6048101184a00cc0bb812b0dca000461c406980fe01dc03483f7096237bc03e4069802e184201bc0370b1a01e40348197172d01a605a80370b1a02ac2d6802b002e01a43b88ee304023502034c0b5006e163405585ad002e05140478187017202a405184b700d102e601b858d016a37443cc408f85d6023a05ac3a7006d02ae0558135025e3db2055c56b019602d201bc0b9006e3db409680aa806f02e403c8017028a00c4065811b020e00dc26284a7025a1d9437e80d10e1104361ae802e817304a4055c0cb006d01e6065805480df04ec0c58097001a14ea034c0f9027a347a016c1610e521cc467686d90329005e00b802d00fe019600d802e80c315bc382404988c205ca016c0170256051406581d5023500a66678cd902a632d200bc02d028a019400b80290212025c024813b08c20afc0378724809340047398049065d00a60a2860700aa0534154401780ca15c400381450052181c00b805500f100a60328571005a001c2df814502123dc41d08069022200a4030806f0726118426a8d63068e1e62009c01303f101be0a2800d065e127c037406980ca00b400d814500aa053471481fb005d01960a280e50c0e05340038c110d7211da016c01b028a04d4098812d006201a40cf80ab0c0e159c2d58159028e019438280b90afe00b205cc065028a051c0b785390c3e0bbc1948299043e3042055c135025a01a40cf814501ca04241d080ab024615546e38060815704d40968069033e03942b88109006204c4003801b028a02ac17582df091a043405485390bc62ccc59586eb0b6a16dc05c81511ffe0e4c7e982491fc504360d3857e815704d4072857100d204b40cf80310262001c0a2810d0afe119c25580ab00f3395c03c8392821b03942b880310a7204340a883931fa602a43cc4069825a04c409a8007003606a404b810901ca00c40a280690276056c23081510386165c31a816b08f101a60728097021205147398e0f200235cc00585db081a01a42cd81f51fa6086c7f141a9826a051430385fb00aa05341b280b4834f05147ef419f86f63dc20cec0a901121b5a081cc8b192203dc640407d80fa329c6528117195d01f603e8cbb0206332203ec0f702a632fa008c07d0021039e0738010832334e40084037806e004201fc03f0021062e0c5801082eb064400841739b020042055c0ab002105c60ce8010802f005c008416d8c9200420a3c1470021035606a801082cb05940084107820e0042056c0ad002100c60188010808f011c008406580ca00420afc35500210576217801082b71be400841598cea))) (q (ReplayFast.packedGroup 5 0x1b2c01d4005800e02f4038800300a2110c0658073003e0314002836d007a1e942588d69071e183c29a85370aea023409a809d044a024c60d817f19422ce436a87270032199c6724005800e000c03980c5003e02f401a801b021604bc09a8ff311b2052c0c1807702fe13ac1908005091205cc0268623099e009c04880930e2100160d2862901da190c7b782ad0f41000e0028003026a016c0028003026a1e02001c01b0006003c00880011c46344c009401180ea003c0088109007a00540018005071e15d40be8dc502ce0112008c0050006003c00e8e0f1ad2001c0f18011002e039c73a814d0c02008c2ac8d2906bd008e2af87991a2e3b6a00ec011002a000c00281f1003a04941128099000e033407c8066803b004400bc60700dd0046008800e802b003c0018005002e01940f68df10029005e5f58be702662dfa00ac00f000607c40f9801180ea0f62007c00300020014061807d006e07b4034800500fa035c02b806b0021000e000800f0186003c00b8001038e001403e803700ae04ac0018069029e005400e82bd030a044c1fe802912f500562c783dd0b59000e0078037025e040c03e80030b1e16b42b480831eda122400a818c8007003c01b812b000a01f402b8103002e00040e3801d057a061407b816900060b5c54d401d802e0014007807d00ae059c081858b0b5a159c1b38060801f005c00e8075000a000401183d91a5a37a4007800b065e162c2c78589000e049c07f80bf0f31008e0848065007a3c9c0678040803b00040188e511bd60464240806d026d005e00b801d000239446f58d78803b005c03a801d021204bc0ba80cb020d00766f4858b0b12035200bc0070002071c00280c300fa00dc081805700e204ac09780a50b1616b42b6856901063db46298489031a00cc0d1801585ae1cda002c0170072001400a807d025e04d403a80a90f1a0e3c0ba80810aea041c146868d0231005603a80170072007400280010f1a02043a481ed1802006c0548f9901163e8c2a78db7025604bc00a802302ce334a011c039172e07bc08185a90b4a07b40a58c45005617ec3b88085047e008a015c039172e040c0a58c450486017c02580238c86063439b82790c7d00562d485a50296082400a81110c0204145b086ab0141007600b803900ea1e347cc83d9010204bc0b9810708c6036a00bc005006e005c0218109172e001c01581210c0200741708ff5018a008c0278307020a103c231810c803b00140848017005618040908037083a010c5cb856b202a39ec051801d07e6011c0e88463020a014a023c58f0b4a064a015c00500dd005e01b80dd0211001600080050002) (q (ReplayFast.packedGroup 4 0x428280050006032c05d80a700e601d400d8a3715aa02c40058f3c800b003400480010a0a000c09c80cb02b201cc003801b001e026400280f31461003e19080030272032c0ac807300ea000400d8a2d159e1f2c22f81890332277c54d8a6d065200fc16f818f02f50026000800d0a0a000c09c80cb02b202ec053807300ea006c12a825d001202bc075816512b900260018139019605640398001003602640e980050b7e057c004400d800604e4065815900e601d400381a5001a155c3c486b704aa3d44480400d8002001c09c8003019605640d280750036068449180050a062492005c6dd0dc21b4439586b509d2000404c8505000e000c00d80bb00162b74047844707d60ddc03881410871002e20d830f003603f40a5868901f616fc016400596721b4c39d86cf09d619c422f86290df6079c580400180020122001c00300020014304807b00060014028800f1a5a0034003800b01820f5c1ec8b8c801f006c017801b0376000400180051c46180c3048051001e07b40f480130152018c04c836117ea2fdc0088bce8027001400781e903da06ec00080031c46180c304860d0b3a014410782250e92038c009815d198e316c3788c788027305c0128c03002316bc04a8058801f000400180051c46183406c40058002000c02880051a26) (ReplayFast.packedGroup 1 0xe000c00d80bb00e6029c00280010042242a000c001066e001400180bb014e01cc03a831504aa292478781708003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22886 : (runProg 6 (evenMask 217) (s22886,get4 s22886 0) p22886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h103 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22886 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1070 93),(R Z5486 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z7088 u44 44) u108 108),Z1943,Z1943⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z190 u72 72),Z4547,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1330,(R Z5617 u103 103),Z1330,Z1330⟩,⟨Z2182,(R (R Z7690 u44 44) u108 108),Z2182,Z2182⟩,Z3202⟩,⟨⟨(R Z510 u78 78),Z5226,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),Z5797,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2386 45),Z3564⟩,⟨⟨Z920,Z5364,Z920,Z920⟩,⟨Z1754,(R Z6730 u64 64),Z1754,Z1754⟩,(R u49 Z2579 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4414,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),Z5522,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,Z7240,Z1970,Z1970⟩,(R Z2942 u125 125)⟩,⟨⟨Z292,Z4604,Z292,Z292⟩,⟨Z1370,Z5661,Z1370,Z1370⟩,⟨Z2231,(R (R (R Z7717 u44 44) u64 64) u108 108),Z2231,Z2231⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z555,Z5258,Z555,Z555⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6002 u44 44) u108 108),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3641⟩,⟨⟨Z959,Z5398,Z959,Z959⟩,⟨Z1800,Z6831,Z1800,Z1800⟩,(R Z2651 u56 56),Z4207⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),(R Z5551 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,(R (R Z7380 u44 44) u108 108),Z2003,Z2003⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4666,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1412,Z5708,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z7777 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5301,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R Z6166 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2512 113),Z3719⟩,⟨⟨Z992,Z5432,Z992,Z992⟩,⟨Z1837,Z6924,Z1837,Z1837⟩,Z2754,Z4254⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4516,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5589,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z7580,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z440 65),Z5206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,Z5733,Z1444,Z1444⟩,⟨(R u45 Z2334 45),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨Z830,Z5333,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2530 49),Z3811⟩,⟨⟨Z1018,(R Z5456 u103 103),Z1018,Z1018⟩,⟨Z1867,Z6998,Z1867,Z1867⟩,Z2780,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z5497,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z7129,Z1951,Z1951⟩,(R u120 Z2878 120)⟩,⟨⟨(R u65 Z226 65),(R Z4559 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5625 u103 103),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z7697,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z536 u12 12),Z5230,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5818 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2409 109),Z3575⟩,⟨⟨Z924,Z5368,Z924,Z924⟩,⟨Z1758,Z6739,Z1758,Z1758⟩,(R u113 Z2602 113),Z3878⟩⟩,⟨⟨⟨Z35,Z4425,Z35,Z35⟩,⟨Z1146,Z5530,Z1146,Z1146⟩,⟨Z1974,(R (R Z7258 u44 44) u108 108),Z1974,Z1974⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4623 u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1388,Z5674,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z7743,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3317⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5263,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z6070,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u80 Z2477 80),Z3671⟩,⟨⟨Z969,Z5410,Z969,Z969⟩,⟨Z1815,(R (R Z6849 u44 44) u108 108),Z1815,Z1815⟩,(R u120 Z2667 120),Z4219⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,Z5557,Z1200,Z1200⟩,⟨Z2035,Z7495,Z2035,Z2035⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z352 u103 103),Z4687,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1417 60),Z5712,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3412⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5316,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6378,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2516 113),Z3741⟩,⟨⟨(R u24 Z996 24),Z5436,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1844 u44 44),Z6956,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u120 Z2764 120),Z4262⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4523 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5596,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u76 Z1451 76),Z5745,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u45 (R u14 Z2338 14) 45),Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5340,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6602 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2550 113),Z3821⟩,⟨⟨Z1025,Z5462,Z1025,Z1025⟩,⟨Z1871,Z7006,Z1871,Z1871⟩,(R (R Z2809 u56 56) u63 63),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),Z5511,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1960,(R Z7151 u64 64),Z1960,Z1960⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z244,Z4582,Z244,Z244⟩,⟨Z1354,Z5632,Z1354,Z1354⟩,⟨Z2204,(R (R Z7705 u44 44) u108 108),Z2204,Z2204⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u76 Z543 76),Z5238,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),(R Z5830 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2421 109),Z3613⟩,⟨⟨Z929,(R Z5382 u103 103),Z929,Z929⟩,⟨Z1762,(R Z6747 u64 64),Z1762,Z1762⟩,(R u113 Z2612 113),Z4190⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),Z5535,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1989,(R Z7291 u64 64),Z1989,Z1989⟩,Z2978⟩,⟨⟨(R u8 Z308 8),(R Z4628 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1402,(R Z5681 u103 103),Z1402,Z1402⟩,⟨Z2241,(R (R Z7749 u44 44) u108 108),Z2241,Z2241⟩,Z3331⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5277 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,(R u49 Z2502 49),Z3679⟩,⟨⟨Z983,Z5421,Z983,Z983⟩,⟨Z1821,(R (R Z6863 u44 44) u108 108),Z1821,Z1821⟩,(R u49 Z2688 49),(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4487,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1206 24),(R Z5564 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2045 8),(R (R Z7532 u44 44) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4704,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1424,Z5719,Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R (R Z7801 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨(R u80 Z755 80),Z5321,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z6418,Z1606,Z1606⟩,(R u113 Z2521 113),Z3760⟩,⟨⟨(R u24 Z1001 24),Z5444,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1850,Z6966,Z1850,Z1850⟩,(R u120 Z2771 120),Z4276⟩⟩,⟨⟨⟨Z141,Z4528,Z141,Z141⟩,⟨(R u93 Z1299 93),Z5601,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z7613 u44 44) u108 108),Z2156,Z2156⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z483 u12 12),Z5215,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R Z5761 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5345,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1725,(R (R Z6630 u44 44) u108 108),Z1725,Z1725⟩,(R u113 Z2554 113),Z3854⟩,⟨⟨(R Z1036 u88 88),(R Z5473 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),(R Z7015 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 (R u120 Z2818 120) 127),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4392 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨Z1966,(R (R Z7156 u44 44) u108 108),Z1966,Z1966⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4596,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z7711 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u76 Z547 76),Z5245,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5974,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2457 u16 16) u44 44),Z3618⟩,⟨⟨Z933,(R Z5390 u103 103),Z933,Z933⟩,⟨Z1772,(R (R Z6811 u44 44) u108 108),Z1772,Z1772⟩,(R u113 Z2616 113),Z4200⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4444,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z5542,Z1190,Z1190⟩,⟨Z1999,Z7354,Z1999,Z1999⟩,Z2990⟩,⟨⟨Z320,Z4650,Z320,Z320⟩,⟨Z1408,Z5691,Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5290 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z6138,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨Z988,Z5425,Z988,Z988⟩,⟨Z1828,(R Z6900 u64 64),Z1828,Z1828⟩,(R u113 Z2719 113),Z4235⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4507,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5575,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u120 Z2070 120),(R (R Z7549 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5197,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1434 u12 12),(R Z5726 u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2330 45),(R (R Z7820 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5329,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z6534,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2526 49),Z3764⟩,⟨⟨(R u24 Z1006 24),Z5449,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1860,Z6986,Z1860,Z1860⟩,(R u120 Z2775 120),Z4294⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4535,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1322,(R Z5609 u103 103),Z1322,Z1322⟩,⟨Z2170,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2170,Z2170⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z499 76),Z5222,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5781,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R Z2381 u78 78),Z3522⟩,⟨⟨Z905,Z5352,Z905,Z905⟩,⟨Z1749,Z6713,Z1749,Z1749⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R Z1040 u88 88),Z5479,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1930,(R (R Z7019 u44 44) u108 108),Z1930,Z1930⟩,(R u127 Z2831 127),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z5489,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R (R Z7100 u44 44) u108 108),Z1946,Z1946⟩,(R u120 Z2872 120)⟩,⟨⟨Z194,Z4548,Z194,Z194⟩,⟨Z1335,Z5618,Z1335,Z1335⟩,⟨(R Z2183 u108 108),Z7691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3205 u125 125)⟩,⟨⟨Z512,(R Z5227 u103 103),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5800,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2393 45),Z3566⟩,⟨⟨Z921,(R Z5365 u103 103),Z921,Z921⟩,⟨Z1755,Z6734,Z1755,Z1755⟩,(R u49 Z2587 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),Z5523,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,(R (R Z7241 u44 44) u108 108),Z1971,Z1971⟩,Z2946⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4614,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,Z5667,Z1380,Z1380⟩,⟨Z2233,(R Z7731 u64 64),Z2233,Z2233⟩,(R u120 Z3304 120)⟩,⟨⟨Z556,Z5259,Z556,Z556⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u80 Z2470 80),Z3642⟩,⟨⟨Z960,Z5401,Z960,Z960⟩,⟨(R Z1812 u103 103),Z6833,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2660 120),Z4210⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),Z5552,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R (R Z7381 u44 44) u108 108),Z2030,Z2030⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4668,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,(R Z5709 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5305,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6362,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2513 113),Z3733⟩,⟨⟨Z993,Z5433,Z993,Z993⟩,⟨(R Z1839 u44 44),Z6927,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2757 u56 56),Z4256⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4518,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R Z5590 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z446 65),Z5208,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1445 76),Z5736,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2335 45),(R (R Z7830 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6574 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2531 49),Z3813⟩,⟨⟨Z1019,Z5457,Z1019,Z1019⟩,⟨(R Z1868 u108 108),(R Z7000 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2785,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4379,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),Z5501,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1954,(R (R Z7130 u44 44) u108 108),Z1954,Z1954⟩,(R u120 Z2880 120)⟩,⟨⟨(R u65 Z227 65),(R Z4560 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R Z5626 u103 103),Z1348,Z1348⟩,⟨Z2187,(R (R Z7698 u44 44) u108 108),Z2187,Z2187⟩,(R Z3209 u125 125)⟩,⟨⟨(R u76 Z539 76),Z5233,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),(R Z5821 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3582⟩,⟨⟨Z925,Z5371,Z925,Z925⟩,⟨Z1759,Z6740,Z1759,Z1759⟩,(R u113 Z2603 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5532,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R (R Z7265 u44 44) u108 108),Z1975,Z1975⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z298 u78 78),(R Z4624 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1390,Z5675,Z1390,Z1390⟩,⟨(R Z2238 u108 108),Z7745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5266,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u80 Z2481 80),Z3672⟩,⟨⟨Z970,Z5418,Z970,Z970⟩,⟨(R Z1817 u103 103),Z6853,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2673 120),Z4220⟩⟩,⟨⟨⟨Z87,Z4480,Z87,Z87⟩,⟨(R u24 Z1202 24),(R Z5559 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u8 Z2037 8),(R Z7500 u64 64),(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z2999⟩,⟨⟨(R u8 Z354 8),Z4688,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1418,Z5715,Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R (R Z7798 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5317,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z6386,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2518 113),Z3756⟩,⟨⟨Z998,Z5437,Z998,Z998⟩,⟨Z1845,(R Z6958 u64 64),Z1845,Z1845⟩,Z2768,Z4266⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4524 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5598,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u14 Z465 14),Z5212,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1453 76),(R Z5753 u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u45 (R u14 Z2339 14) 45),Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5341,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6606,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨Z1029,(R Z5465 u103 103),Z1029,Z1029⟩,⟨(R u45 Z1873 45),(R (R Z7009 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2810 u56 56),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z5512,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1961,(R (R Z7152 u44 44) u108 108),Z1961,Z1961⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1355,Z5633,Z1355,Z1355⟩,⟨Z2209,Z7706,Z2209,Z2209⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z544 76),(R Z5239 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),Z5845,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3614⟩,⟨⟨Z930,Z5384,Z930,Z930⟩,⟨Z1763,Z6756,Z1763,Z1763⟩,(R u113 Z2613 113),Z4192⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1155 24),Z5536,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1994,(R (R Z7325 u44 44) u108 108),Z1994,Z1994⟩,Z2979⟩,⟨⟨(R u8 Z309 8),(R Z4631 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1404,(R Z5682 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2297 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3333⟩,⟨⟨(R u76 Z605 76),(R Z5285 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1554 29),Z6126,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2505 49),Z3680⟩,⟨⟨Z984,Z5422,Z984,Z984⟩,⟨Z1822,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1822,Z1822⟩,(R u113 Z2708 113),Z4226⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5567,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2048 8),(R (R Z7539 u44 44) u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5193,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u60 Z1426 60),Z5720,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨(R u80 Z758 80),Z5322,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6422 u44 44) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2522,Z3761⟩,⟨⟨(R u24 Z1002 24),(R Z5446 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1851,Z6982,Z1851,Z1851⟩,(R u120 Z2772 120),Z4280⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4530,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1304,Z5602,Z1304,Z1304⟩,⟨(R Z2157 u44 44),(R (R Z7614 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3158⟩,⟨⟨(R u76 Z488 76),Z5216,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1472 29),(R Z5763 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2360 109),Z3500⟩,⟨⟨Z883,Z5346,Z883,Z883⟩,⟨Z1735,(R (R Z6634 u44 44) u108 108),Z1735,Z1735⟩,(R u113 Z2555 113),Z3858⟩,⟨⟨(R Z1037 u88 88),Z5474,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z7016 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2820 120),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4402,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z5516,Z1128,Z1128⟩,⟨Z1967,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1967,Z1967⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z263 8),Z4600,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1359,Z5654,Z1359,Z1359⟩,⟨(R Z2214 u44 44),(R (R Z7712 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z548 76),Z5249,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),Z5990,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3619⟩,⟨⟨Z934,(R Z5391 u103 103),Z934,Z934⟩,⟨Z1788,Z6812,Z1788,Z1788⟩,(R u113 Z2617 113),Z4202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R Z5543 u103 103),Z1191,Z1191⟩,⟨Z2000,(R (R Z7355 u44 44) u108 108),Z2000,Z2000⟩,Z2991⟩,⟨⟨Z340,Z4654,Z340,Z340⟩,⟨Z1409,Z5693,Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R (R Z7769 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5293,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨Z989,Z5426,Z989,Z989⟩,⟨Z1830,Z6903,Z1830,Z1830⟩,(R u113 Z2720 113),Z4246⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4508,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5579,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u120 Z2073 120),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5200 u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1440,(R Z5727 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z7821 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5330,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1654 u88 88),Z6538,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2527 49),Z3769⟩,⟨⟨(R u24 Z1007 24),Z5452,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1863,Z6987,Z1863,Z1863⟩,(R u120 Z2776 120),Z4295⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4536,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨Z2171,(R Z7622 u64 64),Z2171,Z2171⟩,Z3183⟩,⟨⟨(R u76 Z500 76),Z5223,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R Z5789 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2382,Z3525⟩,⟨⟨Z906,Z5354,Z906,Z906⟩,⟨Z1750,Z6720,Z1750,Z1750⟩,Z2574,Z3866⟩,⟨⟨(R Z1041 u88 88),(R Z5481 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1936,Z1936⟩,(R u120 Z2867 120),Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4362,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1077 93),Z5492,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z7101,Z1948,Z1948⟩,(R u120 Z2874 120)⟩,⟨⟨(R u1 Z195 1),Z4555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,Z5619,Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z7692,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3206 u125 125)⟩,⟨⟨Z530,Z5228,Z530,Z530⟩,⟨(R u93 Z1490 93),Z5802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3570⟩,⟨⟨Z922,Z5366,Z922,Z922⟩,⟨Z1756,Z6735,Z1756,Z1756⟩,(R u49 Z2588 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),(R Z5524 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,Z7249,Z1972,Z1972⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4615,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1382,(R Z5672 u103 103),Z1382,Z1382⟩,⟨Z2235,(R (R Z7734 u44 44) u108 108),Z2235,Z2235⟩,(R u120 Z3305 120)⟩,⟨⟨Z557,(R Z5260 u103 103),Z557,Z557⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u80 Z2471 80),Z3651⟩,⟨⟨Z967,Z5403,Z967,Z967⟩,⟨(R Z1813 u103 103),Z6836,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2661 120),Z4211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),Z5553,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,Z7490,Z2032,Z2032⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4675,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,Z5710,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩,⟨⟨Z724,Z5313,Z724,Z724⟩,⟨(R u93 Z1590 93),Z6366,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2514 113),Z3735⟩,⟨⟨(R u24 Z994 24),Z5434,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1840 u44 44),(R (R Z6952 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u120 Z2762 120),Z4258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4520,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1278,Z5591,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z7582,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z452 65),Z5209,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1447 76),Z5738,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5335,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49),Z3817⟩,⟨⟨Z1023,Z5458,Z1023,Z1023⟩,⟨(R Z1869 u108 108),Z7001,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2787,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z5509,Z1091,Z1091⟩,⟨Z1956,(R (R Z7138 u44 44) u108 108),Z1956,Z1956⟩,(R u120 Z2883 120)⟩,⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z5627 u103 103),Z1350,Z1350⟩,⟨(R Z2188 u108 108),Z7699,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u76 Z541 76),Z5235,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5823 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2412 109),Z3589⟩,⟨⟨Z926,(R Z5374 u103 103),Z926,Z926⟩,⟨Z1760,(R (R Z6741 u44 44) u108 108),Z1760,Z1760⟩,(R u113 Z2604 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5533,Z1148,Z1148⟩,⟨Z1976,Z7269,Z1976,Z1976⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4626 u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1395,Z5678,Z1395,Z1395⟩,⟨(R Z2239 u108 108),(R Z7747 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5269 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1535 93),Z6102,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2482 u108 108),Z3675⟩,⟨⟨Z971,Z5419,Z971,Z971⟩,⟨Z1818,(R (R Z6856 u44 44) u108 108),Z1818,Z1818⟩,(R Z2678 u124 124),(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4483 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1203 24),(R Z5560 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2039 8),Z7516,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4702,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u60 Z1420 60),(R Z5717 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R (R Z7799 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5318,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6398 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2519 113),Z3758⟩,⟨⟨Z999,Z5438,Z999,Z999⟩,⟨Z1847,Z6963,Z1847,Z1847⟩,Z2769,Z4270⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4526,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5599,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z7606,Z2136,Z2136⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u14 Z476 14),Z5213,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u76 Z1456 76),Z5756,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5343,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z6614,Z1712,Z1712⟩,(R u113 Z2552 113),Z3825⟩,⟨⟨Z1031,Z5468,Z1031,Z1031⟩,⟨(R u45 Z1885 45),Z7010,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u127 (R u120 Z2815 120) 127),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4390 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),(R Z5513 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,(R (R Z7153 u44 44) u108 108),Z1963,Z1963⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R Z4591 u103 103),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1356,Z5638,Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z7707,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z545 76),Z5240,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5855,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2435,Z3615⟩,⟨⟨Z931,Z5385,Z931,Z931⟩,⟨Z1765,(R (R Z6799 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2614 113),Z4194⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4439 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),Z5537,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,Z7345,Z1996,Z1996⟩,Z2982⟩,⟨⟨(R u8 Z310 8),(R Z4643 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1406,(R Z5685 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2298 45),(R (R Z7751 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3335⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5286 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1555 29),Z6130,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2506 113),Z3682⟩,⟨⟨Z985,(R Z5423 u103 103),Z985,Z985⟩,⟨Z1824,Z6893,Z1824,Z1824⟩,(R u113 Z2713 113),Z4227⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5570,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2067,(R (R Z7546 u44 44) u108 108),Z2067,Z2067⟩,Z3041⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5194,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u60 Z1428 60),Z5723,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7818 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3455⟩,⟨⟨(R u80 Z759 80),Z5325,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1638 80),Z6426,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2523 49),Z3762⟩,⟨⟨Z1004,Z5447,Z1004,Z1004⟩,⟨Z1854,Z6983,Z1854,Z1854⟩,(R u120 Z2773 120),(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4531,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1307,Z5603,Z1307,Z1307⟩,⟨(R Z2159 u44 44),(R (R Z7615 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z489 76),Z5217,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),(R Z5766 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2361 109),Z3501⟩,⟨⟨Z894,Z5347,Z894,Z894⟩,⟨Z1736,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1736,Z1736⟩,(R u113 Z2556 113),Z3859⟩,⟨⟨(R Z1038 u88 88),Z5475,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z7017 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 (R u120 Z2822 120) 127),(R Z4338 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4403,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,Z5519,Z1138,Z1138⟩,⟨Z1968,Z7212,Z1968,Z1968⟩,(R u113 Z2933 113)⟩,⟨⟨(R u14 Z267 14),Z4602,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1368,Z5656,Z1368,Z1368⟩,⟨Z2229,(R (R Z7715 u44 44) u108 108),Z2229,Z2229⟩,(R u127 Z3294 127)⟩,⟨⟨Z550,Z5253,Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5994,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨⟨Z936,(R Z5392 u103 103),Z936,Z936⟩,⟨Z1789,Z6829,Z1789,Z1789⟩,Z2628,Z4203⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z5546,Z1193,Z1193⟩,⟨Z2001,(R (R Z7363 u44 44) u108 108),Z2001,Z2001⟩,Z2992⟩,⟨⟨Z343,Z4655,Z343,Z343⟩,⟨Z1410,Z5696,Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z7773,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5296,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z6146,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2510 113),Z3715⟩,⟨⟨(R u24 Z990 24),Z5429,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1831,Z6909,Z1831,Z1831⟩,(R Z2731 u125 125),Z4247⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4514,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5587,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7556 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3045⟩,⟨⟨Z406,Z5202,Z406,Z406⟩,⟨Z1441,(R Z5730 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5331,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6542 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2528 49),Z3793⟩,⟨⟨(R u24 Z1008 24),Z5454,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1865 u108 108),Z6993,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2777,Z4296⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4545,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1328,Z5612,Z1328,Z1328⟩,⟨Z2179,Z7688,Z2179,Z2179⟩,Z3195⟩,⟨⟨(R u76 Z501 76),Z5224,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R Z5790 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2383 45),Z3551⟩,⟨⟨Z907,Z5358,Z907,Z907⟩,⟨Z1751,Z6723,Z1751,Z1751⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨Z1042,(R Z5482 u103 103),Z1042,Z1042⟩,⟨Z1937,(R (R Z7061 u44 44) u108 108),Z1937,Z1937⟩,(R u120 Z2868 120),Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4364,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),Z5494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z7120,Z1949,Z1949⟩,(R u120 Z2877 120)⟩,⟨⟨(R u65 Z221 65),Z4556,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,Z5620,Z1342,Z1342⟩,⟨(R Z2185 u108 108),(R Z7696 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3207 u125 125)⟩,⟨⟨Z531,Z5229,Z531,Z531⟩,⟨(R u93 Z1491 93),Z5809,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2397 45),Z3572⟩,⟨⟨Z923,Z5367,Z923,Z923⟩,⟨Z1757,Z6737,Z1757,Z1757⟩,(R u49 Z2591 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4423,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),Z5527,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,(R (R Z7250 u44 44) u108 108),Z1973,Z1973⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z296 u72 72),Z4616,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z5673,Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u120 Z3310 120)⟩,⟨⟨Z564,Z5261,Z564,Z564⟩,⟨(R u93 Z1530 93),Z6062,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u80 Z2476 80),Z3656⟩,⟨⟨Z968,Z5406,Z968,Z968⟩,⟨(R Z1814 u103 103),(R (R Z6841 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2666 120),Z4216⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),Z5554,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2034 8),(R (R Z7494 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z2997⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4686,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1415,Z5711,Z1415,Z1415⟩,⟨(R u109 Z2317 109),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5315,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6374 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2515 113),Z3738⟩,⟨⟨(R u24 Z995 24),(R Z5435 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1843 u44 44),Z6954,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u120 Z2763 120),Z4260⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4521 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z455,Z5210,Z455,Z455⟩,⟨Z1450,Z5741,Z1450,Z1450⟩,⟨(R u45 Z2337 45),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5338,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6599 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2549 113),Z3820⟩,⟨⟨Z1024,Z5459,Z1024,Z1024⟩,⟨(R Z1870 u108 108),(R (R Z7002 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2806,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5510,Z1095,Z1095⟩,⟨Z1957,(R (R Z7145 u44 44) u108 108),Z1957,Z1957⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R u65 Z233 65),Z4572,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z5630 u103 103),Z1353,Z1353⟩,⟨Z2203,(R Z7704 u64 64),Z2203,Z2203⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z542 76),Z5236,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1500,(R Z5826 u103 103),Z1500,Z1500⟩,(R u127 (R u109 Z2420 109) 127),Z3596⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,⟨Z1761,Z6742,Z1761,Z1761⟩,(R u113 Z2605 113),Z3923⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1151 24),(R Z5534 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1983,(R (R Z7275 u44 44) u108 108),Z1983,Z1983⟩,Z2965⟩,⟨⟨Z300,(R Z4627 u103 103),Z300,Z300⟩,⟨Z1401,(R Z5680 u103 103),Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5272,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1552 u78 78),Z6114,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2500 49),Z3677⟩,⟨⟨Z979,Z5420,Z979,Z979⟩,⟨Z1819,(R Z6862 u64 64),Z1819,Z1819⟩,(R u49 Z2682 49),(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4486,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5561 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2043 8),(R (R Z7524 u44 44) u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u8 Z357 8),Z4703,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 Z1422 60),Z5718,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),(R (R Z7800 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩,⟨⟨(R Z750 u13 13),Z5320,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6414,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2520 113),Z3759⟩,⟨⟨(R u24 Z1000 24),Z5441,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1848,(R (R Z6964 u44 44) u108 108),Z1848,Z1848⟩,Z2770,Z4272⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4527,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z5600 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,(R (R Z7612 u44 44) u108 108),Z2145,Z2145⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u14 Z478 14),(R Z5214 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1461 u124 124),Z5759,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5344 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R Z6626 u64 64),Z1723,Z1723⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨Z1035,Z5471,Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z7011,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2817 120),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4391 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),Z5514,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1965,(R (R Z7154 u44 44) u108 108),Z1965,Z1965⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z4592 u103 103),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1357,Z5645,Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z7709,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z546 76),Z5242,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1504 29),Z5883,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨⟨Z932,Z5388,Z932,Z932⟩,⟨Z1770,Z6807,Z1770,Z1770⟩,(R u113 Z2615 113),Z4198⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4442,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z5540,Z1186,Z1186⟩,⟨Z1998,(R (R Z7346 u44 44) u108 108),Z1998,Z1998⟩,Z2989⟩,⟨⟨Z318,(R Z4644 u103 103),Z318,Z318⟩,⟨Z1407,Z5688,Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R (R Z7752 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3337⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5287 u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1556 29),Z6134,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2507 113),Z3684⟩,⟨⟨Z986,Z5424,Z986,Z986⟩,⟨Z1825,(R (R Z6894 u44 44) u108 108),Z1825,Z1825⟩,(R u113 Z2714 113),Z4231⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4506,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1212 24),Z5572,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 Z2068 120),(R (R Z7547 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5195,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u60 Z1431 60),(R Z5725 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2329,(R (R Z7819 u44 44) u108 108),Z2329,Z2329⟩,Z3456⟩,⟨⟨Z776,Z5328,Z776,Z776⟩,⟨(R u80 Z1644 80),(R (R Z6506 u44 44) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨Z1005,Z5448,Z1005,Z1005⟩,⟨Z1856,Z6984,Z1856,Z1856⟩,(R u120 Z2774 120),Z4288⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4534,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1321,Z5606,Z1321,Z1321⟩,⟨Z2161,(R (R Z7616 u44 44) u108 108),Z2161,Z2161⟩,(R Z3181 u64 64)⟩,⟨⟨Z495,Z5220,Z495,Z495⟩,⟨(R u29 Z1476 29),Z5772,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2363 109),Z3506⟩,⟨⟨Z904,Z5350,Z904,Z904⟩,⟨Z1737,(R (R (R Z6651 u44 44) u64 64) u108 108),Z1737,Z1737⟩,(R u113 Z2557 113),Z3860⟩,⟨⟨Z1039,Z5476,Z1039,Z1039⟩,⟨Z1924,(R (R Z7018 u44 44) u108 108),Z1924,Z1924⟩,(R u127 Z2828 127),(R Z4339 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4404,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5521,Z1140,Z1140⟩,⟨Z1969,Z7224,Z1969,Z1969⟩,(R u113 Z2934 113)⟩,⟨⟨Z283,Z4603,Z283,Z283⟩,⟨Z1369,Z5658,Z1369,Z1369⟩,⟨Z2230,(R (R Z7716 u44 44) u108 108),Z2230,Z2230⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z551,Z5256,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5998,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3633⟩,⟨⟨Z941,(R Z5395 u103 103),Z941,Z941⟩,⟨Z1799,Z6830,Z1799,Z1799⟩,(R u60 Z2648 60),Z4206⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),Z5549,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,(R (R Z7370 u44 44) u108 108),Z2002,Z2002⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z347 u72 72),Z4656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1411,Z5700,Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7776 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3352⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5298,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z6154,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2511 113),Z3716⟩,⟨⟨Z991,Z5431,Z991,Z991⟩,⟨Z1834,Z6912,Z1834,Z1834⟩,Z2734,Z4248⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4515,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5588,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u45 Z2084 45),(R Z7565 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u1 Z408 1),Z5203,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1442 76),Z5732,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3463⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5332 u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6566 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨Z1017,Z5455,Z1017,Z1017⟩,⟨(R Z1866 u108 108),(R (R Z6994 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2778,Z4306⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4546,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1329,Z5615,Z1329,Z1329⟩,⟨Z2180,Z7689,Z2180,Z2180⟩,Z3196⟩,⟨⟨Z505,Z5225,Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z5794 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2384 45),Z3553⟩,⟨⟨Z908,Z5363,Z908,Z908⟩,⟨Z1753,(R (R Z6724 u44 44) u108 108),Z1753,Z1753⟩,(R u49 Z2578 49),Z3873⟩,⟨⟨Z1065,(R Z5483 u103 103),Z1065,Z1065⟩,⟨Z1940,Z7082,Z1940,Z1940⟩,(R u120 Z2869 120),Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22886 ok22886)
