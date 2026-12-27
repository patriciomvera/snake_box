import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 963880284506996808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309039) (lf 7379517371482252951582) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 134152767569976) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 810737552788455440) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335497) (lf 7379481334988652527632) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 8265105209906579554348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507192090799)) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 8855337980866691924032) (lf 132505178546321) (lf 132505178546321)) (lf 1693418338862825560)) (node (node (lf 87421443301523) (lf 900827139401121836) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 7084333436405832597532) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509769) (lf 9002839851673342902292) (lf 123709622509769) (lf 123709622509769)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 123156242071648) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 963857189998084126) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 8560226106682844512324) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 878287699444989976) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 7379562399781945344016) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 7896071250339426730030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194345)) (node (node (lf 114358941237388) (lf 89620667662364) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593222676) (lf 8264961083723387158552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564237461) (lf 76974940848136) (lf 14564237461) (lf 14564237461)) (lf 1966304)) (node (node (lf 7895918115861830975622) (lf 900815593925050414) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 135250937036836) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 6420169578360718196752) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 819747499480105000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789388457)) (node (node (lf 11610988683) (lf 864774695634100248) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884133) (lf 6641530511643681980440) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 819754096549871668) (lf 16040648847) (lf 16040648847)) (lf 8389566579)) (node (node (lf 15944596496389) (lf 900806791725080606) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508519) (lf 1080947481775046680) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 90169080578056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3482023)) (node (node (lf 10330573028832560988180) (lf 900827139937992756) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516139) (lf 1080949680798302236) (lf 516139) (lf 516139)) (node (lf 1585320401457348696) (lf 118759604551736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7895918111459421437968) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 8264952087519248678956) (lf 44535120453701) (lf 44535120453701)) (lf 13429734148749317144620)) (node (node (lf 25840603750407) (lf 107212585271320) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971431) (lf 8264852997332330070040) (lf 131403384971431) (lf 131403384971431)) (node (lf 1974481) (lf 7896071254737473241142) (lf 1974481) (lf 1974481)) (lf 7986798679)) (node (node (lf 99516339626117) (lf 864783498371137576) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7084306414808068325404) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 134149814779916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178773)) (node (node (lf 972878684850651272) (lf 1008906378532118582) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 8855211861385427648542) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 134155988795496) (lf 1892515) (lf 1892515)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 122058542669966) (lf 109962102538312) (lf 122058542669966) (lf 122058542669966)) (node (lf 516143) (lf 819742001921966110) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 127556503011396) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 864780748316999696) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 6715425569931664982032) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 1008900882853265452) (lf 128106595147973) (lf 128106595147973)) (lf 16040911023)) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 8855220865286147522584) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 963875881695756352) (lf 1761491) (lf 1761491)) (lf 1693417238545760312)) (node (node (lf 100615985504407) (lf 963877534184423468) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542185) (lf 8855220867485170778140) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272217) (lf 118757322850326) (lf 15101272217) (lf 15101272217)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 131949717749827) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 7379472340983537303592) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 8560262142076933308496) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 878294296514854936) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 864770301614358544) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246156182241290) (lf 7896107279136445759534) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16175177937)) (node (node (lf 1543675923) (lf 756691603313459230) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 7896071238244798824472) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761350267028) (lf 82472499068936) (lf 118761350267028) (lf 118761350267028)) (lf 16107962560)) (node (node (lf 7896026205551422750854) (lf 1008901980485435427) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 8265006121918684200988) (lf 106115288703145) (lf 106115288703145)) (node (lf 778327) (lf 135251071254566) (lf 778327) (lf 778327)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7379400270195359711248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1876165) (lf 900812292772921384) (lf 1876165) (lf 1876165)) (lf 1049465172316979368)) (node (node (lf 10537279629) (lf 900827138058944536) (lf 10537279629) (lf 10537279629)) (node (lf 1062944631225090188) (lf 7895909108658213191704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855843971214) (lf 864790092823658548) (lf 130855843971214) (lf 130855843971214)) (lf 8389566517)) (node (node (lf 10182836931262867980292) (lf 1008895937332641822) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258007) (lf 6641539521041959993372) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 135249057988616) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 101715094462613) (lf 1008905279020490804) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 6715371534432717832222) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 108864805060676) (lf 15101321433) (lf 15101321433)) (lf 3440955))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174537) (lf 6715371526736136437776) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 7379517379178834346028) (lf 48933703852103) (lf 48933703852103)) (lf 16175177957)) (node (node (lf 9731956875) (lf 756694358065217564) (lf 9731956875) (lf 9731956875)) (node (lf 1071952929991475342) (lf 7895963151853741735960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027399313) (lf 7896107283534492270646) (lf 14027399313) (lf 14027399313)) (lf 135805928128694)) (node (node (lf 6641530511650192507012) (lf 1008898686447255592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 756690507627036700) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1163278) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 1279072875734867980) (lf 107214598537270) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8389107741) (lf 7379481342685233922078) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 1008923970718318659) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 8855301933377975222302) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 135256305746036) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379382255801213173892) (lf 963849490866397200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 8264952072126085890064) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (lf 62129856913489)) (node (node (lf 1224988445433233416) (lf 963859940924637212) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 7379508360984463310872) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 7379508363183486566428) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 135249997512726) (lf 761939) (lf 761939)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (lf 7047274537)) (node (node (lf 24740957888517) (lf 783709902542848024) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068316684945203691532) (lf 8265105194513416765456) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15839396036) (lf 8855401021365870575662) (lf 15839396036) (lf 15839396036)) (lf 7986896947)) (node (node (lf 12013707411) (lf 810737553727979550) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 101164197019656) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 48929945346069) (lf 95668451377198) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992488) (lf 8265042150715703230492) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843423) (lf 1704016) (lf 1843423) (lf 1843423)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 702640715028725776) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 6715398563727063498796) (lf 14430052551) (lf 14430052551)) (lf 16040960235)) (node (node (lf 11610988677) (lf 1008895936929988632) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 6198817661073102192664) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 900818889842688052) (lf 62128917192777) (lf 62128917192777)) (lf 134706416615604)) (node (node (lf 99516339626131) (lf 86869740642334) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7895918118056491204636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 8560262102494514708488) (lf 135804250415255) (lf 135804250415255)) (lf 3326221)) (node (node (lf 101715094446217) (lf 107214464319540) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 756691607138664478) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 114362497499206) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 878285499884830736) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 6641602564839673528336) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152620)) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 6641602569237720039448) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8265105215404137693238) (lf 15101206729) (lf 15101206729)) (lf 7986913385)) (node (node (lf 30238650343447) (lf 107213659013160) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7084324429206577840156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 101164599672846) (lf 5973401625) (lf 5973401625)) (lf 3490073)) (node (node (lf 12617752724) (lf 1008911876090257472) (lf 12617752724) (lf 12617752724)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 9076770951952484466724) (lf 7047258149) (lf 7047258149)) (lf 3342667)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 117658683932758) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8855337962174994251806) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 9076897063737167347768) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7379454317793767399556) (lf 79173159247888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7181033515) (lf 7896026197850478526480) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013001) (lf 7896026214343152943150) (lf 119311039013001) (lf 119311039013001)) (lf 1657386792662138960)) (node (node (lf 79724190736521) (lf 1008892084880957468) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 810731504132325400) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 8855446079352376918102) (lf 14564352149) (lf 14564352149)) (lf 210014640521278)) (node (node (lf 118208171532423) (lf 107213927448620) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 810733703155580956) (lf 4362543129) (lf 4362543129)) (node (lf 1818834) (lf 101166076067876) (lf 1818834) (lf 1818834)) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 8264825971336519286800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 8264952085320225423400) (lf 1728707) (lf 1728707)) (lf 7047028777)) (node (node (lf 86321394720907) (lf 878300893584719896) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856010252) (lf 5829873772398985314328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129756332327052) (lf 7084369478396991160372) (lf 129756332327052) (lf 129756332327052)) (lf 16577880275)) (node (node (lf 945853788350218387) (lf 819741998096760862) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 8265105198911463276568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 118756383326216) (lf 65426781003799) (lf 65426781003799)) (lf 3326211)) (node (node (lf 48929945329673) (lf 864790095440904244) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 8855401011470265925660) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1949806) (lf 1826975) (lf 1826975)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 6641539514444890226704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 783720901484331052) (lf 15503909063) (lf 15503909063)) (lf 68726792478765)) (node (node (lf 17043571204107) (lf 1080947480969371672) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 6715326495137909162008) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756680) (lf 8855446060660679245876) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974935)) (node (node (lf 99516339658901) (lf 810740302842593320) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 6346436651858344083484) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1146892) (lf 135804116066455) (lf 135804116066455)) (lf 3408145)) (node (node (lf 828746454143238280) (lf 963870381587324982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 7084324430306089467934) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 127557308317776) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 711647910458277904) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786378440740) (lf 8855211853688846254096) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57730333745221) (lf 864785694777147436) (lf 57730333745221) (lf 57730333745221)) (lf 7449960495)) (node (node (lf 10671480971) (lf 810737553593761820) (lf 10671480971) (lf 10671480971)) (node (lf 7717969971) (lf 8264916047727113371672) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 1008906380411404342) (lf 15101206673) (lf 15101206673)) (lf 7852597337)) (node (node (lf 47830836371475) (lf 878300894926897196) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 8855211860285916020764) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973286937) (lf 101165002326036) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 1288063580368977934) (lf 105564056027200) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592311) (lf 8264952079822667284510) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 114361557975096) (lf 6778560549) (lf 6778560549)) (lf 3277139))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 104464276177038) (lf 1008916274136809507) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 135252279214136) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454789) (lf 878300893047848976) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 7895990169053459496976) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 8855401020266358947884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16175194343)) (node (node (lf 11745353871) (lf 864776894657355804) (lf 11745353871) (lf 11745353871)) (node (lf 12282388627) (lf 7379481339386699038744) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 900825486912454720) (lf 132506252353681) (lf 132506252353681)) (lf 1693418338862825528)) (node (node (lf 100615582834835) (lf 963864884028997667) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 7379481341585722294300) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 1228822) (lf 123709622509721) (lf 123709622509721)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 123153624596547) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028280) (lf 8855446048566051340318) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577847527) (lf 8560262135479863541828) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 734173610880778264) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 8265006131814288850990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194321)) (node (node (lf 114358941237384) (lf 85770229014556) (lf 114358941237384) (lf 114358941237384)) (node (lf 101716973740197) (lf 8855256894083166552088) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449493) (lf 78074452492296) (lf 16443449493) (lf 16443449493)) (lf 1966272)) (node (node (lf 7896026205551489900690) (lf 963865983540641827) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719529) (lf 819740902410338332) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 1359910) (lf 6510338135) (lf 6510338135)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 6641530507245635469328) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646789) (lf 864783495753891880) (lf 1646789) (lf 1646789)) (lf 132506789159081)) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 6715317487938654404632) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845455) (lf 7379562419573154644020) (lf 16040845455) (lf 16040845455)) (lf 7852679221)) (node (node (lf 29139004497941) (lf 900827138461597726) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 6198817663272125448220) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511405016791359471638) (lf 107761266884616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3514795)) (node (node (lf 10330573028832560988168) (lf 963869287243235380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 6346436652957855711262) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 127555697705016) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 8264852992934283558928) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 8855247897879028072492) (lf 48933166964805) (lf 48933166964805)) (lf 16175177963)) (node (node (lf 9961448974183116652550) (lf 734173611149213724) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 8855148807692109463576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 8265006136212335362102) (lf 1712273) (lf 1712273)) (lf 7986667575)) (node (node (lf 10537312389) (lf 963862690173468712) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 7379454319987958022172) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 135249326424076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077)) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 774706005648179230) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 135255768875116) (lf 1990891) (lf 1990891)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 999903581552427150) (lf 109959484866627) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516127) (lf 7379562407478526738462) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 127556637229126) (lf 1892455) (lf 1892455))) (node (node (lf 110512261177481) (lf 900799095143424016) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962468488) (lf 7084360451406527102992) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 7084360467899201519662) (lf 110514274869385) (lf 110514274869385)) (lf 1080995317913796782)) (node (node (lf 44531361898509) (lf 900805692213452828) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 783709906368053272) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 1008911877969543232) (lf 1990867) (lf 1990867)) (lf 1711436585663037532)) (node (node (lf 118208171548823) (lf 1008900880973791267) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 783712105391308828) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564270233) (lf 135249997512726) (lf 14564270233) (lf 14564270233)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 5756068777307456864272) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 8264916056523206393896) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 9076770976141740277840) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 774708756306296856) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 7896107262643771342864) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906513093) (lf 8265042160611307880494) (lf 15906513093) (lf 15906513093)) (lf 16175145169)) (node (node (lf 3422724115) (lf 774708756708950046) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 8265006119719660945432) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915823764) (lf 90169080578056) (lf 134154915823764) (lf 134154915823764)) (lf 3162371)) (node (node (lf 1253401) (lf 1008901984982138926) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8855301932278463594524) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 1507384) (lf 6376054815) (lf 6376054815)) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 100617059377319) (lf 7895909104260166680592) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613957) (lf 8265105207707556298792) (lf 1613957) (lf 1613957)) (lf 1080992019110232232)) (node (node (lf 11611021453) (lf 963853888912646168) (lf 11611021453) (lf 11611021453)) (node (lf 1062952877763674252) (lf 8264843990133075312664) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783577230) (lf 7896107282434980642868) (lf 130856783577230) (lf 130856783577230)) (lf 7852564533)) (node (node (lf 86321931657363) (lf 1008893184392585246) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 7969822176946659196936) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 101715094462601) (lf 1008913530995081268) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 7084306415907579953182) (lf 1548459) (lf 1548459)) (node (lf 15101272273) (lf 114362363281476) (lf 15101272273) (lf 15101272273)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 7895963147455695224848) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7896026213243641315372) (lf 57729796874311) (lf 57729796874311)) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 774704900767768604) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 8264898033328603856920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 8265042165009354391606) (lf 16175079633) (lf 16175079633)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 6420241642551826022428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 101164599672846) (lf 6510288983) (lf 6510288983)) (lf 3375385)) (node (node (lf 10478164998020038557708) (lf 900825483422752832) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 134151425392676) (lf 1990819) (lf 1990819)) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 864777998195752990) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 7969930289725995352120) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 1008885487810928656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251147) (lf 8855247882485865283600) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906181) (lf 810743598760230958) (lf 128107668906181) (lf 128107668906181)) (lf 62129722695761)) (node (node (lf 1225023080250851340) (lf 963856087936163868) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638464533) (lf 7896017195049270280216) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 963880279742267464) (lf 16309182611) (lf 16309182611)) (lf 14020088509751603462204)) (node (node (lf 118208171532435) (lf 1080971124496269356) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 7896017197248293535772) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 9076770944255903072278) (lf 778323) (lf 778323)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 7084234350616960499728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 783718702461075496) (lf 680003) (lf 680003)) (lf 7584161865)) (node (node (lf 9887652990688889487364) (lf 810731499300347928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532865973856059428) (lf 8855401004873196158992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13960249484) (lf 963865986091106350) (lf 13960249484) (lf 13960249484)) (lf 16577896691)) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8265042148516679974936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 107761266884616) (lf 48934106587159) (lf 48934106587159)) (lf 3227907)) (node (node (lf 31337759301641) (lf 95665833664558) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 8855337961075482624028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321375) (lf 1769560) (lf 15101321375) (lf 15101321375)) (lf 3326259))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 6198817656675055681552) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 7084333445201925619756) (lf 15503794375) (lf 15503794375)) (lf 130857723322538)) (node (node (lf 11611119757) (lf 1008889885857701912) (lf 11611119757) (lf 11611119757)) (node (lf 25841409253391) (lf 6346391613663047041048) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 8265105214304626065460) (lf 53331750363153) (lf 53331750363153)) (lf 2023543)) (node (node (lf 10537312403) (lf 107212987924510) (lf 10537312403) (lf 10537312403)) (node (lf 93696104703966975552176150) (lf 8264852999531353325596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 78074720927756) (lf 118211661586583) (lf 118211661586583)) (lf 3162383)) (node (node (lf 119307280490633) (lf 864791188510081078) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466222563498) (lf 6420241643651337650206) (lf 104466222563498) (lf 104466222563498)) (node (lf 1925349) (lf 118760544075846) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 79791760605869319544422404) (lf 734172510832263184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7084324422609508073488) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7896071249239915102252) (lf 48933703852101) (lf 48933703852101)) (lf 1957999)) (node (node (lf 10671497359) (lf 783712101566103580) (lf 10671497359) (lf 10671497359)) (node (lf 3691421747) (lf 7084324427007554584600) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 8855401025763917086774) (lf 16174948553) (lf 16174948553)) (lf 7986913369)) (node (node (lf 47830836387863) (lf 783720904101576748) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7379472334386467536924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 127552879132686) (lf 6510288969) (lf 6510288969)) (lf 3375389)) (node (node (lf 12617752716) (lf 1008913531800387648) (lf 12617752716) (lf 12617752716)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 101166210285606) (lf 7852630117) (lf 7852630117)) (lf 3211601)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 117656066375747) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 900806795214782494) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 7674737355146901635140) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 107212048400400) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 8264961079325340647440) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792527921232)) (node (node (lf 79724123619464) (lf 1008913529384468508) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 7084369463003828371480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14161584277) (lf 1008923972597448790) (lf 14161584277) (lf 14161584277)) (lf 210014103650366)) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 7084369465202851627036) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 114360215797796) (lf 8389402717) (lf 8389402717)) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 684626316519211024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 810740300225347624) (lf 1613893) (lf 1613893)) (lf 108807456308923179341512744)) (node (node (lf 9731940491) (lf 819738698689306648) (lf 9731940491) (lf 9731940491)) (node (lf 95119232770189) (lf 6198808653873847435288) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 7896026217641687826484) (lf 14027382927) (lf 14027382927)) (lf 16577880243)) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 127552476479496) (lf 65426780905495) (lf 65426780905495)) (lf 3375365)) (node (node (lf 48932092846101) (lf 864790088998453300) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 963856090486456348) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 1998964) (lf 1843297) (lf 1843297)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 6715326490739862650896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 7084360466799689891884) (lf 14430036103) (lf 14430036103)) (lf 68727060930661)) (node (node (lf 17043571204103) (lf 1080971123154092056) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142112669538808283150) (lf 7084261376612771282968) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271053890756624) (lf 1008905280899776564) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 974903)) (node (node (lf 10537345173) (lf 878300894658461736) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669491) (lf 6420223628153316507676) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 101164465455116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297)) (node (node (lf 972861642219094152) (lf 963877534855512118) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 127557845188696) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 756694357259911184) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940896786378440712) (lf 774698309066784784) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 7896107278036934131756) (lf 57729259970569) (lf 57729259970569)) (lf 7449927727)) (node (node (lf 11745222795) (lf 878300893853155356) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 774702707113295896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948497) (lf 1080963974449463350) (lf 16174948497) (lf 16174948497)) (lf 7852597305)) (node (node (lf 47830836371463) (lf 819749701120606252) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813353) (lf 774704906136551452) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 108861583835156) (lf 15101272279) (lf 15101272279)) (lf 3490077)) (node (node (lf 1288081172555022350) (lf 105561438314560) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592303) (lf 8855247890182446678046) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 118759604551736) (lf 15906709733) (lf 15906709733)) (lf 3359063))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122056462221454) (lf 1008916274136809539) (lf 122056462221454) (lf 122056462221454)) (node (lf 516151) (lf 8264961087021922041886) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 108864805060676) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 819734300642795536) (lf 110511187370117) (lf 110511187370117)) (node (lf 828755251310133384) (lf 8264925050528321617936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 963864886579478572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507192058031)) (node (node (lf 6420178585566483398790) (lf 864780749122306076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 7895990173451506008088) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (lf 1693418338862694456)) (node (node (lf 118207768879251) (lf 963864889196724268) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655849) (lf 7895990175650529263644) (lf 3825655849) (lf 3825655849)) (node (lf 119311441666201) (lf 101165136543766) (lf 119311441666201) (lf 119311441666201)) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 123158389555296) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223011896) (lf 1008893186271871006) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911047) (lf 7969930297422576746566) (lf 16040911047) (lf 16040911047))) (node (node (lf 93468018966667) (lf 711652308504789016) (lf 93468018966667) (lf 93468018966667)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 8855301942174068244526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175177961)) (node (node (lf 114358941221000) (lf 107212853706780) (lf 114358941221000) (lf 114358941221000)) (node (lf 101716973740181) (lf 819738703387082776) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 78074452492296) (lf 16443285653) (lf 16443285653)) (lf 1835200)) (node (node (lf 7896026202252887867526) (lf 963865988708352046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 7379562406379015110684) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 101166210285606) (lf 794719) (lf 794719)) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 6715317483540607893520) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 7896107275837910876200) (lf 13490495621) (lf 13490495621)) (lf 1080992019110461640)) (node (node (lf 9731940485) (lf 864774695835664408) (lf 9731940485) (lf 9731940485)) (node (lf 846771849111306380) (lf 7084252369413516525592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783577286) (lf 7896071253637961613364) (lf 130856783577286) (lf 130856783577286)) (lf 68727329415221)) (node (node (lf 29139004465157) (lf 963859941058854942) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 6346391615862070296604) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 108860778528776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3547567)) (node (node (lf 10330573028832560971784) (lf 963869282075697204) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1414164371881738282) (lf 6420223629252828135454) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585320401457315920) (lf 134152767569976) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 8855148803294062952464) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 810742499248603180) (lf 57729259987013) (lf 57729259987013)) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 711654507528044572) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 711652312329994264) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 8855301946572114755638) (lf 15101206729) (lf 15101206729)) (lf 135805928259798)) (node (node (lf 12147990677) (lf 963862685005930536) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669463) (lf 7895963154052764991516) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 82472901722126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 1279055281468375052) (lf 1080963977066709046) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 6641611579735509680158) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 109964250021960) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 118761215164496) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261243017) (lf 900827137522073616) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962452104) (lf 7379508356586416799760) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (lf 1974385)) (node (node (lf 44531361898505) (lf 900827138327379996) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 6715425574329711493144) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 1080969472007602240) (lf 1728659) (lf 1728659)) (lf 1711436585663037500)) (node (node (lf 100615582834823) (lf 1008900885470511148) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 6715425576528734748700) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 91269531746326) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 5829855753602429288464) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 774711503206318120) (lf 565315) (lf 565315)) (lf 15503777959)) (node (node (lf 15944059559941) (lf 878296495538143256) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723173) (lf 8265042144118633463824) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027366541) (lf 900815591307804718) (lf 14027366541) (lf 14027366541)) (lf 1085498367919587536)) (node (node (lf 3422740499) (lf 878296495940796446) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 8855301930079440338968) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154513055892) (lf 91268592222216) (lf 134154513055892) (lf 134154513055892)) (lf 3187075)) (node (node (lf 13745439023113) (lf 1008901980485607470) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 864776898684125212) (lf 101716973658265) (lf 101716973658265)) (node (lf 778271) (lf 1605700) (lf 778271) (lf 778271)) (lf 3457327))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 96218610196615) (lf 8264843985735028801552) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 963862687556223016) (lf 1630279) (lf 1630279)) (lf 1080992018976014504)) (node (node (lf 95118293049477) (lf 963853888912908312) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8855139800492854706200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783495310) (lf 8265042163909842763828) (lf 130856783495310) (lf 130856783495310)) (lf 68727329300533)) (node (node (lf 99516071190675) (lf 1080971123556745246) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 7084261378811794538524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (lf 3326217)) (node (node (lf 119307280507017) (lf 1080962877555081268) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 7379454321087469649950) (lf 1564851) (lf 1564851)) (node (lf 123709958062288) (lf 118760409858116) (lf 123709958062288) (lf 123709958062288)) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 98966985793588) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 8264898028930557345808) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8264961094718503436332) (lf 44535120453641) (lf 44535120453641)) (lf 16175177901)) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 756688308603781144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 8855337975369133785142) (lf 15101206673) (lf 15101206673)) (lf 135805122822326)) (node (node (lf 17044108140563) (lf 1080956280485314600) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 6641602571436743295004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 114358739402766) (lf 53332287348761) (lf 53332287348761)) (lf 3408153)) (node (node (lf 103914386137229) (lf 963875884313002048) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 8264925058224903012382) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 135250937036836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 8560226100085774745656) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454317793297612932) (lf 1008885487811190800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181017131) (lf 810727106085814288) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662171752)) (node (node (lf 1225023080250851336) (lf 963877533110681628) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352197) (lf 1008916276016054344) (lf 14564352197) (lf 14564352197)) (lf 210014640652382)) (node (node (lf 118209782145171) (lf 94566321848355) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953443865) (lf 8264952078723155656732) (lf 35737953443865) (lf 35737953443865)) (node (lf 1558297154291384394) (lf 91270471270436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 7379382255796850196496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (lf 7584161833)) (node (node (lf 9887652997286160605194) (lf 810737553325326360) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532857727317475340) (lf 963849493416689680) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15839395980) (lf 8855446057362144362542) (lf 15839395980) (lf 15839395980)) (lf 16443662547)) (node (node (lf 12013723795) (lf 878300893987373086) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8855337958876459368472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 108860778528776) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 48929945346057) (lf 107214061666350) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495894168) (lf 900805695703154716) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827031) (lf 1900648) (lf 1827031) (lf 1827031)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 6346391609265000529936) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512007) (lf 7895990184446622285868) (lf 13490512007) (lf 13490512007)) (lf 1941613)) (node (node (lf 6346382602072256233604) (lf 1008913529116033048) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 6420178589958019465240) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 8855401024664405458996) (lf 62127843385361) (lf 62127843385361)) (lf 974963)) (node (node (lf 12147925139) (lf 774711505823563816) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 8855148809891132719132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 90169349013516) (lf 135804116164759) (lf 135804116164759)) (lf 3244303)) (node (node (lf 119309428007061) (lf 900827140072210486) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 6641602572536254922782) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 127556637229126) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 79791760605869320014209030) (lf 702640711203520528) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 7895981161854204739600) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 8265006130714777223212) (lf 57729796874309) (lf 57729796874309)) (lf 7584211047)) (node (node (lf 11745239183) (lf 878297595318222876) (lf 11745239183) (lf 11745239183)) (node (lf 3557187603) (lf 7379472332187444281368) (lf 3557187603) (lf 3557187603)) (node (lf 14027399313) (lf 963870384137617462) (lf 14027399313) (lf 14027399313)) (lf 7986913337)) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 7895981168451274506268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 135249460641806) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 103364630315148) (lf 1080969474624847936) (lf 103364630315148) (lf 103364630315148)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 117660831416406) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 8265105202209998159902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 7969885260326791331908) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 734172511369134104) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 8855256889685120040976) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 819750798014988334) (lf 128107668906121) (lf 128107668906121)) (lf 132507192107241)) (node (node (lf 936828446616682632) (lf 1080953531236483100) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 7379517368183718068248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443400341) (lf 1080981566635507798) (lf 16443400341) (lf 16443400341)) (lf 1720439936224313406)) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 7379517370382741323804) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 118758262374436) (lf 6510321693) (lf 6510321693)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 5829873768000938803216) (lf 1368103) (lf 1368103)) (node (lf 1459221259681833026) (lf 7379517376979811090472) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 132506789404873)) (node (node (lf 95118293049483) (lf 819744752580083736) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 6346382606463792283672) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730767) (lf 8264961099116549947444) (lf 16040730767) (lf 16040730767)) (lf 1108019665060905138)) (node (node (lf 15944596496403) (lf 864777994370547742) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 963853891463200792) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 134149546344456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479)) (node (node (lf 10330428896601853558792) (lf 900818886352863267) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 8855446047466539712540) (lf 499755) (lf 499755)) (node (lf 53332555800657) (lf 2015350) (lf 53332555800657) (lf 53332555800657)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7084261372214724771856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930605)) (node (node (lf 25840603766799) (lf 89620399226904) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852390) (lf 7379409281792660979736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712329) (lf 1080962874937835572) (lf 1712329) (lf 1712329)) (lf 7986667575)) (node (node (lf 10268876933) (lf 819747502097350696) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 6641584557038233780252) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 114358605185036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490065)) (node (node (lf 972878684850667668) (lf 1008906378532012067) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389140541) (lf 7895981169550786134046) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 134154915053656) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 774708755769425936) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378424328) (lf 6715398548333900709904) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333810761) (lf 8265042159511796252716) (lf 57730333810761) (lf 57730333810761)) (lf 13503521126143666995246)) (node (node (lf 96217938911367) (lf 819744752848519196) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 6641611576436974796824) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 7896107289032050409536) (lf 132506252353737) (lf 132506252353737)) (lf 7852466233)) (node (node (lf 47832447049751) (lf 878301994438541356) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 6641611578635998052380) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 118757188632596) (lf 14564384969) (lf 14564384969)) (lf 3522845)) (node (node (lf 1288081174635470870) (lf 963880277192015907) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 810734802667208734) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645)) (lf 3408215))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 122058542669974) (lf 1008916280780783688) (lf 122058542669974) (lf 122058542669974)) (node (lf 4228243487) (lf 8855256897381701435422) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 118760409858116) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001391241) (lf 819744752043212816) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468516) (lf 783705508321542160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 8855446056262632734764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16175194287)) (node (node (lf 1187857) (lf 864776894858919964) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 8264925054926368129048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512451469747699730) (lf 8855401031261475225664) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1693418338057388088)) (node (node (lf 87421443301511) (lf 963864884029186092) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 8264925057125391384604) (lf 3825655833) (lf 3825655833)) (node (lf 15101272265) (lf 108861718052886) (lf 15101272265) (lf 15101272265)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 131952335093872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 1080950780309930014) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 8560262136579375169606) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 756694357796782104) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8855301925681393827856) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 864786794288775214) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057856721)) (node (node (lf 1204243) (lf 756694358199435294) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 7379562404179991855128) (lf 103916265447589) (lf 103916265447589)) (node (lf 134154915823812) (lf 81372987424776) (lf 134154915823812) (lf 134154915823812)) (lf 16107962560)) (node (node (lf 7896026205551489900678) (lf 963865983540813870) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107875993) (lf 7896071240443822080028) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510338079) (lf 127554489745446) (lf 6510338079) (lf 6510338079)) (lf 3506477))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495621) (lf 8265042157312772997160) (lf 13490495621) (lf 13490495621)) (lf 1080992019110461608)) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 7379400274593406222360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122059750949006) (lf 8855301945472603127860) (lf 122059750949006) (lf 122059750949006)) (lf 8389566565)) (node (node (lf 10182836929063844724740) (lf 963857187447791646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633258023) (lf 6420178592157042720796) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 127552476479496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3383707)) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 6641584558137745408030) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 135252279214136) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 711647914283483152) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 7084369473998944649260) (lf 40136939708425) (lf 40136939708425)) (lf 15906726061)) (node (node (lf 96216999387275) (lf 878288799225069596) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 7379454317788934766616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948553) (lf 864791192335286326) (lf 16174948553) (lf 16174948553)) (lf 135805928259766)) (node (node (lf 12147925125) (lf 963877533915988008) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 8264898035527627112476) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 90169483231246) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 1279072875734867988) (lf 100066497888310) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8389107757) (lf 7084333437505344225310) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 1008923970718318627) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 135255500439656) (lf 7047274535) (lf 7047274535))) (node (node (lf 6198790635083801870468) (lf 963849490866135056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 7896017190651223769104) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 7896017207143898185774) (lf 119310502125705) (lf 119310502125705)) (lf 62129856946257)) (node (node (lf 44531361882121) (lf 963856087935901724) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (lf 1711436585662906428)) (node (node (lf 118209782161559) (lf 1008900880973979692) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 7084360458003596869660) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 101165136543766) (lf 778333) (lf 778333)) (lf 3260709))) (node (node (node (lf 78582687194285503361908741) (lf 3211625) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7084333443002902364200) (lf 581699) (lf 581699)) (lf 1908841)) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 900799098633388048) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906414733) (lf 8265105211006091182126) (lf 15906414733) (lf 15906414733)) (lf 7986913395)) (node (node (lf 10134659219) (lf 783715955963707422) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 864774699660869656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154915709076) (lf 1114120) (lf 134154915709076) (lf 134154915709076)) (lf 3195139)) (node (node (lf 31337759301653) (lf 1008913530592428078) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288604825) (lf 7896107269240841109532) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321431) (lf 1622086) (lf 15101321431) (lf 15101321431)) (lf 3506479))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 8855139796094808195088) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 1008898683830009896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976939)) (node (node (lf 10537246853) (lf 1008889885857439768) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763625100) (lf 702645113075236888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 8855337974269622157364) (lf 1712209) (lf 1712209)) (lf 16443662517)) (node (node (lf 10268876947) (lf 89620801880094) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 7379409283991684235292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 7969930263337716285448) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 119309428007063) (lf 98966986260532) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 8264898036627138740254) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 127556503011396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 734170311808974864) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 756683910557270032) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 819749698503360556) (lf 57730333745223) (lf 57730333745223)) (lf 15906676909)) (node (node (lf 9731956871) (lf 878296495806578716) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6420241640352802766872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 900819989354315830) (lf 16174948497) (lf 16174948497)) (lf 1112522164304265398)) (node (node (lf 17044108140551) (lf 92369916493864) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925142) (lf 6715389547731715719196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 91268994875406) (lf 5973401673) (lf 5973401673)) (lf 3424537)) (node (node (lf 10537304204) (lf 963875879145463872) (lf 10537304204) (lf 10537304204)) (node (lf 12953559197) (lf 783713204902936606) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 7969822192339821985828) (lf 7047258181) (lf 7047258181)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 117656066375715) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 8560262128882793775160) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399558) (lf 89619862355984) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154468875) (lf 7379517363785671557136) (lf 3154468875) (lf 3154468875)) (node (lf 128107668971721) (lf 7379517380278345973806) (lf 128107668971721) (lf 128107668971721)) (lf 1657386792662171728)) (node (node (lf 1225023080250834952) (lf 1008895937198424092) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864341) (lf 8855247886883911794712) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443449555) (lf 1080973870054113352) (lf 16443449555) (lf 16443449555)) (lf 210014640652350)) (node (node (lf 100615985488007) (lf 94568939749420) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 8855247889082935050268) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 1343524) (lf 1827027) (lf 1827027)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 7895891089861657165840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 7379508369780556333096) (lf 1630403) (lf 1630403)) (lf 62129453998121)) (node (node (lf 9887652997286160605188) (lf 810731500307120152) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068532865973856059404) (lf 1008885489690476560) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15839297676) (lf 1008901982364893230) (lf 15839297676) (lf 15839297676)) (lf 16443662515)) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 900803496679899160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 114358336749576) (lf 65426915254295) (lf 65426915254295)) (lf 3293443)) (node (node (lf 48932092846103) (lf 819754099167117364) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 8265105201110486532124) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 1933420) (lf 14967038111) (lf 14967038111)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 6420178585559972954128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 8264925065921484406828) (lf 127008023060679) (lf 127008023060679)) (lf 68727060930667)) (node (node (lf 1171471) (lf 1080947480969109528) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 6641539518842936737816) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 963869284625989684) (lf 62128917192721) (lf 62128917192721)) (lf 974951)) (node (node (lf 86321931657349) (lf 783718705078321192) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 711654511353249820) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 91268860657676) (lf 135804653068439) (lf 135804653068439)) (lf 3375377)) (node (node (lf 119309428007049) (lf 963870386754863158) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 6715389548831227346974) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 134153707094086) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 79791760605869320014209028) (lf 878287698908119056) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10920724715757726105608) (lf 8264916043329066860560) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 8855301941074556616748) (lf 44535120437257) (lf 44535120437257)) (lf 7584210991)) (node (node (lf 96217938911371) (lf 810733698323603484) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717953587) (lf 7895981166252251250712) (lf 7717953587) (lf 7717953587)) (node (lf 16175079633) (lf 8855446061760190873654) (lf 16175079633) (lf 16175079633)) (lf 7986683961)) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 1212436) (lf 6510288921) (lf 6510288921)) (lf 3440925)) (node (node (lf 1302559) (lf 105561438289955) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 135251071254566) (lf 7852564517) (lf 7852564517)) (lf 3162451)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 123153624596515) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855401012569777553438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 8560181070686570725444) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 702645109250031640) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 819734305340571664) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 7379562416274619760686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175194349)) (node (node (lf 936828446616682632) (lf 1080949679992627228) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 7896026202248525037592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449541) (lf 1080987064193646688) (lf 16443449541) (lf 16443449541)) (lf 16175079617)) (node (node (lf 6715326495144419672198) (lf 878301994572759086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 7896026204447548293148) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369885) (lf 127554355527716) (lf 8389369885) (lf 8389369885)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 6346382602065745772560) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 8264961092519480180776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789404841)) (node (node (lf 10537246859) (lf 819738699561877528) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125901) (lf 6420169582758764707864) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 8855256909476329340980) (lf 14966907023) (lf 14966907023)) (lf 2007157)) (node (node (lf 29139004465171) (lf 900809546275553310) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 1008889887736987672) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 135249057988616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3449251)) (node (node (lf 10330573011789929414664) (lf 900818892459933748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516147) (lf 1008892086760243228) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 114361557975096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7379409277394614468624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7896017206044386557996) (lf 1646665) (lf 1646665)) (lf 68726792429613)) (node (node (lf 25840603750411) (lf 83571205759000) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852366) (lf 7895918115857467949080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843409) (lf 7379562420672666271798) (lf 1843409) (lf 1843409)) (lf 7986896983)) (node (node (lf 12147957909) (lf 878301994170105896) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 6715371533333206204444) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 134149814779916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522833)) (node (node (lf 972878684850667656) (lf 1008906383028650038) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 130857453863016) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 878296495001272336) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 7084333429808762830864) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 900814491796176940) (lf 57729796874249) (lf 57729796874249)) (lf 16175194347)) (node (node (lf 10671480967) (lf 819740898585133084) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 6715398552731947221016) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (lf 7047159865)) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 6715398554930970476572) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 7969822183543728963604) (lf 14564384921) (lf 14564384921)) (lf 3359007)) (node (node (lf 1288081174635470862) (lf 963880277192015939) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 532543) (lf 7084369466302363254814) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 130854232637496) (lf 15638241477) (lf 15638241477)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2a7c9c3d1079e0db27c8c0210bbe096a7c7c5090ab50b3e0c0802085930b241e582ce9f1b1a1c3564f8b82d23e2600b80d49f0f123c21b854d06e539fe2098e7e8f2f1f3c3cb4f8586ae0f4a77bc5a51ded3e0e2dc84c49f03158c37242478422091a427c0fb0041202e29e87ff8b2a1ffc424880a906704a40d8817e8913018c24445198a321662411c4bf0b31156621b80630ab211723f3c64f0cfb19f42e78833109e208a3a9c84d0ea51f1643087c507891ace35986e483a7074c01980908c2f01443f386169d8b086476247e78fce1e5a7bfc3ed05893df630e86468fbf0f441724765881a0dac1e4842a888300b4094844102fe1f7c426876486530ca419283d29eeb3ce479f44898c3e10dc2468f7484bb213c41185ce80ef086412e40758c3e12242ff8648800301d400080769ddb07247764f7b81ea048a7bcc7750f01185e1088617048d1f9e3e787e7089d158e2f1868a8ac315842cb85629eef15fc779474b90221d2a1b9c62900b211721b8c371079a0dca3aac8410ea93dd62a7845c9ee70024003819e9ee3001c0d04769906a1da27b7c283093a025a7b6c4ed1e150ce61168167066b0ce41e483349ed716942058f698e323d9e72681fc9ecb16d4228855a9ec716bc2e64ec580ca3b127b0c15b0a553d7e2788f529ebb069c66483e718b5069e1ee83d707b231920d1c1a70022068a7adcf5b1eba367c1378dc29ebb09cc13a8d989eb734ec69882711a5534f66938d3d063234aa7acc217007608ca7abc3fd0b4e3c227aac12f02d13d4e2c385cc9ea321643d2c83d0f493d3e304823a8a37146c2cc4f4d813e03527a5c6b30da13d261e38f478b6608227a2c0f900410d7e1af835b07a53d0e209836a8ba717442e9868a9cbf397c16f4f4182ca0cca79fc09f02091bb62da85988dd31ba42ee86ec9d133a242cc4f3d82a607c279dc40f1dad3ce62dc82069e6f21ac3e6c3c50fba1f3279ac35110ca1f0642487c09d9b105c7664f33881e1a2a798c5b30b993cbe10d829d00413cb6207842a9e5703bc0914f298a161af2793c0130bd9113e30b842f089d3c9617e83d29c2f1bd43798e169e4716c42634f218a2a166278fc29b05c93c76285859890a70e1c1cc8cde8e7b214c39e8f1b902a170278cc6dd1e2f215c423c7050e7f1cfc4234f1587ba1c32385c59b0e1510fe216843e9e27365c6da82671b453c4602a80908a2f145c2cc4f0f87c61c32786c29b07a53c2e2d885cc8d6b1ad42cc40a38536028c0824e67882a399a784ceff0b813c1e22184b29e0b100c0b881fc9ddf0fec7774f038db21c52780c5c31dff108477ec81b103a1f6277dc5ab02e607ec77cc54101333af43c140978132001c04b44bb89761572398c7490e5f0014398872e9def170c77ac71b0edf392c409404b90921dba023c10f0096011c7684ef38a12157a778c30507a53bbe1ee84209ddb04bc0d24eeb886a085c02180209dd314242cc478d909e1e32773c6b30dd53afe09883d28eff3afc3bf4ee58c4a18b41734ee389be12ca3a2c7890b861d1440f4edb9db61dfa770c67305d5097e10c825e9dbf040c1754edd87ea109276dc86110253b660b18153004105760a7815d00413b5e14d82ea9dab3b042e14ed3875e3a8a768cdb11ad212ec6d74ecf89ba132a766c5b902060822765c2190c5a097a764c4f109651d8e41a87629d8f347c3368c888fc3213c3f04ec58c5a09723fdc8610ff53b0e3ba88148f4321543d04ec19cae205275fc86110a1200e40e88029d7b1cfc3ff4ebb87de07ca75cc3ed1d2d3ade1ff8409193d38fe2e78e3f10613ad636483e30e1d378632886708d2f217c34b4dc585360b9a37dc61d0c891be62e886e68c9b193437c86fb1b8119366e186fd1bb5192e32585d10c991bfe6e28ddd0dfe3782759c2211b313ac63bd885a9d5f029c32a8e9690bf217c43088369d5b01ac6974eab82ce112c297483b9d02197442c86970e831d0441d4e8187ca3a02754ce4b10a13a9e4318ea59cae3a4a751c3ed08553a4e1f08e929d430ebc2154e9f8756390a74ec37507a20bba74dc0cf03e53a6610d821d07a53a5e14d82ca9d2b18d434c4e938b3e1b243874e918e821d6c0894e8f8fa61dd642a87748ebb39d420e47438e861d72746c22b07e20b12745c3dd07b231fa744c137040d1ede42a87b69d0f10e42cc4e8582761afc2954e838cba0ada740c59f0cba1c4273fc2fd1cf539f61ee83db176939ee14d83f107a539e62cf81e69cef0e34364841d0e1a39d672b87d29ce70e641c68b109ce30fcc0ac81f08e8f1d1c3fd85409cdf0fec1fc8c969cdb08fc6d14e6b8b3e1c3a734c15f03c1399e0c482068f2321343c84e659c76108a731c0dd1ad139864358821883a1f6e3a287da8e5b1cb441085ce9cbf1c6c43387ad907a1eb23d4c8610f51397609780209cb714242954e598d2e1c4441c8e5790aa214a72ac3fd0842394e0ff8e518fa2393e430877e9c9b21a43c3c81d0f0d392e430885e9c93029c1654e4788560f241b64e458752390e1f5842a9c830fc41634e3f909a208271ec4211c77217c43087d09c73034c71bc3f503e538d61ed8421015e1f64719c1e90ef71d0c3bd4e31815e07a4089877510aa1d62212c15b03e1108e21283b9084538be2ce83db03cd171e2d383fd03f917162e3858f0b8938b61c083f90845) (ReplayFast.packedGroup 6 0xe9c127828485d30bb41e782e8a18b029c861c15b03dd42261f99088a18313ac39150bf84960dc285ec6d306d942ee0ad8528a173092c85bcf9305cd1c063178700a16b140c39150798d920f9c32e870d10ae21643dc87a520f142ce20e90b19c761c62857c0c903dd42b6339823d081e0b9a855c62b04b142a62cd8eb4a14f144409c50a5881e3a82851c45b098d428626f85cca13f18d4624509d87de109284dc05d04ad42663648704a12f3b1426450958ab220441b6509389da3d3a848c677211f102c2d6871aa11b1ee418e508b87be08841c88320a11305640fa50738b3e19748398710a04304ec8105087881e3a7a2b1c5dd0ac53cde36d82f31e6e1c62842c24d04a20eca841c7051fee1c62840ce4d04013b8606b8ee0a0ff181411a47af8f0e1eba83ec23f05b541ee75881eaa0f30884159907787860c7283ac6770e2d41ce148885110b21ea43d2874105ba0acc1338694a0e3032475d506f85220ada836c4ef024541ae1df831ea0d3057c0ec50678e6e1fe2332c66b0cca17b2832c0810249418e1ff90358b5240d2830c6d920bf0ffc38c4fa3881a3e8a82ec0f505c9416e4018540a0b30e8c21550578fd6212a82ace4b20a716947f6505189f21732827c3890839413633b871aa0970bf419950498eba1c3a823c5ad1fd9411673a8710a08738dc0f88039017a052c010502f85e640ba820c23d069d40be1f1902ea07f1f043c1503d8c4e096281dc4eb0b993f8e1fa8fe2a0731a1c173503784a203b417250358db21c62819c2c52063181411c502f863e1ee442b870ea05b18d434d502b87d2167c814c6550e21409e1158330a04b14242ae502389de0492810c6bf0665407e11f834ea03b0bcc36d823f069e1f044328feca0371b6c67450198b12173280bc5831e1540560af8332a027017401050118cee1a5a807c0cb09f212d234bc6970e3540362d98e66a01710242058be89fd3105c7f450098ad61712803c40b0e32401672681fea007050c0f3500190c63ffe72b8eb49ffb05940f84ffb9d521c3a7fcc7051fef1cfc4324ff58fda21a27f9c40f05d53fc637187189fdf05d41a84fed880a1b6c38c4feb8b2e149a7f4c0f11e8d3f9e07882ea9007200c4344fe58c0e08d27f1c0c703e53f86206839d1c853f7e01f82329fbb102c10087191fb705ac7ecc6d306dd3f5e12582e49fab180411a4fd3846a08cc2e8800704b520be3ad8784892312444174e5d80b63972098c131060d3e9602e8fa49fa316dc103482780ba209a7e7c03b046d3efe3e8842084ff09fc11c46098c12010c7df4fcd881a3a7a2a4c54b0a9216627e0cfc1044d1d3e17e836e8e5718b412d40b38e561d3c0594f11839a3c427e5c60704713f261f88e96830b061409c4fc780aa072c04a4fc5881e3912376c5090dd93f0e28681389053186c4144fc18f1e1d8c0a34fbf80ee096c11c8e7f046d3ef630482389de716dc7794fbb87da10ac1e782ca9f73182411b4fb780aa072c0474fb5806a08ca7d9c5b509953ec63c6837f044d156e2da855a9f5f016424880929f5b00dc24a80929f570fcc0f84fa98b761ca27d3c66d0d593e96171862704bd209e17188269f470e942154fa18b821f2c40a4f9f8c56096a292c52506610a8e15185ec9f3b0bac1e882a1004204e47cdc59709953e6631586b29f2f186c2fd869d0c8d3e563ba8e2e9f030f2c0f94f6f8fde1dca7b1c5770ad628da781c0950062048274ec15502711cce39980e29d0718743244e3187de07c270bc411040537a620a82029bcb0bfc09c48298d4219123aac8291bcd1cce3aa873290c31e242ca472f81361cba301c603096920be02c880e8fc3104c74e463b87a20dd22f7c6d91b4110fe2dc8204805b18ec2f7802d105e1f8421f48558b621632426c56b0aee2cc2424ce4f03f918ee2f7863a9083189422e483d8d7a17b241ac597098d20b605c802090571a8432548299bd209ac6f248278c4e096a412c763000920760d081a5082a206e2dc8208902318b422e480f8c3e1172220c1b1088120361f28e309013188c7c046ff87ce3a0a326c64d0dfd201e3788e168fbb16a47814229841e08a2113c20f044d10f6216843c8493084412447898fba1e223bec7dd0ef91d7e3ee875e8fdb20743f647eb903a206a3e7c81d0fd51dc640e877085f71f3c17d47398f9e1ce23a8c7cf0ea11d363e7874c8e6f204439b47e9907a1fa23cec83d0f391d6e41e875a8c33212430c47b990921ee23e5c8550f951cee42a873a8fdf21843f747bd90c21ef23e4c8350f911cd641a87348f8f21043e347f590821fd2283c84d0a0d1ece42687b28e5721343954619905a18622e7c82b0b9d1fe641485ce8fef209c2e747f1904a173a2cac80f0b291fbe40385948fdb20342ca47cb90121652283c7f70a0d1f263fc850689531fc425447c78fde12a23d9c7ed09510f163e583c48f631f241e2473b8f8e0f1217dc7b305f51cd63d882fa805f1cec01740058e6a0012399c73300091cae39580048e6f1cdc00247398e7200127a7c57b1ec5075e0eb8f6e86e710dc1b9444f842e3d3a028c051089d39ae2078ea2854b086c152425b8432096a12cc21904b108ee10b823a8473085c11c4235842e08d211bc217046d095e10c825688bb10dc22e4307843a0c1a119c217046518a61f48e6a8ab318a42ac4ecb80ca)) (q (ReplayFast.packedGroup 6 0x48c69188c6c9fb745f47ed81fca47b16e4343923ca48b0ac4921c21f066949061cb8422a447488c5db523f8fa6108291ec10321b948ee10e91da9dc3423c7709132a47319b41634eb19d62455291bce570eea167c8aa8711014e19547e452358d7e1c3c314858f1fda2e8214fc29f07a5476672787a923b21f12919c5b521b948c68238bdea38316b48e04347868e0b72917c6730d590b3e0c382cea45b315c8c68b86990f321c8c88bbca4572d4c06e8b86a45304ec03381d8a44f0f441995225a3ee39e2748ce910f09488e8c88c80a4432f7c8c88b52a43f315c8c88b86a40348046364f4581fe3d127b0c57f0a123d8290ec06f0c7209f290dd155243313848d852178b3e1c4290ac2f10f890b561e182d5069d484e20381fea423395c388484f8202213a907c2ff1cf548362cf83e9240e079a8f2c56703bd03f607e91e4a1c70584871520b81ba101c8d252099ad6426c6d252079d6218a2902c7a50ef1480e0af832ea40346445d051ff8d7e1c3a8fec443220947ee8108780a3f305440b08020a3ef3a3c21051f583123ee28f9ce51084147c61fe8399225e45a28d4c643235147be22184b8a3db1afc7a0c3f31e8147ae0af8334a3d30f441e582a2a3cf2ce40be8ae0a3cb03dc01051e3840e3a240d251e1964233c40b98c04a3bf0cc4199803f046d47763b887d8a3b70bfc01051d985b60d140fc51d787ce167c8c88eb10e21475635f8336a3a70a3c15b51d185ce474417542a39d320a8c1e951d180ba01da8e7d191239b3a3c2114eed9dda0cda81fd03f06a5472e6ac8db1021635a28e4c0a31e7e3a328e3c10f1ab1471618083d2a38710d421b849ea38303740ff483d842e0cb4118883ca37f05f40fc42cd859a0cda8dec08f09451ae635c85eca37708fc8dccd2f1b4646de02b8256a36b110c2c5852ea3670c8c1e951b1814e12d28d7c65d1b6d46b60b281f4a3570cac16451a98496023414551a789ba12e285dc58b217546962d581fea3470ff40ff51a189ba3c1a8cfc4dd096946761fa80d30595455e1159157065d466e1cc841ea33313cc8844ffd87e63ff28cbc17d0b5607f28cac3f102ca464e06981f4a323167c86d518f888614ba8c6ce810b3e3ac486d518b872a108a166c3d10599462633f86830bd9451e1f8823105360b1a340c6810d0a17b2826c40920990bb62fb914680fb01f4176462d8b5618b283cc39120f1400e1f09002a04f0fc4813484d8ae62132283c4330a0d1f2621987c885f7085417d4735842a1cd23e3c4310f8d12a621884a88f6710c43d9517d8b5a45f27f8c4051fe145e62d89178a2ab0fa48aa427f8c0209fa8b9c4111e8d39de1ee8e769f7316e48b942c38c0a0b0a408c0431f7101960328810889f010c22751858816393c7259184a30f104487a51858b5a45f40fe86d302d6157a83bd0770561460e2ce83e10aee1704761910ca30307c40f9809f1db145fe42e87db1ddd45f62058718a0430fa42cf87751cae079c8108628a2f7092c7a14ff18b523fc28bcc4df099545de1ec841aa2eb16b47278e4b03fa0d0c38c5173882e040c10551718b4a1702301c6030965410e1fa9042a2df168c2ce85c0a2db0e642114de9833637a277ccef903f90d1e7258717068e1f128b5c1ff105e0452412c09b005220928b4c5ab02e607f28b3c56d0b8945962d385c31dee204c3398e4f1e76035c0ff51638b7245860798208a2bf17048aec76f0e313f5e2098fd6a0230ffc808515b8b22163c1ff86d920b61c628acc189082a0daa8abc3d1079208ac163501385ce0bac04f9012a2ab167c0f451538cda0b2a8a8c4df0969452e8a584caa29f1d140ff514d89c212d28a5cf3f00be13121aac3f90522106c1e2833d05b50b0e01d82c304750d4e1aa83bf06a515362a686e8a293172c39051478632089a0d4c05b035145161d782849e4f005479351439daa1c428a0c4dd098d44fe36786bca27300ec89c51278bf6449a89ec03f0a5d44ee0c781dca273181416182369f8317dc18c8fc0a26f00ec1635135807a12c2899c5ad03fd44c62cf83e90e2144be728841e8e570194395512d8f4a1f5a895c5ad208e39347824825904a051a894c437098900b6306802ca24f1a9432351258c42191a803c5ad200d448e2bf845ca2431a7c338404180823d5288fc22f0589447601b80330a51446e28f8336a233169c1de5117897a12d288ac3fd083d444e21a84b68c5b05cc0fd46098c5a019430451118cc619a42f6510f84360864172510d8b3a400a885c19303320082884c4430961441e2d2859d0f954416284857d0a51440e15082eaa20310d425850ff8b4a414c3b785c0a1fb01ac08b50fb882a16dc0cd8206a1f310540c48202a1ef16dc0c58204a1eb16dc0c58206a1e710540cb8202a1e3167486d50ef8b3a436c76185c0a1db167486d90eb9d86170a874cedb0b89439e3af881ea1cb01bc08b44578c7a115c24f50e3819e07d21dec1ff05733b6c2e042b585720ef415a44cd9c96393c205908f03fe19cc06b84cca1c316d426650df8a1216d4228857d1eca1574369816b1ed5437627084caa1b70f9405781e8a1b3092c17450d781de116c264424f849e0dc286ac24b076d434e03d8122a1a3152426350818816420220ec7d30839433e1258284a19b0f6483750cb8192430a864c0870249431e27184b285db) (ReplayFast.packedGroup 6 0x25ae7a2843e8fcb1b6480344bd87d239e212cc7250046109c12c426999362fb48958b0684b31c84011840d04d23b2c20883cf07e2041c12c822b058e1a9434f86a9051a12f42644259804610341348411236e0962134c023079e0fc4390826904560b1c352828684d31c840118411081a0fdc1e7883f07e21f9464d8c3f180a03748e087810f0a1dd43ad896b186205640fa8dab1b46029c1348110986330fc1f88b2100d649e24b5cba112d645523f2c02308221f92329c6530bd925ae05391528fcb1f9492583851b551f9695692ab24ad12f602991c88047008c73f80230fca1a1c0119283097a338c78c8c0f0b5a102c14d82eb01ae4a040ff47e5897a1c9a389c7e51c722ea2313c40b0b5a3d9c84744bd8e2612f4618821900460a6c1f8805112d6177c3138f7320260b1419581f48e273c6425e839d07520eac6188023053620fc083896b0c4e095479d871301ae182c7568d2915c125ae01184bd073a0ea414d896b23a13dce0a88faa9e333b34011471387e234943894ed18db233c2694c40b22661e043c388690fca411c5d04c31804637144b5c6870e4120f620592848fcb0fa491b4713a23e023a25ece6b0045018617e836a80474a9c0118725047a0eac1d4839d236e095c84d8061251612f441e460b979e2bac8958c3e897b46e46b4924b01ba01ac57042d980da15e40e1402380461c92093c85d0e25028e15e83d280474a9c1ce83a90756008c051812718620b640298d69249603747368c04824f015402d860a81470fc41ce83a90756041c3f28127097a0b1416480a312d630c664d8b0724de2fb24b5c2bb1ad23e5c789924a897b041c79f8d25097a20f66188c9b160e2fb403581711a51049e1d583a9073a1f94083822f011e049c16cc2d915d630fc9378bce8fcb041c7b9819f011e005c082860b824e12f616c924b1ad1008e01185b9025d0b667368ead164104be103805b0411008e7fe802280a30fc40b080cd03e900960478d25006607d2011cf39004a42ac95383a9073a25ac1f883ab06ee20fc0118e9907a6014400486ed0349014614e83f11e5e442c09783370d7e0142114c8510373392c7f840519b4634bc6bb8d9704ca2bac61f8b67189606e478c862880470a9c1848107012e023c22f8009004600dc0d284511b46365c6d68daf00a217e43f2878d0451009685592a707520e744b583f1045e0cac1e98f2f004a04e42cb8206804b4a9c08383a9075608bc0478127004a206a15dcda31ad20b646dc412798623ab45834025820e4a9c1d483ab045e023c195832d21560e744b583f1107e20f430583d31e5e0aec15e812701ae368c6978d771b7635646db82110092009408785f31b623b4425e842f1b72193c8338e6d00d62c82833cb670d8202a4833483d845e085c1f8829f073a0f4c14e8f2f221604dc374883ca1574a9c1d4839d07e20eac083821d07a20bfc19182c521563dd67ba8202a15725ac0d285b70412027c947496b935e278c736896a9a4b00c404742759e8a080a12cc72b047a096481e90ab04ae426c31080612536349413a80dd180a43841c28c1d1ae71b747014d25987e492c6b29209068635d213acd25241209d46b952b181463cfc16552af987e492c956cbcf25571b6c80352a988a24a8a953c3f108561c92952c03101214a8e2da84c4a537438494d5257a4ae2fb2950c15f0afe077294fc4d50c661a6294ec86922f94a6e64d8caf17da4a662d5840b1fe205f47b35297a52e09bc1348d94a52f34b41318d2a84d74a5c13582691a754a5e6d382751a594a562049034a527112c022528989aa0452943c7bd0ee5495e11f928884b7062412d9158a07f16e41039257041118ae0538eb084b70dbc315825b00ba080a76bc407250d39ee02a81a4907f4a0c6858ed707560ea41ce8b3f189e01ac41f840f252520fe94a92831a163b5c1d5839d19f22cfc1bb883f184a05c4201928524ea1b6c11e903e86a71f041a9483fa52a0a6c9418d0b1dae0eac1d48c4f167e01ac1f88107107e34bc73d8057011e0c8c01882c4907f4a5414d810305c91d7e08a86990ebe20fa94ad2831a163b5c1d583a9073a313c59f806b252749448dc52918da61c72947c0d100413b5e76b92831fc2342a76bced7251e30949418d0b1cd64a42942c29b05ca371406b8673250a44ca948ccf9189e32dc92880dd070a4822947d2831a160fc4946c41108554a2e12b909b00c2080a944c3851b493b5e9418d0b1fc24a2461292831a1633e439086db200e035c06e8cb7081e1a1c76b5289a506342c2088e44a50f19dc8e092859c9a423a941c4190e494a063c38869208d49fe7b98fb69dbf0a6c76f5147882e39ea335c66b228d3b7e20b8edea4fb05c41a8527b82d6081a93cc111014e46b293bc06d0af2071293ac5ad1e0949ce06984b4a4e320d42ae526f82e2360a936d1c1184949ae0ba86e306a549469288cf8a4d30f74387526797be470462b4edf8d0e3b7a932c6d322f9498e1e682ff24c33d14104524f8ce6493a83ac6db20e90b5616a8716a4bf139c253525d8da619cc38e525b814e496611582c8a4af06047a252558cda0b22866d12d2199476606e91d8a4a702bc6ac5251989e08fc65b524f81ae4372926d1550cda4862925cc3101ba2f3a0e7c1cf040d308e5ef8c23231a2d4a924ccf7231a2e82923c4510991))) (q (q (ReplayFast.packedGroup 6 0x181e1978607046d3da657c8bdf225631b2767d0ab0e3539b6284857d0886149a696c5db0ce126be72589af18af19cc84749af8806393c7259133055a035c3e2828f05d526460cb819100410d2608185b91d9d0c96174910304a20082156c4050b5a45f41a481fc82ab1a943788db4805b0554016839d0e4909a669d8d2d04ce34aa016c02d07d61c92016c725005a008c0aa83ab075209a46ac81f3064a0ab40578acb00d62d9a192c411020e34bc04b8f391f6e01540048033006e44140d2426982aa0eac01189af1ed209a405789911d763dcc8958b52805b00b439241619a4a00c400780d4805b029c8dd802d1f5605840a884111d3248d2156caf900d630aa016c107014e46ec92b8155075210448ec8d2f005a0286590806b187d00b60118155020e029c8dd9257075210448ec8d2f18ae39b414887210d1a3a6420480a1064a0c8c6bb8d97055a1aa434f86a5095e36c46dc8db51b5a11dc139802c855b008c0aa83231b2e0bc46db91350b6e0ab437487c51b7a1dcc36e92231a350286011810707a6028406a8007007200ec12b83371b461afc93051d99e7201546924e6d882231b4615928b1cd9315e0118107196e315c64d8ffd170e487c8ec91d70ee619547259244a26b3a1c27091351c7d46ee39289af82aa0eac1d48269255e264403589af23763012866d0cd2459438e1f990e29ed33da462b5261a4a208fc8fd8b66a4af0554925c3ab0e493fbe36e8feea493200c29e52438a22166291ac5b91d0e4982916c3d9084148ae72787a903f20b6c0b59207847a0daa900c7832393012c0e050759d524a527e7c6071f9e0cba7edc5ad0816393c7258fda9ed310248e44607865e181c1994f3f882a0db271fc5b924c5338e03181a485f70bec2e743c5878a47020aacffd02a90f163c383c4996b0cc430291de98eb1e0c02581bc935f03742048f69255e1d5c035811093232c847568ae0905f037480347af905e0442396c8690f0e45a2389ce4b22f905560aa87248d8f08f41b6434788121ea41a3415587d64a340aa86c715962e1c0118b7705222d4c915912b174210343d746c787d64a340aa8b8708120fac5df802316ee0f9c148871316a647043c0873b05e240520aad28302a90f068aa871105f3029c32a914c84eb1dd43e9824587fe10820aac71300460c240aa8d0b194631d41f480af052246441e08ce3048a0f1c17c80d701ba206c60741559e7e1c8413a83eb0e26008c0aa8c8920ea0f94148824505e20f049038c89052248b21e0c3e50ee61e7c0f283c1056109161f283310666087c09d89ae82ab09d41f5871307d20554057829123221dcc3bc87a50562087c19882f108121f120aac27507d61c4c12282fd081a0cc4199803f02a9082e1cd806b038905561f4813b1cf21dcc7258e4f004626344c8840924ce40d4640820b02aa3d12122c02315f21a3413a83eb0e2631b41c384010046262c4c7859f07d21b6c3968e7902760ccc17882d510a218a438886c70d8232d443188650e761f0414c834f0cc2091471f4cb5a06a32d216ac4011c961ef416a87c48e5b1b6c200898b131e167c1f487730efa392c42e87170c521c4433d86790d8e1b0439688310cc132d63768c80935f48040f243c18276490a13ac3eb0e26008c0838cb7135626bc62b921f07ce02bc3b987791c961e9465a92350822475c32a924519360bf41988333043e00fc0aa82b1078240d4657819b04e949167f684050db6168438b867309c2437425a9237896200f47a6523587d610ac20682689e7f1c4c0118f3f1a16328c63a83e7232202bc14887790f4a48d2671c2f105fa1f142008ce2a45b10043e24cb5996e315c8c68cb4a3b332dc9168cb49e7f0fac79f928d23b148d60af9244a3b31c4c20491d9202a0bc414883e50f8a1cec3b98781232249b28ecc02323b20bf48e44f3f87d61c4c0118cb7243e1dcc725815f06660bf464d90471fe22fb48c38cae8f2316a42a0478b9cea10821aacf3f000e3d3217cc40905221dcc3bc87750ef61ea43e2875b0f4a1f4c16f82db042a044415b82b10cf619e402482650bea009c113878b0f22091c17c835513e21cb2389c7130e4948c673a8628a443102433b82dea4131044104411789aa045a903c2fd19f148161cd81c2a2a716e486e420b8b6e066c1054e438822390a88fc5b91ccd1c4e1f5928d0e2542ae3bd88688e631cc4039471387d61afc01191530812447c85582fd081a476414887af23f61c4c61247af88122d4c389c713238208f43d751fba40e46428ecc02319122ddc8fd9266a157454c35f802308123dcc88f91c9240a47648558b52a3b30f9c14891d9238221443c38869246948169558c24a403481415851c9a4ce1e1c4349230a2a71afc0119152a373104474f51b7a49231b26fac2711be9049e3be81269847308c6125153996e2e1c903921ea23f48ac06e8c252157481c91047af8f5e0b6a83acc89015e2efa833cbdf015e2d4a135c26b1b8648241368d309ee733e49008c050ee610247b4ce4f23813d9e1358d311b4a09b46e14847908e1f52747ce8f083d3be62d58ef89e33061c21f4ead81ba4aaa6efc40120e920fe33b8dde81470fc419180a28e2716b420582fd06da018412cc6d302d63da2011c02304b24a0c207883f082e303c2098ce3208e1c4c4314d29817a0292618c68705d1) (ReplayFast.packedGroup 6 0x31fc2ba8afaa68b44bc0ff5343880e44629a0c3fb1dde48b45f1501f8802407a99fc56b15ed4cf62d383fd07794cee3f585c4a6731cfc2bb8706a66f168c29e5057a0ae171299ac0f321ed4cce065933189c612d2997c3ff1cc3398481a479f8f3e41ba966c087024549f620a9162a447101c8b45031a4463ad2802d00510cd00fe165803f2061498614882dca03b0dec80e50738cee0f948395217902241fc7ac84b8878708040b583c28f3f4b343cf42c987d21dd472b9155242e029c16451e7a4fa0bcc98387bea3c315c40b9920122d145862dc841122c11c7633b85ad05e61014983829110c61e043d5871d03fa0d2c16e505d8a124612793c24b20b93aa675487109ddb3d647ef81f486cf0d9c8f04ee78bf63782302d2071e4e17b20d4c44f047618142584017802e06a21b3d26123cd055e066815703e904d61b381349c7f0d948858e3f1dce3bb2996cd591a5e04246b441cb8396081a00bc0170022041235cce870d721662793cf2700360412995c21d003a004c0d08374860f0a1c142808d0c8904d609a86bb060d4ca61e38424a61b055c98653279cc23fc27fbcff70e0d4c962dc927aa64705f479a532186f6102480e531f879a3f3a8c9c3f523250d360b8834ca63b0ffc752531b87c2410298cc4111e7145ae06e916aa38310248e05317a0fe3d6422784b6a62b0bc47ed52bd87be0aa418a830b257931d663a81fca62708846cb53118cba4c0a987c5b523094c3606781ee8c2b066c7dc46138c26185438b530b87ba1c42984c50f0b313c667a28f1900411ad62dc86b523114c1693a87830f824c12983c29107be1cea982c6db24f94c0e364870ca33b19b48ce527d85e60df493e530187be4102396c40b0e5a40d212cc4130496102c2d6917b04b20db297fce5725fb1c3497dc7a10e760c3c159468b9bc2194434546c78f021e1439d87ad05e21b1c16d4ea587c23a9297cc1370b31482e0a181691aed3de67bc920aa40f0064009810487870f0c178920705b54bde2c78ffea5eb0df41a842c98caa0b2235bc6b70da14bce1bc92a6a55f103c1f692aea5e338ec82352ef9d52411a940c40b25014bb612584131079487e179831c8933126414546bd87fe487a289c5130d792086410871aa5d7167c96f4ee19c9e392c77052e986ee10aa973c6730e294b961eb92d4a0b3103482c51b189c246c40f452e385e60b52970c451094920861f48820a5bf0e2c74790029043218c4358317862e208296ec21704320a1a345c5d10d153a862088ea0a5b705d479a52d986060dba16ac6db05a94b5e2cf8e78a56b4ad43e852d587fe4b12846c7d11c9640d2820c6db20810bbe7278e4b0142423c06b82ee8f6342343d842ef8ce60bba820c40506fe0bcc2d6917d200e3cdc43280d7051e1f0482082e4a5a700ec06a52d1881e4162361c6c30d96173a967c6430886162c25352cd9c96413285bc41304960e8c966878710d245f484786d30ce642da966c3a3081616b405081fd01ae05ac963d2c71fad4b2e2c79210869b100c3de8e4f069a07e411e80d705c94b2617383a7258f0f448bd52b388264aca8e4d1c90eed49fe35d927e9d4b3a943e992c5871a107a7c5c0391f150c5e1f48316a587143428583069c8f092c2088e46a58306243b24f35880a1b8c79a8ff0a57f04fc0a28738a57b1f3442e870ca57719cc3ee52b985363a5c95bc2c70076180411c52b59c9e0282959ce4f1c963f6c1e88ee0a55f0a6c75788630f023b82956ce931d5240d2929c68f0e2147be27991ee9cf3494c74943178eea395c73c83170c514a9e1fc841e9d5f0fa42cf87751cae3aba770c40b1dc14a6e179886310ca1edc3e0873f063e0d440d88704a51f00cc0b451978806465a946c6c923f54a2e2e886d09d5f45547578710a50b167c941d001208d3ef63ba81e68087010c7de527f80120c1a93cc5fd0da1494e42d877b200546de0048011011d049e2cf83e9024e45527e5c2cb058e00ec7e55175887210d42935135807600e41974ed18db63b42899c10d1a5d419e38987d09ed30f641594c238db63fe24d7c333007e0cc24c5c01b001a0352305c5ad081607f20b0c40b22e902862059132805b139c31e84530945008e0168ecd00461c9202bc607006a0cba011cfe10046309467c840324f20eac59f85ad24ea1b6c89a402380461c92012c1591f9e4222011cfe10e4a3ff49418025004646dc0119283004a308c1d4912b131500961d483ab07d600b401181071ed2182c0508d2f02c2009402b8053186105860508d2f020e2e840b092528c173ff41d583a9005a182c0118f69081e041c4d78ae120ce01ac6ac81611a5d26be1f3927f159626bc3b99190a4ff041c0b8806b1b0649fc6975283a4f21c92940c41f1ca249d293cc02d24e30fac796526f8d0e4372911c5910a81321e15080bf0149262e0118309236e308c20186db0b5a411c803886310d2392c06b80db0eea1e1c0fe817702fa488c2da898b190e49b622891409317263c4c58b7724cf0fa473c882522a9321e3b988372322321c5b38bb10cba18dc26a869aa4c716d4938526182ea05c460e52578ce6035c1745097a12e0ba2922c4430a51487e730871aa3b30a8405251bb843608641734325909e0c9289ace4d0e3140163a086949ea33d443864fab87e646b40b28fce9ee7423c20585ad2009)) (q (ReplayFast.packedGroup 6 0x194c262848905fe008489a822ca3bf0fac00b84ef0d5a408c21583cd26da477c2918fcea4270f940f45023a046005a5e2c813103e392c3ed908f178948463ba8e22a27f42ac7174ecf9d9e07a263cc3e518f141b67f88bfea0d341b400b4f9187ba4842747c2191f210cb62dd832d0e4939a674781e8830b05340c24d459c964a5252bd05510250cb61d58e6907d6005c27783ab08560f3409180d707ee3f848b090710ace057c2bf81d9066616940b586bf065a14962d285c10b361674292900716ad14965d186dd17750cb640988151c9e392c72b8201065a18a481a8c20865b40d45a840179ffa005a180c525065d005e18086870d4619cc19685671a8a005c2dd8d690e4a3f849bf85a50b82204c7258a568a3f147c1994e4981ba4d0a705c71110b61fac8b84a6987fa45a22a6c77522aa029c1f882cb07a24082246d02122aa0f4472443018b761c945348e0b091a0cb400b85bb07d60e7421384e109923e6c35684370a9a3a64376858d08a64444180913e94d316ec392848d065a159c00b83eb1fc210ac27084c926ce3ff47b3828b14d140f628c85170665382e2dd924b0b761c94246903d0516005c1f5842b26ce382a81ec5bb0e4a12341968567002e3f8493884e109921cac7388f6714d33b546b48a68978b2f145e88eef17953b1603284c89c530374909448d865a005c9c484891c5241a42464e298b76492c246c32d002e4e2424685bb24661632196c017065a38a435086a31ad236cc73492e09c530cb47349374865b005c196938b27124ddc343937b073a0ea41d5903d1c51382e27084c8865b16ec9258e0b0d46005c1964e0b8b76492c9c68e0b26f60e741d48ec51c514e3600b85bb09ce4e343924e0b8b76492c35086ab002e382a9c6c3ab1c154e263559388a717139c25293898d4213229c3c5b50ab94e16031845ca707003c00380d49a47348c2e14c6798ce4a646394653843a194a9c0cfb308b9194e1e883010ca508c61188a350ada2aaa9bcc81109614dde9bd83ab26eb005c2708e0b89920cb66d98d69065a11447b14e099c12119c70552098b4a0ffc6a3c3db1e01351600b85bb0b7248226a1cd471a8611946a25209a4121c92958c3e503cd45768ae85c29f4f169482f4f29879a0f1c1984e3f8b4a0ffc1ec8f008d6b16941ff8f008cff1714117cefd0845005e00b86870d0619fc261822f0d461a7c25884491e3a1812117cfa707e24dec208842b26f6104407f80f9002e1a7c7d383f1222e130c34186a3073a081c258844922021ad42259189247608bc71f8f2894af423c38d8a570802296a88bc21726f1128e25284a30a42147c21a844724760cca7d3c0170d461a7c7fe84b108963d3488b401789c2005a14fd0ff179108c62ba9374802f08c42dd80170e4a39ac00b866d002e16ec1f88fa704624ac402d84b1229a452c22185b5053e163429081d8853f39a414f4669a35a4ddc9a190ff1801005e27082310b76005c9388724802f3ff47d3823101ae16ec1aa91c71e0e1c947f086ed002e41a41968668a6ff166c2ce8a50a35b166c2ce8bb48cd319a42cd8a67156a4a6454f4c7987d231e27d3c2310b76390c3924e2587e646b2118c4e10461124e87f8bd68463124c7d382308cd3446c331d0ff14b508c611885bb26f60eac213839d0752124c9bf86ad1ffa19a43318e2526a71bb42c64e259e0e110c2be8355131600b437491d126a60f44712537f9b7e1bb414f52e19ec64b841964493a6f60ea41d585bb0d4a4dfc2588e9d092616d42c6537f89623a7422185b5053d0cb62b9832ca6fb143417f432d8aee28d2118c5bb24961384196422f846208ba2a7c06d0385144e6978db504da368a196c5bb0a9e1c941d4866d26f90a7e4268db2845f0fc407c8217045e0c8c196910b1e8a0a7c37485128a9f16e42dd937b084e0e74103937f270216342a784c4a70316e41038ffd01fe15f40d280091e9a3c1a9bfd37b073a040c1d4909b26fe1a946df8e28a6ff4dec1d4937d8b723a74356537b8b761c92713c4390bd2177c37385649c470f6c0f44e1d9c3a388c2338e26a6f3086c1634e1d88e211ec70e5377a1fe325a122c3dd04894dd62b48a36a6e70f64122537181422d0a9b7c63f04bd4db62fe860106614dae728922ca6d33b043875367881a103c76553658db62e7a9b1d0ff1695017602e92b0a6c31cfc3834a69a1fe29a28afc5a522bd144e28985eca6bb0fcc91d83330662085c8fc511b88164462116c167045a446c9ae41858a1a06129a3c1e922aa0f949a34d6d842e35b29afc5a70e8a07ea9aec16726b708b402253598ae633f2899c5731a253b6e06280209d3b12c403a84c485ff0bfc74e4ed58b3616745b4418585fe061215cc5a7057207ea714cdb31b6a34bc6d1826d26a938963678f289b7f110c2534d6d84320a126a7ce251c5211c46a74d5d8b4e3b526a9c3db07b20f745bd410f9ad636fc0858d5a821b043c0868d5d021234da086c10b021a3482691cedb03f9043e6b68d53021e348a6b4cd69226636c29abc5a7057207f28d9c3fd1ca50c9e19391b2a6ab15dc2b98ae6a38f36c48e38d2ea6a717b48dd86048b0b062c2c2855c80bb016c02e8060a6a3098c6cb534f8b3649a2423c8470845476e1f98e9923b60f4a9a6c66d09c249ca3c5c3dd0f1649a29a5c6390e114d2606481f2a68f) (q (ReplayFast.packedGroup 6 0x50c0e049c1880e45aa4a1c9d51382250c4648577213528960f387750fa6476248dd343144a049c48d4a07886a19b450353438612175c51285e9267f1b4498fc6c91b754b8606484b2a35746ac7dd52d581923892962c5d70bd21b42960ce75222942367fe86d093970ffc846491b92363ff44e54e2187d63882846c3d7211a4b5295ac2f306fe4c8a753c6d91d4e45f28efc6c906fe3862824c3dd209116162db85849e3f02240f04e2185fa0e741994e1f85fa0e74206836a9c37102417f4e0d9bba370418a8d9c9b4b4a5c6d24e0787de0fac47d4a0781a612da3b7c76f0b7d24365068127121911ce2078f1e88d3381c70d846908e6281c5098e0c940f381c70d846f08e6117c2ef85d7086a281c6e74e1b886a11cc21b8dc888e7381c231847908e610dc5098dd49c1b10dc21a8e0d1c3e11f470d4e0d88de11a47104e07886a383470391df08be177c2eb8a06a3bf376c7068465086a3732706c4371ba5381e70684611c0d124e2ef84928ab710dc21c855a9847308c7f64d238b4e100c69151c3882e08228d4c587234f137c785515d8872443e2d88598824f049c21a8dac824f049c887846522ba284c6da510f886e36ba509c45f0bbe175c32286ab1b61281e355864493e710dc21a89f31b9211ac6e749f388c211d46ea49e38426085439d48d5880e443a093ca0723be049c8d38a072352470c431858b0afa3fb446a8a1313c64b5c36c89cb20be3f844f9524b89ea12ca91dc2fd073a40828d3d1c3024e281c2be85870b52284a093d15d140e469c2e2856709ba049a8d3ca07086a20543ba8e5722aa44c40538655234d480621b85b901e6131a8aec4cf22b9477e2c391c2a3b30ffc20f4a07940e470e21a843922ea14a48dfc6bf02764832503c567140d46a621a84390eea395c25e862902761afc2964a07a2ba133c2e58a07086a17148b2c8150eea395c8aa9131014e195425b515d886a440425986551f0b029c758ceb12261049e21a84390a4e12c425986bf0caa029c0934a01886a10e4500856d0a4e12c429488c909661afc32a815b014e049c4864d4389e6470a1aec35d1f0932d665a8d42a2870f9c32e859b0e2144e61f7918084e336d41388daaa0eb41d4898475d87d21d7489850818b761c823cbc5771e2d0926355864684230844357834b0b9e1e5c124451f8a42147a429c853163a0e0c5934d95a2fa16b484049db8db23262139c6d913b507d61f781f484db09a4139826d1b293c5e1ff859b1e2d44d633b8ef6a21f135c06e910e9e030ff42d38f00a2530f9c32e84a2a21f169c2cd914ea21b0fb475750d187064a9a858c5b30822081a84dc1711e0a0df490050958cda4cca83bc053012136966cc8da504ca34c2834d1f71c5d408e1ff85a92162091280ac5a70b861dbc8be50138b4a45727eec5770b893e960b8840326ad396e2bd8e5a859b0fc411582cc9f3b0bcc96d4f37a56a108a78bc3dd22e2457c40a881f1cae1f6c93486f5083d3bd617e83a120293bae78b92689dab0fb47d14ecb87ba1974822922c845f0e341174e9d8ae61712734c57326761f62117c22f2011391e20590349c3b0f5c9624e098b4615ac2e04e0587c2079a6dfc6d90a89353e9c084c89a9b10248af4cb59c1211ec2388e0498f30e949604c2f8746391a5e2c3a72351228e1ed8c78904f100c8df42ed80560bb2334c3e12219194e07d91d88c0f443c7ce45258816459228ec5ad1fb913368dd901289830f7c83b44bf8b6a4342257c5ad099912962028f36888310b422044a38b36450a031c0632129005e7fe80168927175c324429f928a15b4451426b880a3252116c3db1cd1005e2dd8725002e13bc09280cb053e09ac35286a1045a0ea400b84ef065a4424249884c853f005c11683a9073a13bc091812504d61a9435080d7014e458414f84938b6a3a7214fc5250946205488d87750926484c9b1426b845a0ea41ce801709de048c07a909b01ae04948b0832d04d61ab426093791e263b54257426ba2723c4c76a829f0ace36fc9aa422d845a005c0659022845b08b4350826b051641a42dd87251fc23e92135c22d0d0e1a84339832d002e13bc13581250246029c06b80f30982209c7b38ffd0b4a2f1476a85c1097e159c38d84a510c621a43ba8787268e4dc225fc3ff081230ba17fc5a51dea1702135c22d0d0e1a84196801709de45840918fe101ae1304413826b05fe12be14f8567094a4d5217fd0711da908b69bd801709de0fac83482ff0d4a08b4092842b079a4d9c89a828b0c0e32d428e8822845b0bfc352801720d203d406b9161045a0cb427784a5024a3f842579071098a16d442686691c3a353c6a684751aa10bfe00b906909de1ab417f84bf0ca6190c74e4653802e13bc35682ff0c3e41a4077845d8dda1172180c577267d0bfe00b84ef20d203a4077916107d60cb48a684b12202131401e85970b6a3f8491d81a305fe3bac18044a38b3616745d18bbb25322d5a1dec3e70e1d08b62dd8017065a41a411683bd09461c9231fc59b0b3a2492251c6a5051603a407780f509de0fac2518fe11d950ef69bd822d0d4a005c83480e901de0cb427785bb07d6128c25f851907d6049498f842a853f169414f840b0779128e2519352845b16ec392801709de1ab483480e901de0cb42dd83eb23be18fc6b686430c8216342da85092252) (ReplayFast.packedGroup 6 0x3600687248573035c15d4273881645a42b690e884bf01ac08a41d5881a11a203bc5a5209900368ae800d0e41007e26b801b881244d200ac40f1b8900362ef85e9001a006c3738015230e09cc6de4015801a427400f85df0bca01dc2f485d70c0a005400d825f271a0aec4da401b801a3b5400d4077801a006c1f6938d0bbe00542078dc503aa3e8c03b41d5803600341f690a4803f003400d83ed271a177c7d1801f081e0a6c85291d0803f006c1f6800d086a10e400f841108563a7c96281d50a4d007e00d8fe322ba246c2d2801b07da00347d184370572007c48088e720a621a43c381fb104e05ac48a85b51c4d007e00d800d07da3e8c15c938d086e13bc26285b504e6401c8ae891b00360fb40068fa3271a10dc27784c50b6a09cc2d2801f12a60fa44cf871910c6395c49a8711065a1954043808909261ab215cc0d7271a10dc15c4127818e0b1200fc01b22ba246c503863e801b006c8ae891b001a38e431f400d8ab6006c1f6840d08560e8c8ae891b024e216c3f5800d0e9e22a2006c557002a00342ad801b07da103421583a3011e3f842eb8239258a281c00f474f8b4a4e72093c0150aae00342ad801b07da103421583a3011e3f843aa8d2f024e01ac3a7889a824f238475a88b8803f007c006816910ee22840358d3d11f6049c4e8475592e23ad44ad474f9d6a220a2add15d1236156c503801a8e1715dc87f455b8c7e22842bb90ff1202049c4f4455780363f8c8ae891b0aae169445085770c7e1704409915d1236392c829855b024e3f844f4455b9fc224022abc01f001a05a49628435087214b215cc4ef0991006e8ae891b0036155c4c582b9099e169443f89250b36170c40a855b0caa444a377c3930e1111a61ce874e8477102c8b4401ba0e20fbc00d82b9099e457448d85d7002a00342f48ebb03e23ff4053813b047611a4047937509e61aac36891750ace36ec2e28819102e1d6c02586ef1eb60ddc385887121ca2322385c1c500e201ac44646ef92b61b244b84469857213747fe85d70bd210d421c84690da2149a234d0711d0e3ff438583ef03e204ec00d800d002a02442eb823b0b42457448d8437086a16342db828d074632d44a14267874a3f6a11bc75504ce098c6fa401b915a00342eb8469046e0ae48c38411099e457448d85df0bd216e473386ef002a007c006801b1d9a3a3c13988db1b4236a413182651b8e072c69f48db92ce257c52b9008915b427415c84cf22ba246c9c68437115a239c2d3840b124a166c2e188131c9e392c050903501ae438448a48ad8aae457448d82b9099e169443f4469a13a11a42ab88db0822457448d82b9099e22b246dc469075e175c2f48e4508561b442ab82b9099e457448d88ad230e236c43f81270b46287246dc925263e381a456c877131617942ef85d70bd2181484d932d0b4e019c43f89c111e90f1620583c490ff167409390eb267521de9a3887688d311a4385c2b90d564dd22adc7751cae27cc99d892488d3103c1d7855722ba246c2eb800d0bd2421c11d86d1051a0a1c046824b26ce243423485670ab6266444d93991249156e2ef85e90dce049c48088fb0db6477a2abc4e30571127e07a82e8857310dc21a85570572127c044858b0941127e21a936d0aae4de415cc55722ba246c15c88ad0ab621fc24f937113263a1c26b85a1237a3f744098e4b07de457448d904d20a625d4968897c893f156c15c855722ba246c21a89990b36169409388ef096212cc32a849f0ace170487f881512fa395c75a870b12f21afc17e839d1e81156e8ae891b057241c4477859d115a155c9c6843725523e0c2648989125a035c2b6911a893f10dc00a8435093e12843218d2485734e3421b84350962195426480d71f06155c954855b22ba246c46d8d430ace0ae44a9859b07ce382a15cc56714020ae44c088e0940328744c0c59b22350ae60b985670572164436c8efa91b74e3421b8f830aae4aa446d455b8d1a28522abd1011302156c2ab84690ace457448d938d0bbe00545008925240216746a7895301ae446a500c55b0caa457448d859b13e6216c3f5855708d2159c74385a10b8127ce388913107ce23ba4c0d3710ab73a1c2d0843509621954970855708d2159c8ae891b0ab6134c50989f28ab721fc44d83e70b361cf43884557a2ba246c21a8981141a16942cd83e709623a1c32a871110b61fac2cd8437087217042b38a010ab6155c9c3539d8aee17029cdc3ef1f454e662d290ee9a871a946a153978b66105410342679be6099c6fe539587fe0e64116499f881210144cf539381e237a29c8c3a51cd54e3e06b9118a71b4dd421a938d0d3e12c29c6c4e126e9470e07891c29d533aa4847538b8eea484a970c43525c14e061fe922c83ab0754296537787f610828dec5df0bae10dc00a800d086a46f250ac5e50bae10d49bb494d81ae028246dc94d11b61cb450a42738db609ca8dec64723794de621c843521754dde33884b0a6eb45743905371886a4db64c584b2a6cf0fbc215536387fa4d561ed8420a6a729a4728911493e727cc21b84351b9637442328dd89143238409388a09e0316741ed8f00936b23d409389b4a68f049c44d4eeb871a1b243698eeaa6873bf420f533b913643c44cc509ba136239a49ac8e712a63a4c49a4fff9ffe20528b5d33b10b5426e093895293ab))))) (q (q (q (ReplayFast.packedGroup 6 0x36aa28dc5e5015e029c353851b12091a9e2f280af03a2029c28d8219043a2484488892b0d4e0db228dc5e70bb207bc28d84b3096e1384338493b8432238c75d894f1276430c376932b128a1a9e369902285df1794057802703a2029c2f082190bd6104c76682ef0d4e261447190c30dda1b9499546a7842e0e8c353830a930b261410e8259074e230c376872d13d926161ec83fd08361f442098d7c85df029c10c821b1db2249c75d840b12c245dc17787d092573b6448883a3073e2414417c9cb11f11cae8d984228bcb009c0e889550e560e7c1d1897712fe0f5c41789851d9a24ac2f28d7d8432086c1774985804e07444aa872b074625fc1cf897707ae25cc1fd841b0fa2393c6be90fb139626126bec973238224aa417c415082624ac4b980dd1e6d1cae0138daa8d4f179c2ec872b25b917e61b6845f8bc217ac3724027804e0ddc0838219043a117c8ac892b0bf20db42098973240e398a2fcc02706ee117c2f085eb0dca1b4c10c821d22b224ac0c78f43105e25ca22fc02711560ddc053821d042e117c1c9897707d60cbc198813b0d7e07cc476920d132d117e455839912fd009e0138217061736dc047c2af1b2d009e0e8830b014e023c697845f238e0ddc10c82170d4e0a146d18d971b6a229c036802688bf179c2ec8670811f041c2f385d90016004c048808f0ce20ddc1e24441814e07cc76c43c58c864b72185c0af06ee086410e9159218a238c18583c51e860dc447886d3105d0f160578219043a4564471821702d6063c48885ab240602bc1f5890507fa4dac0fe430b83a2431476c80af06ee086410e9159042e23e4220808d12120c2c0e3818f039a24442b78d9d062635f2185c3df11c60ddc0838219043a085c7a1920711e203741488d6706160f12220c1d1218a3b641bb8d6c83af086410e81ef03e6071c1e3836a83a33b6c083833b1b56024e10c8da3042e365c10c8f1304c2002c00982651a5e3edc0eb8093011e3ebc7d68d831b66117c0e88daf1b5a013c29a8d770bf2110276dc219042e4d446d14ed992aa02bc4744d218032004c005821b121a041c06a8219042e356c6aa8d57073e0e840478d2104ca25bc4aa91cf11d13b2617992f49d1f1b6c54d4e878b362f02742d10d102939760118aac9c4f0bac8dd80fc9c170a1c11b89549c0f16d49364df5a25e07f26e3c4431d910cce17e83a1066536a61fe91f31c51368632a93309b1b195425a4d4f8ad2134c2e24cf782e615b49ab443f81e610fa603c41701e2080a54ec4d31fb9003620b800c933f267c3914a258b5e41724f2d263099205ac3398626933f427454e89e5180e2c8c6a78cf7144a33cc4cf8cfb8ada05cc2059356944b27946038b231a9e33dc67d8b231a9e33dc1f781f102763f742bb881700963ff465f83931b1a07142be8a249b1b15dc6d94d4f96462794603872d19e6350e7a785cb234d2a768388a9c9a7f204c9ce4d3da1ce045267dc40b0b4e133c2698ced19f607fc8b480d719e616d422884c699f7169c7278787102621a48478673255233cc4cf8a578ada1702512c06d19d928761f781f313a207c24f2c41107de279450ac5b9142708240978664941b15b48b74a0787fe0e64500d0351c760cb24f9c59d22e127a62c781fe93a342c44be91729383169c71449b587ba4114210499f8b3633ea4ccc451270d14ee1ff846881f70a6c05e80fb0149121629d848493270f6c51240418a5601042934991838a477420f498b9c9e171a4c4c3ff07ae4baa006c5b31e8e0034103498186ee0cb21a1c39907ba4d4a1a0c7751cae12f4742870e85830ffc8af42bd857a0b041e9433f86860cfc6fb40859b220d046c6407f810a01fc010497d813e00e4006497984120f1c0f9497582860e2c8e681e48c4b1944312804892e3214442d8e4f0ef6499c0ff496b8b5a24d24b3c77310a2254a4afc59f045a250c3ae495b888a033c2594953a2aa44c44a1c0a70caa454249ac40b1c9e392c050871b125b035c3399178924b16bc7c7491b8306063443b400d801a397248ac00d26b9243600691da920300348fc48fb801a2642427c00d1e310b3e00682ce8f2b00344b54325801a0c923c9c00d23111e36006903e8e9700344274749801a3d1207ec00d01f90a8e00682a28d0300348f44665801a4602266c00d0999183e00690428c0f003433245f1801a1a022f6c00d22150576006815c84df00348884247801a3b62113c00d0c0d01ce0068f2e809300342f64021801a0082013c60f009209bc0138227048e17c41c380728be317c47d88748844f01242f8826f004e1e4c3ca878d0e96089c1c9807288bb0164245845c91eb166c2d2915f0b820ee49b448ef8b36382a473c00d2271095e7cf836f04ad238620c872291b70e0494048c98bf61cae35286708d3f0e8c395468b8d3e1a2a45cc5d10dc904ce0998e89078e07c2456c3fd07b616748fb81e891530e2c9a948a18a1215ec293489b8a3612ca446ceef1ca24702441c3d107960cba43fc221056921de00680bb1db520b600680c3105921c66c28d31035a35e23aac0091ee100368ae800c8e9f15ac8af463f87ae413a2f4c3db21a117963e891148bbf135c33f45d78aee0e642adc59d22e23bf4196455789ae1712249cf95102911a61eb838b083d10e620b8fe6886f0f747ab44358b6e470a196c3db23b1) (ReplayFast.packedGroup 6 0x253c4f3871d136112ae208840d081e466429384290e3e0c64255854f8d9226da27fc6c9126112ae2cd857321fd126e6f184958d921b6c4db4429939e253c4f389b107be16b414884a487ab1b6c4f3424989fe3d4a0b4cec32425035606a821b043a10a41e940d58492153c32a85e10bb2002c00c842b07de03541ea81690c8a125432344418e361a3c2e1416987d625dc4cb83ef11da05a41eac219042e382a0b4c2190436087438f86a1131a3a4c17388510b4a25cc725840920a61c6485e897a81ab10ac0e880d4821f17842ec864681ab09242a785d90bd6085c1ea83eb07de126c06a88e912b2167c368810f1d261ebc22040d58cba17ac96e927902d217842ec800b042e00641af86450882022c06a41698bd64b7493c862f0432002c10d82170032190c38f86a105ce05a447c8917121210742b9859b08820ef406a8857010e1cfc377889c82d3085c2cf8169138e26fc2b985a5011e1704761915482d3002c10b801902d20bb406a844104da02bc2fc4169801600740b484ab063223441c981431b0112ae25585a50432087408488af0c520a442048851094a392c45e90bd0e31126e4e7892112de4b7424d86430e3e282451085730b4a43bc8c18897010e237224dc6550bc2176400580190c8a125604584950936035425c44419ac20abc6f542498a9e086c10e83d307d60fbc2148d6d103a11040058019020e03548e38d6d0bc2176410c8217049208da40ec429103a085c10c8da4903b10a46b683ef07d60f54474895912de255443d859f0cba25b427d81251d261ebe0538e3310b51e3e07882e48a9f3a643c7821704323c4c2f3854e8f1f0fac2ec85eb05de10a42f392dd0a9f23246db44ab828635da24ec219042e4512220c00b0032041c06a8ed9088110763648920878b086c10e83ed07a50d7e4e686c9144d0c664e386c9144109b644b86c9110109a610c8013003a08740d08f3f0349099613682691b4e09946cf42ed810e35b2151c7751cae254a14fc4ab095a45420a4c73b0839024e1f092de804f041c00580130032009c0a482ed0d7e024c48a835e812708640a4821d06320dac14f854f00ce024c01381070016004c4bb82a321f64564048849d0f1e04443ac87a1078a25dc4cd8291139a1bfc4e7478f8126052414f8319004e153c03389771d9a0a8a24ec013003a035c40e42a3843a24c412c8931043a266c1518291080e0444915875686330a7c2a7806705da1afc0a48027042e10542098f2912620a8c4cd87af23810a7e17686bf063239b40838217004e052417685f90a9e024c18c86bf011a004c00e849d053e07dc0d086a6893b127496e46a78bc208642f586e506e10a7e005801901aa085c70691a7231e07b474c8415053d17e66aa83151ab50c6608380130292086410e854f001602448ac82ed06323c440c786a7082617e2353c2170d7e383408392070d4e1e3c06e893f128a15a48d389488f1f26844d28569234e26aa18cc14905da086410e836b06120c62353cd6b062a359a18cc40d03ae1b241ef831913f1153e04981491ad9149e4df86c91411146e005801903e2035214fc29f12910bb60138107001600646dd82ed06bf03546ac42ed8bb217ac84642a3926203744cd42838b1e21220a4c0930bb217ac1cf86d11b76024c1cf83a702121afc083800b0032009c1d18d5901aa078c1bb8261050626e44e784230faa1f6402587eb029204ec93b89bf08860bb46d985870afa271c15189c285db159c2b885270a12270a0a4c6bf020e002c009821706be26fc03685790a9e02446958d2700560bb4094878f0ec605221afc443220a14bc4e18587138e0a8e2cd8e0885070e7c1d3810907460a0c1514319882a104c4a789b10b5a36a2151c6c90432085c1448d2f00da282432187228507086c10b82831b2e36d418c86f11aee36f40f6835e83af25dc3648996821322d436488dc8127009c083809312aa075c4aa81091b56002c00c80d512aa08640098217252e146c692897f1ce20e244bb4093804e024c6ac42638fa60912049c0931b56041c005801901aa098c04985e10bb2086c00985eb043a085c28d89611b2e1a9c49585e508260a8c48681ed12b20c4c6bb492b8016086c0098019082a062448688a7071625622f2c957020e1792353c107043208741b58f43082a255c2f2d2071cc6249a28dc40d26cd098e04981d19db636aa084c219042e35546ab82631ab5024e083833b012604244ab8413004e0ddc0e8839d1a4225820e8c02703a211064ac896f0bb217ac36886c91abd074608385d9001617ac00c80d503a20fcc0eb82ef92de4cfc4ac41d7820e0cec04941d1820e0cec04981090bc217642f5821d12ae104c1514109804e041c005821b043a00646ac80d5021210341f783d2821f2564364896e8213041c0058019004e356406a829106ee086c10e833b012625841ec83fb22ee1f4472787c502120f4c20a91c1124d042610b8d9703da0fcc6bb830d12b1009e10b81d10bca0bbc0138ed90882255c1f783f312de25844ac808f07f639da013c2ef020e146c0fb92070bca02bc01380a70016004c3538d6b021e042406e8d3111e213740eb80908d4f0bbc083851b03ee481c053800b00260e9c99691cb09ba024228dc5e5015e029c28d83c7082a07cc471451b8bca02bc01380a7127643ec2dc851b0746)) (q (ReplayFast.packedGroup 6 0x4952440c3c722c521f62bb88ee81a7029c0698eb1120921ce96b89b890df3e443e9412787ea049a0e4c1c9222921b61798f349093104c793482f9b721c8c2f385e11e65209610d821701960b1240ec2f326451f5648289b90016007490588c2878b0f1400c47af9cca42423cbc3db07fa169c78084210216394a395c59d24111c7620783c48dd70f6c83446a78b06469a2b0c9c101ba3a422aec0dd0e55117e478867712390cde802908e837306e44dc42a9866e0aa41f5897e88bb1b3436285ce841b15a48b741b984ca271c0dc820d136e17a410ed0550fa108360dc8265138e273c2b08219043a083420a845d021206241ba86d308be15743e88e4b1f4d117613289c70f2e273a106c1b904ca271c4e785610b3a1a9c13289c70372273c2b084ff0b4e0ff42ce886d07b6083422e822d20d23d5c39581290aee013441246a78dea1bf416045618b3a21b41ed820d241a4d3c428885b10ba393c3f587db1c1243444e189b70aba24c41fe85a7067e07fc2e3804d025225c22aec219043a10540cd898106d509962ae8264860f1afc183455d91c212ae2758f4e883b140c7a743719ef2464219bc3f105510cd615187d2866316248d342a9843a085c19891bf065d09a63e887d30f8a1dd4154921284cb06e420e83ff0bd617843728219043a09941bb838d06e20db40b58269078e105419a8931138640d4726860a866b087410b920284cb0ffc1328a01143109961ff85eb0bc21b941ed85d90432002c10e82170b3e15742558993045a1afc364813b014e270c19a8337073e0f1c4b183751b8e3f1c32482648abb0ffc500441d83720ffc20e832d0fa21f4c7258775206a28643ae894322a910761c189e713ae0d2e36c9022853f430479841b992420f740dc889d07320ffc14f8e6112210a7e1ff829f124206e444e839907ba16bc2bd8509083e1f448c288e30696066c6f488230ab90d2e20c829f0a1216bc49081b9113a15ec1ee83ff0732107c3e8918511c60d2c43987d50096392c2f085eb11fa1b9c7f689250b1e11442b08909027649da1a5c57b216a3cc214fc921037222743cb891683931f447278e4b06bd06e614f88fd03921b6c0dc41c9853e17842f586e683730d2c0dc829f11fa0e0c49083f9042e07240af83350d7e10742cd9048883b142448b85af0b310d2e14f88fd070606e42f085eb0dd635cc48841c98bb217ac36888f9083a38620dcc921053e23f41ee81c9122243440dc87d083930a7c47e838312420fe41ee834b02d6062c47181c90b1e37d20e4c92107ba0a7c47e83f907060d2c0b5818b11c6117448b81c90ac324841ee90d10fa6396c72b91fe88bb169c6fa434b92420a7c38e89170b361a9c47e85610d7e057c2bf85e1069614bc22e81da8ac30f742b0934e8e3b16bc14f85e10bd61b9c7bb46a7853e23f449083dd11f23ad42b0c85d0fb6434214fc9210bb217ac2b08911031e1a9c471871d0da223e4377891711420a7c80b471d8432087410b83a100c20f1c90146ef8b360f741c692c11d691a9e2b090fb122115864908219043a15844719159201a062420a83a1122e0dd447c859b0ad63baa2b0c561074220ba347cec11c1117e62b593568ac316ac298892107ba1a9c0b583fd23e607f22a7cfeb0b99149e0478d58895748c420f449d8ae21b74382435f8142495c847434b8bc217ac3738560867f169c2bb83198b361702144c6a505110c1e09d8e5a83a3086410d84170f1d071e2d2871a833f02bc0f241058b361e2a06ac5e70bb24482042c5510b1900662f580d5081a178437381050032103c2088013003a02141d483ab033e071c36d82191bee364411f892f02e222ba0e3c9270a4e229a042c5eb01aa10342f086e7020a006420883c70432087410b8331065e0c1c0e88d6d038e0c6419f80851b1d0cfe1a5833f1be50c66701833f1b21071e009801d038e067a183c6db070a380a0e8c13b0d7e25bc0b2920d11d1041600c80d5081a0f1c10e8217020a25741d48331065e04ec35f89e702ca483447e4105884e074200cc0d5081a17642f5821706320064368854f12f626dc4ae82211bd5006606a840d081e153c4ce89b712f60d7c08283190bc2176410c85eb042e1b4421392dd1ada127418386450116006224ec71f13be10a44288e011c9e0e4c8e088bd093a221a214c59b07790d7e18c80d5081a104449b85e10bb217ac37384aa820b0354208835f129d006600e80d5081a004c208819f081e006408283f70bc217ac37385f9043210a406e8d6f1aea0d2c6b24429910221f443786db23cd0d7e1af842901aa103c009801908220414206854f0bf3398c443454f8bd6035420685e10dce0c642ec85eb09571b4436d8e108853035420789b086bf035420789b101aa1034214835f095622f439686ed13ad12ae00e840d002610440cf85eb0bc21b9c1fb84ab116a149e36d81711b1512ae1799307260a22aa1afc4290b5a035420684ab06be26da24ec087093912ae2f580d5081a1784373849b8db636f2214c21901aa16b443183f70f0207fc1fb871b0ce60ae21afc0d5081a0fdc21382ed13ce0bcc983901d12a90c6606a840f081a10442f385d903ae0d7c338842906be1954206841107ce13fc2a785ad1fda218c72b87110b361c7c18c435f8bd610342f086e7081e1044255835f0a4e197424d4527939e) (ReplayFast.packedGroup 6 0x3ac08744418b720724099c1330b31109e3368eb887f3166c42685c087ab137c26343c59cba33321dac7d90fd61f4472583ff0b4a166c2208980875b03c417443458b62137c262433d89ae43b2005c00b14290bbe005894285db002c4be407f801601fa167c00b12350aee0058624801b002c00642a98016274214fc00b14250a260058a1c850f002c416426f801621da136c00b11cd09a6005890084cb002c47d42478016213a10dc00b059d08660058794842f002c3c941d780161e320e8c00b2469073e005874a8393002c3a440fd801603f20dcc00b0cc90576005860682b3002c2f84155801617b2087c00b02b90426005826e81ab002c12340d38016183a024c00b009100860058020804f002c328862309861ae200ec655245d002e00585e10bb2098400e8649224e4664087401d8016086410b8f128033088426040138812397a005c0d301aa0424275801d01a6009c0aa8109003216cc79882190016004c10b85991ea6145404882890961055601388812692034a00cc019265216cc10c8217040e0a7c0e781cd0509042606980190e45035600c8724804f034c00c872301a63ff406980190bc217642f586d101aa36ec01384ff037236f41ff83dd0dca3d84084917d10d61f6c8cd40d5843227e44a789cf07ae0e3497285ad03921f4435e89b11c9e19cc15c80a0804f034c00c80d50bb217ac3688dbb09fe06e41ff83dd084205540eb802702b209b20aac0d307ea055488b41b98d9226e20acc2170fa21f4c7278e57019213ec29381212616035c4f440d58bc217ac3738dbd07aa176436884951b75006671c801881a700742f385e10bb208642f5821701a6006451083ed014e445c32a83c50e3a104421382870d4a2094799882f0c0a117c15d8eb11361034e00e80d50e4a09940dc80d309ee0562069c8c3120a07444fc821b042e270c7468e410caa034a0e8c87313f106e60dc81d1104a0fc43ea41d193ea27e448285e70bb2085c4bf86710cba0c2c75841b98a0605662f085eb1e9e265c4f640d58e4a0994482801d042e27e406a80a722aa1df442e8e930c5206e435f83ad23d503564fc821701aa0eb415482ed0a4e475c44440d5937217642f5933f13f100ae36e8dbc803b19344b0896f003a23a41ff8344803b19344b081d110f600741fb83f9136e09a200ec01d1c72255200ec64d12c225bc1ee84210fa2085c6cb802b0016086c00e82a702b21f1414882ab12ae36dc20b80d51c4d05660e8887b004e257410c864d1b460bcc19e89591b5605641da41d18c9a2584015821b042e0744177895707f61794474812712aa0a4491687d31cae25bc9a480c907e6149c97e89588bcb19344b0802b03a2255c1fd896f068b078c3268961042e167c13286ab12d225549168d9713021f4c157938a85df086c10b83d907b6255409388e8805725bc493821b042e0bbc4b4889d0056258400c8a2107da029c16386551d6223a438e80c70bca21ea015c219042e0ff41ee86ab12aa00ac4748d971b4626d4210852705561f443e9873b1c9e03242e3887b068a09a6013895c80570ff4355895507ba0ff42d382171b2e1e2c2108f0920d209a449b802b02563f02355c3dd042e26d421086550fa6445c16483f511d10bbe4b785e70bb20bbc4b6864d12c2099471c89550ce246ba326c96f0436085c00c8a2107da38e416380a711d2195475842ef85de1c7c4b042ef924e0bbc453896f07ba099420c85d90bd647c44b18f4f1ffa15ec35586d1076e1932177c2650bb217ac73882ee9443086c10b8f7f003128662bb8f08941308841904a019e0a394471649e7852248824bcc0c90b7203cc4bc49df89c6032425a49d7825200a439949cd8b4a26824e3c5b90995270e132890512fe27d4444918d13f126fe7258076936f0fd474c49ab9c9e259a4d2c6c90f15268626b9128933b134c74e499b9c9e27021eac5e10bd61b9c1ea8dbc932f1b944c6c6d91b79146e7fd8e4682b30fcc0ac851b211126163798f169303166c4da497b8a1215ec2af4977902244f24b9c6d9206a15c47fb49718c6e01bc243428b851600d41434733809a026c39949538606429a0d2c3a50dd1002600480070349125e2e584970b1925263348ec3141920861ff85a51041251602184b8928723ec7dc493f87b63c2249dc08903bd24de1ed87d10fa6393c3ba85c70362079a498cd7f035a352a497c67311b924ae2d48dbe924b1024839432588260c92454c3d7115124862d29060923b0df47ce469d8d3a3b9a48bc57b124924562d681fa8d030f3c340491187be4bea486c2af257924261bf929a91fb04bc8f14325a3760c9247cc3fb219923c61ef931091db0e1c7f748e3889612ca46ec4e31f652346284857d133123262da926e917b402445ac813115f392c723489d8b3a166c2c78b69113a2f443768c4d081622bc576815b213a464c6218c2d07b210843e88e4b20c122be2cd889d17a21bb43968c4c913b166c2ce8b6912de227453790af2692058c0a983c7246922862dd84190e4d22762cd859d16d22274621859b0b3a2da41ff88a1084248b41eb8c2d232a30ea450c59b07fe1f443ec8e4b0fd63e9c369903520a63134620819b082a3bcc450857d09a63122455c29b233922862e290090aee313487a8aec913b0fbc4b784111429225e9a185c090db0dfc43648878196))) (q (q (ReplayFast.packedGroup 6 0x27ea212c425261a0f1c0eb48058902427441289f09003105c07e8202838b071424088d31016166c46f468f8c9210541018191050e176429e464981d643ca255c43308623e820e2c64902e60714472817511fe105499241c58c9205d40b984ab038a20940b5893d13a610b620a8f3884db166c3478eb4849f203c2cc41c587de07c40b19071027605ac0b983ef02ea168c1368e1710f224e47fe8f3d1d7624cc05f8021038a17042cd8950838b10cc2178813102e1fec0259337038a1b4c49483a3049d09b6136805f085a10bc6e485211ba5192625588010c9210bc21985a30a7e3af440b85c10b3620144a8848313f521ce36c88b6901f14340e448058956168c21784330a7e3af440b915b0b81200621784330b4614fc75e88170b821e4e2cd89228c9310bc21985a30a7e20143c4860a8957120425589188a7b03540f744ab8b52120421784ab129605cc3288792897703ac43944ab89023ff44e4848313e224744f0841507160ffc71c898f0b5210cc21791770fa21fec992853e89070fbc208800a853f0fbc208829e8903350c8d48481095621ec440853d13fe42747fe88cd097627141c98a1b0d92308c4ec840d090625942a3c3a326cd120e216842f00e218e424186490e1114f625588810a8e120443d91a9213a3ff440088990ade10cc21786d9101e14f420587fb114a24cc4218393213122664a0872d118d22062a384811a8646a4485891311ca102c4074547890212ac43d8d4321620a240b589130a8e3af44328ecd252a23ca255c4811a8612ac8d48433085e27ac4f789070ade16a436c853d0ff6210c440893d1ffa26ec44c840513a627ec80686c9118a22de1c98704913312ac6a189ef2352203c4f548819a8612ac4f785a9086610bc8d489eb0ade1b6429e8ebd10ca45f243dcd430b5216b44898289128d1206255848110f6167c4fd4481a35222dc24088990b5210cc218859f10161f2c2b788631101226645b8801a35210bc50589510ade19444054481916e16a48d490b102d61ffc2a3859f10023af43f488651186159c2c48a0b11be236444c848109aa1c7c51448d99fd24a544d948c389be3cc245bc3311a8612ac4f788b7128e286c46684110b6604bc8b992d7138a0fac07c91a711fa3a240108517073a0bf44d748b7a34e350c25589ef0b12233445b859f143522de20585ad086610c43e585950e3a218c3be816b02e2400c4ec89c5112349940ea48819c8e250243dcd43095646a44f589ef0ade202a3ffc433086216a43ff8546901710cc21784310b521b64405487792d6259a425c0d722f1211e25e859f1edd1f3e8be86658da623a2324c7cf109512ae25586491a860ffc4078913234e19940fb887b119a0e644af8a1a8ccb350c32483ff101e251c50d84ab1a8619241ff880f0cca244a3c9c433085e1e4a255c4ab105f1a3447044ab905e12ac1cc838d1ffa22da417c5891e1613dc47044ab8c9212ac46c84f707fe3d3c40788cc8957230c47084ab105e3ff43248579083246a44e286c9120204ec0f890af07920f1c448887710be211c2e4816b0da62204103836f06ea43544734901905e13dc1ff86490af20f7447d8891019226440338124918728a432484f707fe230a47dc06d132121ce07280d5215d1db6151876c8c9346a432489410b6642842b3882510e519268d491a70c92162446343079cae1dd425e83070c5123a62d7897a8ccb16b42cf866491cf251c44689a68d1314dc8be45538b623ee4081917907aa1a249c285530b3121de0d5857910ed199621884330fda216c1ff88690e321f6433248c39e9e286c407c56f101d12ee2b785791199062e87b818b0a1212ea006c3f51c6e02f40f880cd001921de083842d085e01b469c8dcd10ee374a240c42d085e01b424048a78b5a1fba444c33b005521ee2b3858310f616cc73386e91b7a220641286db13b121ee412894690ef00dc02c80908c93159c8d4864910e715ec4ff46498b56192404c8a6890bf0e648b691dd05b1091e0a58246909f10cc21885a91fea3fc2417c571104920b617681f0904b0ffc407402b8dd200aa407c433085e1b6481a85a924911f5688486551f0a3c1a3cac3ff07ba0e6473047938bee1ff429f478d8da21c422a3c433085e1b642a3474b87320cb23a4c433085e1b8c2a3471d886610c42ca878903f919d633a80d703fe1e1c4348c5709ca4aa2373c3dd22291b4632a91088d73393c3c387d110d2445437b905e8d57022408e467f88a2244a33ac45113c919c611082768ccb0f7493486f5222919462f58ebd10ca391a326c96b0fa11926219842f02e614fa0e2c06b071e071231ec3eb1e4918960118ab68c4715dc33f414987fe0a441ec81488c1f0a6c1e48303058e3a5c01d80208c0f100483e4605a0064a1c76445f7886210cc3e545f189be3c8a2f6c413217117ae2c8858f0db214f22f3c3e9094501fe221858b21764664259850d0a16042405f807f0c7a129a2f2c69910be423a2f0c05f101d17661438f81014913fe2d98265040d130e2cd900120a509f620983a32171084631a806b073640b434c81c3022a09f413d87090e0e193c33a804d0bee0842173c40d22f642fc12583d10da64b9c17344c18e821e743ad863500d643f41cd902d055e09f224ac3ff07ba3c5c2cd841f0dee1bf47fd8fa688bf062487c81d901ca) (ReplayFast.packedGroup 6 0xbe4898482587d60bf4810848090173a4c402d34d14951ffe9cd8f628fcf08cc7f2897684b30bf41cf82588f970f747f68e3b21a11cbe305817f01411816302872f156a223c1688a8f15461e4c558840b07ae1e223c9c14b0b5a102c1eb84210fa2392c38d87190c2204144c083b50d8a1b343f347679dda365a397c72f07de18145478ab507c61d9c558871f15661e4c53a88f120f221445358e4b216e411c54c4793881e0a6c41e8e6b20820d7454c47678c0a2ad4397859b151e130c75a8a990b2b395c9cd8595146d1cbe3028a8f0816292c1f0876715621cbc55187898c9a108222ec14b07c210843e987750b3e1e2c4da9155097a193c04d92bf08b91cbe3b38ab114962ad42d692af14ea1c7c39747678c0a2a3c3b38ab489371ba424d476794963a4c76084328c0b181455a8e71146e16b42058767154609141ee88db0fa22a647278e4b08260bf4305871902d61b4c1ba82511c4a4df446e476782ca38c23a4c3b504891cbe5598e81126a214238ec6d303a9181652582d10816223c3028aa307b610843e887d31c9e1dd430580a10e3a1cbc4b58ab08e5f052c4eb8e2e8e3b455455a4605a4e217de1d5839d146e44ac54c4595951e4b5c52588630f021f4c40a80a125ca0cfc06b8aa315620fbc206908f0ce610ac38f83a3156629ac848907915063cec53a417f82961b2402692d71d26483442d8129028a1dec0bf91550e5e1d9a240c78110c645f430586d302d60752219c59f0b4a17042e18573099e1f5455544318276050c7108a8e833713743ea411f810e047a0a5c595100a066c2d2814b0b3a10cc2189107102a170c2678fa10fda216c240877d0c0a17dc8c3882507d24554388867f814e3632302c19b0b4a052c2ce84330862441c40a85c3099e3e843f6885b0f02218c84780a122fa19cc06b8fb30bb220922fbc595033616940a5859d086610c43f6885b1f4225442b985f70c52250409d86bf2369176637986288b2b18140a5819b0b3a10cc2189107102a218c7049053119a22fc2ca840b081222942ec8fb911611656302814b0336167421984310b4a3e842b988c7220e20547048595119918160cd85a50296167421984310aee3e822cac5c3099e22da273c66d233112060a5819b0b3a10cc21885a50b29066e240819b13e2052c27388d307fe288c2cf89891392008c44a8399272a1d740538da08b0b16e407984e30995157e284930e89cf12040cd89f10296139c2d685a91296284499a88950046272498e8a2289cf12040a5855f029612040cd89f107b60ffc21984310fde3efa0cdc4810296157c240819b13c210c4219860511a616148c3894b0b5a19fa0cdc14b0902181446985850336139c428857f074a44ec0af89c91d26288a2c2c19b0b0a1204508860511a6202c3ff85670ade05ac502808903be0e9442789e08c0b052c240855f029612040cd91611296102c2d684330862139c3f6871d0ee621a40b581712006278444889c88bef052c2198431108d066e240819b112916160a584810abd066e240814b0336157e2cf8a22833712042af8a11086210cc0cd87ef0ee6161446985f70ffa18144a58481082216e41038e6702d61d244f04605886210cc240814b03361fbc3b9802313920f840f480a721b6263c2ca8789238226b42d0c4270e41157e24084310866052c0cd87ef0ee6161446985950f121fb44348509230e15fc4a5840b23821c7405090db135a05ac06b898f1e7616d492e855e8b0b052c24080230b09066e240814b0b4216b42d4894b1422461c28488d30046272480181430eee012c1c99277140a15f42288f65204a1b4c0b5819b13c2101430244e78902139c8b0894a8cff1b6c3f6929c86671afc1994585a0062722217c6f30e1d07b622884dd2545071628485b70b31052e0a584810e4a161448c83ef0902052c48c81c511a610bc0f981f103da12040a581c511a615e450285711c0e28422c2c14b0902427448c44e7886610c445341ed83da0bb40dc805f00a6361c0da8d34895721bc234420189ba44220a5c14b0f26052c100891f0956135c44f81c50ace15cc2b5890b1226114428485b5204a16140b5818f11ca348c47f44ab829621d40a581c5095615ac48944ab8b4a052c100891f113e10cc218933511ca102c3e588630e36413425588f28403052c44f81c50ace15cc2b5890b122619fc28493870b0a05ac0c788e511fe169c20185b509ce10cc21884c701ae218410048df8a12381c92282ed1e0d227e0a581c50aee227a46ec0bf019e008246cc45b270d2316221924a8297052c0e288250ae615dc50588df02b647f2412c56b1435052e0e286ed0ad6209203fc4f300fd03ae85780c9261a052c07548c38de61c62412c5a50b3610c42198825128e1fbc3e5886322fa214471c89870de60ef2412c825090627ba45bc86311331c6c33992a891030a4400948258b4a166c21984310fde203a10dc67301ae3eca0e2c825038a166c10d487b9ffe17020e2c1c50dda286a43cc6bf1c4120960e284810dda2842407c7d10489201624087248bb3066c0c788a48a2316dc14f41518a22064c0a88de4895719cc07a88dc8437169425541c5901607142408793123106360c1818d050d03ae0f983c701d6080c0c385d9043503ae07580e5004107160e288050b46203c21884330b363e82407d09d104a)) (q (ReplayFast.packedGroup 6 0x18442f986590cf9202e1ff8a188feb347426b86228f2f134c67e469f8f2e22b226cc7110da233f20f9c5a5184234246598da910c20f6c1ec8bbb269a32120bfc20902fe346c0f98d1b183a13649578e39176d136668d8c81183a2ce40118cd309b22edc1f7912b19e242dc62584ff9dda4c4a26cc023251a334a0f9c209195e307459c802319a63b5c8e08d190f02395c0f98c81269a3a4c5db41f3829647043c287ad0eb61e043d087751dae101c06e802319a60f8c5078291260e464416f82f7176e19ec33c8ebb014e044c08882b100da089426c87f50fe105fe104817f09fe07cc39045619776347419e8c8483e7103c0f98b3d0ac22b241f793670d3e1ac671c8af68d3f202c7278e4b1dc20d7c1508ffd210a03540f845618b4e4abc57b90ed23ae133c269865522122cc20f9c56111561584207936707de1a7c7fe8f3d1d7607c401c81f31c9e392c770835f05424214010469f8ac20fbc64287ff1fc242dc3b38cd7044231322b0c40f0ac20a6c34f86b0867f205419f469fa55e1a7a358c5a7177616747708d3e8ac315842d3869f0d621f2e2bb90ee8d631ac43e5469f8b3644ac19f8b9f102a3f8472b86719d6a2e4a2b0cbbb190a43c43b987791c9e1e7493a80a119ea035c7f090b70d0e0ba466b8c4d047a0e3c0358670856f3abc40a417f841205fc15b8e3910dd0ade2d282b710c2229c2cd856119622e1426b90150b861b4c40988151c9e1dd43058891200605ac43a45618b36102c76b91c101ba2ee43c0911907d21dd472b857503d244c434f8d10856f2d44610859f114905fe104817f09fe0adc59e8b052382393c71c880b15ed0ade10484ff111e082427f817f196647043c087a11c723aec7fe8c85014e335c14883df0ac20adc2698655116f466468944ff8b4a2b7c610859b09fd227e1ce882482ff22dc0bf8b3d15922c148e08781112b1dd472b884682ff22dc45f889f06763f8444a91c10c1602844d18b8502fe323a45fcbbb196616748e087810eea400c66b8fe10ffd22de2d28adf16a230842cf84ff89fe15dc7f090ff180522c63398014914f2c1476b8b3a914b2fac00f8c1e911f223c44fc891112b393c0f94891a38249d464c488f8b360cfc40988151c9e392c72b91c10c1645f475a816b0da621d60ea8c8e90df1694430859b10de102c43a89a107ce2cec65891c101ba1e0472791191cae204c2ba87110b86344432a84cf221121d662a8ed7190521be5ee89a1183d21866108cb31dae3472427c7ff073642dc62646c78816470406e8291200e1b4c363480b8b4a0f9c2cd881310a20fe430187108d633214358833f073a201695988128fff44ac67a47cba25631aa358cc8518be183e2cd8fff067d165675a8c8e8a8f1b6c60144ff98422fdc2bb84338b3621ea0f9c813067d027e0f981f10072105427f809f1e8d05760ae860e85af10342a34209956a10cc52582090b4a2ac416b8263154510ce10482d71546163c12287d31cae3ad42ca42d785ae29843588ecd15060a245258ab50e3e2acc1518863086628dc8068ddf153110ce16b8a610d623b3454184090e3e2acc33b8ab50512292c15188630e2e4b5c36d84328d6308242d28ab088630ffc71e904c84130b5c530843115621ac4525828915462ad42d987cb153210541048207025e03e40c888dd0a791ac655a86b1154610c455882d714c21ffc51b900d0f962a623ffc43115621e7e1ff86fd8732257a131c2a304c51ac655a843115620b5c5308ecd05461c7c5418863209a2aca311c3990c4500762cd88ef003a0bfa218c43115690ed61da8eee886310c455182d714c21f2c78b8a99223e3d8a218c2d714c216e414f84308d3f029c32a919e886316ec218872088672a647f08a8e8863292c55a85bb109e392c39282d714c210cc829881515321dd472b911f086118161f486b4886312f43148a370d7e10c2301c655233108c63ea82308bef013406f80b38eea02ca2cacffd151d10a63e8881310a2107c18c86fd269d0bee42093830c050b5e55a888f08520a9c16b8ab30c0a2a0c33b86272122218c3ba88690f0e028407080df016638e452540b382960fa42cf84bd03d204a401480b285af2ad42148605150616b4205888f0b2a2a8c122917f07ba1f443e98e4f1c96182c05087190e36038430882d70cf20ab439d812d0d6220140a58629226211742f982fa8b2b10a44028605150616b420583e90bee393c72580a10e360b5c2ca82ad153117de21483ed0ee621448aa84bd101618a489880a702762a3c35f86550bee489c165459587d2102c2068595151e3a4c96b8851146e1f141d293148b2b17dc412442994ea1654551840b245a1f4472780a10b5a392c38d871901ae19cc55a922d0fa6395c8bc8ab1130a10a22cacab514ea181454185ad07ce1654559865d21221e7c43180a71cae44c475d8a4a8b2b29d43028a8308161a7c52587ff151e165454c82f3260e1e0493a88608b2b1ffc5478a750d3e292c38f8ab10b36165475a47ff94ea1a7c52587ff10de2a62156c40b1c9e392c15687c490df44ac430d09d146d1ffe2fb8a750d3e292c38f8ab10b3616b417e840d1fb6204c3ff85c08d3f0f9c3028a83052216b420584e1109e393c72587c50c161c6415680a10e360bc40b586d31532035c339840d09923f6c34f8374909f1dcc4288847a2aa) (q (ReplayFast.packedGroup 6 0x1e64428875f16ea0f9c32e870d0d7e3b5c5c2912b0eb223c45cf823d172642dc7108e1f16ca04ec0b5806b073606f23afced7170a103c4b58799107a08f43acced7170a44ac5cf90b716ca01ac1cd863504f51cf60058bb922e6035c7668b850cee1cf45ba83e70cba0a444f3801325961eaa39ed1a722e619ae2d98599049e14540688ee287ab135439e410d82fe002c0868209174e0f54606866b19421d64639919112d61dca3acc59f0cda0a6c43787732006455466280a71f9119ae4d591c087ab08241ea8ba6882f105c33683f1053619ac7e491c501a205649078e2687ab13dc2d9848b18e6475c32a914d096200f41ea448b89ee16cc336914d096203441eac449049e3c7410b9178821b05fc5d3800b021a21dc606410d801608240bf8ba71a0e1d642d9855302063ee41ea8455231a31cc08680d101824be4010410d89be3b8c245810c8eb308245d38d07194219dc26f82a30eb21d7c0538eb10caa045c8848cfc822f01b408b475f89be0fa42cf91510caa396426a8f0719f913c627887d48e7b01b4319875e82ff05fc00586979c6211062d88519234d05fe005844102fe16c49378687020213dc2cc850d083623742258ee282ff002c220817f19424d34639829104120f9c2d88c0d01ba13dc2d6896b00262144339914b229a389432a930319891106005817f0412341c60685b109be1a5c7af8cfd09aa102c2d6896b0eae110234bc6550cba49cc639444199fa01b434b892d0229106e7cd850d039d05fe005817f0b6640ec28c81ef03e2033c2208f4887e70fcc04f417f801603e61448722801705fc00580f9247a1ca207cc0f91672002c68282090046334c1c58d1b07ba32bc1fd841b0fa61dd439e8bb70f97167c801473d81f2346c0058209195e05fc39485b91a0a0f7459c83fb0046334c1c5841b0fa64d34640829109c20c0432a914d0962033c22485991e3a093c10b8f9a8603395c4888f1481f3002c0bf80f906022ca43a48b3b0e7a48f4582478b9ffa2c4a39ec59b07f63bbc3c587d11c9613662d288c31e2d0c0607c817f09b20c04283923d0412134c267859b048a1f4c72b930b0caa1cf43d9d10919511cf62cd83dd07f6169450c430181f213641ee8209060205fc39e84cf09ae134c68885b912b61ecc65881031f72321c26582650ce6267c2d283810d791ece1fd86d113011cf626c80f90a0f0f742cd86b489b3082407c8301001605fc26c923d1a0e38e44e68c7289b3002c10480f90b3613640058ca102fe03e418085b904121694204850707ce044c2698cfd2332195443e41138b36170c77b8815103219cc72b875b21ba1c4406b86552432044a283d34d18e503e60bf820906022cf40058d0901f21fd2244c6730d7903e668483ff0b4a16e49a68c85245a1f44725871b0ce6437407f80f90882033c29e430180160824244859b0602141c5948b3b07ba135c35a46f18896093a283c00b02fe082424483011d9a166c28386f109b3328400f8d0686031224005817f06022ca456484d90b360fec777873d130113667668b0486031224005820902fe0c0428386f109b11cf63e986550eea486471146f18b360fa42d2880a89b30fa42d2924d0b361dd43be881510ba17042e18575099e1362283cba70a0e0f742cd8eef1e2e1ad43e98575099e198672b878d175d141e7668b848603141c766830107d2166c6398c5507f6169478486b50aea133c44745078b362e9c5ba83ff1c7e26d426784d30caa44245d744898016082459e8d0917761fd4104859d07fe38d464283db0d6a134c33688b687f3126c678400b82fe002c68d8483167208245db859f004639e4669400b80163b340bf432f9d763a6c79e80bf04ca2002180c5a50f95070e0368633090d007696b8cd4801722b40bf8209003a22b40bf84110386002c56441c38b4a166c0e185c307f20b2626787d48387204c40a8e4b0eea395c7f684bd1d6a18a458f813b10f22c4a00ec01d0e4106fe5dc923b19e50076241801c80eb3ad462f401d8b4a070c26784d30602007403a866d24361dd440a87d507f101d62cd86710aee1cf200ec59b037e00742738ca8803b00743ea884c803b19b420483e90b4a166c2e082ff003a205433987750592455411580a7097201d47c141bf8b4a2e142bb8d4d0b821b4c40b804b037d0c0624485a50602475c877865522122132180c3e906020cbc63d448996ea2ebc2bb83e7065f1b4447741c38b4a166c2e188150eea395c0e188470ce1070e2cd85a50b86205472b87750912070c5c284bd0c5215dc87f813b0d7e388464c41c3854e166c2d285c3102e012c40a8e570eea204c725868d08123bdc38c86790da606fc8aa84bd0c5244c4054813d0be61abc33088310f66141c3f741bf87d615dc87f8b9f073a0bf40ea816b002e019c0df81c302760e6c197822b16c912262d28489170a43b462a44898b3616942e188151cae1dd4423859b0b4a170c4098e4b08121c643698ef70ce6205472b8b750aee43fc1de8b9f0de21bd41ce81d509c23e0c70a84891c2522b62d28b3d02fe10444568cd723062eec005c3ef001522b67f088a5893633d2448c59d177505fe0bf8724911f31ec3ea919916ea19547fe84ab18bd21d63ea8ba690df393c77092750826338233ec14b07ce102c2cd85c31dee204c40a8e4b1cae45f41de87110d5e) (ReplayFast.packedGroup 6 0x2e148eb90ef21da19542b984cf0f65042e2cd810b0b4a0f5426784d305f60c063ea8c14821742742cd8b7516a20f9c20380dd138244643c084e10ae6198202ec59b041219b471c85a500ba2fac5c283010b2a214442d8e4f0ef61fac05091550216170a180c3ed03ae20944318fed193101761f685a51c7219b4104805d0836108c17d83010c56453217dc4090b36037417d89c08847166c2118eb5098621444cd8c0288472fdc7568cba883719b42cd81d70f0220544e085c309a6466460a41d78eea123202ec3ed0b3608245a8840701ba270480391190f024d9437b8e57081a35c402e86708397072c88f83f8839708240e581d708360e940d28422883708240eb81cb041236ac88f86e91b7a106c37a91fa884736f42d2841b23f61bcc877441b8db631aa0ebd09d223e1ba49b28dbc839710441f6842b0836133c2dc81d7039603448e3441b89c236c21eac5c321da204c4cd8bdc82271c8408682091a0a32842cd8113181a169c20380dd1382393c40991190b8615cc2678cfd00fe21d2089cca10e420434104811318e634142708425174e475c32a91090b4a33f41cac4d321d9044e68285b90b4a10249a68ba707d219b48cc879702250d1e31a83910e110c063148e930d7e3bd45fb42fba00e1e0488c8e570bb10b7e36d89da8563169c3a289c0841f0ffc3268421245a0f6c64288ab1775043608682b11a12002c59e820f05be30841fe85ad140233d449a87d1245a108c642839525da313216fcecd041d0ac6005871f021a08240058b3d041e34747668c210b5a137c49a88370562035c8bc86730c4e05c467a90b7189a18d434c869509aa0c02158c5ad126a1e643ab80a10f0e21a48478673109e1ffc85b8c4d00d618d4088827b014e08f475d8015177602bc642420f821a32cc10482b11842037416f820f16790ac616f810d1966002c1048a17167a238407f916d07322eec3e887d307b60bec72587750f4225d49ca81e50916163c09e8c850d7a417c14888f9029219ec33c86db0daa0ac439a85f50cd50c0632a91091a250b7e08682df1a110bee05380af229a19b464242df821a002c16f82090e3e218216fc00b021a2cf4104917301ae1c7c68e85b3196619dc1ea8f5f1a25083e1cc8f36821b0434104800b003a083c5828ecd15be25ac407420f911a3bbc56f87d3054603fc564413389362c7a086c209003a002c107813305f60ffc91687d30eea46443e882df001616c400e810d041e04cc17d83ff245a1f4c72b87d11c9e20bc180926f0d0e035c1a38655261627a420d4347868a137c8a880cf068d106e1a284df1cee2fdc87183478836208a19ac68d0e450c064b58c1e85f7091440587d084c713f47a9420f80160074086820f04c60ffc71c83dd08421f443e982a305bf25ac5a8426385be19cc71c829b09be154c0818fd704c60f745b283ff072a1af42c786d11369083e005801d041e002c08685b30aa6040c7dc914125f2338a107c3dd1c721e7c1078b5085bf040c8bc421184563902107c8db173d04ce766810d803a002c37e83350266083c5f5810d07ba1e22107c2450fa60a8c07f8b84826716c409984f71dde08443e8880b05be083c39e903a85bf3c1c053860311f1083e14882091dde1f4c3d087d10f52392c2d883fb09ee0f7417d80a7229623e415886730cb2197c10782df05ba037460a871b0e2e0d1c309806d0af2217c1cc858f0daa19ac4c881290292269439a42fb85223bbc3e983fb07ba45347128655136a0c042c78da917ed04ce1fd84f71dde08443e887d70f521d6c07f8b7502663c1c88480a70caa23e2099cb75052216cc27b8209175e3c74036813301ae45e426382fb042d04ce2d982df022219cc05391790de23b8a07fc5b3088204cc0f881ef11ba03fc7a446fd803a002c19a84f7269a122c0868f0b0dfa1cf219ac8e10039084619a8eee8297052c108473382961cca3c5c14b24cd1cc60a587308d87052c361475f82964afa002c14b00091ce60a587388e6f052c3f846b182961fe212ec14b04b9173e0a585ce8cd7052c3fb427d82961cda134c7d30e9504361fe83fb17d500760058209003a2ca4086871f167609a4564827d231a2bda13ecb3b04d22b2476692af15bd09a61448ebb1c622b7c71c80a7017e2bdc20585ad0cba19ac42888591c961e94823917d0e360ad458f86d30ce609f41a2917915d2017c1108269162519ae478878a82ff0194174410d803a2ca4005871f003a08240058b29160a2cec08688a715bd04360868ac90b6645cc33b8f5f166205fc26a883b15ed05fe33591a6821b0a2456f80dd0b5a043438f8b3a821b19dc00982910d6100760bf801d021913c67c481a0803b002c38f801c837b3c84258401d801606f400e875e837f18cc383401d9d9a007427887ee803b307c00e83eb225633cc0df84808fdf3b34104918d081e082426f89670fde202c9078800901725ac5ee4801a4e20ea404b8d69238e03440e747ef92ce25ac96b8bf68ebf002c0de875f04120a8c4b3883909e225ac3f747f580da4a223f7cbeb183e305433b929e8ebf45cc26f91a70ebe029c7588655096200f43358f4c8ebf469c2d987599e423b8a0dec00b0e3e06f239ecb510b5a102c2d884f704122e148e0878710d21c6c33990dd068a452c7718515104506f65dc800b0e7a08245a8896b0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103431e45d98a62222217cc3d705f1165637680468afb0a6c7eb441b9cd60a6c20783ed083512761fe8df4870f0e1c24e45658cee12622b0c9bf0fa113f62cd84fc8abb166c1ee889689fb0f7450c44d98b3a0f6c44b43cf87020f3a10dc8630f02423c10d80a0898b102c22885b51c9e392c0ff81fd01ae05ac92388350ce64a442b244998aee0bfa002c7630009125e2749246879f0f6c9534199a1f632520c9d163087e0f3c0c98199050e029429e448d8db6404a15dc5d30575057614d815c83af395c0eb448b81ae05ac9af41d7a056075a22ec6771c3511061f6905884471344111435d85360d720aec25102ba0f4a182c66d0e410576182825302b9109612884728847063c468441b864e0b121fcc5d50df10f5679e80bc832b06544a94353a56e0b2a180c29b07da40cc75c42fb8816088a024cef100910be61f183e117590bd60af91fc85d70fc48ab427f8ae62ed2135c59b0b3a2eb2133c44b01a212e2123c57d0a12237c4cc424589c21312112ce4f1c960284927908e8447169c8a7421985fa0dd2024c66f0cce0122102cd3d0b8905561ff840904d503361eb92f2817b02f4066409181223c44029820482a30e1480f4073a0a61b6c1bf8ff880a305440288219039206640aa80731a51083e3698c2e83f3169487641f38bc6176c37241cb85ea052208ac3990ab90336066802082271954100410d8446089408540db8ed20012069c3ff0b3a38d2056c497093102a683385e880bb1b6c670404781b601740238c85021a082468d80a901a602b45dd90f10ee6393c7258113081e48f461080a101ae1a1c17583d120a6099c67a4113990a2eec87887731c9e32cc4e08c21223e2292069c05d1a36011c10485a50ac202b6086909d0153017468d8047190a04341048d09015216941ff922d0fa21f4c7278e4b0eea417c38d90f10da619cc5dd80ad247a30842e380a102d6035c27084c920a633d43f0807f00c902b621281f2815301740238c851a120f6468d8209021a34742d283ff086215849168cb30fa21f647668e4f1c961fac0ad8c210142423c2ab80d70ce6159c89984dd1f364912023c113008e1c7c02e810d008e0fb468e80a9210e39ac9c890a5034a33d462686db0c6a383c95c91271f2e188400a40a980ba3474104810d0226011c65980a91dae3082054d0b1201a034c0b58cf5189a377c36d823f070a0d4c43240478226017408682091a12011c0548cb31dbe083c61040a9839630842d691c11c9e1f441228e7125ca335a023c05d1a12044c02383ff1c722eec1ed84210fa23b344b58c20808f01746848209021a044c68e8cb31c722eec1ed81cb184203741fd8a17035639549b1858f0fa21f4c3eb8e4f0eea1d6c3a081f903ce388c09480a7015202b48a88655008e13546e38d12808f045434d902d008e18cc39841cba01a2292089c05d021a346c08981cb048e103c14d908719ae48f46108ee10ee642742138bbb014e167413ec3e103d1091e08981cb00ba346c08682091966091c61085a71382393c409934d0cda2eec2ce85c1233244ca123c3ed0822034c7d18e9f189a33d466b85a52641072e089805d1a36082468481cb1dbe3084455869f1775072e02e81cb1a1109165dd83db1b51072e02e8e3917760f6c68d859d022619b465983fb08421f4c3ba91b08227017468d810d0412347426b81cb07da38e45dd859d0226103c14d908719ae0f841228c210b4e170c40a88190eea1d040f48e05014e04ec75c82c50caa19bc15e869b0d6e18cc8da8d12848b3b34089c05d1a3634741048e391776167408941cb80ba346c1048d1d09ae342471c872b1775044e26b801b1965034e1f68ea0801f044c1fa80d303e2003c12341578b6213ac80c40db8662043202ec10d0662036c20c805c81b7043410481cb00ba055c507827d183a0ff40118cd30e5216b412287d11c9e392c05087190e36035c06d86730c221384264845d176e01fc032835e84fb3b340e5c20900ba055c65781cb183a008c66983fb07ba36a42c789a48397055c02e810d0e5232bc1fd82090046334c2dc8e6719e20de42128bb70b3e1d7417c822c82af0174082c3ff0209044e1fa8156820b0f7421087d11c961364082407591ba3aea02ec10d0412017439280750046334c0898c8103964a345db41cba7360fe2089c075021a0fb47d183f880eb1c8408682090396427403a84cf09a63b342d2840f0226082413e91fb232243bc3b98e4b0de645f4180427d8faa31ea089c59b16a22dd45d783e723321e34783865510a221640538ee10f4a474a03ac2090b361a3420782d11d9a16942e18813102a1dd472b807507d60eac089919120422f741e88ee082272d445ba890f0cf901d62cd8113232201d20e5c721021a421c0e584cf05360fb43368427058e03443438f8d04fe00520e5d08705360fb420790a51f4636c435481cb226e3ae20e5c29b0d461aa48e882c70ba208e2089c59b16a23574338410b84fa1ac202ec10d0e42044c0e5805d195e08240e58c1d01ba101c0118cd302160ebc1d28c4b19e20bcc17d8c8105224c1c3d5860685f7307471c9285176d042e104802319a60f8c0e58c1d195e042c64083f9081a1b1a085c02319a638e45db8e930efe470202ec10d00ba0e941d58209034a36f421182de80bb0434104805d02162fac62a85a7213a) (ReplayFast.packedGroup 6 0x2eb42cd857712022eac03b886310d2395c3f591430b7e2dc426880cb23422e923a2c0f3114e1d144858ac5165e166c20486ed0ede011a485c7451ffa242a0e4c1c922a5242e5238bad0b36007c5d58bad0b3615dc3858907173643ec5d348ff88224d9a3a2c90b0dda10447fe8047081216945158acf0e8a40d4473859b10ca21a475e87eb0b7e133c26b8acd0b7223fa485d0810dda011c2b685a508221b6494a85b909c2219475e88ff840e05ac2a2821711fd241e36c92951a9a21942c88ebd266e11342dc890589c2085c122466f8dda002a329c5c509ae3a1c2e044998b7206e2079c66f114e126420485a50b3a458459784e301e60fa4339871b10c6395c3888655266624045799143165904ae2b6812a888b138c22280f30ca64ccc33980a711463b3a24cc66f0812167427180f30ce61262480c4fb0b72085c07947c98cd61cdc3e487c71f41137671088fc848f137412348ff889a0912337c6ed0cdd06e627082172332437412285e10d5904ae204829107ca16748b782ff1a9a23bc4098815103e19e4371865f0f8a1dd44f181b90256079a47cc5b91d56093a337c0470ad6167433748f38ce61612079c0f3138d23c62b984d891d315ac33742df8dd20b7c6de46838aee15ac58242178d063c7410b8109089212c2473c5770ad62b22472c56b109a1f5459e4017810e005a46fc21d167a1cf42b58d4c84f701c413d46ab89ea1f5214ec19126f9071e14e80a4830f13ec9664181a66a03cc2dc843f0302061c27184c704de132c3558840837716742d282ff0d7a071c0dd913e91070f441f89021110608ac61948cd919a382246dc921008d23662cd859d1731234e0828b1891a3496c71148cd9026392c49048c7a6fe223c78483d9147d230e2b58046917f205410648b79c121652456ce09008d229e20c937a913715ac78b41d783ae2052447c59d127d223627d80cb0cda251444340339eaa00e4019811a85bb0a9c11082dc911348547ed487d89f6032409048798d921c1442188450ff6395c8184875859e053c137486f8afe44ea3fbc4fb242d0b763fb8de70c5e3ed47e98f6684bb0b7412e486187c64bfa42fc18325b11fc61fe8eef0fa21f4c72781ff0bee07f2306d02b2665064e25d819285bb090416e860d04f10ace7a882b286d72f7c3f88bf884af095c1b5419d833a148c46c4859929a0482389c7130ee5213e280812280af07640438056908f1a1c24f483b81ce440a0a7c303029e3f0a41cc73b0f7e0542418d0670659200627d86f28ac7102c7278e4b0142182c06b816b21b249742b146f3882a19241018801024107060a181c10de60352274cf591f6a046a045c08b09d120964848718901f112c132480b8c6a25ca3b5c5710f3d1bce379876a9003064413747ff89c604943a3826e8ff318d49898fd51b691fde6fe8fd51bcd111607985b909c61112329c0f309c616e4998844589960aec26342ef81e237a42dc8fb909c6132c0cb8191098e09bc42086530966111417747f184422f3a0dfc56f037d1fbe06b892e8fc303a4077802104de238a3efc26f09691f362da80c909c6226a3d9c29126e644b47b445638826158a3d4c7df06e91e7e36c8ff925291d7e3748ed11b791b0e1108c3e84b7105412d445f810e0e9c22f45cf8ebe173c36182f7063913a627481228f330ffc993479780f200823c4c2f123a91aae27486aa800b00140a34215842608543e244938816124a28dc6c907c6146a3bfcab902fa2b0a3b7d03510c6395c75a8ffd161d1da633b8ea88ec706741ba475d8b6209223abcffd159d1d1e07790d28e8b1b64564473d8db22cf2398cabb07122b021a0c3e906810de61bc82f302911cbe97892e48e5342ac81a466582d61992384c16b0cca011a054c6db01511bf6253861f09411be6094878a8def2cf437ad2991649035606a90028de716443a346e18b3633da29ec56d0b4a1014371853d0b22457a34cc5a50ee61dd43be8e4b102a217484792530b851a3e20186dd1df114f67f881750d310a1e2bb887a837310246a687cd0dbe1b8434d40d582864722061c6490d1e03940dc853d01aa0f24061828704ca3f0a378c68706491b462d18a568c7b168c31e46b7a3062d42358c06b2409177e1c585de8afb03f42be469b8e6a19aa34cc6e320b5082e35f904b204e04ec1058b5a8d2b03c434743ad980e10e41d683cb06c23cb2338c6e9131919be36c8d4c885f101c67b44298fa248b210ec3dd07fe169478b849508521f4c7258e57085e3e9a0dbc21d21a106be1ed859d0b4e0ff40db85c1112e06bc9ab46679d262144727872e8cc30f641eb8a708c9b0e4c1ef8a0885cf0e8c173462b81ea18aa31ec4fd17c518ee076824d05d1158e125863b1fad06de1ed863d0ac644543b981b7131518f671783db0ac606ec88a449781ea1a1c27781230242125c86c90d7006300c404a403f853600fa24bc0f5092d106e1f78ebb1e7a0a1a063c0c7083509461f78ebb1e7a0a1c12880ed186118ae27790968c4303d434390968c27169c8c14607873a49c20fac0711a81049e2d2876f0e2900fe1f780c7024e00fc0fa44af89ae45ac8a1445188a212ba301c5730aee2b722e9c5d3105117d61c989d4895f16d425745e98aee2b52249c40915a906be0d784928bc713544b845638b3a24da15dc56305750f561fa83d48bb7)) (q (ReplayFast.packedGroup 6 0x1dd43ed918b059219b427e8bd111a22d5a164c14d26e60fec31e414d829a10bc7fe826a829b304c2cd86d1102a3ff444a8b4c80e321a494a4025802e075c005814d00e20b247fe802507f6168c2b580f3111e2b3a012c3fb0b462ae4572856b00490b2656d8b2d11822cbc46a8a331ffa2b141a085690d562c9a038c56d00e238e4164842f035e29a42cd8e4f1782204c8b38557099e134452891ad01963c1a164c56d0b461534368881f0fb60fec777888f16ad01c62b68e3904d610bc3688c13169a304440a881907d21dd472b87e903ce07a4388870f0276029c32a86bf059a12dc5e5843b0886302c26880710c6e121a0a6c0170b46075c0058ffd029a0b241fd8d5308421f443e98e4f0eea395c22291a503fa03840bc871d11ae2b343c58b408e3b0fec6a984210fa61dd438e859b1d96278c17a8abc8e3b0fec6a984210fb21fac567859d1c1111162228ae28593168c5628b2d15e62cbc489912905922c9a0a6cffd029a166c2ce854d04d62dec2038547a6d629a20a6c42f0da2205440f8e570fb64d046088bd92286304a00bd081002e42542ca4017a1021bb49bd83eb00161c741d580471f9a3a7c45285a50dd20f341fb8dbd0a8e005c9b290210f0213ec0fe81ff02d6035c02b814d0f2d1c760eb800b26f61bb48408ffd11f2243c20385a70976011c27d889111ea4d5c0b58b3d1f4a457c38e8cf4921f075c376908100163ff447c84bb15922dd44878bbb0aee04b247cc4bb16a2011c27d8c210b4a23d6448867f1e35229e83880469123011c42684f50faa15dc59e48839cae086a3cbc123024201e413747698d32079a39ac4e10b6a09148a584590df304248a6412d87ce04b236ac0810f2d0bb617681de8d9f3f8460446b1843a2eea26cc3e90b4e44649ab85c11d860bd2012c4d906ee0092335c0a7234104b614884070b4e17049ab90ff22be0bfc47788130dae1b5433c865f0f8a19ac09687348d070a4483e45dd95f606bc5bd45db810e1ffa2a6c59b0b3a2d5a0aac4f302a912ee2cd889088af2f8c0578a66888b2ae45698e8115c910de32e83e70ed10d062ce84070b4e4d5c88c85c1009a037c40a8e571d0202ca16fc5b509c6428a0ebc17700162f940eb8b7d0b3a324c16f822d191d0b7e2ce800b02ee2f942d38437033615fc2848c8d068215cc78d41d7886e432c0bb800b17ca165416f8c8b03ae2df41e0c59d04590b7e0bb85950ad63c5c64941d7a13a10da012c3f103ae0c6200bce9f079a0eac1f5801700490a762ca822d916a38220bbc29d02ee166c10e8437045a15cc16f422d801610dc0bb8fa9045a169c2cd85c1102a1dd472b8e7117020fa41e042f5809a1be40f342df88ae0bd464f422d8b3608745f34177886e002c0bb83ab17de3f3464e82df0db63dac0b592a082ef002c25d8bef0ad615cc65990df195905862d38e4f02c2171c0ff822d132605dc22240058052001225dc43700162fbc2d38ca707fa39c44478b8a88af15ac6504437886e2bf40058be50e5a1bb4647444580521cca21bd37b053b1bb47f082de82ab110c73684570d9e042425840f38b3610da005c00b030203cc453800b02aa0a7464543338eea2054704429da30e082e88f82de82ab46e453f8e711702167465385a502be082c62983f10b2a1b642b5874f11ea0ccc0aa420ba31a47ec87690ef194a1afc26785670b72085c47c84ca8017002c840419997122dac4e68b8a8017002c8b0800b01e6229c6458b01033213ec6538b0125aa2e042ce8ca112321b420ccd2d5170216742bb90ff0331002e079937b00162bf4649859b09062df43768c8f120e1b42005c5bb0dda002c2d1820b150e2c2c2b6853d193a0e747fe8b8b0b3a2834877874f102a205c62c83b90eea012c33681e903ce029c09d85db23de4964441858d012e1ac41cd8930841716ec376800b0b46166c105868309062afc222866d22de43fc40a8aff073a1532105c59b0b761bb40058ffd0da2205414e866d041615341ce82de8417166c3688817009615b41f58a410a7a1b645bf88f505fa0e74105429d8b361b4440a8e570eea15b42d1829d097a18a409d86bf1c4212ec87785dc853b166c36888151cae204c72583eb16d60ef429e87dd0d7e2dfc33982fd073a0a744d781c88bbb1c2c62844bb8e1629f2222ca2f157e43bc577412b8bba4a2a079c12b22c203cc4538923198e01dc4318e57081216940958cc90b36450c62d8e39088a2e3a08ed349215e03241e380c30976054c1018e7b0239248e480812b8b2a04ac48fc6ed223e19c2406c59d101919be5cc8b6d13422e5a095c0f3025638e42ca866f26fe23a2337ce390b2a19bc204891f09ae01dc00f88690b3a1fac7ee8ac0923f22645cb466f8cde1652483c895102919be491856d120d15962048564825703cc48f85bb125a28c45388a43152a04ac337492d8b7624b4491866e925b15dc20485a50b7624a42cd85c11026392c81a866e92532e648778c64924f166c3a74923963215ac36c859b1a99247e45380f309063324204859b0e9e246e3768cc4846f08dc7da8f66901b135c4064919902a19fe3ba8e5722aa19fc898491389a244a23a2c56b26b101763748dbd0db20172079c74501e5242e02388998b3a1d3e36c874e8edf22640234745a3724dea079c8a701e61d148b0876f1ffa2b123b7d2d50b4a) (ReplayFast.packedGroup 6 0x1aac2b4929919bd02c64098e4f0c1620543ba859d07ca121c90980b102520956727840b042a0952395cc110b4a1cac2688c0b0d56304a395d12918251c761eb84308deb0f6c37a46f78dda335237ac49d0a6e20c236fc7d10fa6051409f8e4f0eea171c0ff8e2313c61cca367cc650d563172344c56b183e47f460c85690dda307a22ac9cb17090de62c5924508aa043a071c66b1c45038637689cb183d036e7278e4b019b1a2430540ab819a0f6c2ce83fd0b4e4dcc13a87d10dd607a47278e4b042a051409f80ab0b8e07fc38c853701c2036c41940cd86f20f6c06680e30fa11ac6044884e8a5f029c13e4045808a3f5465a4447888e14bc7f280448d5f2e4454690f118b9060648f81810b291a6e4908c5a8d1f48f400546819486272c523464989ae1caa072c3fb111d020687c86490312117c0728875029e4c5c010810f01024a4a331c3a7217d191e7f88e3b019913665e084d714a107562ba8569165105f627d8177814a1e5c076826f20ca00820b2ca6721de2d5a02bd29919cd005e477865f0139001602b830902ca002c002854d002e23a40bb40058612059400b856b0009015e7388158800b0564738800500ae0c240b28177002e09ac115812da6e635143e8400582b239c41848165002e168c2e0881f0fb620543ba8177080e4d5c0bc88132232038406f805702b206ac0be9373000a2eb4481812c800b228c10992b1242627dc002417d880e0c240ac81ab02fa2dec78b8b7082fb228c10981e703d2265400240578612059400b856b0612056484e8165002e14c402b859b0b3a3f341644057861205641d583eb02ca05dc203815f26ae05ac0be8057079a10aa0bec30902ca005c0bb840726ae05ac0ac83eb213a14c40d5817d1dea07547cc8e1e82fb101c9ab817d1c922a7c323888509b101c63c380708c8f101c9ab8e4902fa2912316c407113106de0db8c028a732d5c5aa89a1147912b65a2909d17b10b265d182c917750ab6428885b1c9e1dec15644498b360ff42d384290426262a156c1fd0427393c0ff821505e905867238046828f08b463940e38b3a1a7c1fe816104260ab2026c69f0b3a0ff42d3922d0dd61f443e98e4f0eea171c0ff9213009a04a405880ab028e038c3a9876086bf0bd430542558c161ccc050422b8b3616745bd421180fe306a0b3c6ed118505960ac816507564dea0b2d27126f505360a68309004a39fc27e859482b305341848025053616ec840866d1c821c9414d840f064e49c20aacadf0ad22b7204ec5c11026393c40a840b05fe457c050860b13c6193c30886df0a721cdc7d0809d0f8d05360a6815921023ff40aa884d09e623944734155a10205342b3815502b205947fe82cd0ae62c9c10e8b3682cb05340ac856b0dda22444538ac8829b16ec392814d02b20c240b386ed0dee166c20581650e9e229a0b3c309004a0bf41ce8167059a42dc7d54167873a0c2401285a7100a17020b2c40b21fe22ec59284d9158505360a6815915a62b941f3859b0b4a43fc9bd85c115b20fac40a82fd073a395c11591ed0e1d05669bd85771fc2059c2cd835f0b4e170440a8e571026393c1089081061200940a685bb1c4a059437688a7034633dc316937d0772035c46e87110e1e195435f91990b1a14ac297850b0892056412a435f9fc2059c2cd85a50b82205472b88131c9608448389081029a198c0b28e250b76414c5eb83e7077a23bc35f86550dda1ba445386d9233230042c684d30a5e12b471542118aee3f8418480252102103c0b382110b4e166c2e088131c96393c40a8fa5081633ec770860b01420d7c847917d051e05b406b82e10c8e48cc5cf46478c22395c31486af1cae0fa4898862913c61f142f9864f0d3508462bb8fe12102059c2cd814d0dda16942e088150b7a13ec33f870b1695059e108862b02cd18f634381ec8c571cb42fcc6ed114d059e7f082112102191c2ce85f90dda059c2b6889082cf053437681a326fa0c2401286470b3a103c31e868702ce18aa2fcc5770bf1191e8958ba28c7b169c7d28ba321de2a7a108c14d0c7a41c45338fe104223024829886902ca1fac8fe8a9d183518f60a6854d0aee43fc367463b89a22cda31bc59b07d21da2108c2111841185e94c8d06826713f409944a78dfa129c32385fb2211029615080e7017602920b3c83b0c7609bc010844b02ce020c9ad45f998de3e9457d45dd81ea381a2dec4fd008d09567f982e904aa1a020ddc3ff0375164628581088a7f3ef440a44fd8a6219c2243c3e50b3a079a222d155242629ea1a0c4bb0d622e9a0a6c3091d9a00960128fe102990b362cd859d159d08ae5729021157105360a6801703ae002c16684070dea166c11542cd95b22b94200892684573ff4115817d0bf10b268cb817d1c9e204c8048e090b2216f4347422b91762c94561856b0b3613620a6c01703ae002c0a642118a7a30220a6c72d1ffa03ce2a688e8804b075c00b8025029a002c108853101e608ac46f40f38ad603ca115c59d0ead08461fd874f0b3a3ff455c414d83ae00940058adb002e101c4938b2e804b009400b81d7001615b42d1814d07f60b240b9842f22d206bc2c8859b0f0a1e0c72787ad1d7a1f44409853f26e6462c44e8ffd0bba19b41158211110e0a3c5288a9d01ba280430b82da859305341fd85a31ffa15343688815103e))) (q (q (ReplayFast.packedGroup 6 0x5844098147009a039400b8a73005a353c03f8c7082c3051c0728181002e2f64205804d14e616947278e4b1c5207fc62980d7119205820a3c6ed002e03940268a7303022f6463b84d7117a011a00bc6ed000a0604016804d01ca051c00b8211008e353c03f8d030b3622b2108c8131c96084437681608423205472b8bf32152304a066c3912439005e2d28a5d1552166c00b885110b6395c7278e4b0fd6170c2e084cf019a086c02340179552166c54583df077a01fc35f8aa11ec2005c023414781ca01340028147198e34340dbc26d0b29051e02681b7028e135c45e8594836f051c0c080e50b4a30444d08c12828f060407285a5009a29740028a8b07be2a9c55491291226450c32e84cf1542214447784c5023f393c72580cd008d0396108802d023e01340c08147036e09d403f8223133a039213ac005089208be631874918c9088e002899d18b906de002844917a9051e08f804d03020014409881f0fb6051c37681b68423047c0268005089229c20dbc04707fa392c0028e1d0d35051e9728bd4825b1bb42d38047116a15ac18c411f823e013437693810fa222bc023411f809a00b40c08005028e1bb40968047023e134c44d8210823f0f64117811e828f04b43768047028e135c4e58bfa828f141c1178bfc825b0414533411f80fe0ffc5fa8e69084102ae1ff889680af0dec90f404da19600b60db8181005a01340558057023e1bb42ce80d7028e04b43c080a0825b1dd444a90db1551047e2708c130faa047a02bc1b701561674026802d01ae04b42d386ed0306053c20581ff22321e0402b88951a1104b601680f5009a060409641b7815601340168181036e31dc6088d0d0b4e088c55390ed099e134c3ea8d008447060c0a786ed0c2e33920dbc0ab0b3a013401680d704ea169c11181b7101a2aa48948913099e0d02111c275005a0134055859d01ae03d40718183029e1bb4633840b04460aea13ac181005a013405580d717b220343958a5c836f29cc26b82fa8307138c3f040e389c603a407787e1021e110c2c5850d0a5102ae0c0804d169a00145c7802d01ae02843c08e5704d63ad45d6404d815601342d3802d01ae0ff40ff8e4f0fa24d52055c0e3009a06040c180ab14a9060e0718181009a16740c193730fa61dd4711889508ad060e069827481c7013401680e30b4e035c1fe81ff0b3a4cf41ed85a70d71038e0c083ff01c613ec02683db005a1bb43f08899029e06da0bbc177029f060c0a740e3809a0f6c016818101ea038c5f08bd307f6158421040e381ea16740c083ff245a1bac3e887d90276392c3f586ed0b4a1704344856b00ee2faa026c02d0ea6169c06b83fd03fe393c3e8800526e638745b6402d81c601340c0802d17b21bb40a3c59d028d08964318781102a03342e0402d830200b402680e3044a0f042ca43418faa2a82112c5a514ba43bc87684d31816381c46140e3830201345a68005005a291c07182251cc62e02112cb71171e1a1c464804725322e6c86c8b61262e4c4a071c181009a2d345b8802d1756291c2d389a1175901361a0804d0302034c055c3ff0d3e0f6c2ce86b50842134c3e980e317b5013622a8341005a01341ed859d07fa3d5c21087d11c9e392c11285c71f4e16d429b8208809b11541a0802d000a01345388a790b4e0f6c21883fd0b3a1bac2108145027e1f443e98255242101360d58005009a0ff42d383db0b3a3d5c375842101561b7a026c5a707b62a4c218804c88ab00b40c080050892296213aca650b3a0ffc13a922d09a21f4c52f80e38eea038a1a0c4550b4e0d040168005091212845b683d71b522dac46483788943122422a85a7068200b41ec93811b521f4472584a1044a16d41bc44a183ae232446d448988aa0d04002848916f22db44758ed70f262dea244c455068200b49c084490fa2393c2e387d90fd6392c0028b970aae3e9c2b385370abe011a22ac181168a00145a4802d0b4a0ffc91687d11c961c6c339845524660de222ac1810b4a2d14016853888931bb41bcc9cb008d0d060c0802d147a169c00286610682293c5218681008e0e34244923286830ff42d38a3f26fe4e043e888c71c7e393c72584cf09a2171c7d38a490a6e1dba13ac59d1c7d00b60c0802d0b4a3ea427d8733025a09d42ce86ed06821f546848ca7080e1d3a1a0c59d0e8a170440988151c9622547238d0884eb06040168733025a2e0420386ed174e09ac3a7412d969a2f9c2ce84090e9e1bb4606411f98161bb444a88bf1819005e2b48016821b037c33d867905ee0432072c6ef18fd02ee2b98b90805b3ea427d873301ca04b408f80890886162c8d08201005a128405d81090a160de208fc6ed07b6167427d81ab068209d47ab8e23014e453408f865508aa11240558c850b2345fc388444987b6001462f844919ad11561ed82750b4e15a437a845501560e24614445587b6001466884490d9d0d0637685a707fe075c44c8ca9071a23c2096c7330dda11541a08005025a272c5b6445588aa075a072c1810e660ffc7d487530b221bb42d28899182a03945f5459189f60224221858b0dfa1bac09d91990b224912072c57301c91d4e0c08b4526e61f4472586ed1f4e1b645a847339f52188627d92cd0246048403c88750c410aee64f84371a0502c62d3859d0b82117405841299f360aec41a405780ae) (ReplayFast.packedGroup 6 0x2b0411b8b1883f709b41278165045641c4166856b0e9e382487f840b102607ec5728e4b25760eb2127c26d02ca08ac83882cd11d22c2a11bc9191c1108ae0b2815903fe088e4698b0e842f0ffc0b2815913be19544c08b18841b1aac0aa41ff82ca272c1368b2e83f709b459241f981e221f20e3d27d09f906a6582826d1615069602a8122821f07740ef8079021d062e1f08815062e207a0b4ce1d1cea42a20b2c007212a42020b0c7491731047e270821681df16e412740178b6e005a071c4010d05031e44687f6807f031c01f40cd81de0b7a05bc1d7192102d60d58158804b0c2401240b18182071a047c5ad0cf9022e2ce8604802f15fc0c54003816e000c05a4007802e001c2ca4089899e45942e14007830202c4045859d000e00147048813102a392c3ba8e4717aa2f6c335827c802f022c2ce8017000e023c04486ed016208b463d40b1800a1bb4047808b000e02c462f8983190a02ee94286668163023c04588b50419023e0c08007000a2f543768bdd04da2f8a045c007002e427420c8181000a12b45b685a704562dec13690a916ea216c3f585c10ae6091c5b94007811e02c42ce8007048e468402380a70666484a044c08b011102c6003908109e602c41f3859b0f1a216c3f5808f116d02c60479081000e059400b8005233242745cc83df14a2162c37691a1008e0b24161856b074a1034363837b17162f145b4408fa102001c045c0e30d610226044858b09ea023c78383af04ea022a047c4f50886129a022d143044602c2003c1650b4e001c02280bb21e243bc047877281771674205874f00fd023e376811e80ff1bb41044045800e005c84e8005008a01fc0db8b9080ff01142cd800702ca169c00b909d0302001414288151cae3ad403f4045802e42745da800702ca005c84e804514a209fc26985c51026393c72589c11716414c85b8ba2808b001400b8007213a2e64528827f16d2134c2e2822110321e74066400782ca169c00b80bb0b3a001c1d78087008a133c86481692599001e0b280bb07ca167400b90810b4e00140038161034a1fdc0478781102a17042e18567099e3a4c364885710b648343dc877b0276484c053812101ae07ec0ff816b077e100c0ee8377074a0c741108c3c834b02ec0b080070b3a420400287f7011e205470486ed19950586003800519a205849898c4882c3420400287f6800f02ec8408005000e0582047c3e50eea395c909808f0e2105860b2859d0b4e15cc2e08813102a393c3ba9213014e0c2c35488588177420400b80bb075e00140d440bb802e427400280bb16c62e441108391176a09b436490a9175e215c2bf87b90fce015c6cc83a5173902ee2b98017210202ec0b0859b02ca169c84e80050d9242a4261885710b61cfc3f585bf099e0c645af83a5213a07e422a81a507220b720fcc0f50c4105860b28017213a00145b4827f02c21b6c36c8ba317760e942bf87e706f502ee00b9081213a00145ae8639173202ec0b281f906ee0e945c690470db63fda0fcc4fb0b3605940fc86a50d4208dc376914d02321244264423788164e3c09141f982ca102c1f3859b000a005c84e8b5d046e08f43768b931c8e218c4338e570f5a1c4432a8f8d0d5a075c3399260834b01cc5af4169814e035c90987730eea393c40a81fb0b8205ac8f240458b3a169c2e188150eea121c909813b014e0764245811a800f3d647ef844f046608d47da87e7008a001c2e8912282cb05942c59081002e00140b483af0c860234146844f24bd05a6840816902ca0ef41ef8017213a06042a681a503f21b2475a885110ae216c72587b90ef643c452983910442422c18e813b077e40d48fe804683f306940b4818103f2299a0d2c00502ca162c3f39081077a005c84e818116ae130c5a18b4b084606921dec017213a06040028b4917fa13843ea416582d2005c84e818102ca2d3c52f81f98b4a1bb446190ee82cb15cc0028181002e42740b481f90a9a16940b28eb510b6005c84e81810a9a1fac2d282858b8215a42ca41f996922fd40fc8a5882d3420400b8181000a05a4044858b0a021ac40928275074a0ebc142800502d2162c044801721021ac4280812504ea0ebc223909d03024c4c22b4285877a2f1a0b4c017213a0604002816917ea2d3c60d86c9098609b49068c01182a04ec1d2886e82d3005c84e81810a9a420400284890ae60a1427785a5219217040538168850b005c84e81810a9a15cc2d285c1102a1dd490980a71cae43fc840800509f61fdc0908527226230240a78182835313ec86480c5030e021c3ff874701ea06a40a7828526de0a32244cb4916ae130c5a584ef08ab053c22a41a584422d4436c856b1be206941bd41f989a607e2223c2331eb23f7c223445796921aac5fe44558fc21e5a224c14f0bb50ef65e884c317910dee11083911bdd090e12185ce86833ffc2e140e581ca3cb218cc39126950bee60d84af18310bb666789a119a10aee54a8a9312262a3203fcb9914862e4447b8b4909a601fa158c66f1485078617681e084eb02241768f1e81cb0f2c072422381b62142108c5a70a7e17020b0cb69176a45f41c886391fed051e1ef82210722422c18e813b05e2429a072c0f51fe502ae20591190a6e401a03fc5a713420ac433e405787be088402b404d8b4a02aa016cbfd04422f4200bc04d0b2a)) (q (ReplayFast.packedGroup 6 0x42418093020e1654007800104da002a007c093020e1654000800b1396003c59740938126120c00040ab83260472049c0010126166c4bc800f043a28ca049c00112f2060451d40718b3a024a012c94900fd00060558165000200940eb8ad50b4a01c48c18b4680e3000401285a50156059456a81d720e22f9c1ff838b17de17a42ae4025800202ac0b2802500e203842cd81b1041a07ec2b6845d17f506c6070859b0dda06c2070c001015605940128bfd01c201c400086ed16ae252461041b181c201c42d2800111d21ada070c00101560594012907101c22fcc0d883b517f607ec106c6ed17ed06c60558165004a00045fe80e1815601c420480e107c6277c10b86550ada23ba070c00101561bb407081fb184103862d281b107ae10c407041b1a0e2304a038c00101560594572807115721bb42cd816515be07ec571820d08b901c6055816500022b942cd9071043a2b6a00dc6ed15bd00060558001003606c42cd81d70c2601c20d8c165050e2afc2cd81070dda06c45828b09008a08945778e570c190a1e0b2907116021d2458481b182ca07ec3768b04803700040eb85a70036460c000801b0dda06c43968b84836302ac376801b000241c406491a11966075c0fd88a904e632942688c9e80e31bb420581d719ee2e1483880c9194246841eb838b195215d4026401b800202ac0b28b0a800302ac0b2802500e2000400d81b10b3633ec0f185a709c61bb4309842f112a20542e0857508a906c62cd86770c6e11740d886268037059401284e30dda006c0fd88cb01762c4a00dc59b080e1d3c0f1859b02ca2cec00d84d10801000603880ab02ca009400082870b3633ec16486ed1726166c67d844e8593166c67d840720e2277c10b934d0dda19547ae859119890a1e03880ab00020594012859b19f6169c3078287172e2e4c00d824709a22e42143d0710192277c37691a10caa0c44662421787c6166c83880c913be1bb48d0865511de12ac2ba8cfc80030594012800103f6085c1f182870dda2b2210bc165004a2b048388217161d0a1e271859b02ca41c44ef86550e22395c8bf821b165100062cd85a702ca0b240008287159a2b2400d824709a22b1a143c16520e21bb41438b2880030f8c2cd8165020e00041128acd1cae40a44ef42c982ca2b041fd9071161d043644a833e80e302ac0b2802500e204341d681fb0c26072e3768cd6821b0434316859d02ca009427181cb2006335c66e90df0036134466841cb8ee61dd4725821b21223472086c62d0b3a059459e8b4121be18ec00d4071821a02ac03886ed177501c60e580712445072e0b28ace821b02ac0b28025059203241d6907103f60b4c20385a7269a4cc43768c85034e195450b8cd70f660e2c24e86bd268a072c0a4816f02190eb60fd8165061f1bb459e42d38dda3422164c0ab061e059401282d3059203242d393310dda468432a831107ae10c468e431199aa332c268901085a7169c0b282d2861f0c3c37690711a110c3e18782c9a0e2059401281730c4e19dc164430fa0e2059459742d396821c741fd428796761c7458940df81922312055c0ab01be2fbc0db81d6848316942cd8a2d14b219a43ba8815033617042ba8a5e81e72b6c4a48bf281bf165406f80ab01e5000e001859481bf037c2ca417b8b36169414340df8812249c2ca80ab01be122c71c802515ca2ff45f1829108124a541c9886310d21dac3f58911153a19541008c1a81bf1654055848b004a0eb452c40ab8156165406f81d702f6166c28d417b881622645c540df82f6165406f81d704da2a1a06fc0ab01bd08962d3822481bf4dfc06f40ab8156122c2ca853103ae1cb40d440ab8b2a38e4003800501561cb41df417b93821e1c434802e81bf101c06f41798b6a4c2439a40df8e9e1652059c3d726ed02ae4e0878710d2101c81a402fa52a1652001d37f0e9d00062cd8cfb07c6101c2d3904d0cee10dc00d845d10c621944348e4b0c4e3aa426885370a6a14cc72b89e302f605e4055865b0cae1a4c3f6870f01be12a43e386c501661d343a887390fc61cdc001843d0c320b4c120873b00020c44187802e895b0ff463285471631129e51886e1152912863118ac087f7169c0b2810707f622cc58b8b190b363b2c4c087f10caa277c56044918f9a42ba007c00f000d122e71c80068913091c30144859dba09aa22bc44f177502b61d1824b01590a7e136829e815b37e40568dfa80930a6c1f680491d7110be66a8b970b3a10ba22ac7d51995113e3078b50853f252414f8a50888f15b42fc442380da0b643198485037d100656487d516610efe518826d14750ef61368ace875b09b4533414d829a28c21bdc44f09c212c416184b286671dd413e41a180aa068218ecf591fbe07ba18cc4111fa10c5e07a88c885bf1a1c42380f51d890b765bd8b9904422da2164cd0d11523372146c91d16fd0a161c583fb0ab909fe5668431157d08de8b0823684eb03c437942379f5207ee0fd823704ea0a1413f9071016a226c146427f83f608dc13a856d0b460a142cd85c1102a02d427d867f04fd0a363968bf2850b07ec11b8275016a1cb45fe427f8e5a2d2213ac68f046f09b411b424f8ada168c2e0881f0fb6252467d853b169908de0fd894926f641c4396916116ad08ae4e5872d182507ee27d8165045641c416681fb02b2) (q (ReplayFast.packedGroup 6 0x33e0168011016a06ac0678e3917fa12b40e540cf805a004405a80cf19ba2ff426b82730395033e0168011016a2a2c3158a58805b00b400080cf0203032427d831723420b7a016c8a10059033e3768379005902b60058046805b042400080ad0016040483880470ce200440808117000202b445580b5019e0b5c5f183ef1dda00b46cb41178202004405680010e5a229c005c687001503662d285c11026392c727840b0142182c847917d042a03640b686110c9e1f22056c109020200442238101002202b408b899f0a7a17e208bc6ed0002004408080cf015a41c4023872d184d02b605686ed020241c42de40ad8dda00040088101019e045c26b85c5102e1cfc02588190e821fa43ce875b20e206ac0238e3904e604741c984c108462f4405682fa823b06ac16883930296108c5e180ad17b5045e0808011088e04048388001022e144406785bc822f38e4080907100221bb4023891d022e299452a8a5b07261b6408e8a5f09a2415c0df411d872641c410091a105ae19540538a5310fe18d499c87a2822f1cb40084101820204260bd801082030004080923d002208ac16941018202041c2ca8101002200042b68d0d09ae09cc2e28c131026205c725873f07261b643ee81bf0ce60d246814105832a03f2080c2d300222474673810101862aa2080c22b002100963968a5c8023122c0ac80111632166c012821d161d00960089081091605640128107000204045868105099e134c588923d0d0e4aa456b9299008d0416245801102b2040458684051632166c2464101891605640088b190002166c0128107019e0a7456b4011804a041c2ca84fd0202004408283ff0b4a122c57d922d0fa2392c82f8025020e165424585310e7900462d2848b004a041c008859b0212011c08e85112152216c3f585c1091200940838109008e004408b84cf110642a208ec48b004a041c08480472102000408e84d30c7a2c9a08ec011022f166c2d28340821309b4008c10109160564012810700022cbc57d83ef0022011c2888ae5216e13fc5764011891642040008413004a1b6408484cf09a62cdc91e868715ca256c7b59007064a05ac06b801102a6089a084c48b07de15ac36c81590b8a22f440b8ae50e7e23fc16b8dbd06ee3bb457683630e0e18bc7894101800201c484040fb8c8e1652070c749162d033e1f7832e81673b3400040b187464b1a03bc22d000501c61fa80fb0d0e104c0ae8dc4805f2cdc3a48b34804b00940b2907102b2088c83881ff02ca00bc1ff8169061d00be8388165032500962458159077e01fa00fc0010d0e0824005c5b524660404059400382ca1652000c003004a000448085948007009400f84e1005e00042dc8003001625242b68b8b023e0f8c47790dd0caa00f2017c025000216e427080ce804b000403891610b2a00042d2801f005e01c401284110006002c4a4856d051a2e2426b85c510321d6c0cc8b8b07c6128c32a82011706045c3fa80a701ae12dc10180b1101d0096000807122c200bc00f8003001600945204071805e007c001800100161bb403889490ada01dc5c485df170101c66508b8507fe01c203bc00b1292071c520402f800216ec2418726803f0004001800b0dda06a400080030dda082a001c01f020e000c000800b0b7200bc241807709c23c74376811f008e437412289490ada035c01e86550212114c07083e311dd03865da84d300da081203bc01f020e000c37680770ada011a03bc01f00ee000401784830b4a17042e2859d023901de00180010dda00bc241800b10262054725877500ee19a494a8bb8805f00042dc801f020e000c204800b005e3c743768047129215b407084e1023e3e0c26582f9007a1954336810911de2dec2298bad176a0e2c3d988fb061a0522070c5a501c2194a08ec59b09ae2f02070c813102a207c72587750fb601dc334853b175500be00085b9003e041c001802f0dda011c2b685c5099e0384067c11f019d03860008003005e007c08386ed008e15b42e284d70da2166c00589cb1a1900be00f88131c9600ba067d0dd01de033c471402f820e00ba059c245248611642cc88dd0a1e1be2049c3930ed5007e000801f22c201fc0008003003e45842dc829f0015007e00f80011202024c00185a50002002c2ca89490ada291c1428a50812700044bc8595000225e400588e90b36272c554401f80061694000800b2306000c0008fa9090645849bf8565149d003e22685ea8007007c0018107001e1024000800b0dda242c1de8ac8803f000400f911f0006041c2ca91870ce1000e00f800f081200048b08002803f10242d28001001616e404980e1003e02cc3e88e4b0e3619cc08e859b0a0e26d42678655099600f625884b5007a03ba08ec001001602cc3e987750b4a003c2048acf0b3a351c13e84d3014e468459b401f801e024c0708ac50b3a007c59684e1165e064c44a88151a9e1f5459340e181260384000800b020e06da070c1070b2a000400589cb000e00042dc80e1000e121400f8d0c8127003c2d280010016024c08e83e3030208dc2c2867303262084480827e83271bb459441818002002c0078093023a166c20485a5145628cc0c589f30b861bb42678230823b003c04985a50002002c59783d714761614339838d0d790386270866d023e099c0779152812710240b28002801f) (ReplayFast.packedGroup 6 0x455405384b70876110c35785750385007e0178045013a00b400f8595016a030204ec02f0b4a00b400f804500360534549808b14e2197415d866b1d6100be2d2802d003e01142cd801b002200045218b9705622b0426b85950a4a170c2b6853d169220645c6875b005d022e2ca856d018100b607e801f808a166c00d8001005a169400f83e90166034c06d8595016a170447788151cae18a42f9809d1d9a03cc3248bfa805b01142cd801b005a0874663402d803e011404583e90006168c003859b0036000426b86490946170c32a865b1026205440c8e4b0eea395c3f48ff1097a4554314802d0276029c35f814f236a12dc661843b089615a42f1809d186a15f45f9408b808a007c00d8a8b1526022c26784d10faa2a32022c01b000201142ce80ad0b4a337454a84d7067a31942928ecd17f903f600180070dda037e1f68fa30ce1034e2d280d3067a331a06dcc5b0c92318a059c01b029a175c54540ad808a006c0398cdd0c923322039c01b1529011600d80111731007e00d801114862e5c26b8b8f0942007c008801b171e290c5cb84d70b8a204c7258fa70db21652017c0b308e6005406b867304be049c1078b5c805b32e45448649197d006e056802d00e6006c00083170d5613ec16f8000803701cc01680ad003600bc2b685750d561bb433483e10b3a34444c4869919fa458460a402f805a01cc056801b0d561bb40b280010b4a00bc2b48b3b09a2244c2f3808b15ee195406c81d4805f05940838001166a2cc40e38155005e011459392af15e901ce01680ad003615dc0b28073166e15a4187407382ca0c3c2ce8165038e01cc57240b58ad215b42ce85a50002022459a864909ae02d459340898b3a110c04487d4816b3a142e1407381b601cc8d040ad82ce006a016c011003600b44738577002215cc1238ac680e71dcc297402d8036007e2b58002803700b42ce85a50b8220543ba827d0cd2204c72583e100e602b400f8165000202d420282f305fe1f14339828f0872006a05acad9086a04ca016c01f015a01cc0088001016a037c29e80fd086a00b207ec49b01bf2d2c21a8671173d01ce00f810700e6169c00082d10b3a0f8410885c1028a04fc409881504aa0cca056c01f00020b4408385a5015a16741f085c1102620543ba827d1c0a051409f8255014e19a472580a502ca16ec00d827501e210d48e184f5180e046c2cb858d223a099200dc0a702ca006c29887dd0ce6138c07a84c9234205fa056c01f00e602b206cc0cb1d7102d60b2801100022ae411b8435159102b62d28165000216ec05680b5019f09d427d8720816b00440bd8b5680e7007c03981f70b4a059400880ad0dda115a056c011059a21ec567407382ca004439683bc805b00443768b50803f007c01685a500e616742e088150eea395c3348eb50b4a16742e088131c962c947f8859480e7007c2d28433005a00445678a51174614f4023905300e621a435f87eb1cda2a745da402d800216ec0038003005a16748b788150eea09f405385a1000609b4001802d22de204c7258ff1103e1f6c9728ce6805b000c1368003002217645d1401f805a007c05a80ac818300042ca83ed056e45ba05ac59d016a167400084130b4a170440988151c961dd4334827d1476029c0578afb0b2a01243ee8253116102b6056859b016b169443d40ad8022007c0168001015a02d402380c10c2a0002060cb57216e0b7498b8d96816b004456785bb0e4200443968b57247a0002056c0010826165405680b3020611ca059c3ed06ba39aa00fc01f005902b6000829b002229445ab8ee1102617146a784d909ce2ed2016c0010b4a02d4016859d0b8220543ba8669015a0ffc2ad82c103160bfc1bb83890da619cc2f68aec815b16742d285c1102a1dd43348e5700220be40008b2f11de18a42ca86cd013a3b34079402d816a004417c8001015a02cc1ff802d0182166c1668bc10a761f643f58a9d176a48f41238b57115212ea059c0b5015a00442d282f9175a09ac56288ef0b82205472b870f0d9a1b14059804701b243ec5a640b58006272c001826d016a000c8b788131c96000472391f5182502d600189cb0169030626b8eff0b8902d6008826d175902ce00880011d9a093a056c01126fe00b4523404d88260a6c1f68eb907a60344060830301fa1094010402d87fe0f5c00880010582013417f86d306ee0e2c39886730bd9007e0009391000d00460088577003e41c400085bb005a07e4393402d805a0004080801e805b02b40168011016a02cc5fd874917f902ce05683ff005a004405a80cf0166166c91687d10dda393c5348cd6819f38e4056802d002202d411740b3815a0f641ff85a51e1102b600f9071005a004405a80ad003e41c40168011016a33242cd85a50192170440a8e571c72316c7ae914311de331c32a84fb096902b62ba80df1985007e059802d002202d40848577003e2fcc78b8bfc803f000406780ad005a004405a81090a7a2fc42d280cf17fa166c2e088190eb600044558bd507ce23bc32a801f09c2080425a82d717ea029c5e384d321f904260008011019e04240168011016a1bb43968cd68213166c67d80ac803f0044067802d016a06ac52c840b094e007a067c0cf005a004405a81170b4a04b40844117819e166c0168011016a296467d859482132fec4d08e3917a9))))) (q (q (q (ReplayFast.packedGroup 6 0x281c66a40f989f21f7a020c19501b22fec02080f9172d01060f180cd01b22fec0ca90fb197e094c66390b10db636f41fc8f4b0aa215540204253819a2c5c0ca83cf060e1f4a000c0010c49093e00083c4848f0004747424580020d9a120c00124a108de0008ec6846300044ee422f80022b82116c00115f108ae0008a1e84530004449422780022a6a112c0011509088e0008bec843b0004583421b800232da10bc001135108560008d1e842300045df420f80022a92106c0011935082e0008ba0840b000465e41ff800233aa0fdc00119f107e60008d0e83db000460e41db80022eda0ebc0011a3507560008c16839700045a941c7800230120e1c00117f106fe0008c0e8377000453141b780022caa0d8c00119fd06be0008c6083530004548419b80022c520ccc00119a506560008cd88327000466d418d8002233a0c5c001167106060008b2082ff0004565417b80022cfa0b4c0011665059e0008a7682cb0004644416180022f7a0aec00115d5056e0008c3882b30004615415780022f3a0aac001187d054e0008c4e829b00045bb414b80022ea20a4c001176105160008b9482830004526413f80022d9a09ec00114d904ce0008c46825b000426d4127800228e208ec001170d045e0008cae821b0004651410980022ef2082c001184904060008d1481fb000450140f780022ab2079c001199903860008caa81bf000463e40db87ca067a06cc0cd162e03643968cd481b3000466c80d90b96000466c85af214103660008f4f19b102e6861815b029e162405c818d0daa076a069c40b0b5a0c1c431878122fa19940fe40cd800233642c48001234e3362065c5ad0ce902d607b8264811f000468580b5011e15ec684408f8e46023c4808c12811f0cd4686808f0e5a2cba060c393038102d60008f6d1a1502ce2d98598811f00046858503011d02b6000875e813b00046698bf9253232f2047c5891e15022e000836a803300043db87a1152229dc00c8a6c81130aac44440778d4a0d4a026d09d009a055c39140738d761a14372404da13a1c92022c6d90816420a017c24b2591008e114870e803f0004011401d86fe4b8a00dc001156d004600086c318d9001e0008d0a800b21cc42188451c961edc83587188007138c07a8f7b0bba0334781400180023b34003815900060014000908707e2006c00f801d00223abc43187d3092a41b2008c01d000e056400090870022006c2cd8003119a2d3200ec01b000e05642cd80768037001c0ac8001210e000c00d859d003a007c46685d917fd007e00380051cfe000200ec00702b20f04001401b80222d5c0038005000205640018011253239fc5d140078002006c003801d0b3a007c0fd84fb005e10d413a80450e1632ea017c001000e007c18b801b003a00bc0268007003e07ec0868bf6809b001c00f81fb02ca006c0008317162500be0008007003e07ec00d831719ad007e003801f22c200ba022c165038e2c4a017c01d005e0fa4022801f000e006c00085850ce606ec37682ef198a14f465c4045808a00be003801f22c200bc00f801d000e006c66483db11e606ea017c01f000e059400d8001038e10d4589401f803a001c00d8001003e16940178bfb17fa01342f384cf09a21f545fa404d8caa197406c8bd4805f00bc00f801d0b3a006c0008cfb009a4abc37b801d0b4a0fa42ce8007020e006c00082d10c6e1a640a0813d22aa0954053881310a217042e191430aea133c7838c5c809b1bb400e859d005e33ec00d8cd6805f169400f801d0b3a001c0b2801b00022c5c56b840b16320fa495782ad22862bc200fc01b003e01340178bfb0e922fca026c01f008b006c003816501c22c3a00fc01b003e2ff4017c01d0b3a006c0d78cfb1235007e00d800702ca2c6200ec01b0022000400f801d000d00b60658426803f004400d8007172e007c5c7802d22c22d22016c011003623640038165158233ec3768b92803f004400d8160803b07ec18b8b92800f000400f923d00e601142d2802f072a01349bd8419000e00b400e801f00360004044863d17e9022603985a5008a00bc87684cf21e21dd4026937b0832001c016821b003900be0268045011201cc017801f0036066c62e8907153900b602285a5011201cc2ce802f003e006c67d856d21de00b2044c045009a01cc2d2802f000e006c578839523ae044c5884073808a01341f4859d0b4a00bc9bd8419000e006c00082d1029a29c4039801d03362a342ba85c111de204c40a86550eea111424380a7005204ec09e870b096e0954544844b048204146f44073803601140268007029a167400f800119f648f4120404d8b4a00bc003801b002201cc58c857712510116017801f00021a3400d801105a223dc5b68b99009a023c022404d803600440268b931486007c00084d30d0e07b45c8404d8036004400f8007158223640008cfb008b48f45a4402fa6f6001c00d85950b4600bc02280c1011615a40448b10808b004400d937b003e000446c8595000e2c6467d853d0cda2ff40268cc0805f004400d937b003e000446c8595000e2b0467d853d0cda2d240268b8c805b1a3c5ea4007800e000c37680df26f5007e00d80450b4a00bc04e801f005a318c1ca808905d900b600f802f008a02742d2802d0b36006c00884d7231a170c2f38af1102a206432a87750fd2) (ReplayFast.packedGroup 6 0x3f840a280030da6033c0e1917d10c6395c898865510ca1cfc02a815b0e4200fc27d919901e618e4383857902ee066a062c0cf00ee1c8402a803f00123f841f184fb111a03140e5808b0d923a4c42b87b90642050c0bb822e818b3f843908055111a13ec063800907c601dc01f80030da645f443188651cae1cfc0628287027e08843648d9b0e1a1c14381847d0caa46640a440c580061b4c8be88631cae3a4c004407784a21c8202ac3a3081e10ac1e58848807f103c1bb842b0796212401f8721029e05f201fcfe1005b00b41c9839102b900b60ad839b0335002600481530746092c00186d3081e41643b283cb02d63f5c3c780d71b2a0412004cfe1032600241f68165262600241f682611fc2064c0018fd51fbe3ed4289836906c607640bd838f10e10026130907104223f840c98003081e3e8c215817b06c60d941ad8143180e0414004802d0a263c347da402d9faa180414d80771ef90026130819307c21b4c789861d224e4ae40b2830b0e260792001c055000600b400483a31fc200fc0b283ed018900fe10a815303260a9c3fc402d80aa002400183a502f63f840c98377007e00b410881050286102c8f080e4807f01540018009074a0e8c0a98fe103260fbc01f8eed02ca08842f780e5892e075a062c35d021d0296319909e812b18cc31a8c3680ab1d7400483a5074603d42768121024600c407681a50149000e07a80090746000c390805505b20d5c05283a50b3e0fa427d81210246029c062826f012a143409c813b03d61df442e878c80ab078c1d183a51fc20d8423982e909d21a8478982ee805b03c44004003805a015400483a5074603d400191a70be23dec155917880ab13b4016403584663d6401a8124805b00b4019c68d0e4100b60169071021100b6004802d02d6301c1d2803302fe072c0b980e4806705ac0a3402d801200cc01680d7023601540a3c0a5083501561b082e90d46048c02a841a823700241d283771fc205fc0a282a501cb125c0ed4033874a0ddc7f093930d2a076c0bf82a5028900b600483a3074a0ddc7f08033014a106c0bf813f028a072c36482a5122a076c3c087b71cae3c3c32a802d09f61f7c0a380ca814b00241d28fe1210a03b416c403386c2211a004c0e505ba0b7c20993671fc23cb41e483ed06da0dbc12582e309d20294176811b00660bbc17c82fb05a6064c0d780090cba36dc6cb869d04e10b4e1c78d991af2088416942fb83364c4c11642f989d21a841388d9685df054c09f815b25ae057208dc2cf10be1b5408d42ed89f20484170c26f026f04dc88742df882640da16ec2e11f250b6620987a885a7050c06541358af6245c09a9024859b0ffc204810c859303cc364810085831b6c0ff42bb9d9a089200bc2bb0b6e005c80c42bba30e1c9215bd1610e490ac633b90910c4e3dcc2fb8862855b053459a42ab80b2123c420429f87ba4892146c39323c109a6183826881773a9c05d427b900624aa0e0c3ff216503560e0858f01a908661c982a4829b458419a40cb851a05340658b45053e2dc45bd83e3216205ac10c8abd04f61b241528b7521f62dbc20286db1d92242438c92f70f7d0a962d486d90ae221e214fc28d04322af41c583d701962d148b6932f0fa22dd487d8ecd16de4b8c5b5428d96f60a340658b4516e205342d983dd0e4613ac80c8f4f157a2dd414ec399265d0a365b6828d1fc22dba146c28d0bb22dd2146c0cb168a0534144c5b31dd109ee0658b45029a0e4c1bf8abd201a2dba12cc5832141032e0658abd04330cc40a641e182320782065c219081605343968b750b02032a10cc2190e5a2dd210cc2190af6053210cc14d0e5a2dd42d7905104322dc41438b7922562dbc5b985790c6606ac51f8ed700da2dac85b80970c963542065c4e5019508661cc828d16da1cb48958b7516de0a245bc87af16d6104c12c8b590c6a462c3e887d71c9e392c3ce860b22fa05ac369821908a208f413d8b7285131cb45ba814d0af60a22146c5ad07160f5c1fe814d115211a424e8b750fa205ac72587ce85130a1c5b883fd029a0e646a99353083e2dd451287d0850f1c7c0a642859d9a06ea141d161044509fe8db928e84fb4b5c00f80b684eb447c106427389be48dc8a8426da70621042f842658b62137c0de91a6807b16c47af84df068a4e14132803c84d701d402f834484cb17446964171803605c484e812682e3089c0d4837d090606ec0b883e305e6100c3648e3102760c7c81782830f69097e09381a9044a097c00d41f387a60dd40f982a484bf1b24049425587da48e2129c15d02e6055a0cac86310d2401c3ba878706bd043e14d80f508e60b9420983b081f315fc08740ef860a4cca06cc0b7021a08744548222819b002466e40418af64282004c0cd162e065406c8bfb00122e5c1448cc707320f74020932f19a900261298cc7032a03645fd91732162016c2cf83e9019a2c5c0208cd50ae200240c880ef06ee09543fe87751cae44c432a80f91526436c0f48c63014e3eea12ac19501b22fec2d986d9216205ac2cc85050f2103be0ca80d917f616cc7af8ccf216205ac0668b1701de012c8b082d9152503be0ca80d917f642c400481910b663d7c667917300b605ac0668b1710ae44c432a80f915261db416c4009832a03645fd917321620334020800901dd094e0668b170082)) (q (ReplayFast.packedGroup 6 0x245a784110292046c5c8812b021a2ebc0988fe11c8a1c7c0208b6317661014405413187d64ba2095c009169e05240868ac7201a036208dc0bd174a05240048b4f216205ac0868baf02362b1c806886d0081046e05e8ba5029200245a790b102d6043410c8bae801304345d780092532010208bc5ab02e615c41c98878801304345d780bd174a0524723872d0db221a45638787074a182c6de816b0b12077c0ee837302be2e4400486c91bba14d46eb410d829215ec8d38148817b1bb41a58bae81432ebc7f18c7a808307fc02084f91e9e0362020ccef0082337c0ff80a10e3e33b2050c0a10082337c0868b9d090630041f78ebb1c622a5c76b8c97081e39ac14d8329107a3afc76e83b3049a02f2050c04119be07fc0868b9d0906300454b811719da3b5c64b840f0236028406b91a709be12fc06c411b8082337c0ff8c691d76029c2418c0107de38c43c087870f4221a437f908f051e19cc75f826b22f1045e0208cdf0e3e07fa086c117021a300208bc1ff0b6642842bd80d8808307fc02083fd1cde154c600404199de0f740208c01021a2e740268b1d23e21bb4674410d90ee07fa020ccef03fe16cc1ee84190212214c20f87d11c9640d40208ce8821316cc12c80d98dd236f436c901a805f104c017408d82120474749885b0ef602343e5821c811b043406c8109023a3a4c4288e4b0236083420683a51f460f2409582231d4e45f4046811682573e8c1e483a508be096a08dd04705050436086810982361c9206cc1090256046c06c412b8212088c10b80bb0239042611286c907c6042410e804d023a167c0869187022e008c13a410d823a04341668ea4821309f408e811b021a272c084411b8906088c84e821d0e5a042206cc309009a0364084c6ed022d03e60a98391032503b60b8807e81c73b54087407787da4ae47cb85fb00ed027600f807e807701fc00f809d0396082c0a2803b08161cbc179837f22fa401c0a5886501ba1f0408e834f081e410411e83df107a032a04ec07f003e02740e181c701c610141f08e931d4a21440df80e78db610141bf82f31c961ef400e87c50e2e0d3c111828f2159027603f801f013a08c410280bb03f50276955807f013a038e0198000813b037406b801f0e424bbc74980b71192027203fc725028201fc0dd80e3035208a405d801a81c7038c113807f0376050444f801a81c7050403f81bb00660cec11480010b3e0fa4123912b25060654823408d831e3f6203fc725009f013c0d481410036167c75a88511c9603b415d404f9fc201fc1f58f2d009e046c1138fed10c6395c432873f0f82101403f80e707d60eac09380e3011a071410440e387520504898865508220c9c07182a110224b4c25b407f844a03b443287c11c860ddc1d5839d0752049c113813d047e49ac03f40e781ce390a076d29500fd039e08d813b0e4205041d5839d07520cac0938227048e013c09e84050e32167c1f488630eea395c0f59131014e19548d58167055e466407b809703e9038e8a3832324e102361c3878911d901a62cf84370561015e00f8227041e049c1c083dd0f32165200bc017008d0046008820480771b6c1054007850236aa000c04f020e00ec00380010325001e00389cb01e9010e279808d259d00ee0fd8043020a100c01d80ed02f60ebc02786db0b5a1c64434878700ae470410d4057881e49c49b3819326360842021c03b01da05ec1d781fb230e10440eb8e9f0dba064c374837f1c0500ee02780570e42013c076817b0e4a07ec36d80e300d20a9c1f6829b02120a6c20783ed01ce00ec75c83011ac649fc15e403b80860b0c01d8fcb047217541e992c3026214b2073c29b04a901a60c980e31dba08441f0872503f61b6c20282f302a608ac10d824102a220e43df87c3051e0a5c14c87b70f3a01a410f825480d30f841798385243e0c6c13c82770d9618c403485ce81c707ec0c986db080a0bcc0a9816507be038c10d82911071038e39281fb081e038c0eb9187020a064c980816481c7054c0c98165044207ec36d8531009a1ba41088ded015e3d646b14057820e0002027c725003607ec076817b01c6064c02781d706fe0bcc79a881d02d610fc082404f81da05ec027886503f61b6c8c3917d0209013e076817b03f6006c071819301de059407383af02a6461c082822b0f721f0484e821100ae1b2c179837f04420f7c18d84030b5a1b6c252834f06a20a4c14a804f0485039e8c381050806038c0c9837f05e603bc0b283df0b5a1b6c38c84a510ca0a3c14887c104360d3c1a8840f047a05ac17280e701f1038e39080ef02ca421c74f91b904360fdc08285ad0db61c6443388690f5a1e1c277812b03ae06143cb85db01ae038c0a9412ba372041474f83cd07560fac077882701ae4b34090815f1f9d046e2d4807e821f1bb405640ed81da07ec00383810dda075c2d486e325b60eec0e040ed81da07ec08291610002064c48e80f4821305940538237059503d637681d681e3070c241814481db44ac0fd40e588061f14147834c819f34bc13f8d76818f050c0578d771f163562062c24b082641641e590390e4101de892801480ab3db42c384ed1e9e015403b805900ca210424f407781ea17c202ac4f91ef500fe2ea88b8801304ac3594003801213e400180f50b623dec8d38f87098d0026062800900ee) (q (ReplayFast.packedGroup 6 0x21c807803a810f0fac207829b241e49c40e782c707520b9430485f0807716c438f8c1917d2402c8a592950cee377c2e98c150e2e01042bd839d100d00a601d800d0ee6393c3ba802300a202f411d80d30052332a042c04b007600343ba8cd10052306a025c04b00463d3c011877300761c7c04086d9216205ac2b887fb0b52150428280b28097008c3b9803b216205ac2d987fb09da16643768505008e15c436c8790807700343be885d0046002402880bd166e2c4401d85b3214218a489886bf0caa02e46a18e2101b100ee0048773004625ac56e400d801a1ddc025803b009f008c0048051017a2cdc68985710bea05ac0b990b1183500363be885d0ee6008c02880bd1d26003402090fb12d6306a006c009166e0e4c02880bd07c2393c17982d524ea0034656403b8efa21740288e930179008e004816900a202f408092d701e6008c3ba8e57097a18a409d86bf1c420104160912b03aa02b46de8509063202142954023801205a40808051017a4b5c12780f3005245840ea40098012014405e804f0d1a1c7c00080fd0582008c0ea803b01b202ec80380f301ae13ec0c287968047014405e8009009e1c7c34680010b3e0fa4020918703f2008c8dc82c88103011c0a68d10809f1c8400486a701b10026004804f21f6075408080fd00a202f444f80bb01e5013e00481f90012040404381d52372038c06f8051017a0b248fd8081009d021e02880bd113e3a9c079400980a202f438f84df201a405c00481070006021c65489fd182a34440348d12810f402c36c90351b7a218c40480871836212c803408780a20a8c05e400989be405c806871f074a103402880bd008e1b646de803f0df600240438a5f183246345ed8ed3179a18d47358c1917d2202441f408780a20432004c05118362abc68b90071dae035c65691791cd637840044051810e1a5c390808700a2021c04d90710906093c08083e301ee075404f80e1014a010420683a30d8e4d3406f40a5810e120c89581d4813f021c24181d5013e44ac020409f810e026c24190b703a9026e043909d010e41c407b813302d201ac04b801f049e38e418e8d2b0442037a043c0070136302c043809f19fa1cb48658b26813f1244043409b800e021c0d884f901d602aa043c007036203fc605804d164e1cb42ca4051a13a05a2014d12b0902010200ecc490c96029400bc09700d634ea006cecd1835001e00680071d160ffc21087d11c9640d42ca400d802e003400e8cd10052306c2d68051017a39f46d48cad01520282028c01d105e345c02888ab1959014600e8edd166e00a460d85ad022a0032014c017003a33444178d1707fe04c471c866d082e02f473e8cad26ee1f443e98e4b0eea453488780a701a2388c2c7871b0ce614340e4401d803a38e405e401d87ba0ffc210800707fe04c43e887d31c96026a00bc3ff002e013405e8ea50262005c00e8c1b201a042200ec00d07ae0ffc2d68da9195a0a6c397804108264bb47708c490fa218fa00bc3d7002e007405e8029105e01449a68c1880a30f5c0038051026100a6006882f166a2b7445585ad1b522c0a00ec01707fe3a941eb80070262306c0288b36802f001c1bc82890261003600383ff02622abc1ee8017005228d44c48469017a1f441fa805114be027c0068041003a2a02028c3ff08d21f44725838b0b5a22a48be8709093900a600b8007155e0ffc76e8ea50179005e02880410706001c0438a5f00a2010454680291ce202f419687d11c963fc400b408780a201040038a8d005239c405480bc80a3001c54680291ce202f41f88aaf07ba0ffc17e83a1204248fa014c007151a2abc4458a35010e014452f8ffd073200a405e4051800e2abc098805104d202f2043c007155e0f7414e80468013137c13984b504da45e2003c007026210744704007810e002406c80c3000e31143968ae68187030c064927d182903261ee812b053a2b72061cd1318362cdc50380c30179001e06c8087000e344c3968b36800f16b447080870262140c1ee811b0dce1af40e087d10ce61b647278563234632a406b82b9000e048a043c8e10262140c0439017001203648068bcd030e43241d3858903c1021e09885031e9e04c428183ff0012036409c8d13188a021c86483a701920b3c0ec80bd02760a7a09cc131001216b428183ff206a272c36c8869200e1e1c06b81fd259a05ac61b937d0f2d04c609c824f139604c209cc72101de037c09c810126e61f4c8658895017904e6376813902020f740fc85a9028e07043718140828f04e40b48381028349f40204139820205a41ee81d50dda47c40fc41318dda07e2095c3dd07fe106481a886b0fb604ac20f87251ce60fcc429412b87fe40d443587db10c6395c3ba8e4b0a62002405e874b22624ab45738655162202f42cf83dd07fe107c21481e706ee2bd409d82ea821732b402a8aae81730aa429084b6814339fc020409b860e40d40234009872e098420c83ff0262011c68981f913fa0f7420f87d11c9604ac60a8029208e002405080411fc63ff405c8ccb063a0edc759402987ba0ffc20f87d11c96423c2d68e4f234612743e98e570eea12f42cf91310c523a948aa85f30d8200a4418821302de05b404d86d70c9e042a098c3ff206a21ac3ed9240825749f406c411b9ce64b54086c877017b2ed4004c0bd174a) (ReplayFast.packedGroup 6 0x2c2c0588aed0c6a179401ec337022602ca00ac5a921621c7c01384df0d2e2ae45168ae512ce46347258ad3206a3fb43ee83ed09262b6433982e70c0e005403b8ad115ae0d741c8808080531c842d880290346104447e402980b61a5c01484df1e1616c43ac840d019e0fb421583591e4212c415f83d2805310342d884df1e1645cc0c88ecd03a2443c79080291dc60344345803c80b7458402d81370341016e27c8123024a016c17040278e461c8434b80d901a62cec39086d90b6645cc8588f5f1b7a156401f8265004e0d12069c7210b5e034c57190b121f62c8c36d8dbd0aaa1662069c7210d2e2b340698b4081b32b8c5a08877159902d619c80b4816f05740cd87f90459001e6ec80071b9501ce08391c706aa35a2017c02f0cc601cc8bd406980d202da06acd311b8206d46c240cf8eaa4e0c27840cd9f0613241aa84b48193012c07840c389f23db4887871f025200a2060c3e907ce032a05cc5b10031028681a83b90e1d02360508dd51bb602346e740a18182028405c8dc88183374c0478dcc817b00fc741400788f6001a05cc479000d01be03780068167135400340ab88ee001a054c475000d02962b78006814711c400340a188de001a04fc46d000d026e2358006812b119c003408f88ca001a046c463000d022e2308006811311fc0034087811e2aa2042c3e905e9007600e858f0e1e039c428406d80da001a041c08300f60082040cdc3010237e203cc0791e5502063488dfe80ff03bc00c4069811a086a028c3ed0096050c00f81e30356041c82c92d702a601ac067404f8dda1262025c01f00961c842058409038648f405b404b803e064c390801f009606bc37681990e524932025c01f23221dcc024ce4b0dda40d40cc40458dda0662020c6d9041100e600f801980323ff403f40338a8a164c2a1401b8b521b642b890828033006410781a900fe0134093838b07ae006c376820926a60a1200dc07f009a010200cc07f01da0b5c01c8225008a059c0d4801b0d920a441ef807f090606ec20380330e4208a409e839104421ec415982f70caa197c32c84e1096a4c5c6cd80a7025a00643f9879b0f560972022c03901c6010612f859480731c84076807f007201c40b3403981da01fc16b813d081a4d9c0d4801b0d920f8c9cd8127090606ec1f78ebb1c6200e409d80050c9a011c3da8e4b22fa423c36986731e7a133403a83d1210a1d8a011c5ab0089005e7fe82d707de022c3b340118dda07b2006c01f01c600441bb81af213a0514057800c80230e4400b801f00220564071802c802f041c241801702aa0dfc04e815a802f005c88f802c802f120c083809c8023055c0ad8377005a03e4205890d001a427409f400d87ca03e4006859f02b60c4c83d8e92801b03e401682a704420e14008840d223e167c1f281c30816436c75880890ee500261108152800f001c00481b1234e001c0048d030012001c00b8c71004606c42bd8cfd0b122c9c028800d154202f48eb872d0caa302c27b85b3037900a628a84b0802f002400381b10af633f42d48017198600a4004800700a202f40118d03112a218a011c007001206c402880bd1a06008c151886280470024003802318e206c42bd8cfd0b52005c6618029a06a3fb40508eb6804700240038051001a340455080bd231a340a00bc007001206c402880bd002e159c2c4857b164e33f42d486d9018205ac0ba817300824e5c605401d880a2092002c3930ae21b642d48004802f001c00491a70361003600b800d01b1005e0038009212606c2006c009000e06c40068b270b12001c0048f6d03610036004800724fa302c376872d19f900263768023005216cc006800900a202f4850801d097a04ec00b84110a2e137200bc01d009e0124011871f001a002402880bd16220334546919118ba012c3258c37012a005a025c3ed0095013e02880bd001a007425e8023005216cc85085670e3e00240a186c9166a0ab47498a35231a215c57a873f07da0d1c573804ba0b2036200ec023005216cc85085670e3e0204858816b0012014405e8b37003a33441c986d901a90076004802300521c7c68b814d003a16cc85083eb0752036417e903c803b2abc68b801d166d01268b080288077050c1464029810a00ec014800d0046014405e806907c21f2c0a1839303ca029c04380db18fe0fb40258cad081e0a6c75c82c5043e0af4178831b0f6a1eec07287710082013c02485af1dca04d2025c087010a003402880bd00d21f2c014804b0045021e042800d00a202f403487cb0726050c01480230216101c6a191e11a2501a601d802319a2021c5468055191a00ec4de80290046014405e871f00d2333a043c051017a003401d8cd122aa00a401180af18ba1c7c6678ed7255e3232042c0290012008c02880bd10ee2cda025c71f1dae345a01dc0290076014405e889f0046002459b872d1a86344a01dc0d900520104011800900a202f4069912b166d00a601180290e3e3062014cc1b00122b740068051017a1f2c5fa83eb22aa029c011802917d2103c02a8a5f231a2f6c938829b1d72028c162402980122b740068051017a306c3e58bf507d600a4206839d20b23a8c5e6892517b500a60118d4301b10036006877d10ba1dcc7258023009602140148051017a44c432a86290e3e2fd460c8e8109be2f6c13384b122a2)))) (q (q (ReplayFast.packedGroup 6 0xd46cb800d0ee6214489882af03d1003600087250032000c03484090091002e000872520e20062004c07f00030004002c009021d000608787250e420004005810701c6007c02186ed008e0dec00280a51b650016392800100160ebc6d5800501c6007c0078d97001a070c0b08105062a47ea006c7250002002c1d780e3000a1c84270800d219e01ca006c0010e421c946cb800b00fa041c00280e3003e010c3768047075e36ac00781d3039a35dc017831300d2064c1b881ae80171c9400f800101c64c5c6cb810f074a0032000c725000a0004007800b00a2043a005c01f000a0004014800f020e031c96b8164800b1c9484e80011ffa1c8439283ef000a041c005801705ae00b437680470b5a05cc79e8e310276058c63a86f1080e01a200bc7210e4a02b42da801708b6241200bc3ef1e7a01d2005c0011ffa1c843928483020e070c08283930d9200740e3801700e201a401e80470a1236ec75d83d5033a38c2000c0c3001608bc39080090d1a00040c08107036e015c07d819a80171c9400a817b031a007c0cd80bb001e16b40fb8721020e002c9a6821d02f208b406e8673110100360068daa800b00141f78023105a3aea002c1070dda013400a8047006600142b88d888067001434b81070dda013400a806b008e019c241816b0366091412983a301a9001634b81070dda013400a80470906078c0198039035a05cc00f810502c203c41f3800480731a5c08386ed009a0054035804700723ff401f403985ae00e201fc15b0432054a01cc4830d2e1bb4026803e806700cc34b86ed009a120c01c83a3007f09140d18d82807300cc34b8ffd0dda013400a84831b5611041c9805a80671a5c376804d002a01ac0a98ffd02b61b241f781f10a4636ea011c69700ce008c6b440058d920012011c4e10e41006e1c986c90ae202e4011801b043202dc52e40178906005c0e34021813200ca004c721009e0adc01c87250906008400c81f7007e0c1483f911f1b2e027406492d70012059201fc2b7003200fc88f80af0e4a120c01081f700720324390868d25ae08da057c305045900fe39283a30caa120c15b8021003210541f280af007e03140c4820301ae032c3d382b5043e31e46ac807d04963dd2065c77b0e8607949148110818b1c94061c6ed002900fe3928483056e00841f28655003202bc01f87790f4a41bc01c8725018a01a201fc00f007e067a05fc5a907fe38f482f40b787ee49ea059c4fb04de0492058c82b012620a2051c6e9008236f204ec15d03360884116403f807e003a049c5ff0bf6190404991490961024e04984df012617fc2fe854e811f023c6e540958a962152049c6410e41023e69b80951ba10206699809f1b9101de69980a91a7501560558dce8097028c69b4007800e34da013c0270096373c0458dd4809702a404d8dc8807f050c0254013843605ec91181d6801f1c94087800f0422004c390400f801e04fc010800321f608447f0811d03b605141c886c9007a1e7c0bf8567014a0e940c4893a807b1b243b54021801e04fc00c911f02fe01ac37681db1fc2051436c8021019608846cb82351f6a00fc6a440218dda00f2007d11f02fe1bb40ed83a3001e04740818fb9049630bc7e28fd7032e064417486d3028a0a840108673051616a4317871510ca15c41c99360801f0e8c390911f02fe1bb40ed840d042215c475186ed03b6102481a88651d7a218c72b85b9018213840dc811f0caa3e0c0078710802710340e580130006047402a80cb01823f840a284fb00ee0e8c82c83c90e8e02044288e4f1c964a54847851d0fde076a040c6c90e1a1954376914d03b621d4049817e80ab11040098fe11119004e0e5809d028a1b2400980e302fe0e4c205801b0101004e00c81cb00aa047406e801280ab015404040138026020637681da8027072c20585ad0196103402a811d00260a442b8817f074a0844060903510c6219c434873b0f5a1e1c1e140558db2072c2058003013a051410883e30d9240d443188651cae1cfc02a40138db2072c065801309de08447f08077028a045c224817e8027032c08e82910396102c2d6809d028a084428d90350026194443184e10ce611344308655019901de0a282a7027e00d4989405b840a070c895819a803b1b6c36483e3003900a60258144804f37446e5808f1bb1005600a8029002a009c0c580390336016c1178077269a05fc753817a80ef0054390405b802a009c01ec5b90e4219b40dc4027802a009c014c17b20e205fc8b0822f03161b647538e470336218c72b91310caa3f84100824503461ba42c680a51b25009e00a822d0316009c0bd86d907ce00a41178e4710c6219472b873f007a087402a86c90072066a02ac4e10e1a19541008f8d014a1c0201ec015004e05ec0c58019005208bc72388690f0e219c3d68863081608b41f382d105220dc406e873b05b605fc413891505e208f41f7818102d63aec20680bf03e500a60bd8483247a013c0bf821d0caa41d2013c015031600a498c8019045e00e40cd8027256a06043f28ed701ae087405880b6802b005402a85b10b32030c2868182802b011c2d4871f005242c401386970db20054205896b200e45f441b80d710c621a48bc87870ce607f402d82a314561dfc76b8abf01622aec74a86350079016e06b91790ce64a6451d8b251dae) (ReplayFast.packedGroup 5 0x48c02f812500ae09ba013c033000e002401880268067002401880270062002435284b9006600c40048062806704649c440218066003a00ecc1302e6008411d40158022023400e8026802700d400a844d001600ec01684c700a641dc01b8012806b113402a844d006900562268067002a00d6005803480cf002c00780330d4a06f2018c011001d0056007803100f6005202dc031001d010e018801e800f016c021400380c6000c00340658b3e0fa42d586d908163a9c723900710c621a43ba89e30f0e02140fe404d805a013201dc00b005e00ea025c00b007900d6025803480c701ac04740558162010a025c071013e02246ea4007800e015403b40359ba2012c6ec4013802600d202cc05900ce00d6952803480c300dc048404185fa01940318060806300c40178005001a01d403c8dbd008201b403786d915d101e603a8011005e00340188097000a02f40118055800e022402a4075801a00bc0188097002234cc03a864b1a7602a400e800680eb00bc0068031012e004401fcd33005e0014006800b1a6e01ac0548d3b0bc200fc04a811e80e334ec04d8d34806300cc004803100e2131a039c6d9165101c6000818280630034017803100ae060a018c0090246048402c803080d7020404580ab1a6901a602c85491081019e02c80148003143400040038c3e000a02dc61b0005015e28688228037021c00d8a8a80a314640f74001a21e0002027c3f30001013612480008093098c0004045a0760002021c345000100fe8bc8000807b3d3c000403b9e16000201ccf53000100d6771800080671724000402f8b120002016c5b1000100a638f80008047137c000401f8b9a000200ec5cb0001006636c80be802f469c00040158002469c0088ee30026046442091788027000486381190be1004600085b11e41003e7b68000801b161c000400b89d60002004c4ed000100162bd80008007192c049864480031c8408787251fc200340008009032600140828725003241c4007800300d210240bd803b01e900263928001003241c400780090caa001489888511c9e0034005819b038608ec022400b801a002432a872500020064838800f2262216c3bd86ed0f960052004c0090016003c00280010e4a006400180690812004c08292ad0021004e005800f00120f8400080190e4a000c376800d002a050c8a680a703ca1dcc3be8e4f10ba3a4c009400d8e4a10340008019000613bc1d2807908560f2400680e9029e1b54059400d89de4b3409082cf04ad00260008725003213bc0048747000a070c0008019229a1bb443a81990e5a0052004c001003200240d7800b001e064c2cf80c109de)) (q (ReplayFast.packedGroup 4 0x2601682fd00120e7c0058039003e001428f83c70082006a00cc02d001600e400c801f000a009a008c02d001600e400f80050022009200cc001005a002c00f8005008e00ac01d8031006638e40d380188067272c5604031800200b4005801f000a011c01d802b1ffa0d2c567402b801600f4000804707b60062013c02d001e01b47908025803600ec02c803e803700b4482400f805a0004007800b003e0014051400f805a0004013803b0052006c007800b003e001402380250f2a28ac0328a2c804b00040128a32803700b40008029001600ec00f802b146600147fe801b008d00ae01680010076003c013800b003e0ffc2b3804b008e40d443188651cae3af401c8ffd002617ac75a8a3106862962013c02d0002002401490fb082a081c0b580471036003c005803b004e28cc00d8571073e013c523859f0072004c49587fd1d7a395c43280a1252a1afc05a8a7e804f00b400090fb008e1054103816b0016007c01c8567002609ec831400f800200b4010800b153e00a4043801f0ace003c533841521f6081c023816b20c6219401c8ebd002624aa007c001001600ec0078a3a8043000419d804b0056011a007c72d007a011a004c02d0016010a000c04d00b600c4004800101050026018800f004e008400480e900d2132a018c0270012) (q (ReplayFast.packedGroup 3 0xec0048b1b00922cbc5628045000a011c0398065003636f456d8559085900260168001003200a4004800b0056007c01c8005008e1b643968dbd00662d32004c02d00160064014800f005600c400e81431992007c01c80050012009200ec001005a00a400780190062002c01d8035003e00e4002856700da011c0098d270db200746bd806100b100d6016800f0016007c01c80050a4200960368024806300b4005801f000200b400592d7000a011c01c800f00da0064014802b0db21cb46de803117e600ce2168559003500c6016800b000a00e40048024805700b400f800500b9009e0168415025e10b40c888dd00a1) (ReplayFast.packedGroup 2 0x5c006802d0046000479080050012000a000c001000e0052001c001000500260178058800300b4005800f000200e40368010800300b4000800b009200a400c803b165e008458d8009003e159c0028ffd004e011c0098b0f15b6194428d4009805a000400c80290042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32088 : (runProg 6 (evenMask 217) (s32088,get4 s32088 0) p32088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z750 u13 13),Z4568,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1564 29),Z5248,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3998,Z178,Z178⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨Z1840,Z5494,Z1840,Z1840⟩,Z2817⟩,⟨⟨(R u103 Z345 103),Z4144,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2075,Z5713,Z2075,Z2075⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z539,Z4332,Z539,Z539⟩,⟨Z1419,Z5104,Z1419,Z1419⟩,⟨Z2273,Z7245,Z2273,Z2273⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R Z4702 u126 126),Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5301 u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7742,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4052,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z4849,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z5536,Z1866,Z1866⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4182 u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1333,Z4997,Z1333,Z1333⟩,⟨(R u106 Z2177 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z560,Z4382,Z560,Z560⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨Z2382,(R (R Z7409 u16 16) u80 80),Z2382,Z2382⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4754,Z943,Z943⟩,⟨(R Z1736 u42 42),(R Z5361 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2667⟩,⟨⟨(R u102 Z283 102),Z4077,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1139,Z4908,Z1139,Z1139⟩,⟨(R u103 Z2022 103),(R Z5596 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z2947 60)⟩,⟨⟨Z470,Z4215,Z470,Z470⟩,⟨Z1369,(R Z5052 u126 126),Z1369,Z1369⟩,⟨Z2212,(R (R Z6794 u24 24) u88 88),Z2212,Z2212⟩,Z3335⟩,⟨⟨(R Z588 u16 16),Z4432,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5188 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,(R Z2757 u38 38)⟩,⟨⟨Z317,(R Z4116 u126 126),Z317,Z317⟩,⟨Z1187,Z4932,Z1187,Z1187⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5657,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u63 Z3016 63)⟩,⟨⟨Z502,Z4270,Z502,Z502⟩,⟨Z1394,Z5077,Z1394,Z1394⟩,⟨Z2239,(R (R Z6979 u24 24) u88 88),Z2239,Z2239⟩,Z3412⟩,⟨⟨(R Z617 u80 80),Z4495,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),Z5218,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z4582 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5256 u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z4006,Z185,Z185⟩,⟨(R Z1038 u88 88),Z4826,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,(R Z5501 u126 126),Z1847,Z1847⟩,(R u103 Z2832 103)⟩,⟨⟨Z354,Z4150,Z354,Z354⟩,⟨Z1307,Z4975,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5741 u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z544,Z4348,Z544,Z544⟩,⟨Z1424,Z5111,Z1424,Z1424⟩,⟨(R u106 Z2281 106),(R (R Z7300 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R Z4715 u126 126),Z908,Z908⟩,⟨(R u128 Z1645 128),Z5317,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2615 113),Z7797,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z249,Z4060,Z249,Z249⟩,⟨Z1101,(R Z4857 u126 126),Z1101,Z1101⟩,⟨(R (R Z1894 u38 38) u39 39),Z5545,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u1 Z408 1),Z4191,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5006,Z1345,Z1345⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6764 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z564,Z4401,Z564,Z564⟩,⟨Z1450,Z5143,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7421 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,Z4758,Z962,Z962⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5380 u126 126),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u102 Z288 102),Z4084,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1144 u88 88),Z4915,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5606 u126 126),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z484 u42 42),Z4234,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,Z5060,Z1376,Z1376⟩,⟨Z2217,(R (R Z6827 u24 24) u88 88),Z2217,Z2217⟩,Z3352⟩,⟨⟨Z594,Z4451,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5196,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u128 Z2467 128),(R (R Z7444 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3593⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨Z997,Z4787,Z997,Z997⟩,⟨Z1823,Z5444,Z1823,Z1823⟩,(R u102 Z2772 102)⟩,⟨⟨(R u103 Z330 103),Z4126,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1197 u88 88),Z4946,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2063 103),Z5666,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z506,Z4294,Z506,Z506⟩,⟨Z1406,(R Z5086 u126 126),Z1406,Z1406⟩,⟨Z2247,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2247,Z2247⟩,Z3427⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4508 u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),Z5225,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4675,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5264,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),(R (R Z7685 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z189,Z4027,Z189,Z189⟩,⟨(R u29 Z1044 29),Z4833,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,Z2846⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4166,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨(R u109 Z2122 109),Z5775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z550,Z4352,Z550,Z550⟩,⟨(R u60 Z1428 60),Z5117,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5335,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 Z2637 60)⟩,⟨⟨Z264,Z4067,Z264,Z264⟩,⟨(R Z1116 u24 24),Z4889,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5573,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u65 Z440 65),Z4202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨Z2189,(R (R Z6782 u16 16) u80 80),Z2189,Z2189⟩,Z3320⟩,⟨⟨Z569,(R Z4414 u126 126),Z569,Z569⟩,⟨(R Z1461 u124 124),Z5152,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z4766 u126 126),Z979,Z979⟩,⟨(R u103 Z1796 103),Z5419,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u102 Z292 102),Z4102,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1148,Z4921,Z1148,Z1148⟩,⟨Z2047,(R Z5615 u126 126),Z2047,Z2047⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z491,(R Z4247 u126 126),Z491,Z491⟩,⟨Z1383,Z5067,Z1383,Z1383⟩,⟨Z2225,Z6863,Z2225,Z2225⟩,Z3380⟩,⟨⟨Z605,(R Z4464 u126 126),Z605,Z605⟩,⟨(R u93 Z1493 93),(R Z5206 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3976,Z161,Z161⟩,⟨Z1004,Z4800,Z1004,Z1004⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,(R Z2782 u126 126)⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨Z1254,Z4953,Z1254,Z1254⟩,⟨(R u102 Z2067 102),Z5693,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u60 Z3054 60)⟩,⟨⟨Z518,(R Z4308 u126 126),Z518,Z518⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u60 Z2252 60),(R (R Z7107 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3437⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z4535,(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨(R u93 Z1531 93),Z5235,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z7550,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4686 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨Z2600,Z7730,Z2600,Z2600⟩⟩,⟨⟨Z193,(R Z4043 u126 126),Z193,Z193⟩,⟨(R u29 Z1057 29),Z4843,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1862,Z5526,Z1862,Z1862⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z380,Z4171,Z380,Z380⟩,⟨Z1327,(R Z4989 u126 126),Z1327,Z1327⟩,⟨(R u106 Z2166 106),Z5853,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z556,(R Z4364 u126 126),Z556,Z556⟩,⟨(R u60 Z1432 60),(R Z5125 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R Z7400 u16 16) u80 80),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,Z4746,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5347,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z2648 60)⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨(R Z1121 u24 24),Z4904,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5587,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z455 u77 77),Z4207,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1359,Z5042,Z1359,Z1359⟩,⟨Z2205,(R (R Z6786 u16 16) u80 80),Z2205,Z2205⟩,Z3327⟩,⟨⟨Z580,Z4426,Z580,Z580⟩,⟨(R u29 Z1468 29),Z5179,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,Z4771,Z984,Z984⟩,⟨(R u103 Z1808 103),(R Z5429 u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2743⟩,⟨⟨Z302,Z4107,Z302,Z302⟩,⟨Z1167,Z4925,Z1167,Z1167⟩,⟨(R (R Z2051 u38 38) u39 39),Z5643,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z497,Z4262,Z497,Z497⟩,⟨Z1389,Z5073,Z1389,Z1389⟩,⟨Z2235,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2235,Z2235⟩,Z3393⟩,⟨⟨(R Z612 u80 80),Z4491,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5211,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,⟨(R Z1011 u24 24),Z4809,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1832,(R Z5462 u126 126),Z1832,Z1832⟩,(R u63 Z2802 63)⟩,⟨⟨(R u103 Z341 103),Z4138,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1267 29),Z4961,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z2071 102),(R Z5700 u126 126),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u60 Z3066 60)⟩,⟨⟨Z525,Z4320,Z525,Z525⟩,⟨Z1414,Z5098,Z1414,Z1414⟩,⟨(R u60 Z2262 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3455⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4546 u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4569,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z179,Z4000,Z179,Z179⟩,⟨Z1035,Z4820,Z1035,Z1035⟩,⟨Z1842,Z5495,Z1842,Z1842⟩,(R u103 Z2819 103)⟩,⟨⟨(R u103 Z346 103),Z4145,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1292 93),Z4969,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,(R Z5715 u126 126),Z2076,Z2076⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z541,Z4345,Z541,Z541⟩,⟨(R u60 Z1420 60),Z5105,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2275,Z2275⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨Z900,(R Z4703 u126 126),Z900,Z900⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5303,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z7748,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4853,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z5537,Z1867,Z1867⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4183 u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1335,Z4998,Z1335,Z1335⟩,⟨(R u106 Z2178 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z561,Z4397,Z561,Z561⟩,⟨Z1444,(R Z5136 u126 126),Z1444,Z1444⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z4755,Z945,Z945⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5371 u126 126),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2673⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,⟨Z1140,Z4909,Z1140,Z1140⟩,⟨(R u103 Z2023 103),Z5598,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z2950 60)⟩,⟨⟨Z471,Z4216,Z471,Z471⟩,⟨Z1370,Z5057,Z1370,Z1370⟩,⟨Z2213,(R (R Z6819 u24 24) u88 88),Z2213,Z2213⟩,Z3337⟩,⟨⟨(R Z590 u16 16),Z4446,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),Z5193,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7438 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z991,Z4779,Z991,Z991⟩,⟨Z1820,Z5439,Z1820,Z1820⟩,(R u102 Z2763 102)⟩,⟨⟨(R Z323 u39 39),Z4122,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z4933,Z1193,Z1193⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5658,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u106 Z503 106),Z4290,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1395,Z5078,Z1395,Z1395⟩,⟨Z2240,(R (R Z6980 u24 24) u88 88),Z2240,Z2240⟩,Z3417⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨(R u29 Z1507 29),(R Z5220 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z776 u77 77),(R Z4583 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5258,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,(R (R Z7654 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z186,Z4009,Z186,Z186⟩,⟨(R Z1040 u88 88),Z4827,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,(R Z2835 u127 127)⟩,⟨⟨Z357,Z4151,Z357,Z357⟩,⟨Z1309,(R Z4977 u126 126),Z1309,Z1309⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5745 u126 126),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z545,Z4349,Z545,Z545⟩,⟨Z1425,(R Z5113 u126 126),Z1425,Z1425⟩,⟨(R u106 Z2283 106),(R (R Z7305 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4733,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),Z5322,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z7801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z4062,Z255,Z255⟩,⟨Z1102,Z4862,Z1102,Z1102⟩,⟨(R u102 Z1962 102),Z5546,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u1 Z414 1),Z4194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1347,Z5007,Z1347,Z1347⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6779 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3317⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨Z1451,Z5144,Z1451,Z1451⟩,⟨(R u45 Z2395 45),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,Z4762,Z967,Z967⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5403,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u102 Z289 102),Z4097,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1145 u88 88),Z4916,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5611,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u60 Z2961 60)⟩,⟨⟨Z486,Z4235,Z486,Z486⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨Z2220,Z6832,Z2220,Z2220⟩,Z3357⟩,⟨⟨Z599,Z4452,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5197,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u128 Z2478 128),(R (R Z7445 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨Z998,Z4793,Z998,Z998⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,Z2773⟩,⟨⟨Z331,Z4129,Z331,Z331⟩,⟨(R Z1198 u88 88),Z4947,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2064 103),Z5667,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R u60 Z2248 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3432⟩,⟨⟨(R Z696 u13 13),Z4515,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5266 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z7705,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z4029,Z190,Z190⟩,⟨(R u29 Z1050 29),Z4834,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1858,(R Z5519 u126 126),Z1858,Z1858⟩,Z2852⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4167,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z5777 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z551,Z4356,Z551,Z551⟩,⟨(R u60 Z1429 60),Z5121,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z7381,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4740,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5338 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2645 60)⟩,⟨⟨(R Z270 u38 38),Z4069,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1117 u24 24),Z4890,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z5575 u126 126),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5016,Z1356,Z1356⟩,⟨Z2193,(R (R Z6783 u16 16) u80 80),Z2193,Z2193⟩,Z3321⟩,⟨⟨Z573,(R Z4415 u126 126),Z573,Z573⟩,⟨(R Z1463 u124 124),Z5153,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z4768,Z980,Z980⟩,⟨(R u103 Z1797 103),Z5420,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R u102 Z293 102),Z4103,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1160,Z4922,Z1160,Z1160⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,Z2999⟩,⟨⟨(R u106 Z492 106),(R Z4248 u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1384,Z5068,Z1384,Z1384⟩,⟨Z2230,(R (R Z6886 u16 16) u80 80),Z2230,Z2230⟩,Z3382⟩,⟨⟨Z606,Z4471,Z606,Z606⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5208,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2507 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨Z165,Z3978,Z165,Z165⟩,⟨Z1005,Z4802,Z1005,Z1005⟩,⟨Z1829,Z5458,Z1829,Z1829⟩,Z2787⟩,⟨⟨(R u103 Z335 103),Z4135,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1255 29),Z4955,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2068 102),Z5694,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u60 Z3055 60)⟩,⟨⟨Z519,Z4314,Z519,Z519⟩,⟨Z1411,Z5092,Z1411,Z1411⟩,⟨(R u60 Z2259 60),(R (R Z7112 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3451⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z4536,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4687 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5275 u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2602 113),Z7733,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4044 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z4844,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4172,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,Z4991,Z1328,Z1328⟩,⟨(R u106 Z2171 106),(R Z5855 u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨(R u60 Z1433 60),Z5127,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2332 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R Z4749 u126 126),Z934,Z934⟩,⟨Z1712,(R Z5350 u126 126),Z1712,Z1712⟩,Z2651⟩,⟨⟨(R u102 Z277 102),Z4073,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1127,Z4905,Z1127,Z1127⟩,⟨(R u103 Z2010 103),Z5592,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1360,Z5043,Z1360,Z1360⟩,⟨Z2209,(R (R Z6787 u16 16) u80 80),Z2209,Z2209⟩,Z3329⟩,⟨⟨Z581,Z4427,Z581,Z581⟩,⟨(R u29 Z1469 29),(R Z5181 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z4772,Z985,Z985⟩,⟨(R u103 Z1809 103),Z5432,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2745⟩,⟨⟨Z305,Z4108,Z305,Z305⟩,⟨(R Z1169 u24 24),Z4926,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z5645 u126 126),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u106 Z498 106),Z4264,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1390,Z5074,Z1390,Z1390⟩,⟨Z2236,(R (R Z6935 u16 16) u80 80),Z2236,Z2236⟩,Z3395⟩,⟨⟨(R Z613 u80 80),Z4492,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨Z173,Z3986,Z173,Z173⟩,⟨(R Z1014 u24 24),(R Z4811 u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,(R u63 Z2805 63)⟩,⟨⟨(R u103 Z342 103),Z4140,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1278,(R Z4964 u126 126),Z1278,Z1278⟩,⟨(R u102 Z2072 102),(R Z5703 u126 126),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u60 Z3067 60)⟩,⟨⟨Z530,Z4322,Z530,Z530⟩,⟨Z1415,(R Z5100 u126 126),Z1415,Z1415⟩,⟨(R u106 Z2269 106),(R (R Z7193 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3456⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4547 u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5243,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4571,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5253,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z4001,Z182,Z182⟩,⟨(R Z1036 u88 88),Z4821,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1843,(R Z5497 u126 126),Z1843,Z1843⟩,Z2820⟩,⟨⟨Z347,Z4146,Z347,Z347⟩,⟨(R u93 Z1293 93),Z4973,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z542,Z4346,Z542,Z542⟩,⟨(R u60 Z1422 60),Z5109,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2277,(R (R Z7296 u16 16) u80 80),Z2277,Z2277⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R Z4704 u126 126),Z901,Z901⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5305 u126 126),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z7769,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4055,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1091,Z4854,Z1091,Z1091⟩,⟨Z1869,Z5538,Z1869,Z1869⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4184 u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1336,(R Z5000 u126 126),Z1336,Z1336⟩,⟨(R u106 Z2182 106),(R (R Z6736 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z562,Z4398,Z562,Z562⟩,⟨Z1445,Z5138,Z1445,Z1445⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3531⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨Z954,Z4756,Z954,Z954⟩,⟨(R u102 Z1751 102),Z5376,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2675 u124 124)⟩,⟨⟨(R u102 Z286 102),Z4079,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1142 u88 88),Z4910,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5602,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z2953⟩,⟨⟨Z476,Z4230,Z476,Z476⟩,⟨Z1374,Z5058,Z1374,Z1374⟩,⟨Z2214,(R (R Z6820 u24 24) u88 88),Z2214,Z2214⟩,Z3339⟩,⟨⟨(R Z591 u16 16),Z4447,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5194,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7441 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,Z4780,Z992,Z992⟩,⟨Z1821,(R Z5441 u126 126),Z1821,Z1821⟩,Z2764⟩,⟨⟨Z328,Z4123,Z328,Z328⟩,⟨(R Z1195 u88 88),(R Z4935 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),Z5659,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u106 Z504 106),Z4291,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1396,Z5082,Z1396,Z1396⟩,⟨Z2241,(R (R Z7056 u24 24) u88 88),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4498,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5222,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z830,(R Z4584 u126 126),Z830,Z830⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z187,Z4012,Z187,Z187⟩,⟨(R Z1041 u88 88),Z4828,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,Z2840⟩,⟨⟨Z360,Z4152,Z360,Z360⟩,⟨Z1315,Z4979,Z1315,Z1315⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5748 u126 126),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨(R u60 Z1426 60),Z5115,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2293 u124 124),(R (R Z7320 u24 24) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,Z4734,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2617 113)⟩,⟨⟨Z258,Z4064,Z258,Z258⟩,⟨Z1113,Z4863,Z1113,Z1113⟩,⟨(R u102 Z1963 102),(R Z5549 u126 126),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z420 1),Z4196,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,Z5008,Z1348,Z1348⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6780 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3318⟩,⟨⟨Z567,Z4403,Z567,Z567⟩,⟨Z1453,(R Z5146 u126 126),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z968,Z4763,Z968,Z968⟩,⟨Z1765,(R Z5406 u126 126),Z1765,Z1765⟩,(R Z2680 u124 124)⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨Z1146,Z4917,Z1146,Z1146⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5612,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z2964⟩,⟨⟨Z488,Z4240,Z488,Z488⟩,⟨Z1381,Z5062,Z1381,Z1381⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,Z3359⟩,⟨⟨Z600,Z4454,Z600,Z600⟩,⟨(R u93 Z1489 93),Z5198,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7446 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3596⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,⟨Z999,Z4794,Z999,Z999⟩,⟨Z1825,Z5449,Z1825,Z1825⟩,(R u102 Z2776 102)⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,⟨(R Z1199 u88 88),(R Z4950 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2065 103),Z5668,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z513,Z4298,Z513,Z513⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨Z2249,(R (R Z7074 u16 16) u80 80),Z2249,Z2249⟩,Z3433⟩,⟨⟨Z714,Z4530,Z714,Z714⟩,⟨(R u93 Z1528 93),Z5230,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z7706,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z191,Z4031,Z191,Z191⟩,⟨(R u29 Z1051 29),(R Z4836 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4168,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨(R u106 Z2164 106),(R Z5781 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z554,(R Z4361 u126 126),Z554,Z554⟩,⟨Z1430,Z5122,Z1430,Z1430⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7398 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,Z4741,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5341,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z2646 60)⟩,⟨⟨(R Z271 u38 38),Z4070,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1118 u24 24),(R Z4892 u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5577,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z446 65),Z4204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5017,Z1357,Z1357⟩,⟨Z2198,(R (R Z6784 u16 16) u80 80),Z2198,Z2198⟩,Z3323⟩,⟨⟨Z574,(R Z4416 u126 126),Z574,Z574⟩,⟨(R Z1464 u124 124),(R Z5155 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z981,Z4769,Z981,Z981⟩,⟨(R u103 Z1798 103),Z5425,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2734⟩,⟨⟨Z294,Z4104,Z294,Z294⟩,⟨Z1161,Z4923,Z1161,Z1161⟩,⟨Z2049,Z5639,Z2049,Z2049⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u106 Z495 106),Z4254,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1385,Z5069,Z1385,Z1385⟩,⟨Z2231,(R (R Z6932 u16 16) u80 80),Z2231,Z2231⟩,Z3385⟩,⟨⟨Z607,Z4476,Z607,Z607⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨Z166,Z3979,Z166,Z166⟩,⟨Z1009,Z4807,Z1009,Z1009⟩,⟨Z1830,Z5459,Z1830,Z1830⟩,(R u63 Z2792 63)⟩,⟨⟨(R u103 Z336 103),Z4136,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1260 29),Z4956,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u102 Z2069 102),(R Z5696 u126 126),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u60 Z3056 60)⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨Z1412,Z5096,Z1412,Z1412⟩,⟨Z2260,(R (R Z7116 u24 24) u88 88),Z2260,Z2260⟩,Z3452⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4538,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u93 Z1534 93),Z5237,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4688 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5298,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2603 113),Z7734,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),Z4845,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R Z5530 u126 126),Z1864,Z1864⟩,Z2867⟩,⟨⟨(R Z401 u80 80),Z4174,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1329,Z4992,Z1329,Z1329⟩,⟨(R u106 Z2172 106),(R Z5858 u126 126),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z558,Z4374,Z558,Z558⟩,⟨Z1440,Z5128,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4751,Z936,Z936⟩,⟨(R (R Z1733 u38 38) u42 42),Z5353,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2660⟩,⟨⟨Z281,Z4074,Z281,Z281⟩,⟨Z1128,Z4906,Z1128,Z1128⟩,⟨(R u103 Z2013 103),Z5593,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z460,Z4211,Z460,Z460⟩,⟨Z1362,(R Z5045 u126 126),Z1362,Z1362⟩,⟨Z2210,(R (R Z6790 u16 16) u80 80),Z2210,Z2210⟩,Z3331⟩,⟨⟨(R Z586 u16 16),Z4429,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z5183,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2446,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2446,Z2446⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,Z4773,Z986,Z986⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,Z2749⟩,⟨⟨Z308,(R Z4114 u126 126),Z308,Z308⟩,⟨(R Z1170 u24 24),Z4927,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5648 u126 126),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u106 Z500 106),Z4266,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1391,Z5075,Z1391,Z1391⟩,⟨Z2237,(R (R Z6938 u16 16) u80 80),Z2237,Z2237⟩,Z3397⟩,⟨⟨(R Z614 u80 80),Z4493,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),Z5216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z3990,Z175,Z175⟩,⟨(R Z1015 u24 24),Z4814,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1835,Z5468,Z1835,Z1835⟩,(R Z2810 u39 39)⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,⟨(R u93 Z1281 93),Z4966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z5711,Z2073,Z2073⟩,(R u60 Z3068 60)⟩,⟨⟨Z531,Z4324,Z531,Z531⟩,⟨Z1416,Z5102,Z1416,Z1416⟩,⟨(R u106 Z2270 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3458⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4565,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5245 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4572,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z5254,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z184,Z4002,Z184,Z184⟩,⟨(R Z1037 u88 88),(R Z4824 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1844,Z5499,Z1844,Z1844⟩,(R u103 Z2823 103)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,⟨Z1304,Z4974,Z1304,Z1304⟩,⟨(R Z2107 u42 42),Z5739,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z543,Z4347,Z543,Z543⟩,⟨(R u60 Z1423 60),Z5110,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2279 106),(R (R Z7298 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4714 u126 126),Z907,Z907⟩,⟨(R u128 Z1639 128),(R Z5308 u126 126),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2614 113),Z7776,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4058,Z247,Z247⟩,⟨Z1095,Z4855,Z1095,Z1095⟩,⟨Z1870,(R Z5540 u126 126),Z1870,Z1870⟩,Z2878⟩,⟨⟨Z406,Z4190,Z406,Z406⟩,⟨Z1344,Z5002,Z1344,Z1344⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6749 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z563,Z4399,Z563,Z563⟩,⟨Z1447,Z5142,Z1447,Z1447⟩,⟨(R u45 Z2386 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨(R u106 Z1753 106),Z5377,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2676 u124 124)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨(R Z1143 u88 88),Z4911,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5604,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z483 u42 42),Z4231,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1375,Z5059,Z1375,Z1375⟩,⟨Z2215,(R (R Z6823 u24 24) u88 88),Z2215,Z2215⟩,Z3341⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5195,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z993,(R Z4782 u126 126),Z993,Z993⟩,⟨Z1822,Z5443,Z1822,Z1822⟩,(R u102 Z2770 102)⟩,⟨⟨Z329,Z4124,Z329,Z329⟩,⟨(R Z1196 u88 88),Z4942,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2062 103),(R Z5661 u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u106 Z505 106),Z4292,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,Z5083,Z1402,Z1402⟩,⟨Z2242,(R (R Z7068 u16 16) u80 80),Z2242,Z2242⟩,Z3424⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4506 u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4673,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z188,Z4025,Z188,Z188⟩,⟨Z1042,Z4832,Z1042,Z1042⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,Z2843⟩,⟨⟨Z366,Z4165,Z366,Z366⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z548,Z4351,Z548,Z548⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3493⟩⟩,⟨⟨⟨Z61,Z3794,Z61,Z61⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5329,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2628⟩,⟨⟨Z261,Z4066,Z261,Z261⟩,⟨Z1114,(R Z4866 u126 126),Z1114,Z1114⟩,⟨(R u102 Z1969 102),Z5572,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z434 65),Z4198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R Z5010 u126 126),Z1354,Z1354⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3319⟩,⟨⟨Z568,Z4404,Z568,Z568⟩,⟨Z1456,Z5151,Z1456,Z1456⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z970,Z4764,Z970,Z970⟩,⟨(R Z1788 u39 39),(R Z5410 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u102 Z291 102),Z4101,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1147 u88 88),(R Z4919 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z5613,Z2030,Z2030⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z489 106),(R Z4246 u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1382,Z5063,Z1382,Z1382⟩,⟨Z2224,Z6856,Z2224,Z2224⟩,Z3372⟩,⟨⟨Z601,(R Z4462 u126 126),Z601,Z601⟩,⟨(R u93 Z1490 93),Z5203,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,⟨Z1003,(R Z4797 u126 126),Z1003,Z1003⟩,⟨Z1826,(R Z5452 u126 126),Z1826,Z1826⟩,(R u102 Z2779 102)⟩,⟨⟨(R u103 Z333 103),Z4132,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z4952,Z1200,Z1200⟩,⟨(R u103 Z2066 103),(R Z5670 u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z3051 u127 127)⟩,⟨⟨Z517,(R Z4306 u126 126),Z517,Z517⟩,⟨Z1409,Z5090,Z1409,Z1409⟩,⟨(R u60 Z2250 60),(R (R Z7095 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3434⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z4531,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u93 Z1529 93),(R Z5233 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),Z7515,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4685 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z7712,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z192,(R Z4042 u126 126),Z192,Z192⟩,⟨(R u29 Z1056 29),Z4839,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1861,Z5522,Z1861,Z1861⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4170,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1323,Z4987,Z1323,Z1323⟩,⟨(R u106 Z2165 106),(R Z5784 u126 126),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z555,(R Z4362 u126 126),Z555,Z555⟩,⟨(R u60 Z1431 60),Z5123,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z4745,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5342,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2647⟩,⟨⟨(R Z273 u38 38),Z4071,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1119 u24 24),(R Z4896 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5579 u126 126),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R Z5019 u126 126),Z1358,Z1358⟩,⟨Z2199,(R (R Z6785 u16 16) u80 80),Z2199,Z2199⟩,Z3325⟩,⟨⟨Z575,Z4422,Z575,Z575⟩,⟨(R Z1465 u124 124),Z5178,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z983,Z4770,Z983,Z983⟩,⟨Z1799,Z5426,Z1799,Z1799⟩,Z2736⟩,⟨⟨Z300,Z4105,Z300,Z300⟩,⟨Z1164,Z4924,Z1164,Z1164⟩,⟨Z2050,(R Z5641 u126 126),Z2050,Z2050⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z496,Z4258,Z496,Z496⟩,⟨Z1388,(R Z5071 u126 126),Z1388,Z1388⟩,⟨Z2234,(R (R Z6933 u16 16) u80 80),Z2234,Z2234⟩,Z3392⟩,⟨⟨Z611,Z4490,Z611,Z611⟩,⟨(R u29 Z1501 29),Z5210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨Z167,Z3980,Z167,Z167⟩,⟨(R Z1010 u24 24),Z4808,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1831,Z5460,Z1831,Z1831⟩,(R u63 Z2796 63)⟩,⟨⟨Z340,Z4137,Z340,Z340⟩,⟨(R u29 Z1261 29),Z4960,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u102 Z2070 102),Z5698,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u60 Z3062 60)⟩,⟨⟨Z524,Z4318,Z524,Z524⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨(R u60 Z2261 60),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3454⟩,⟨⟨Z724,(R Z4545 u126 126),Z724,Z724⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R Z4701 u126 126),Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5299,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z7735,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4051,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z4847 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,Z5532,Z1865,Z1865⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z402 u88 88),Z4175,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1330,Z4996,Z1330,Z1330⟩,⟨(R u106 Z2176 106),(R Z5864 u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u128 Z3310 128)⟩,⟨⟨Z559,Z4376,Z559,Z559⟩,⟨Z1441,Z5132,Z1441,Z1441⟩,⟨(R u45 Z2339 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z4753,Z941,Z941⟩,⟨(R Z1735 u38 38),Z5358,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2661⟩,⟨⟨(R u102 Z282 102),Z4075,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1131,Z4907,Z1131,Z1131⟩,⟨(R u103 Z2021 103),Z5594,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2946⟩,⟨⟨Z465,Z4214,Z465,Z465⟩,⟨Z1368,(R Z5049 u126 126),Z1368,Z1368⟩,⟨Z2211,(R (R Z6791 u16 16) u80 80),Z2211,Z2211⟩,Z3333⟩,⟨⟨(R Z587 u16 16),Z4430,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5185 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2456 u64 64),(R (R Z7436 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z4774,Z988,Z988⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,Z2752⟩,⟨⟨Z314,(R Z4115 u126 126),Z314,Z314⟩,⟨(R Z1172 u24 24),Z4931,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5653,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u106 Z501 106),Z4268,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,Z5076,Z1393,Z1393⟩,⟨Z2238,(R (R Z6943 u16 16) u80 80),Z2238,Z2238⟩,Z3399⟩,⟨⟨(R Z616 u80 80),Z4494,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,⟨Z1019,Z4815,Z1019,Z1019⟩,⟨Z1837,(R Z5471 u126 126),Z1837,Z1837⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z344 103),Z4143,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1286 93),Z4967,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,Z5712,Z2074,Z2074⟩,(R u60 Z3072 60)⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨(R u60 Z1417 60),Z5103,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2272 106),Z7241,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3460⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4567,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5247,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2551 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32088 ok32088)
