import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s35216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 140750776918086) (lf 57349)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 9150449844055423057960) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 9298113886230101524552) (lf 15906726091) (lf 15906726091))) (node (node (lf 13355901063) (lf 756694358199435294) (lf 7674485122781442850828) (lf 13355901063)) (node (lf 7449468943) (lf 7822194192156302082076) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 900814488574951468) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513108) (lf 139654889193596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 6125057705276382412822) (lf 14161436819)) (node (lf 31339772813353) (lf 9150593952646429409308) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9371909855430677545006) (lf 1810525) (lf 1810525)) (node (lf 17249067247) (lf 1130485979371716622) (lf 17249067247) (lf 17249067247))) (node (node (lf 8117414155484147122316) (lf 1116992771199623222) (lf 140753461166136) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 86866653708318) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1135007169977614390) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1130531060825522212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3195253) (lf 1130537662458789992) (lf 1335431)) (node (lf 57728185999397) (lf 1144031966183538774) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747652) (lf 1116985074618318888) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 138554371817644) (lf 1117009263874179148) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9597722763) (lf 89620801503262) (lf 1062926485121597452) (lf 9597722763)) (node (lf 368681) (lf 7379508363183486566428) (lf 368681) (lf 368681)) (node (lf 990909030104334484) (lf 116559775957036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114751159) (lf 137997836550152) (lf 17114751159) (lf 17114751159))) (node (node (lf 14295670933) (lf 1135001675037114412) (lf 7674593222366639472676) (lf 14295670933)) (node (lf 1548467) (lf 92369580261406) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471708) (lf 8265006135112823734324) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1157564759124410560) (lf 1062934733740933134) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1581213) (lf 12886237248) (lf 9003056057440805912656) (lf 1581213)) (node (lf 565315) (lf 9150539910550412492830) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 138550679928886) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 1044926383417786406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 8559928836122088685576) (lf 2483200005)) (node (lf 1400875) (lf 17046986878) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 783720898263105580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 1144030862041055310) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 94568470126724) (lf 1134993975838007326) (lf 7231862345302922264590) (lf 94568470126724)) (node (lf 64324987412517) (lf 864776895597117468) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167561) (lf 8264961095818015064110) (lf 5839167561) (lf 5839167561)) (node (lf 8121032761) (lf 140747891343368) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546503) (lf 1135002774548742190) (lf 8560181053094384680996) (lf 10671546503)) (node (lf 4362575925) (lf 7084333437505344225310) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 12080234548) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 1130517865612050452) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608610) (lf 1117002671837872200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907571875973) (lf 6641602578033813061672) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908967) (lf 1116998268757852224) (lf 1908967) (lf 1908967)) (node (lf 3211591) (lf 138004279394360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 900827138327379996) (lf 1098953083654176776) (lf 2617319431)) (node (lf 7315234829) (lf 9150296715071022415900) (lf 7315234829) (lf 7315234829)) (node (lf 53331750395977) (lf 819749695282135084) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 136353669906516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1006739465) (lf 107213658619944) (lf 9002947934765865107470) (lf 1006739465)) (node (lf 1098981675319574676) (lf 1144000075715411996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778315) (lf 109962840309806) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 891797947766325260) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 1135006070465912884) (lf 1153030367398641702) (lf 1269787)) (node (lf 16980091061) (lf 7084369466302363254814) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 7379562420672666271798) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 1130512368188047382) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 139648916504652) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 9150368779262130241576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 139650862661696) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211609) (lf 1071964473856475204) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 1062963871671484496) (lf 548871)) (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 7896107275837910876200) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 9298122893429356281928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 4899282953) (lf 783715955963707422) (lf 8707529812508821061644) (lf 4899282953)) (node (lf 131404458745999) (lf 9297933718055750565916) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933397) (lf 954857684640301100) (lf 5704933397) (lf 5704933397)) (node (lf 9298262528114529304756) (lf 698134917183275016) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 94563100811308) (lf 7674584207470803320854) (lf 46732801187861)) (node (lf 66524279136297) (lf 138548935098396) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 136351119769646) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 747682759824424974) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399830) (lf 1144014371850010678) (lf 1153030369411907652) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 10603823134) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1008906378532208694) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 1130537657895387172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1099008061853302892) (lf 1597579)) (node (lf 7046766601) (lf 15033983072) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249731208) (lf 9298113868637915480104) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 14362001484) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 954870333990141982) (lf 1153030365653811212) (lf 1155085)) (node (lf 3691421747) (lf 9297969746852769595420) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 117659287601196) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114521783) (lf 1130512367248523272) (lf 17114521783) (lf 17114521783))) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 882795691481956388) (lf 7822230220957683957892)) (node (lf 1564851) (lf 6641602572536254922782) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 7822320306140008218676) (lf 8523620447) (lf 8523620447)) (node (lf 1157563659344150720) (lf 140747891392526) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 303139) (lf 1135012667535679552) (lf 1153055658985029712) (lf 303139)) (node (lf 1614019) (lf 9150548917749667250206) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 109964048269376) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1071947981182058534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 734173611149213724) (lf 6125057697579801018376) (lf 10000343173)) (node (lf 11611234443) (lf 1135043458626453624) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 7084360466799689891884) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 1117015860944044110) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154370575) (lf 1144021518340046878) (lf 8781388847497343172622) (lf 3154370575)) (node (lf 64325255864341) (lf 9150449837458353291292) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120885321) (lf 7379562416274619760686) (lf 8120885321) (lf 8120885321)) (node (lf 141303956283625) (lf 698139315498287116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 864790088998453300) (lf 8707800041680603316260) (lf 14429642887)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 116560312827956) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 1130533258775068692) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 5235114051) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 774711500119310376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8265096213702441074752) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 138005084799032) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 954852741669879836) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 103915460010125) (lf 6420223628153316507676) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 9150404810258172526636) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576181) (lf 123159664394326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 663567) (lf 1008913530189774888) (lf 738671706507608084) (lf 663567)) (node (lf 1499191) (lf 1116978477548552220) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 11677564974) (lf 1810635) (lf 1810635)) (node (lf 141304224719069) (lf 1044920335097200652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302683) (lf 900819991971561526) (lf 891820483057057848) (lf 1302683)) (node (lf 9298023808193998979228) (lf 100066161770526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 8265006136212335362102) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 1130533258909286422) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 116553870327875) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 954873077803089992) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 140750642700356) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 1130537660848177232) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1144030864524427348) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 9371846801737359360040) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 139651399532616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520453) (lf 819744752982736926) (lf 738667308461096972) (lf 11342520453)) (node (lf 1071961176664260750) (lf 7379481341585722294300) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 1135001672419475500) (lf 7852433429) (lf 7852433429)) (node (lf 16712097975) (lf 1130484879457419272) (lf 16712097975) (lf 16712097975))) (node (node (lf 12147925139) (lf 954857689941966892) (lf 140747555143702) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 9372080982320913285148) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369933) (lf 7379517383576880857140) (lf 8389369933) (lf 8389369933)) (node (lf 141304358969569) (lf 137998239203342) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819095695) (lf 105558217089088) (lf 1153049061109858372) (lf 12819095695)) (node (lf 17114325167) (lf 954849988058923038) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1144014369366589494) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 91269867438118) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1130537662861443182) (lf 1089541)) (node (lf 128104447402121) (lf 1144037461594194016) (lf 128104447402121) (lf 128104447402121)) (node (lf 128656485138570) (lf 9150593959243499175976) (lf 128656485138570) (lf 128656485138570)) (node (lf 13503516619794991923246) (lf 16643981388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 1008895937332641822) (lf 6051198666989325418510) (lf 42334217805837)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 136350985551916) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1144050661036048566) (lf 1130531058946473992) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 47832447049751) (lf 95662612439086) (lf 1062939679261130788) (lf 47832447049751)) (node (lf 1466539) (lf 774706002561171486) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 9298059832039456702516) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 1130494775867523092) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 109964249628744) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 105558351380544) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140754334040102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 1153011673687425032) (lf 11074117765)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 7822230229749414133804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 17046683726) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 936826793187803150) (lf 96217938911371)) (node (lf 99517816152213) (lf 109961632350236) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449786155080) (lf 8265006131814288850990) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1040507) (lf 738675560435449868) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488007) (lf 98961147322420) (lf 1153049058962374692) (lf 100615985488007)) (node (lf 8389107757) (lf 9371729702649489375262) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 9371909858729212428340) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 140754333892628) (lf 3277077) (lf 3277077))) (node (node (lf 125905424130181) (lf 117653516156995) (lf 125905424130181) (lf 125905424130181)) (node (lf 47834058006599) (lf 9297933724652820332584) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 9371900858127027437632) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 1130512371275055172) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 1153030365385375752) (lf 9597689991)) (node (lf 1062944631225090188) (lf 7822176177757792567324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034097864) (lf 864785691555921964) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028021) (lf 139652339056726) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 663561) (lf 1134999476013858856) (lf 140747420925972) (lf 663561)) (node (lf 11437260579666835947542) (lf 116558702215196) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 2056415) (lf 11677581358) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 1071941932861472780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478020865789331144716) (lf 100066497511478) (lf 1098987168514752568) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 109963377180726) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 747687708499165220) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 639043) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 7379517376979811090472) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425576) (lf 1144024264971223112) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539291) (lf 1044943975603830854) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1062977065811017832) (lf 1335429)) (node (lf 3825541157) (lf 1117010363385823299) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 1116985074618302504) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 136347495546956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 900809546275553310) (lf 1153011673955860492) (lf 1138699)) (node (lf 385069) (lf 95667980976156) (lf 385069) (lf 385069)) (node (lf 134705007206597) (lf 11543363628) (lf 134705007206597) (lf 134705007206597)) (node (lf 16711999703) (lf 1130493675550572552) (lf 16711999703) (lf 16711999703))) (node (node (lf 12147990677) (lf 1008900885470511148) (lf 1153035863883120662) (lf 12147990677)) (node (lf 1007677) (lf 7084306415907579953182) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 100067638165556) (lf 16980386013) (lf 16980386013)) (node (lf 141304224751809) (lf 1130512367651176462) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12953313437) (lf 954868679756505152) (lf 1153035867104346182) (lf 12953313437)) (node (lf 1441187619047702584) (lf 1116979577060179998) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 9150593966940080570422) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 891803996086911014) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 1152998479547695112) (lf 4630585349)) (node (lf 1044928033423917192) (lf 16644595832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 9298275998224501112872) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 1144050653250650188) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85771370446980) (lf 13087522846) (lf 7674521152677973508110) (lf 85771370446980)) (node (lf 16308920467) (lf 9297978754052024352796) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 810743595673223214) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 1130534357481406472) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 954858789453594670) (lf 7674728330355460833316) (lf 84023517546408279781031942)) (node (lf 2056363) (lf 9150359766565317345310) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 12080218164) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 1130511268542185492) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9298275992726942973982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1135012667535753280) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 138001997414456) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 819744752848519196) (lf 1153012773199069192) (lf 13221798021)) (node (lf 59926403964941) (lf 7822131141761518780444) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 9297969755648862617644) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528305913909) (lf 117661971955796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95667109314694) (lf 864783498371137576) (lf 7674737325460087685134) (lf 95667109314694)) (node (lf 134702859460757) (lf 963856087936237596) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549304248956272712) (lf 900815588086579246) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2056427) (lf 85221546852364) (lf 2056427) (lf 2056427))) (node (node (lf 10134659209) (lf 1008913530995081268) (lf 140748628885542) (lf 10134659209)) (node (lf 12953559197) (lf 8264952079822667284510) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 136351522422836) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326231) (lf 1130494776001740822) (lf 3326231) (lf 3326231))) (node (node (lf 8412490009117514285188) (lf 622659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 7379481348182792060968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 9150593972437638709312) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 1044942876092203076) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 1116999920441557020) (lf 1153049057083326472) (lf 10134610055)) (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 105564659515436) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 139653010145376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 1153030366190682132) (lf 10134659219)) (node (lf 12819292327) (lf 8265105201110486532124) (lf 12819292327) (lf 12819292327)) (node (lf 1728667) (lf 9298113871936450363438) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 140747891376140) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 1008906383028650038) (lf 140751447654456) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 9371810767442782191646) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 963870381587398710) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 1130511269615927332) (lf 3260709) (lf 3260709))) (node (node (lf 6715398561535624495238) (lf 139646433083459) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 9371765736944066543656) (lf 5436416069) (lf 5436416069)) (node (lf 1117020815994978472) (lf 1135017065582280776) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473761) (lf 1071965573368102982) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 140754334302278) (lf 155653)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 9371900862525073948744) (lf 15906726059) (lf 15906726059))) (node (node (lf 13356032135) (lf 878294296917508126) (lf 6051198665889813790732) (lf 13356032135)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 7822320301741961707564) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618513076) (lf 85221681618958) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 900814488306475052) (lf 738672806019235862) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 9298167905236374257692) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 123156980039726) (lf 6510321749) (lf 6510321749)) (node (lf 17249067231) (lf 738668406630473742) (lf 17249067231) (lf 17249067231))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 140753863868472) (lf 1302559)) (node (lf 12953575599) (lf 954849988058906654) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1144014369366573110) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 1062939682415673380) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3277173) (lf 140754334580840) (lf 1597575)) (node (lf 57727112224777) (lf 15033172003) (lf 57727112224777) (lf 57727112224777)) (node (lf 936859236700815496) (lf 1144006672785195048) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930598572) (lf 1135023662652096588) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624254603) (lf 107212987547678) (lf 1098955282677432332) (lf 13624254603)) (node (lf 532525) (lf 7896017197248293535772) (lf 532525) (lf 532525)) (node (lf 1098999269653364884) (lf 9150539918246993887276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309215415) (lf 882790748243132424) (lf 16309215415) (lf 16309215415))) (node (node (lf 99516339626117) (lf 1144008874291871788) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 1548459) (lf 9150341752166807830558) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 105565196386356) (lf 1826911) (lf 1826911)) (node (lf 9482770506747171569856) (lf 1071941932995690510) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1843357) (lf 12885450816) (lf 1153049061915164752) (lf 1843357)) (node (lf 581699) (lf 9371900839435329765406) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 900825483691229248) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 1130531060959739942) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 1152999579059339272) (lf 4630683653)) (node (lf 3154485291) (lf 17046683715) (lf 3154485291) (lf 3154485291)) (node (lf 44535523139655) (lf 95669054717996) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 14362001486) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 1135014319085289502) (lf 7305649321597894688782) (lf 1171471)) (node (lf 64324987412501) (lf 7822284264148849655836) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885333) (lf 100067235512366) (lf 8120885333) (lf 8120885333)) (node (lf 17249018101) (lf 140746616168456) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282224791) (lf 1144009973803499566) (lf 8707755005684329529380) (lf 12282224791)) (node (lf 4362575917) (lf 7379481342685233922078) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1116991671688085556) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 1044920335634071572) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 6715389554328785485864) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 1135012667535769664) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 129752774836280) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 107212853313564) (lf 140746615619592) (lf 4764803079)) (node (lf 59926403915789) (lf 9297870667660967264284) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 7822239236948668891180) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320661) (lf 138552693194836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 122893) (lf 954870334661230632) (lf 1153035863346249742) (lf 122893)) (node (lf 1098977826827436180) (lf 954848888547295260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 9298059828740921819182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1130512367516958732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237595) (lf 1144013272338382900) (lf 1153035864956862502) (lf 237595)) (node (lf 12684992669) (lf 7379517371482252951582) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 864791189114060854) (lf 843843) (lf 843843)) (node (lf 3490077) (lf 1130517865746268182) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 139646433067075) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 9297942731852075089960) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915945) (lf 9298276011418640646208) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277145) (lf 1130534361507938372) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 1130533262801600592) (lf 155659)) (node (lf 57727112241189) (lf 1117009263874179139) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 109962437656616) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 123158724870216) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152082650513412) (lf 878297595452440606) (lf 6051207673089068548108) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 9371720694350722990108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 963864884029259820) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040562678857908) (lf 1130480481410842632) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981046450943836164) (lf 107213927055404) (lf 8560027923010472411158) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 139648446742556) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 138550143057966) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002361) (lf 1130494775464869902) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777399822) (lf 1144014369366499382) (lf 8560226106682844512324) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1116979577060163614) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 12214452278) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 140748494503963) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1130537662727225452) (lf 1335443)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 1144031961552699468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3020136461) (lf 963859941058854942) (lf 8707800028486463782924) (lf 3020136461)) (node (lf 3691405331) (lf 7084369465202851627036) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 9150548925446248644652) (lf 1761367) (lf 1761367)) (node (lf 15503909047) (lf 936833943771676680) (lf 15503909047) (lf 15503909047))) (node (node (lf 1237015) (lf 864786790463569966) (lf 891802890870915108) (lf 1237015)) (node (lf 1564843) (lf 6715389548831227346974) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 7896107282434980642868) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 738675560972320788) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371909846634584522782) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9150485886046581620800) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 1130534359494672422) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 878288799225069596) (lf 738665109437841416) (lf 11074084997)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 7379508371979579588652) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990867) (lf 1144037459110920270) (lf 1990867) (lf 1990867))) (node (node (lf 5301854223) (lf 774711505823563816) (lf 9002749776382260445198) (lf 5301854223)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510256201) (lf 864786791067549742) (lf 6510256201) (lf 6510256201)) (node (lf 140754200461544) (lf 666609718919331852) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14429905047) (lf 900818886352863267) (lf 8781587017975575740452) (lf 14429905047)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 9150539922645040398388) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408145) (lf 1071941933398343700) (lf 3408145) (lf 3408145))) (node (node (lf 125905692598437) (lf 116559171977292) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 7822194198753371848744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 116561118134336) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 17181925432) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617434119) (lf 954870333855924252) (lf 1153029265873731592) (lf 2617434119)) (node (lf 130303739076749) (lf 7084306414808068325404) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 9297978762848117375020) (lf 15034097864) (lf 15034097864)) (node (lf 134706483601589) (lf 9371954913417183887446) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 106505) (lf 11274616867) (lf 7305649324896429572116) (lf 106505)) (node (lf 34638441930775) (lf 1134992876326469660) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056413) (lf 1116988373153185838) (lf 2056413) (lf 2056413)) (node (lf 141304224653533) (lf 1130531059214909452) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 900827140072210486) (lf 936856480001851448) (lf 1269907)) (node (lf 1564735) (lf 864777994974527518) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 105565330604086) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 1130534358420930582) (lf 3440927) (lf 3440927))) (node (node (lf 96218610196615) (lf 117653516173379) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528773) (lf 810740297138339880) (lf 4899528773) (lf 4899528773)) (node (lf 128108474212521) (lf 963880277192048712) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391835) (lf 140754334285892) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 140751447654427) (lf 1106053)) (node (lf 31338833174537) (lf 1008923977362178134) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 92364211847208) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 9372081006510169096264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13490004101) (lf 819741998096760862) (lf 7305649320498383061004) (lf 13490004101)) (node (lf 1071961176664227982) (lf 783712102170083356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1144008871808434220) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800359) (lf 698140414741495816) (lf 17114800359) (lf 17114800359))) (node (node (lf 14295408787) (lf 954857684640227372) (lf 7674728322658879438870) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 6346436652957855711262) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6241755165) (lf 819754093328646196) (lf 6241755165) (lf 6241755165)) (node (lf 141304358969537) (lf 882790748645785614) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14966579343) (lf 105564055650368) (lf 1153052359644790852) (lf 14966579343)) (node (lf 17114325151) (lf 963857187447881758) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 116560447045686) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 137999849816102) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3441021) (lf 140754334679156) (lf 872488965)) (node (lf 128104447385737) (lf 1144037463741677664) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 136350717116456) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 16912449612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 1008913529518686238) (lf 666610813934665742) (lf 95118293049483)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 14430134471) (lf 138550008840236) (lf 14430134471) (lf 14430134471)) (node (lf 1117025763931635894) (lf 1062934733338279944) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 10256632915856606773254) (lf 107214061273134) (lf 1098968476816965668) (lf 10256632915856606773254)) (node (lf 1466523) (lf 7822194193255813709854) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 9371846808334429126708) (lf 8523604047) (lf 8523604047)) (node (lf 3285391) (lf 85222083723284) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 136350046027806) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 954868679756578880) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 107762541953080) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 747672308692598792) (lf 13221601413)) (node (lf 3020251173) (lf 7084261378811794538524) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 7896017206044386557996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329415221) (lf 1135043453861691470) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96217938911367) (lf 878300894658461736) (lf 140747018272782) (lf 96217938911367)) (node (lf 134702322573477) (lf 9371846795140289593372) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054145634376) (lf 105564793733166) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2072827) (lf 1130493675819008012) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 963869282075697204) (lf 1153055656032239652) (lf 118209782210711)) (node (lf 8389107741) (lf 810734799445983262) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 123157382692916) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 738675561106538518) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 117660831105100) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848834) (lf 9371720700947792756776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 117660629778496) (lf 1908841) (lf 1908841)) (node (lf 3539277) (lf 936856485035114564) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 8560226073697495678984) (lf 10134560903)) (node (lf 1062952877763674252) (lf 8264898035527627112476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034097864) (lf 864785691690139692) (lf 15034097864) (lf 15034097864)) (node (lf 136905641205973) (lf 9372062999808240975958) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080049508360) (lf 1135014319756378152) (lf 7305793440084505690132) (lf 1225023080049508360)) (node (lf 11437260579116744491030) (lf 9150539909450900865052) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826971) (lf 1144009971320078382) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 1130534357749841932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164980977407000588) (lf 954863187500105782) (lf 140750776483896) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 105563719991326) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 9150485880549023481910) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 90170355810340) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 1597518) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 819747496393097256) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 954873077803106376) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3318163) (lf 1130531063107223622) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1130533264412213352) (lf 1597573)) (node (lf 2751766537) (lf 1117010368419266646) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 1134999473396219944) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554371817700) (lf 138546787237964) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1006739467) (lf 89620801486878) (lf 7674593209172499939340) (lf 1006739467)) (node (lf 385065) (lf 9150368772665060474908) (lf 385065) (lf 385065)) (node (lf 121510330671253) (lf 1116987273641574444) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711999671) (lf 747682759421771784) (lf 16711999671) (lf 16711999671))) (node (node (lf 14295474325) (lf 1008913530458210348) (lf 1153055655092715542) (lf 14295474325)) (node (lf 1007679) (lf 7379454321087469649950) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 7379562419573154644020) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 936833944174329870) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1581215) (lf 963875884313002048) (lf 1153049061244076102) (lf 1581215)) (node (lf 17248559295) (lf 1134993975838097438) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 9298167919530025418806) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 1130512369261789222) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 639585917635510280) (lf 1409392645)) (node (lf 1044928033423917192) (lf 16912769148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59929625468997) (lf 9372062974519473537064) (lf 59929625468997) (lf 59929625468997)) (node (lf 131407344877742) (lf 1144052852273938508) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 94567463469188) (lf 1116979577060089886) (lf 1153003977508569102) (lf 94567463469188)) (node (lf 8929043885775664726162) (lf 9371765730346996776988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 7822230230848925761582) (lf 14430036119) (lf 14430036119)) (node (lf 8121131113) (lf 1098963530357309448) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546515) (lf 1008901984982138926) (lf 8560172045895129923620) (lf 10671546515)) (node (lf 2056347) (lf 9297933719155262193694) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1116991671688069172) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 891797948303196180) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 13423108168) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 9372062969021915398174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1144019866924712000) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 114359611818040) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 878301993364799516) (lf 882780298319167496) (lf 1105927)) (node (lf 3020201997) (lf 7895918118056491204636) (lf 3020201997) (lf 3020201997)) (node (lf 5436465229) (lf 9371756731943835041836) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 9298122900026426048596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95668115988618) (lf 878307491728326696) (lf 8560181040999756775438) (lf 95668115988618)) (node (lf 134702322458773) (lf 10469605404) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549304248956256328) (lf 900815588220796974) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2072701) (lf 137998104985612) (lf 2072701) (lf 2072701))) (node (node (lf 1237129) (lf 12080930868) (lf 7305793449980110340134) (lf 1237129)) (node (lf 16980123837) (lf 98966650126366) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 138550545711156) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 85222217941014) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 1597516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 783718699239850024) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 9371954901322555981888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 1130531062973005892) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 1153055654153191432) (lf 11208351879)) (node (lf 3154468879) (lf 7084324429206577840156) (lf 3154468879) (lf 3154468879)) (node (lf 16309199059) (lf 9150449846254446313516) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 9298276029010826690656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 9002947938064399990804) (lf 12013707411)) (node (lf 12282290327) (lf 117658213859356) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 9371900848231422787630) (lf 2056395) (lf 2056395)) (node (lf 1720444884832075838) (lf 140754333827084) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10537312397) (lf 1008913531129298998) (lf 140753058463800) (lf 10537312397)) (node (lf 4228243487) (lf 109961766567966) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1008906378532192310) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 891802896575283236) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707362447522) (lf 139651063988302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 7379562412976084877352) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 7896161336625625464904) (lf 7449976939) (lf 7449976939)) (node (lf 3490145) (lf 1130534361642156102) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 1044949473161969744) (lf 286725)) (node (lf 2751782949) (lf 14228414548) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 900812289551695912) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 117661166649416) (lf 16040943819) (lf 16040943819))) (node (node (lf 7305658333200028598407) (lf 774708756708950046) (lf 666609714423037964) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 94568469331996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 109962706092076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 129752774959212) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 900827139401121836) (lf 7231862349700968775702) (lf 1220629)) (node (lf 35737953558569) (lf 9371954881531346681884) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 9150593962542034059310) (lf 6510321741) (lf 6510321741)) (node (lf 17249067199) (lf 738675560569667598) (lf 17249067199) (lf 17249067199))) (node (node (lf 10551816850382935736334) (lf 1135007169977540662) (lf 7674737355146901635140) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 963857187447865374) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 954863182198456374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 1130533259848810532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1071986464089030764) (lf 1204363)) (node (lf 3825541129) (lf 15033720928) (lf 3825541129) (lf 3825541129)) (node (lf 1044945627757707400) (lf 7896161319033439420456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138554371768492) (lf 1144030862041055308) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 13624270987) (lf 954852741804097566) (lf 140746884055052) (lf 13624270987)) (node (lf 532521) (lf 8264952078723155656732) (lf 532521) (lf 532521)) (node (lf 1098995421161226388) (lf 9298113870836938735660) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114652887) (lf 1130511267736879112) (lf 17114652887) (lf 17114652887))) (node (node (lf 117108525670533) (lf 810743601377476654) (lf 8707610890496253411364) (lf 117108525670533)) (node (lf 1548443) (lf 9297915704756752678942) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 9298023803242437673012) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124213952) (lf 1130534357884059662) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1843393) (lf 13087801408) (lf 1153051260938453072) (lf 1843393)) (node (lf 614467) (lf 8265105202209998159902) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 900825483825446976) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1062940781927301158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 1153002877594271752) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 17047249022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 9150368781461153497132) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007283) (lf 1144031961552699470) (lf 2007283) (lf 2007283))) (node (node (lf 2080497675) (lf 1144003926154002462) (lf 7674584203072756809742) (lf 2080497675)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272585) (lf 9150404811357684154414) (lf 6510272585) (lf 6510272585)) (node (lf 16712114409) (lf 140754333794312) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429708439) (lf 1144021519413788718) (lf 1153030367264423972) (lf 14429708439)) (node (lf 4362575901) (lf 783713201681711134) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1144013269854961716) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 1130531059751780372) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 7084324435803647606824) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 1144019866924728384) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 138004547862584) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543626759) (lf 89620667285532) (lf 7305793433487435923464) (lf 1543626759)) (node (lf 95119232770189) (lf 9371657643955939688476) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 7896026213243641315372) (lf 6510223437) (lf 6510223437)) (node (lf 136905641320629) (lf 139652204838996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5435940877) (lf 963877533915988008) (lf 1153049057485979662) (lf 5435940877)) (node (lf 9002857884217955877012) (lf 1008892084881047580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 9371846805035894243374) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 936833944040112140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 253979) (lf 1144013269854871604) (lf 1153049059096592422) (lf 253979)) (node (lf 16980091053) (lf 819741998700740638) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 864791189248278582) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 1130531059885998102) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 139651063988300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 9371729708147047514152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 9372062987713613070400) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293529) (lf 1130537660042870852) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 1071971070926241872) (lf 286739)) (node (lf 3825541159) (lf 1117009268907638868) (lf 3825541159) (lf 3825541159)) (node (lf 114912455614661) (lf 9150485872852442087464) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 136352864600136) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11342520455) (lf 810737553727979550) (lf 7674521151578461880332) (lf 11342520455)) (node (lf 1071961176664260774) (lf 6715398554930970476572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433477) (lf 11543347244) (lf 7852433477) (lf 7852433477)) (node (lf 17114800371) (lf 698136016694919176) (lf 17114800371) (lf 17114800371))) (node (node (lf 10182981059645083369476) (lf 94568939372588) (lf 8707601875600417259542) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9298275991627431346204) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 139649654702126) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 85221681070094) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10671546511) (lf 1144021519950659638) (lf 9002947964452679057476) (lf 10671546511)) (node (lf 17114325175) (lf 1134993975838081054) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1116992771199713334) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 140748495216676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3375485) (lf 140753327054956) (lf 1597587)) (node (lf 92919941079177) (lf 1135030262339436640) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 117659019165736) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 15033172044) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5167620109) (lf 963857187447791646) (lf 9002947933666353479692) (lf 5167620109)) (node (lf 7717969971) (lf 819740899189112860) (lf 7717969971) (lf 7717969971)) (node (lf 5839052823) (lf 9371909854331165917228) (lf 5839052823) (lf 5839052823)) (node (lf 1144050661036179670) (lf 1130517864806744072) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 30238650327059) (lf 900827139535339566) (lf 936838887815708708) (lf 30238650327059)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 109963242962996) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 1130493676355878932) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1144019869408149568) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 9298059838636526469184) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 1130537658029604902) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 756694358065217564) (lf 7674584199774221926408) (lf 13221568645)) (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 61029271330887) (lf 810742496027377708) (lf 61029271330887) (lf 61029271330887)) (node (lf 1990835) (lf 16643981390) (lf 1990835) (lf 1990835))) (node (node (lf 5301985295) (lf 783718705078321192) (lf 7674593210272011567118) (lf 5301985295)) (node (lf 93091568025198314593337380) (lf 9371810766343270563868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967253) (lf 864786791201767470) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 1130484879725854732) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 900818892459933748) (lf 9002947946860493013028) (lf 100615985488019)) (node (lf 8389107765) (lf 9150368773764572102686) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 8265105214304626065460) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457297) (lf 1130534358286712852) (lf 3457297) (lf 3457297))) (node (node (lf 99517145063557) (lf 116553870311491) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276495052932) (lf 94569274638376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892551) (lf 9150539929242110165056) (lf 1892551) (lf 1892551)) (node (lf 3391821) (lf 891820488761327684) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 963877533110681628) (lf 7674737322161552801800) (lf 4764917767)) (node (lf 846771849111306380) (lf 7379454319987958022172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712328) (lf 9371765739143089799212) (lf 1712328) (lf 1712328)) (node (lf 139104933028069) (lf 136353804124246) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5435924489) (lf 11275624488) (lf 7674584206371291693076) (lf 5435924489)) (node (lf 31339772698647) (lf 1144000075715428380) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 963865983540903982) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 1062934733606715404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269899) (lf 100066497495094) (lf 1098986069003108408) (lf 1269899)) (node (lf 4362592311) (lf 864777995108745246) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 9150449851752004452406) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 1130537656955863062) (lf 3473695) (lf 3473695))) (node (node (lf 127005338443943) (lf 117660831105102) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 7822230227550390878248) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 13422395464) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473755) (lf 936857584546742342) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 140751448006736) (lf 1138821)) (node (lf 57728185999399) (lf 14362001475) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 954855485617045544) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 116553870327884) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490266249) (lf 864780749256523806) (lf 7674584201973245181964) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 7822203199355556839452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 954857684640317484) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114800343) (lf 1130485978969063432) (lf 17114800343) (lf 17114800343))) (node (node (lf 117110136283283) (lf 963864884028997667) (lf 1153029266813255702) (lf 117110136283283)) (node (lf 11511308769138242388008) (lf 6420223629252828135454) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8389369885) (lf 819754093462863924) (lf 8389369885) (lf 8389369885)) (node (lf 141304358772929) (lf 1130511268139532302) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140077751713934) (lf 105558351306816) (lf 1153055658179723332) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1008893184392675358) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 117659958689846) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 882796796832153638) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 5239505895649074839560) (lf 1409359877)) (node (lf 92919873962120) (lf 16644333688) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162629) (lf 138549740404776) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 17046683724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 10940039198) (lf 7674512145478718750734) (lf 95118293049477)) (node (lf 12282388627) (lf 100066027552796) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 139649520484396) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050660230742198) (lf 1130533257969762312) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 10256777031044682629126) (lf 95662746656814) (lf 140748494667812) (lf 10256777031044682629126)) (node (lf 2056371) (lf 7895981169550786134046) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 98961281613876) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 137998641856532) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 963880277192015907) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 138549069316126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 12885524544) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 138001863180344) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 7674593206973476683784) (lf 11074183301)) (node (lf 3020251149) (lf 711654508132024348) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 8264952087519248678956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 1144050653250650190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206178758790) (lf 819747502097350696) (lf 8560172033800502018062) (lf 783713206178758790)) (node (lf 134702322573461) (lf 85767142080540) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956272724) (lf 9298023799943902789678) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2089211) (lf 747682759690207244) (lf 2089211) (lf 2089211))) (node (node (lf 7896026205551422750854) (lf 963877534721294388) (lf 936839987327336486) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 810734799580200990) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 9150593965840568942644) (lf 17248821469) (lf 17248821469)) (node (lf 3211543) (lf 1130493676490096662) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 622627) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 6715398561528040243240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 9150548936441364922432) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359055) (lf 936856482887630916) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 9002947931467330224136) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 92369446043676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 136354475212896) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 7674728321559367811092) (lf 1204243)) (node (lf 12282388647) (lf 9298113862040845713436) (lf 12282388647) (lf 12282388647)) (node (lf 1728715) (lf 116559910174766) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1098963530625744908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606868) (lf 954863182198366262) (lf 1044949469739221048) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 9150449838557864919070) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 100060793241654) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 137999715598372) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 138546787237955) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 8264961092519480180776) (lf 4899528713) (lf 4899528713)) (node (lf 9150634525732254580904) (lf 963880277192065096) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375457) (lf 1062958374113345606) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1071984265065775208) (lf 1138823)) (node (lf 7046766629) (lf 1135024762163740739) (lf 7046766629) (lf 7046766629)) (node (lf 128106595131529) (lf 1008898681950814248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 139646433083468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885787659) (lf 86866519416862) (lf 8707610877302113878028) (lf 2885787659)) (node (lf 532527) (lf 9297942725255005323292) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 1135001672419491884) (lf 134704470204565) (lf 134704470204565)) (node (lf 16711868599) (lf 1130494775062216712) (lf 16711868599) (lf 16711868599))) (node (node (lf 12147925125) (lf 11544059948) (lf 747687701855387684) (lf 12147925125)) (node (lf 94905178124558540946620442) (lf 7822176178857304195102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 864790089602433076) (lf 14832803997) (lf 14832803997)) (node (lf 141303956119745) (lf 1044920335231418382) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1843359) (lf 963875879145463872) (lf 1153051260267364422) (lf 1843359)) (node (lf 17248559293) (lf 7896161313535881281566) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 9371954895824997842998) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 936839992360697894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7231763262812585050120) (lf 2483134469)) (node (lf 127554691580040) (lf 16912449603) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 14227767374) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 94568470126730) (lf 1116999920575774750) (lf 6125057700878335901710) (lf 94568470126730)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 7896017207143898185774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 1130537656016338952) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 11678277678) (lf 1153029267752779812) (lf 12282159251)) (node (lf 9224227824150015983770) (lf 9371720695450234617886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1144013269854945332) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 1130512368053829652) (lf 3547567) (lf 3547567))) (node (node (lf 29139809902597) (lf 13422362691) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377215173) (lf 9372080983420424912926) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 954868679756595264) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 138002668585016) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 864780749122306076) (lf 936823494652919816) (lf 1006706695)) (node (lf 7315234853) (lf 8264852999531353325596) (lf 7315234853) (lf 7315234853)) (node (lf 5436465225) (lf 7084369473998944649260) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582389332) (lf 9371909876321398472788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95668115988614) (lf 900812295390167080) (lf 8560226076996030562318) (lf 95668115988614)) (node (lf 846776247694688404) (lf 1116978477548535836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778333) (lf 7822320302841473335342) (lf 778333) (lf 778333)) (node (lf 68727329366109) (lf 882790748511567884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220745) (lf 13087703092) (lf 7674728331454972461094) (lf 1220745)) (node (lf 12685058221) (lf 9150395795362336374814) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 139650057355316) (lf 827427) (lf 827427)) (node (lf 3391773) (lf 137998776074262) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 136352529055820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 783718699374067752) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757367775272) (lf 136352327729216) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359063) (lf 1062957274601717828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 1144003926019784732) (lf 6051171644292049518604) (lf 13355835527)) (node (lf 3154436111) (lf 774704902915325980) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 9298023798844391161900) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 138555109113976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 810742495423397932) (lf 1153035863748902932) (lf 12013723795)) (node (lf 855784546461073558) (lf 9150548916650155622428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 117659421818926) (lf 1663131) (lf 1663131)) (node (lf 1720444884831944766) (lf 698139315632504846) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 14832345229) (lf 12215148598) (lf 1099008059235991608) (lf 14832345229)) (node (lf 8523341871) (lf 9150485867354883948574) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 12214435894) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1130512369127571492) (lf 3326245) (lf 3326245))) (node (node (lf 8486285992611741450374) (lf 963886879429279828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 116561655005256) (lf 7315742763) (lf 7315742763)) (node (lf 3514795) (lf 1130537660177088582) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 1130531063778312272) (lf 548869)) (node (lf 31338833174565) (lf 14227767363) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416009) (lf 7822320299542938452008) (lf 5436416009) (lf 5436416009)) (node (lf 15772246187) (lf 9150548940839411433544) (lf 15772246187) (lf 15772246187))) (node (node (lf 1122313) (lf 878296495940796446) (lf 7674512144379207122956) (lf 1122313)) (node (lf 131403384938639) (lf 9150359765465805717532) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 94563235102764) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 138004682096667) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29139004465171) (lf 94568939356204) (lf 7305649325995941199894) (lf 29139004465171)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 9371954891426951331886) (lf 8389402717) (lf 8389402717)) (node (lf 17114718431) (lf 738668412469018638) (lf 17114718431) (lf 17114718431))) (node (node (lf 10551960965571011592206) (lf 1135014320695902262) (lf 8560181070686570725444) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 1008893184392658974) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 963870381587415094) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1071946881670430756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1130534364192292972) (lf 1335435)) (node (lf 7046897705) (lf 15033172035) (lf 7046897705) (lf 7046897705)) (node (lf 1044949476249747592) (lf 116559507521576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1008923970718318668) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 954849988058832926) (lf 7674728317161321299980) (lf 7453250302387237781643)) (node (lf 1466419) (lf 98966515908636) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 9371900847131911159852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114652855) (lf 891797947497889800) (lf 17114652855) (lf 17114652855))) (node (node (lf 117110136348821) (lf 819750800632234030) (lf 1153012775078117412) (lf 117110136348821)) (node (lf 2056381) (lf 9371702681051725103134) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 9371810779537410097204) (lf 6510338127) (lf 6510338127)) (node (lf 1157564758855778496) (lf 1130537656418992142) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123158188507292) (lf 1116998268757762112) (lf 1153052360450097232) (lf 123158188507292)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 7822320312737077985344) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1130533259983028262) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 1153003977105915912) (lf 9463472261)) (node (lf 11745468587) (lf 1135043453861691459) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 9371729710346070769708) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 15033172046) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080497671) (lf 1144001175226966046) (lf 8560027918612425900046) (lf 2080497671)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967255) (lf 9371765740242601426990) (lf 8120967255) (lf 8120967255)) (node (lf 17249018089) (lf 698136016963354636) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 819754099167117364) (lf 8560226089090658467876) (lf 12282159239)) (node (lf 8389140541) (lf 7895990176750040891422) (lf 8389140541) (lf 8389140541)) (node (lf 6510338129) (lf 8265096207105371308084) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 1062934734143586324) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 1144024269602144328) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 774711499985092648) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958119) (lf 7896161332227578953792) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 138004682096696) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 85767142006812) (lf 7674728314962298044424) (lf 2617368583)) (node (lf 130303739125901) (lf 6346436651858344083484) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 100067101294636) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 9372062998708729348180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122889) (lf 1008898686447255592) (lf 6051207677487115059220) (lf 122889)) (node (lf 1098981675319459988) (lf 10469621788) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810643) (lf 954858784151928878) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 1130517865075179532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286299) (lf 864791194952532022) (lf 1153055656166457382) (lf 1286299)) (node (lf 16980091037) (lf 8264961087021922041886) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 7822284278442500816950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1062934734277804054) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 116559171977294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 6715425583125804515368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 9372081002112122585152) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342681) (lf 140750642962500) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 1130534362313244752) (lf 548883)) (node (lf 2751782921) (lf 1135023667417153620) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 9298059825442386935848) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 138551887888456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13490004103) (lf 810734798842003486) (lf 8707538819708075819020) (lf 13490004103)) (node (lf 1071952929991475342) (lf 7084333436405832597532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704818709) (lf 1116987273641558060) (lf 5704818709) (lf 5704818709)) (node (lf 16712098007) (lf 698139315229851656) (lf 16712098007) (lf 16712098007))) (node (node (lf 10537312403) (lf 107213927071788) (lf 1153011674626949142) (lf 10537312403)) (node (lf 66524816023593) (lf 9372062967922403770396) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 9372080992216517935150) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002305) (lf 78073580421134) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14966579351) (lf 105564055633984) (lf 1153035866970128452) (lf 14966579351)) (node (lf 12819226783) (lf 1144001175227039774) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1135007169977630774) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 140754334023716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 140754334613612) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1135030264486920288) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 123156577386536) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538450182190) (lf 1117015860944044108) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5167751181) (lf 963877533244899358) (lf 1153035863212032012) (lf 5167751181)) (node (lf 12282405043) (lf 7822239228152575868956) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 123156845821996) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661036179638) (lf 1044920334828765192) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 30238650327047) (lf 95668450983982) (lf 1044925280483213348) (lf 30238650327047)) (node (lf 2056383) (lf 774706002426953758) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9150485879449511854132) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 747682760227078164) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1144019866924638272) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 9150593953745941037086) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9371846814931498893376) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 140748628738075) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 878294296783290396) (lf 8560027915313891016712) (lf 10000375941)) (node (lf 15772016811) (lf 6198817663272125448220) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 810742496161595436) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 16912449614) (lf 16309182643) (lf 16309182643))) (node (node (lf 43433863667727) (lf 878297596123529256) (lf 1153012773601722382) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 7822320292945868685340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967241) (lf 7822284274044454305838) (lf 8120967241) (lf 8120967241)) (node (lf 1024123) (lf 698140415009931276) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 900827139937992756) (lf 1153035864822644772) (lf 118209782145171)) (node (lf 4094009373) (lf 9297942726354516951070) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 117659824472116) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1130537656821645332) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 116561319460940) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9150359772062875484200) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 9298113881832055013440) (lf 1892519) (lf 1892519)) (node (lf 3457357) (lf 891820486613844036) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 8560181037701221892104) (lf 4765048839)) (node (lf 1062952877763674276) (lf 756690504405811228) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1835217) (lf 7379562415175108132908) (lf 1835217) (lf 1835217)) (node (lf 139104933028053) (lf 138552827412566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 663565) (lf 13087604776) (lf 8560027921910960783380) (lf 663565)) (node (lf 11437260579666835947558) (lf 8265096193911231774748) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1827027) (lf 1008901980485697582) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 1130533258238197772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 100060658950198) (lf 140750642249784) (lf 1286173)) (node (lf 4362592303) (lf 7822284265248361283614) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 9371810780636921724982) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 140754333909014) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 123158389325902) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 98967321215016) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1117002666804346952) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490139) (lf 1130517868967493702) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 140754334384208) (lf 1204357)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 11274911784) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 639052) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 864777994370547742) (lf 8707601870102859120652) (lf 900812293645844612)) (node (lf 4362461229) (lf 8264925057125391384604) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 963864884029276204) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800311) (lf 738675560167014408) (lf 17114800311) (lf 17114800311))) (node (node (lf 10537312389) (lf 963864884029186092) (lf 1153030366324899862) (lf 10537312389)) (node (lf 516157) (lf 6715371534432717832222) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 8264961099116549947444) (lf 15101305045) (lf 15101305045)) (node (lf 141304224751841) (lf 891797947900542990) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1302685) (lf 954868685058244672) (lf 8560226107782356140102) (lf 1302685)) (node (lf 4362575929) (lf 10603839518) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 123157516910646) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 1130511269750145062) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 7674476113383164837896) (lf 2483101701)) (node (lf 127554691580068) (lf 16643981379) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388872717) (lf 139649252048936) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 1135043453861691468) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 774704907278172292) (lf 10603749406) (lf 6051207674188580175886) (lf 774704907278172292)) (node (lf 16308953267) (lf 9150404801462079504412) (lf 16308953267) (lf 16308953267)) (node (lf 14967038151) (lf 7379508373079091216430) (lf 14967038151) (lf 14967038151)) (node (lf 1144047361695858870) (lf 1071941932593037320) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 10256777044238822162438) (lf 107214061289518) (lf 7305793448880598712356) (lf 10256777044238822162438)) (node (lf 1400987) (lf 94568603549726) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 954862082686812212) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 882790749048438804) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1116998268757835840) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 108862053597240) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 878297595318222876) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 7315234859) (lf 711654508266242076) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 98967589650476) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1144052852273938510) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86871016292486) (lf 878301994170105896) (lf 1153029266276384782) (lf 86871016292486)) (node (lf 134702859460773) (lf 954848888547278876) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248285167688) (lf 9371810776238875213870) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2056435) (lf 1130494775330652172) (lf 2056435) (lf 2056435))) (node (node (lf 1237141) (lf 1008905283517022260) (lf 1044926379994841126) (lf 1237141)) (node (lf 12953559213) (lf 7896017198347805163550) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 9298167918430513791028) (lf 17248821457) (lf 17248821457)) (node (lf 3277079) (lf 747682760361295894) (lf 3277079) (lf 3277079))) (node (node (lf 8412526040113757855906) (lf 1335372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 7084333443002902364200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 123158187999296) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408207) (lf 1130517868833275972) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 1153035862943596552) (lf 13355786375)) (node (lf 1062952877763625100) (lf 9150341751067296202780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 7896071249239915102252) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 138553498501216) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1153029266679037972) (lf 1543675923)) (node (lf 12282388631) (lf 9371900838335818137628) (lf 12282388631) (lf 12282388631)) (node (lf 2056403) (lf 9150539919346505515054) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1130537656284774412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606860) (lf 963870381587324982) (lf 1098992666072973368) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 9298023791147809767454) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 954863182198439990) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 882795697320525860) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427527) (lf 138551552344142) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 13422411848) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408225) (lf 1130533262130511942) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1130534363923857512) (lf 1204359)) (node (lf 31338833158153) (lf 1135024766928781398) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 11274928168) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 14227767372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5033271307) (lf 107212987531294) (lf 936825693676175372) (lf 5033271307)) (node (lf 4362444841) (lf 9371729701549977747484) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 1144008871808450604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114751191) (lf 85221278416904) (lf 17114751191) (lf 17114751191))) (node (node (lf 14295408773) (lf 13087637548) (lf 7305658340891777351716) (lf 14295408773)) (node (lf 1564861) (lf 8264898036627138740254) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 864790089736650804) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124410592) (lf 1130531059349127182) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 15101075615) (lf 1008913531800387648) (lf 1153055658313941062) (lf 15101075615)) (node (lf 140750441922748) (lf 116558836432926) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 136351656640566) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1130517866820010022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7674485120582419595272) (lf 4630618117)) (node (lf 127554691563656) (lf 16913031292) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344237589254090412032012) (lf 7084333445201925619756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017630382) (lf 1117009263874179150) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 774704907278172292) (lf 1134996726899245086) (lf 738668407972724750) (lf 774704907278172292)) (node (lf 64325255864371) (lf 864776895462899740) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272597) (lf 98967723868206) (lf 6510272597) (lf 6510272597)) (node (lf 8121131065) (lf 140746615382024) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 13087653934) (lf 7674737337554715590692) (lf 14429642899)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1008905279020580916) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 936833944576983060) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 13423370312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 6420241649148895789096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 12885540928) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 127553751547960) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 864776894858919964) (lf 1044909887320424456) (lf 1543577607)) (node (lf 4094009357) (lf 86871887822876) (lf 4094009357) (lf 4094009357)) (node (lf 6510223439) (lf 7379517379178834346028) (lf 6510223439) (lf 6510223439)) (node (lf 112434528969722038816768052) (lf 123159530176596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 783713206178758790) (lf 900827139132686376) (lf 8781587005880947834894) (lf 783713206178758790)) (node (lf 1098981675319574692) (lf 1134992876326453276) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761931) (lf 7896107279136445759534) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 1130511268005314572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10067542152) (lf 1135006073083625524) (lf 1153029267886997542) (lf 10067542152)) (node (lf 12685058205) (lf 9371756724247253647390) (lf 12685058205) (lf 12685058205)) (node (lf 876647) (lf 9298276004821570879540) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 1130511268676403222) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 138546787221571) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 95668786282536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196222757233557544) (lf 138551351017536) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178841) (lf 1130533261996294212) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 1144021518205829148) (lf 639588116658765836) (lf 11208417415)) (node (lf 7449468967) (lf 774704903049543708) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 9371810775139363586092) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 139654620758136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 1153055654958497812) (lf 14161207443)) (node (lf 35737953558581) (lf 123155772080156) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 9298122879135705120814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 698140415144149006) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 103914386137229) (lf 12214362166) (lf 140753326932024) (lf 103914386137229)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1116992771199696950) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1044925283906158628) (lf 3162407) (lf 3162407))) (node (node (lf 8486322021408760414342) (lf 963886874261880899) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 105564391079976) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 9150539933640156676168) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 140750777180230) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p35216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c860d585bd03cd4c7e13e81e4a63b09e406f531b8f8e4c440f25319850e452a98bc6c7229d4b7617686bd059249e496e53158b6e0bb436092dd25324c3a989c74101154c463f98784a61f16242ed530d8bb64a24403530b806a055c876530984fe0792982c57b0d014c0e1d08597091a0ee2019c1ed03d607a41018423084e17b482683e9081e4c0c8a5913f0b72018c1d1930507b21efc41487410116000c01980e7218a4bf40c1818d25da4422982d13f00c612ac25691090d6619148a69305011600cc983c0e7218a063497e53058b72018c3a1874910561e943a787c907ae113c862818d02aa055c07a90ed092200d4164810ca6074134143930181ce431297fc6af0c66161297ec0e725f90f561d181830f8a1d141ea808b019600cc97ed2b121894a461d5841125214bee0419228a5f319142d58584a5ef057487652f5891e0ee231fc3a90c7d4bce02f81370006022a978c04f25df05ec95a4033806e00cc84a52ed87460f6409a92eba4121f12974d2d300c64b9e40692e581164b8e3f98746a5c3173403b83e4a5bf011c962527f835249fa96ec1ab25b14b6e0d5821303ca4a8404552d98b6e01ac0f343df87560f7a96bc1ab01ee0bb40f3813725ab1e0c904c8190ead0b9e03e83e285c70b9c19082e28d17020c9044685823614742514343868e0d041a18c588c4b1a2c2b686848c4318942b58620a5a716d42ed52d18d86453a24bc49709fd4b3e05080b6a59b191434152cb8c8a16ac34152c987120bf28d0d2c923424b248ba51a18d7e46820e1c1a9007a098c0e152c98d821aec8bb52bb8c8a4aea963c12705c14b1605080ba8d6b1b5436987228d631ac42ba86b4a58706cc91552c18706487a95fc8470f470c743d887a2a57b21043cac8270f294aee2e387010d5d4ae61378277049202e295bc6af0d5a0bec25e52b5814202e2959c16d02ce02e2410c82b10414ac605080d6a55f06d4124802ea55b09e431d52ab80421612954c5bd07af0e8c1eb52a7874601bc1ec48239032208a952c2af06794a8e0d985cb0b094a8631e87408eeb1dd494fc82b0e854a762ec929b83ca4a6631e8806a52f1efc4148740a49f007c9275295848e0a2a949cfc9058a3d3a948c04d0795192e2c286d70c9613fa947c05707954a362df85f0a5170d141cc43b787420eda944c8290f7d4a1e0d481c28dbf1b3c36f5285851618ea941c6cf069a1b7a323c6d70c8d4a061d0858d07f60eda323c64709fd49fe162858f0082071293ec58d07fe176a93dc1ab00d60bb40f2927986221dfc4148796a4ef19f43795275885a141421f5273828a15040ca40c18a860e4c38440bd817a0054060527182ca0dec067818aa4df19e43338584a4db0d4430886e28e2b1fec3fe87ac8deb1b5438a85c706b6146437a85ff0e5d49a629d9268a4d71b4c28d866f0ded49a636a871524cf0e1c384526582c612440ba472f8da61bcc37a86450b4a1612396c0110e5e1cb2931c60508610f9e04083e6a4c3152c37f925f90761fd21f3c3ab097617341f3525d8b4608bc2f9525b8b66177292cc58f0385495e24a849909fd49560b792538a8a069a928c5c503fd493e01280d6a49b0adc19e47e3a47e1e62399c7330fc6135a3cdc8190f35492e1d481b100b200ba924c40f0ef9491e415874e9e4b0d540d34f239e4a3c8c27f5245a47e2022921c5af00b20f223ddc7f30f7549062e483e6a47f20ac3ba523d8956135a91dc4130efb170c91a47378e6e1df2053c16d014d48e640c87e2a46f029406b4d4b8592352a1f0c3ab07c148d61d583e2a46717441465229875648a2911c1c9005d1d9e9118766a463189c148522f88a2210e39c876c8e7f1cfc3b347d990861f62916c5ff0c6d48ae2e78200a45317441f152278b9e07fa912c1b30401488e41e87f4a443044c08f802ea43f091c14847d58a4e1424228873f0fa948761d583e6a437480c2a552198756485e2e883e6a42b06cc2e88200a42738b43868e32a42320f43ea475190321d42409c8251025483e3228680a41b1b4c37a520b90561ed2904c5d103fd1f7641e87dca40f1d743fb47398e721f6239fc73f240b1fd42a55203905e1fda900c7bb0fe61dea8ffc35723b947f62f68428a3f7135c8fcc7b510561f823afc78f104e1d7a8fbc24723a547d63da882b101147ce0b4816d01ad47c632b834d0dc147be2ff861ca3db1e3c41388328bf3091c14645f78bee15a42fc51eb8aea15ec31b51e98ad215ac31b51e784da0cf40dc82a70599479639d8836a3c702a430591dca3c320ec41651d78696475a8efc1b5036e0cf28eec24704e5476e1518c848f5f1b3c3d751d980e2025c00a80d6a3af1b3c28a86570dc147568e383988f131ea43aec8310eb91cae39587890489474e0e3835d04d947461d683af09fd473e08286510945473615791cb848e0d7419e51c982c614540ba51c7905e1ea23d7c5150dc118fe2d583ca8c7b20a43bf40dd8c7a15cc31f40db81b6007406e473d8e7a1eba400c72b1002159a421c81f1085471623c84a2a387073411d482f906220ba8e0c7a7237f20f43b351bd908a1dbe3fe876e907720f441d51bb815209ca8dcc35d04dd46de41d883d0f4d46d6293852b17311cee39d8762a367149c2a551b182c614241a28174a35f05942958371031146b671884591c9946ae304833709fd) (ReplayFast.packedGroup 6 0x496c920914aa5a3413489f800d0ba6109c2058229225a08fc3608c0d181212b4884815721da00d4974858b25a24532984c1ab2611485e030921722414d7e05184fea6bb01f490e535b8b1a16cc2ec53518bfe1c0431b52ef8c0213fa84ac0eb25de425298bc00d07ee08a43df803390521d04019808a903b12dc40e52618b86451e1d593168e8f0eac04084bb07c90f8e03592d6801b1d1c8a385c3001a0fa41d5926100ee0f8a930d261002641348a38747075600341f48401227216841e4531787d20f8a930c747001a0fa43be9146905714a49304811905620423a3c747262e451a412c5a1046217ca40bc825102d45261308593087a4cca3a3d13f001a44b43a3912107ea41348a4820d0b7a01bc25687b5a5ae4bda3a3c00d228e0fd41f5904d0e8e44e23cec83d0f3a0c723a2c75710321d12006c00d0f6a01f4862807701ce413299dc5c326751ed600687b5228d4d0e07b848f00860432992c49109ad4c7e1ae82e4a60f06ac107931ea5db191435647b5a27e1ed403a807300b644842de912d22120e8c9764d4b895a352a980c59d267d2d762dc844f07ad1ed689f805b0f6a01fc03c81410292051c8909317225a413486285c10d6619148a686bf02ae45342de912d21da0b8c01a82c916ba032496d47b5a09a44b489f805b221212b46a587b52241352e1d18d4a8f6b1ed48265251a1da44b48a682e30592124c5f64d4b842616f498385f48f6b01ec98045f585da4c82006d147001a41349a8800d209a451c0ad85f48eb344e4876848f225a453417184a51a9517d689f85f5083a44e404a912d221201b425687b50eb21ae49a14759a25a44fc2fa809522121ed4256806d083a44e41d1875925ed1ed617482ed24a11d662ae858725f917d68a4912d00da1ed404b8019009a012489c90ed0bea1ae49929121095a17140ff82e90eb117d63da8097009243b40269139003201b41d184ad0bea44842de820d25ad17d62e281ff0bea0ba42c3855c8f6b01b43da53518756170c20b83e2a68f06cc3455251a24212a60d99250894b129427384a8a68b0d5c1365343a5ee1d6607b848f026e135c3ac87a50fcd4c9689682ed0b7a01b41d184ad07b21f1440c8757026e03dc97b531187520f2a983c6f907b14bf62e085f0a5db0bb425683d90f8e1fcc3c2820d264148f6198828a8f6b0e8c1018231224206ac2de82ed0f6a079a8a4c15b22111ed63c387a50f921d4e25683d88e9f15b435647478b8a08c420e93448abb010c24780f7077204dc1eac7b3021720a43a9400da28e4d1c896822502160f5498885c3075600342ae855b0e9e4484030808b0e8e1fcc3c281e726b21b141f2914d081e165c89c474f82160f5400685870e9e4c4402f808b0e921e943f3874310561ed40d986b90b861b148a69325247a17b4345410b844a4d1c085874fa60e4422085c00d07aa4c4402f808b0e861d1c41587f30e9e1e14099810b224104ce2ae855b05da079a085c3d52622170c1d5800d0b0e06cc09991390b26165c8a4914d0c8a161497790ed091e03dc085810d02de0af405e86170d050f5698b9343225a003489f80e7218a03ac84a80a100c6161c2ad80870b820f5489081b326a207fc2fa82fb084644241d48053095a4bf4017818301ea4bb29acc2ed265d003698b800ca68f03ac84a53338bf61852994c0f7026d00369a1800ca623170c1d59328a617063406b48038aee15e401746f9a6221f1a317c18d256108063a1808a801b200c019800d261500ce0759095006a18ba006d12d0366018c1e780eb212a00342ce85c1010e022c3a1874910561e943da87c90df24ccc89c81ff040200cc9a9533b8b424cea006d359227e0eac2e0800d265300e4994481d896613fa006d359227e00348908061010e08d49a3808b103a44e29acc00d2617448489683d581d6425407390c507aa16f4030935704f24b6a1eac00307aa4c2c88443d58b7a018417684ad026e4bb43ab881907a94d5e05080d8801b0034401c803227d20763a1882b0f6a1be2401c0eb212a04cc89c80390df21ed441587430116017c1f391088df300e41d080eb212a0ee4247862fa5de43b2099c5a1081e4d4a006c1b3229217041d1806326ae07f40ff82e905f64424006808b000612b409b875710321f141ec85b901ce452c14390c4801b09e403183a30b821d0c3a4874110561e9441488030f9220743a980e701d6431484a8287229617ec2dc862f07b21be425592b10d5a060c3218133001a159a977c04f01ce4bbc862535781ce03ac862935121294d560bd804f01714d4e1d4805307914d4603183cf0b82021c9a89139084600e42f7808b0b3e1d0c8a6882b0f6a4c0a9a8c0a1225a0f3c2e085a10bde00cc06c534f8326035a9a6c5c50be10be6346858485eb0bd417c833ca69720ac4018566a69306cc0ff53478b86103c9a2c5a10be94d0e112912ca683000c09b528f804a02fa91ec3ab07ca48f4243928ea67f17fc30f533d84fe18c299dc40f0bdd4ce61d0803907714cde2ff863aa66b16fc31d53338b8a0e8c2ce82fb221212b41ec85b9229617fc94681e90c754c16982861aa66319143738680a65f12ec884528f891a124489c928f21d94cb63ae8768a657093c19e5329a272103c1f1529fa53e1ed2993c17f02514c962e183ab0d3a1b141f2914d081e44e4991c0392605)) (q (ReplayFast.packedGroup 6 0x1f14904923909a6151c2a4815d216242fc07b803b26521b0409a872d05d6135c04f818b21271224845c77109c5134e26c84d30d76121c8654b7d87920f1c2d584a28bbf485492c815b001a2df422390928bbb177c2ad85dc96fb37d484980e5095a422a3c3c21505da12b43c3463f893a18fa5b1cb1b16c60c245be52f79c0e04c46b95259801a496497b930d26370fc4861530d80ee494297bd30d00ee4bda98cc15d09454c5e2df85f2a62b17042f9530da4b2494497b53078d661ab41c592ff8a86065297bc00d07e2424e0729092a4b3003497b807724b14be67bd8f7d09fd4bde00683e124b14bd62ce85f2a5d347d496a52e1a5324b5289dc40507f244ea96dc7a707314b6696a858d0086202490583b8a28745348a152d780ce09f42db81e4a5ab16342ec52d1880a431a95bd1f925531be4913529d8b3a17ba93fc437250149de32286caa4cf499c8fc52758b161af42ef5273a3d61ab23bfd1eb0efd48b62df922ca1974c442d590caa4e30ba435b526d888e111486452678f9220640f25265844e083489152638b9607f292ec3f907e244da008c7510021496620283f122810f962e883e4a4a3170c1f252438a12499207fd1d101fd47c62e392fea357173c95b509580c24b6a6a5c3f725d11d5e2db87568fbf16243ef47bf8b6e1efa41ec5b9212920c60378d4a904f085498a481f8db246aa402c061260d04ce03581328ffb0ea497c45f580de17d23fdc1a924b11fce367926c8fe31b4c93b46f58dea49a23f7c45924e905d60b18174830b05940c2418b82ca062a372c6cf0dc907060d481c0837f06a40df41c5835207120bbc16302ed05e60b1817882e3058c0b8417382c605ca1dac3a107690eee1d083ba831305940c4418782ca061a0f1c1ab03c50f661d183d883cb06ac0f246fb8da21bea37ec6d10df91fb636791f08dc31b3c37046e38d9e1b8a37fc6d10dfd1fae1ff929c8f631b0c04047718f621dc23b2c7b10ec91e7e3fe879e8fa31ff43fd47a58ffa1f423a4c7a50e911cd63f987348fcb1fcc3f247c78fe61f1a3e7c81f0f9d1d3640f874c8f1f209c3c7478b90621e2a398c8310e611f3641887cc8f4320f43d04791907a1e422b3c8050acd138e3f884e28fd31fb427147a18fd2138a3cfc7ef09c51e2e3f584e2863b1e8418e47318f3e0c72122c78b0489004639880108e6b1cd400852298b7a01bc22383d696bb01a45ae522780de4c8290ac3ab25c10b9e1d582e6838716540e151f980de4aa28a7c16924e5452e1d69262a28f14d4938513f844249fa89cc6d524cd44b62e2925c820705ac08147098daa1c220fec1b303f907ee0d981fa88630eb4218418182ce06020eec1b103b9076e0d881da83af06c40eb41d9836207620fcc1b303f10f1e1d483c6879b0ea41e646098db21822379c6d30de51bc636986f08ddf1b4c37743e587560f9215dc1b7057512161d78484832b05a40ca46f78da61bda3d7c3530f5d0f261d483c8878b0ea41e2512180fe489a3a3c5cd0e8d030636a80c0a213020c90a50c58752490a3acd11f226e16dc0ff468b80d201bc85e43d38b6a0e8c98683d2801b00cc0ad800c84ef04ec01741ff87fe4bd20f3c5b703564b440f3400d8066003403a910903fe01b489f85d1246a44240ff806d227e00cc208913907d2003403290c50ba244b403a81b3012a1d6498c81fc83ff00cc006807503fe1a2c2e8914684e309c41918276901f104491a47b5a60647e426d478780d606ac99492d525b11d4e1ff8752801b00cc884912100d607fc00685b7225a1a2c10a83e90f6a0eac8a580328d1744240ff83ab0066003489686c10d1644840d585b7042a0bb496c87870f4a1f9c407927d0bb644e42c384112522121c26b914b89564b82345c68b006648a40ff50ed80ee48d2345d12d03fe00cc04a84112272453c3ac914b0d1644e4006912d044e00cc361815d094a49423acc00d044e1b0401985b325ea4bda345c00d225a1b0488481ff03661a2c17491390b1a453c1d0803302ba43b43ac855d0c8a12ac3bf529d80861d4a3abc2110ead4a6e2e49234a45301dc91451cd8bfe186a8a6c5a726a520a61c491cc8ec71d8c18e87fd0f4120663d287868fbf089c2ec41ff806605740ff47bf842206ac92d827f25351dfe2e3877e8eaf06ac13f929c87974a642ec41ffa1da003489f85b5225a07fc8908215262e4b5a0ffd13f001a44b436083f321da16d41d18033036601d498b9109095a0f643df87c50b9e20a440c87df0eae135c99484870922123c174914d227207fc2d583a9009a02541e5531782b600ca96bd109095a4b5a97ac04324fa47d43a952dd842a4b72968d2990bb5489e0d982fb244d490639687c08ea70e842c692f48c8f00e4045449b87461d4a07fc64709fe03fc24244978936125a1dcc3a1077148ae0d581e6a12b06ac5ae8283263541362e393368eff1c04356474580fe06cc17d922a810316949984033a09a02042559241227e00342e9912d047e4cbc2559241227e0034205822900be1d1489081ab0b6e4d640f380330efd1d162559241227e0034205822903661a2c1748745212a43b23a2c05f242e1d149945241801a102c1d185b500c64c5c1ec5217806a022a040d04d212a0034826912d0d824b441d5840b21da057c0409217010200d41d5800d0452022c3a487a5101e) (q (ReplayFast.packedGroup 6 0x14dc37f53d9820a4f62a0fc71b24194afe36882a9257e1bf2a0ec64d272148c60619230a83707a4146541985520c0c16654178a521bf2a0ac36724191fce28887f2a8271cf43e951ed8cb647b2a08c42d0881503e38b940d8ce21bcaa05c1f3259150261b994078a5e1bf2a02c3730df9500e41c93baa8030d3432d86e0a7d714641b2853b0e1a0e3490687090c2e4faa9ffc24707220a429fec1c705b94fee0e38234a7f30abc17053f78cde4fca9fac5a726214fce1b287170a321bca95ed2bd0df94fc609084a2a7df077c17751ed869a47b4370476b8f2a1daa9f6c5ab07914fae2e3872ea7d311f408153e7905e1b829f2c3530a2a182c37153e3838e4f7c9f0c6e704dd4f7e0e382dea7bb11e425e53dba57a0bba9ecc65105c14f5e03d802ea7ab023411f53d384ce0cf415d856d274534a632a86571a51210e4218452a7a30dfc37e93cfa37a062a1efc5cd07bd4f36299842d0fb14f2e05481b904d94f26054860b04e54f1e31686fea3db47b416747d98dfe1f6422953c5866209ba9e1c479093d4f06195826ea77f143432a86e0a77b14cc9da53bb8caa1eba9dcc79f10894ede1c18290a76b0de437e42c185821e729d9d3ad087d4ec61a4850b016205e60848178a75f47a498b53ad8f9e1d829d5c5cd21d91e963d2883683af16b40eb53a9886213fa41ac8350f9e11029d3c26d0496186a9d2c5a50d064e8e2bd861aa74307a4145539f8e7211429cec74d0ed94a5e03083f50b7a022c94b83d8807b166c01e51fb891e010c8fd83b8a737168c9ccc04b03b14e5e10c803ca61b105c9865395a6620b1c3f15201808a4cc49009302a72716f40f2539181f60aea9c7c07d25354e3601a9217253e1d4a6fac4931be937ae25582e91bd54e2e944849a8d1701ec345538980a207620dfc2c5037d4dc62d79370a70f08bc0ed53858c920aea993c04f264d4e0e2d7805924a14e060fe882926914dfe02a85ad05b6076a9bec4b924394dee2c7803ca6f316bc02c83cca297028c8a553778f520e622b5c57b0ad61a1a9bac58f0b6649cc01e537380c24c229b8c05926214dbe00a8430a6db10349a952e7a5ce17629b4c58d26d14c2e03c930aa6d7168420c93528c7f015c31f536987720edc285847708824d9e3e787e8a4b308bc92c440f8b42103a984c5bb26114d960bd92cea6c712ac90e524981064922998c2c726614d862cf86c90bdd4d662cd83b6a643170c99053318b320712997c12105c11f8e3f18310a653123c92e532188260b9a98dc07f24b1103e20783c8a61f17440fe51f5a3ea176201ec03d04b64a1a975c043058a071218ac79b062948ae03582ed24554ba602592e18b5a076a96ac04507da071492292d2a5a30d748ee52b78242471294cc13f02054a062d181d8a4ff0844412929924f949ce91f88090bb149b6022859b24ca0b14933c7bd0e6e0712932c48f0771498e25683f107b149762cd928724020ee292cc5c50b4649469a481fd03b620a40ec52478b5e076a920c32b04e548662d781d88e67126c25687330f89439e07b809b00760e8c920849aa193010c1d080f700224d0a863c0770ef9430e2db90e6a16f16dc10b81e4a163018410b92168eff1c043bf472d8b7a01bc13f844524cd1a2e14392628abb4ba4781448389061934081409f8d1601d4396809f2432430a04fc72d0d16027c1f480950aba43242dc815b216e01b4256849b0f8a482403a815d21624ca417490c18b9e4d222aec095074601d41f485cb26920ba40ae815b216242dc03684ad265248243e2849b0ab616d42ae90c7083a430224dc06d093548a615782dca287173c0fe513b82f60b8a127c24f0b0942fe2d286caa17b040c017449d893a0f3240cd1f50ba91a2e396815b216e42f404f913b218616f434583e9095a0f643e48819217e17d610685f4a283171c939513b87d2105c20890c7218216dc10892d51012482c3f5815d216144ae8f4928ca23f10d4940511d8b3e442e2e086c50be1441e1c6833ca20b16242ea51038b4e0f32880c5c9243943be3d0875aa1d7145c25050e7a5c24b5a865c58d0d82079a83ec11502053c1e2c586bd0bb53c0e01f927e9beb165c1dc4deba4561be41ec482584fa0792269c04d0b420f2204fd215104a027c023815b09a61cb485b90c3095a01b40ae90b10bbe42fc85e82ed0b7a4ca497583d889a74854412809f008e056c26980750e5a42dc86390c30b6a12b403683d92512201c04b90bf04061e1e36085dc89a74854412809f02b6057426990b7216242fc86390bd0f0e430a3acc4ad07c5134e00687592206134c89547599bd637d4223914121d6447c10a87589beb37d478184ad223d3c0e03282ed1e0608548a090ef245212b43e2920926513c0e17692b7228243ac3acc6c1104e450c3ac4deba20e439c88591010d8208542db922903fe4a248828807229a4c3c88649b5891e4b623aad2470ea92096006872d263601dc92892d08e5b03a400645df846201d404b45478b821b1497642eba4ca44bc108911c813f027c0ad800d05d6177c83e90c1216e10dc90a90c3095a37aa269c447095a37d2175d25d00ee494489d409f82b6177c85b907d24b2003404f90c7261a430c256815d216242fc6fa926d0b7e209485e81358b7a08341f1409fa16e3c0c783804d242a430c1d1806d095a16d44da83d90f82) (ReplayFast.packedGroup 6 0x98421e8c89094e038c8f98efc989b13e4276804d0092128402582e504c2320421e8c89094e313494d8f3a894f059c53e83250666129a640c04d08da31460778fd29883165410e85b507e63102626c3eb1901310693981c2903f10cc1dd8c3d064a0cdc13982e523e61d4e0718e8c894f042416e8c4c85cb00c4744804d0096012476e94691da23b243a98ee905ca129ca3b8ec91dba13b427c84a1091e3222253c5bf083e4d8477c42e59d923b4476e832509da0ccc27c8ef505ca129c40f4753843a1fec3bd87bb0ea530f6075946492670984646490782da05a447ec28701bd205640a87bb076d215e10c8e9e90a7035c148481f89260b2c62847778eee01640268e968eef3a8c0258f7687770cdc19683bb0c8747cc14843bb8776241c0b6816901c6190c06a8e8c8c8703ac1ddc907064a0cdc13984330776215ca3484ed09e613f427c881f00623b44744859504364a1c3b9863d0c864dcc76a46438bf63b442ca803104364a1c3bb88130c2a48fc40487730352006400d8325066624cc77485c5244a3b6447e8edd28ee0e8442988010c8616142cf8ef505be0b1c62b48538b723b84990885291fb3b6476881a90032006c192833300ae168476482dd0b0a0b1432188fd187a200431586a118b524ce2d9840b0bb1241e192833704e610cc1dd885728d2241c7688933040608741028ee903fa3b52499d2851d8e0a040488bbe920f10cc0268325066e09cc1dd885728d205b40b489071266070c3bb88132292038c06a8f12926701340b681691eee10f4620828101aa3c12483c04d0406241c7bb843d188209fc8a18f70920f080c026821d040a241c21e8fd903fa3e52483c29b1881215ea348ef11f0e241c4878eb7009a3f8421e8bc7043a081442b490f81d63bc2483cef101d6024475b43bb88660c9419b827302d6059c27684f902da492c025805507763f847788eb71e9610f41308a7d120e0734626810909423222483cbc7041e08a442bcfa9203a07f62e281fc877705b40b5924b0866012c192833704e60eeca33816d02d2098442b843d1882450c06f946c90af098475188571f2a07f42e28fd904522f3242bc27f041e2efa1ddc055009605b40b5924b00620734a3383bb01d63a8a1ddc26102ce10f42c99149188229f4626881504fe1eec1db83bb02123cbc747822f08063d0a429c0e71d8d10ce192833704e605ac196816d086651ac0d881b91efe00bc429885704c24b9c7788ed5051a09fc49f4857866e059c1968eed204a51d41468fa504fe24cc058885690a70c9419b827328d605b40b581b1005e059c4838853121e02b4776490f864a0cdc139816d02d651ac0d8802f037210cc19692e7051a243aa35c433064a0cdc139816b065a05b4a34946b051a06cc48f802ea8d751a40b6816928d6243c812828101aa3c82487d46b02da05a406f816b02da51b40d9802f0752243aa34d47328d23bb2a39c25b04c23e0aa36d46d050209f47d4546d89fa13cc27684f91e1209fc791528582da05a406f4f7f82d605b4a39443388660c9419b827328da05ac0b68f7f04ba098476881b1005e47cc2be8577066e0cb4942547383b206c42b7802e9eff0c9419b827328da10cc7bf91f328e551e61b88398920f05ac0b68907121600baa3bd477087210d476e54779dca10f47e95473866e05ac196816d02d20a2ca35890f005e24344429473120d243e0b4890f1216221ca39c0cf1e2610f47634f7f864a0cdc139816b02da0ea448e802e9d0b3a1410e82111ee13a167bf82051f4123e619b832d0c761f5e8f9828a886705ac0b68eed086600bc0d88f8304b60c9419b8273123910ce192833704e651b47d28eed0c4e05b40b483a907563f747fa803f0b7a01bc2198f8304b6166c10292870fae1dca219c56f03b210cc80c823328e51f5e31e8825263910ce1018fa507563fd403785bd07523f7401f8e85066e05840b3832d07da1634a3b87bb0f8e0ee41db8f0307ae0f64285843308ee14b43c587d708a6030c13e828b10ae02c447c547780de16f40b681690f0a4b5c98ec1e5263a3c82a38c5d3047951b60b5816d036600bc2b7946d1dda51c47c181d928eb08b4a39c0eb1d6551c60b3825b121602b4429546da8da4b9aa37d2730ff551b612e891ea5cf15bc1d583a925ce098448f52e79dba3b84768859303b2080c116822f1d123ba401c840300c616d4973546b82d605b447c88f7005d51a612e8ed0a8cf012c744946582da05a407380d71d8d1fc628d83610fe14e0e2e880832705518e0588176a8c304840af545f875e0eac25e545d8b4e169424f47ab8f2a1eaaa2dc6d928b3181427f5457836a06cc14554558a521b440b185090f15514e23c84a0a8a319a433d8584a89f10a421185c3243951362849444a82f0de4a0b544b88be149ca24c509288a511e903854aa88b0d3c0558176a88714a42958b78a8830e141c98726a87f462c83983ef232d0ff61fe83fb20f110268c7906b08124642a1ec3670de5452e8a584fea82b147ca0a543b82320b8aa1cc1eb04690a4e0f78234851f0a4c195828ea86f11dc3d05435805e15fc2184d2fa86a34bc1838d10a86b0c3417f8d72a867046c25054318a761c44a17c3910e1150b63e7876ca857195c32c8e00a83f1464a0f54298b9e07eaa13c5070fd950962408102a84701ec0fc542186fe)))) (q (q (ReplayFast.packedGroup 6 0x12b47764c4d83623dcc7ee8cdf1dfe40240b584f309da13e40b68c4d1d6610547fa8ee52052127c2468f21011e05640178f6728be4c72790ceff2012337c6268eb31dca40a435d8f731fba10547fa85b50b1a06c41f4816b064a0ccc0b68f47008649940ff87b304064a2424d8f6700e600bc2b782e103b53b9666f8eff2012313475984151fea16d47b98fdd0b1a0fa47e186c11dca3d1c0ff91fb040608542568fa51ddb44847b34ee5812a4dfa626cf731fba16342e981b119be0fa40b5816702da00e47768ff507563c6c0178ee500b64e347a3808b0e86482c1dc9323090e31348144eed84523bb407085b51e42018c7b98fdd0072337c1f4931300c605a431e91f301b601ec13c81e51f493bb60b3816d01723bb27f8c6c11f85337e66f8fdd1ee73f8409a4cdf9fe2337c03a8eb300f63dca66fcff119be3acc01c927f1f4a3acc5588ff4a4ff337c759901d9fe201f47b94ab1841e2ac47b380791ee5337e7d2901d1fe20cdc279832d09f201c403b80731e420a2c7fa8f67097a09f42568cdea03b40742008eb2a03b3fc403b83eb1fe93fc67d482e49fc3014c9594fa9866e0c940b3816d017202f4028826e9ee7039c7904f37808e025a78dc16b02da06cc041802e9dff3c6c77f8eed066e0c941378f2b82ce02f278dceff1dda01449594eff9dfe03b47594eff81ca3c84054807105c93ba629b818a9dcb3e9410b90189dc3162410b85d89dbb14541a986e29dab47041cc4ed181064c3a767c5150dc53b260b38169034d3b1e10782291f413a4e3b288390dc53a261ca81a69af34d443974bd584fe330a5a3c2fd041a0bb45ea401180220432418c5c9266d1dde2e59336826b04d43bb80e301ce3a223bbc135007a1ddc7448ec700fa01ec03c8ee11daa3b3c76c83f510612ac625692968eef04d40758e8d01d604d401e807d1d4e01ec03c84f309f212f407581351d2612b474d8167065a0ccc74f82fd05da2ac40568d78826b00f4039807500ee01c43bb8b47095a057476480e31e1a3c2409a8efc9d933b6476a81351d913a162de83e2968f3cac77047779d9e038c77f44a7968e03345c9403d9dca00f425382e514e202543bb492da3e63c12253c2e5007a3b945388777012205ac0b684a70ade15c401744a785ca00f47728a710eee0cdc0b5832502da3a14017857d094e08cc7d444a782da05ac742802f0afa0b9430f8ed102da05ac742802f0756129c172803d1dca29c43bb8337064a0cb4136822d1dba24b47e68f951dd20a347f0928504fe3c6c7894edd866e0cb476e83ab1fe23e8419b832d051a4074942827f1e3a3c6e2278936925b0eac19b832d1e360a34942946d125a0fb4795c0e31e2d3c6e2538ee9866e0cb476ed1f305164cda768c16d02d63a14017857d07560b9401e8ee514e21ddc19b83251dba3b8430f826d045a08cc76a8ee91db216dc03791f31d8e1b0493f4e8585ca0cdc19281b10afe3ea2538c5a7009a106c1e44777a5360cdc1928777036206cc1368e85119629c412d91f303663b5419694571d8e09f44664a7182ce21340d880ab1da11dde7b98325066e00f499a804b04da4b9c3bb80490062059c5388ec91e6e096c62883ff14ce1dec05687bb26b129c627c84ed009212840258a711e360ffc2478093180d29c6192816706662f2c533810905ba2f023bbc0490096021c0b384ed09f21ddc7688f2b0942123c5e580ab14e13dce01e933500964b9c113821d1ee54cd6973803d02d605b401788ef044e0eac27984ed09f205740ad84a11e6612f47ad8fb31f6e123c98ec4ad14014b9e94d8ee923e6038c78e529b9dca00f41728337064a0cb42ce841f0be616fc2e284a7051a012c942826d28da2f7c19b832d051a0a846214f7f80963dfa78dcf1b1db949ce208938ea46717fc99a4fd98e161bca772cee523e63f640748ec69fb303bc7724c3d866e0cb461e4f1b84b63dda772cee501c647cc78d4fa984da187a7a5cec10dce3aea778c2350be532ee0d98234987b0a34942403d82da05a4778803c8ea7086c1128f728c87113c91d8ea6807b00f47448337065a190c942875291f30b2465d403d85ca17fc01e88f9187a3a2407189071d1900f601e8ee901d63aba7a1c2251f7d3bd62df86369de3035c77848f98b7e23e206fc40107ea3f3201ec2e5066e05ac192816d007a037c79d924b04da3bd279dc3e92536102c75383ed1d45037e01e840b007a0fa474480e31d1a037c1f98ea681bf0cdc196816d02d2037c91982e69deb169c99f4ef181ce03ac7634c818b8e4d42628c21d26f500f6172833702d60c940b6803d187a3a2475185a7249609b474b821d26f64dd491f8eb7101217fc62886bb1d763b04373861c98a305b40b5924b1d2e08742ee403d85ca00f43608e9f05ca00f43608c50921f018c1ec403d921e00f4628c0eb1db1243e74f803d8b1a05ac0b38227121e176c0ff8809241648fc61e8e891d1e00fc01e83b926063a5c2438ebb00aa313616d8128921f16c42d9890f187a3132487c90f1d6d31369a88ec0988317fc951481f8b4e0f22402c063043e022a401c2130115129e0b5816d10050b961728eed01c647cc7904433844a3f0a1ddc16d02d216f4402931c85cb10cc192833704e613b427c83bb187a0b9440f804d009601242508c4d094e1ddc628841f082a3f646208fcc894f) (ReplayFast.packedGroup 6 0x128416e8ebb091e23e23abc201036613f40198eb31d063a3409a81ab05ca3abc3ab8eb7050216cc3bb8ea707563c6c496804f1d463a3c1ff89b48eef05ac0b683cf07e6113c49b8cdb005e014c212475784021ddc172420189fa00cc7598e831d1a06ac1728e9b00ce080475387571d5e0fcc41e904d1d6d1d5e0198eb305ca13f47418e8d1d36019c1008ea7026a06ac9b58ea307d620f49198eb684033a6c09a892d0fae3a8c75b87571d5e104c10047578b1a0ffc3ab4201875605ac0b6859d0b86080401781b11de113f627e81349d073a0c09a4ed99db23fb41fc8fcc9db30fac1f88fd29d6704d475992b29d8f1b1c2f74d7980de20f261ecea30b1a0b940d58167256602f4018804f00a209447478e97187a49743bd923f09261eec4048ebb0bb6169435c8ec10dce35e26fdc5bd00de18f495681e49af301142cd83b9090e4c1261ec0450b364a1a483c07b2561207e11785de806704d401992b28ff7008c955444d8bfe241a02ec419103d00ce009803d00a2014c01881ab00ba00cc61e844d1af2018c77287fb1db2022c7638741251237ea3fdc013007a013c3fd4ee581ce3c32763c8fd25ca1dea6bcc0e71e2d30f6009803d00a6037a019c033187a1714172859d0bfe35e261ecee505ca00cc2ce8ec7002630f40738f089dcb0174009803d00a600cc0d582e503be018406f8ee5187a51b477687410c7a4c240f285bd1ff13bb6018808a9dcb1674763c5ff0b7e35e630d85ff0032006c483c32509da35e2418c0190036167419284ed0bfe3b1c30d405d8066004c91d805d002600f4028804f00a606ac078883091fb166c97548319fa63cfc006926d1f7508062e18013007a0144209823525e901760099261006700cc205805c82c306c4028802e806700cc02ec13502d24acc00980e725623c72019c135010e0b940b3816d00ba0eac0788201006200e401b8f1b02c202fc496826b0065080602e8135040213f447e883109fa0eac78d890700a63b6247ec13500ba080427e83ab11fa3c6c0298ee491fb04d402e80f1040213f4172816b02da3b94925892d001a40347ce858f11f93b968f98ed981ce3c4a496c5a726d9080609a820109fb004c959420189fa0174100883185ca1f5e19b832d0fae20c2100c4fd0b1a47cc0738f09040223f6030875689fb01741d581351e36014447e8083010e0cdc19691f309f923f61d58f1b00a2013c04189070ff606ac0b380bd04a2039c9948f048ff7039c77e44fd852208fc768420189fa13cc27684f923e63c8a0b0ced91eed017609a816100ba00c4959405d82ce05b405c8f2b00a2004c0d5825100ba48fc3fd80e712590176100816d02d2018c030805d1f3223f478b4161826a13f427984ed09f2039c0788ee502c23c8c741d2b3089b004c8f941618b6a06ac0b38161256602f4018805300a209447bb858f28dd05862da8063015206ac0b0816900724d6c404880724164a241eb83d9089a112c959936900264ac47414ee58356059c7fc92b31fc202f401880511f9a09447bd935b248a1fea76cc23d0bbd3b1e39785ff0e0218e26fdcf0516ba3e1a66fc40d103d27f620690c490af486c37141ab83560b923a9c2291e8506ae10181ab026a177e02885de835706ac3a988571d2d18ee7638eaf1d36085474f45df8b5209ac0ec41ab82b6057466f8eb3040613cc27c81ab0bbe107420b84bd13fa3b646fd8075040600f410c863b1ea53b6603a820309fa13cc27684f9007a086431d92f89bf705b40b58075036600bc2568a1693fb13cc27c84bd1bf6083427c84ed094205ac0b68f2f1f3227f47ca45df84063acc0d585df041a167410182191ee2076413581349bf708347ab41ab9bf6177c0d58f909bf73ccc7ad816b09e613b427c816d083a105c2508fb3097a3edc4fec48f095a28044fe808f005d06ae7ad806b03563ccc27984f9012e01c403b8f0d097a3edc25685bd1bf629c48a68fbb1db20fc48734dfb9e6613b427c84a11f66123c1f58dfa99bf337c759c013008e00f266fceb31f7e337c1068fa09d67337c11382111f21337e03a8c4da56600f2558c421012d18ee1358f7e88673e7410890048777171c31d42e59dfe402466f82e51f060eec759841f203210cc1108fc28867337c77f900907763acc20a8ff5083e40647b98fdd05ca3e0c2cd83e90866482c4048ff125a510ce66f8eff20120eec75984151fea107c80c8f731fba0b947c1859b008a0fa40b58167077249942438f47009204a415e8fc30d824b521ddd01d1fea018c7b98fdd05ca3e0c0228cdf07d213cc27c83bb1ece12f4219821b011510ce66f8087203a3dcc2128ff51fba0b947c1859b008a0fa419284ed0e861d04905928926460ee424d9029090e16e42cf86450d8a151c81286810e0248321ddc433203a3fd40318f731fba0b947c1859b008a337c1f481571e8e499494f921685cb0eec009805105c90eee7b98fdd19be0fa477f9009189a406420f84131d663fd401c80631dca2ac49bf8203045e0eec0454ab19dfe402466f8c4d2032107c75984131fea018c7b98fdd00720fa47a38eed040608bc90b83bb9f4a1d04558863d07753bb662690191dca1b142d192fc9dcb313480c8cdf1dfe40242098ff5083e3acc1f48f731fba40a499187bd0e921ee491c848d00c600e47e186bf1006022c26b8fa50406)) (q (ReplayFast.packedGroup 6 0x4f1e29993c69c5f2c047558e2e8dbf1b7c942548986e24a3aa43d0cb108d392e8df928f1c95026e1948331013552167a59483a37a0622a40c38f229d51fe09082b1282151de0ad8e8ca8eb056c74681a6a64f06dc99346df868e51dca3a811924ba1b7c0cb8bad28cb0dcca32547d82b208d2a3dd42124623ba2a3bce7926e6091c1ae86db0daa0e449eb947502ce477c92e92651452071c8e9943b016a169477686330c3551d69b98247068e49749328aff23a6182c28a9473815251be37191e51d6551b6417875d0a2a3acc37180a90c164b42a35c73b1d554f26417875d06ba14547a38eb30dc60cc49e444dd8ca21b843d784dd276a2acaa34c6d904960cf2a33c35d03aa19d416f52d58a6e4b52a32cf33105909de0a08276a8c701c404b46df86ba071c36f543d995e407457f543582ba0b8aa0fc1d50cea0b8aa08c13b27d11b7e16e82e31dfa194436f5401838e08da9f8c4790d094f7e153879ca7b30dec0c553d782d60ac48e553d18a2a0d4c9c98174a6b3034c9ac53a183a604741715219a2c6446417691788f4b1fcc3d29218a73703241bd90c2a72747943d74cd1853633426bdcab31d5635ea8a5c1d3256905f60be914aa71b1a041704ae5a51e2b929c3c2e31efe1292963c35f258d1b7e30586dea43314443089218a6f70d7419882d104d94dd63a292c300f63a329b9c29d1a054da61988323066e093a9b0c33106460b7a9acc0d1005d4d460ab82e0a67f17b4365533585be0b8402a81d8a6532894514858495df194433b86e10f5e14345775327856200ba98ec97b060a23a298dc35d2396477c1598584a6274c4c3ad4e9386a21454749901ca62746fc0c5524b8d4e492a987c28d25ce0a42982c24d05294bfe1c886d50d4e1a84127d1df049e0cf2975cf7f08494b9e03d9348a5cb334414d8bfca5af0acc19e52d58192062a0c2c13103094ab62b685690d6533be19e91df049616125cacb9519de032c5a452ab9a0a39248a38bae972b03240668b94a53f014c1e6529b80e23a3294bc429084201dc90e41f980ea07e2947c0cb0a6a062a942c2a3195d49fe1dd80c0a4cb0d7414e925d1a06071c7fa5263824e0602930c6350b0949761528c2ea4971a842c2523383d2025411e5219815e441622d9410a1cf0db48ea50cb8e7a0e62863c7af020a194425250c38a62062a85bc7a921631d74755504d87160cf2814c1310a620622812c1210949407628a9444a0333dfc0ec804b085140361988274a0130b4413a46918d221a6c2c25005812a3fe60e3823e9feb091c137482b8da220aa61ec3ed187923e602088f8903f102c40f44fd8b7a13f2770c5b71dc13fc61d6943490070184401480587ea20127f6c59b25a93f86117931a8abb0fec2ae4fdd87f6430a321c3ff0c853d4e33b8f529f9b16ac1e24f2f8a3a3cba7e1c5b322090f2e2cc83ca852702341494fbf88f250ca7ddc53727a13ede1ae93de9f67102c85841bf808206fa7d2c21d26e93e8603692629f3b011492e482580ce2092122c1ad04891cae0d6872a9f330d3c7ad4f9586f2501a77fc3611dfd3ace1a98eb28faf01dc3eb4f9180de4e4a7c3c50d280137d620093228087010c6fa4f838b464e1a318c21125ad113e22785b9050217ec31841dd8b52077241ec2d5107912762d5849c9e370eac78d4f7f80b248627bdc35b283d3dde28f943c9ee708cc9cd44d3883a134a1f2c08307c93dc641d8f4b8a6e3d2a7b3c3910c6a07b42fc4f5b8a26518a7abd0c5229a09b2092c12503013d4e15792c69e970dfc37e4f4786a614543ae882f02ea4f643d74f4386c2048433e82e09e7f07a49644f3b8a1e5112799c53710761bf2755c5131d553cbe0938f2b8cee128a04dc2b11dd9004604d803b00213c8e29586d10a9620ac3fa8627237e4b04061818a9e43497c37e4f1d87124e8278bc42d0a16138a789c4e509de3c3633b93f09e131c542a54f0582860e2c17e4eff8ce21bc277ec3310642071c1374eed851a0a4405093d69dcb0d749e282de9d770d740e393c527bd3ade1a393be9d6714540bb4eab815a05da74dc6650b090be634982f89d2f1ad480b4e8f99c20a746d44e8d87264bfa0eec05104d60772741c5a5188130f601c89b58b1a16d40458d4b0e861d0490592890772130c487419183220e4406d492d806e163c6a548f989220b2c086417f809e05fc9479326907b03ec9c2483180c242da40fc58d26461aec40c47d7882a3cda24ec05709391dde20e90c68eaf01142cd83b88c87085486544fd89361be4915416182d605b40b044138b9218da1e5c2cb03890b96009923484030f2c0f241e785da079a0d5c66f0de500ce0198eb303563aac74180e91d1906ae74180331d6604d40d582e5066e059c19684fd04020a2c14884131d5e190c75383ab1e3624b4018804f00a23a8c79d8e8f1d2e02f4247825124b9190e0198eb308263abc09a83f30b6a4acc0298c3c88270b947418337065a080414885ff051613f40198eb3026a06ac2ce881f26d648ec980861b1d2e3a8c7538251008a0fac92e848d1e95080627e8e8300663acc09a81ab05ca08043ab85c5103e104c41892b288273a7c09a936b1d463a5c0d98e8d02d605b475b82810c863b042098ea707d624dc936802f009e3a3a209ce9f26d63a8c2e2832509da0ccc27c83ab1e36104c02793611d1e) (q (ReplayFast.packedGroup 6 0x19ec125815729b607c499447b181362e541ae8ddb073e071c72586e726c21ec41714e4b838e0d7477e826f1dca0b7412586690cf6057411a823f0b8a1fec9124ddb838e0d74194832b07020b743d8d1d30f62057411a4dc9a7820e7a683c3cd26f2014c1364cd186ba074ca524bf58aee15f431b4b958136535436994c101365354123835d07060e7c68381a103361c3c3698b9519a20acc6e485cb269200740118bf5188202e49684dc9975a4b040618fbb1cf1341e1ae81d327c24e82668cbad1b3a39e25fec35d03a6530a5cac24706ba52fc19e4aef8e1e0e7a562c12b29092a5e2e094cd0d5d29ce056817283f30d4c755409b8dbe026c0fc83831bad13761128229041e455a0fcc09b06520d7426e81c71f6e0b7432886df013607e41c3832b1cee0d74090811914e6372456287650a1a0d4c41c86e50c1609ba26ec6df013607e41c38bfd0dbe026c0fc838719a107e636f81f91bb6026c1948e7706ba2a5c0e38fb705ba04645398ac5034e1d6c3b28353071620ec41c84dc952f1b7c0fc92e494e7041408c8ac506130d4c8e441f981360e04195832906ba0c240fc81c723a60b740e387b083f3026c1c08309070a30bc0fd942303f217141cd90e48f634d5400e922502ba171411f430981360ca4184835d038e3a6c11a47538d921c7a184c09b070a2e5418494d31a0d0c2673b809b070a0e046178d9706d60e6c0d0830929a62d2454b8aef1dd11bf636f8dd681371b7c04d8dd68c7741e410e9050813718ec3d88e7703361bf4123835d038e09bc305803303d60e7ca3991d303660684438809b0e3e1b5495891cb243e0acc74194a305c616740ae823e8dfb1ec43a986fd06ba0e7c38f86d529811d4e0d0875291671da40c547539cee1ec40cd835d073e29cc37e863b048e1c7c36a88b326924c3c011807517ea528c94687531d5e089c74f48b38b9e18ea37ec35d0f620e7c389819b0c7606cc73b81a11c961bf436c94c08dfb0abc1ae8ef9116621c437e8a329c971ec40d0835d073e1c4c31d8247268e392c14885cb2692008c03f807517ea47ac31b8c410db209bc35b815f05a2093c27c84f30979392e31d8c1d8b9e4b9a577d1bf15dd2c161f6906c8c770d741cf94d906ba1ec41cf819b1cee2c143d885f9048e0a2c72580231cee0d7438f86d50c6618d431d816729460754137826d0b4a44ea31dc247051601e4a6d8071004617e45398bf5251a18ec98d4bf5802600741ae81d5163f02e41364a73963e2fd45398c1d06ee0d4c947946d0ed1392e38f824706ba1b5406b91f3256200a413681d5294536761bf94ae960b0d741cf8d9d0e2606845824d9da9ae536a582d4df1762367458283771c962bbaa6fc5f90c4e537c577883b28422eb2a6fcab314ba0ddca5754db855e0bf294dc073253551be1a9851528dd52ce41d8f948f631b7c3d88dd69e53056c11a47b19cee0d741cf94db29aa071ca398f29055e07bc7db82dd296605ec09387b104e152ce1ae82af05ba21c408e812102224abc3d8826e9e53071c1ae839f296608fc2e2922503423ca2381c6b30e064f72794c1c706ba537c7db82dd1e521b24090920ea9bf004c00e83310172474aa6ecea1044e3ac2794c35d1e51536e1ae839f29aa53660e3823529b208daa39c1c706ba0d4ca398fb705ba194408287af23ca4722a39c51506a60cc477e91d30c1651caa6cc1c706ba02540ae82dd05c63bf4364859f0bde15cc30d54d7855e0d74361935095df14541a9835d0eb620b48e48eb315de1b8c08280a905c2182c1988272a9ab340ca69c29b185d531e0cd80da9e5307542cf82de9d833b047944ef9855e531a760cec101c23be2872cb952086439411590d2a94f529c85246fd86fe14dc37e43098612340aa68c5c10d5d0c26a689159061239d2a01c35323921d94a0154d183c2365aa41c53106fe3e540989482a99f0df4a0354cd8ada17c2a65c62d1c8d53268ac9059043e449aa63d4670d211bf637e8f47107d53162f6823aa7930d4c9e454c3808e09b2a60c829297f00cc09a860b1f5152be123828b0bf2030c31394af1dd152f62e2828ca97707d414654b985220a2c2e594b180ea4d2274dc15d05b9026e1c1824723a6071c74d809b29713a6e0e3835d048e09bc3058033046e17e42f485e30bfe52c436b931a8137091c8e98047038e0d7413781ed02ba0b7474d85ff013552e611f86c91f6e0b8c15982b1009e52c477654b78dae1612a5ac23f046e52ce03a92c2a963071c2f485e30d9216142ff8ee4a95f46f4a1054a38722528aa55c48d22dd529605a826ca4c7147493153d5855e519ca555265868e1b8236fd2650dbe4a1408c9373048e0d8428f8181016a02cca5286690cf649740e382dd04de06dc15886171452161404d93d5005d39269478e48a94b04641b094a4a7ab16fc9ea5265a50a4dcc92e926515fe091c305834523a638b40548eab0a261d843e791051c8d52b629986fca95720a436c8690a95319dca0fc12105c53a6ea0f8e9b05c540361ae900d05b9529e0709062a94b147ca1d818104d61bdaa51c6350c664c6aa50c675039e0b8aa4fc45b1c8d52761c4816902863c1419e82851d19526e9968eaaa93347443975497a65a4a3aa4ac1cd05b9524e0e682e2a9230e4431a85cf05191b7e36f8e76a91f07a4782548da37e4a3aa45c3451d55) (ReplayFast.packedGroup 6 0x3fd20c9c19309fd55ae35b854102be12f404a938eaa730e3c0b48e932a53171c31b547b8dae0ae419e49ef871e091c04d81e90bf2189c4f7947b23ba09b42ff81b103961a424f7c9ef12b2267c517853306e61bfcab18870a8f7091c78e81e9256a4f6e0e48047046938be2bc857f0c6d00b62c0802d057535ee012801701711e56136955904691e465d8891b01360e0c0cd95290f222a9452e8b012a720dfc6ce8ab303be0aa418193db1e951e46a948383013655ac6a9824706961e445c3875b1c5e1e546bd4b87a37e20eca3d479186962d9c5d78b8706f20aa41818eab0eb620ec3c886fb05de189c0ef85f8aa530e0c1ab955b2a5239daab5d539175955a630581b91fe953e6324938529f2557e00b92b4aa7b3fd4378920d03961924a9e4bb1976239e274fc3412aad2ec6681955f2ad22ec496a876f108a3a7aab4d55f17591b9630586510dc954c68e487af020a54c2ab3d51723ca3e1aab1c3532ac555960e48091047d4d2e329934aaac720fc42390cb8ed6432aab0c1b1036608daaafc19b2abb4dcc6eb41ab8a3606aa229c42d08b6114aa65d4cb1cf1556e38c839e859f042416754cba996340aaacc0470171555e1b99555861a0e62aa9c7a71076501a6aac2ff060e3552aa8c30d1b31553e73c8f951cd153d604a815ea7df0fa423852e585fe365a95fd2bf0dfd246e48d94e2a57f189c14a484182863a323cac37906060aa40b285371e963eec95f8841018609043ca93ef0515246e48d92e503361c3ca7a554d8c8a1aba972d2e51236552e1ad875eaa93144c882554787020e7aaa2c5c30b09550e33786caaa8319bc377553f802603629f1c38b27c53d6e15487631eb554f628d8686923739dc48d8afeaa7717b411e5539aa721dbc4228f4aaa730dfc29b8ee90312030ca9bc12b2a6754e478e55318ca2471248dccaf2a6654c45d6891b1b2d54c6a989536aa730cc479f5531a03a1d9441c86972a6154dea99901d0eb62eb47b88e788ed70d4c3b55535856a3cfaa99c19b29c5094e129879caa63548c8eb8e74aa5f07cc145552d8b46076aa95c15d085154a657f8bad2a4a39e2a93d1bf1dd1549612391e3107e1da4a3d55238136354a18ec3530a2a058c36787690ede20bc37187af0c160b0c1398241063954862d182708ce71d9441c91d68cc719cc33186fcaa3f012c0af551d8b8a4b9a69fd4d91a7d546e16587aeaa3319cc36555178696143c0848174a3db145408491ecaa2b1d74a89c7a92a230db41cc51e386a614543ae882f23c551ee1bf947aa0530ddc814550f86a614543ad882d23c73acc8f186e2aa1b170435b524780b2491a3b5c75d105e472416487ae85e304c429882f10ed606223afc383073d0b3e3af82ceaa1709cc137805125c1542601380190171541617595052a0f087410d905eaa0b08641755503875e0ea424f550180a2013c16e54ff9ee21e9a070d09f20ba038486854fd851617fc930c1ed0c6d1bf631992608137026c37e533586c24cd437b54fb85c2015416f54f5975a53d473c54f985160a445fa92a2a9ef05ec9c4549fa93e38b2a11c01d002602ea04dd4230706026c1b08aef1cf2066c5d694f5a8fa391aa79cf710eb553c629b837f031153be1b0867d0a361bdaa76c15d29d53ba61bf8ee8a9ab535472354eba656012c16e53058aee171c982802ea9d3085482c54e7a5fa53962d1859f05c5538e9428dd6a9c30dcc2998399236e4ed2a6fc62701860a3aa6bc57b0ae61acaa6ac45d1c1552be2d2861c8137026c37e547d81963eeaa2bd4870dfd026e0d0809aa87b06d40d9828ca7bf0d7c931812727114f3ea10837f0a6e4f3a483c291120e0a329a8c0d728ad4cae16e948503b13a4e36c932a850b0a14964491ba03a1d6c8df94d91c8d05460a8814d005d1a9ea51807f0515026e04d86fc84af0abca47409ba846026c1aa8257055e529479f86a7295e19449a846a787060abc0f48f3f06aa0e7c48d8e930e3e1b5438086a10d4e0a349b481cf28fa5212749c383055e07a479f8355073e1b0c36382e102b208f212bc09b29aa535ca578e771b2e2bfc73a943d0ca21954367835102c63a4c3ad8e5f04ae0d540cd8121175a0b841bb93dea9b30ddc94754d7813632baa6ac35528460e0c1cf8713013639dc73c8d97287a0de43ad883b295a391aa69c19b17594b5e36b92d6a99b013c02882e2a95f39dc89d8afea94b30bc1508caea9470a4414594958b964d227ecc3610ce23f620f8c51f02ce50540f885ff0181524e338870b1eed048e1af8123292951ce33b851d28e54e26a42938905b950b6a169104a90b0b742d682e0a09b0abc8265473824e471299ac2df0b524cd2a36c237047e01d4912542381364b969728d02a8170474a4951c7a38e1eba9f1c54102a606529e0c5cd0d5d4e4e2e786aea5cb0a64657513ba72640725d8c37b06fa2ec2824d0532092088482b50e582c61d8a7dbc4e509413be627b84eb09413abe3ad837d237e4b5274fd3c71c8d3a0e2a191d09c971e241cc4ddba4ba375a3ecc5330fb12e56038807505151b7e0a3940a81371b7c04d8dd68f630cc4169826e83e31b4c06085430b8e526204dc09b06ba2e540e381f10706091c1cf93e323a609bc15986190dce0b8c978935505220a2c0148c4083e30d7404d8b95038e376c1cf87b1055e3edc16e93e30cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4722581d37315652c0613685ff15cb16a430d4ab3859a375a167c34b059e545a06ac0270042035252ec0a50861267e012801f01b10b3607d891b059a1e363878375870e2d2218ecb6706790b3648d80fb063a066c6178357013634846828375154a2c045818ab314ba195c154830306ee0b348df8ae4859b0d343c6882d059a55a494143759a0a0d5c04d899f1aae2d6468b83752a1d267e682838706ae34844cf8baf1cf60c0c6cd4bafaa1e46fc5d783031b2d267e73b82470daa34fc32b91d7106e1cec75980a9026a267a69fd50f237e2ebe5d78d9906ee3922682c38716923306380815096cf00b41239491018218cc32685850576072c0128017163d0c7607d838712360c743878b4986ae0e7a18ec0fb1236351c18e8afe933f0d348f382730f1e182c4199282863b39dc18e952286eb46fc69f431d86a61b3c0cd816306ae348418e8d051692330432b91d705520ddc181882d106620dc3ce878f0e7609044cf431d86a61b3c0b1838706ae1b546aa8eb3239202a409a831d0cae475c4168833237e1e3c5b3837505520c0c3ce824123cd2d9e5b3837b251e362218ecbaf063a4aaa6aac75b0eca46fc6aa4dd98c1609c26b4c6490d05351e57f8d472a45355641c91d725550c761bd831c9a8f03ec48d819b1cee0d5c6908d03175a39d48eb882d237e4e6c3548e689a430e1c389839e98a3478c3d440fb81f639e25d8c64f09020aea4cfceb327960b323c8c38306ae549207dcc2f0f2203ec0d3426984d234846aa8d1684d309a46aa955084d337641818d6882a707a41c48d9c82a307a41c485f8829b0dcca2b40fb923603ec1b2832117621e440a6815104d2072c4cf838f02a6351c62885f893df11bc0c9d2dd296d054648d8bb1029a49840a88271071e064c2fc922d046d064e5d8891b0f2203ec1b2814d24c20c840a9815104e2267c39281ed032627bc2ce93a30d5d4b7607780f1207127be04d8287123627bcab2823f26b202540ae941108e2535431291a082a70e3c0f48f3f0bf2054c8a05261933e0e3c123921f1e3a47a4628cbf52ae11d2e04a85ee82a32ec43c8891b01f60c841b28725029a05446cb809b256a013c237949f21fa00348bc82c51aaa34820c9c5810d5d0546068899f071e07a42fc8bf503d24f6c0a88f3e829b2ec448d80fb06420e3c1238c51039205343a58bb112361e4407d8365064231440e4814d032649845d8891b133e07241c785f917ea4d646cb8725031a4b742f6847129aa486296ec18d23d608f40ae85c70d6e1204ab5526186ca351e39294f8829b267c1c7824703d23c7479f85f917ea05349ac4c5192362ec43c880fb03260e3c123827129fa246c5d8879101f6064c13883650e4a0e3c62885f90bfe18dc2f1823698a31ae414389ef0bda08c423894d5296d27be11f809508e2535497d800d215e46648d391a30b72163c62892450bad064e1b2832104d2523c0c9499f871e15e42bf86372879064e1c7824703261d2e90f828b03da47ac8a786b6832702a43928d970186026c0c985ed08e253548bc8d5305fe375a0c9c23f0136021c04a847129aa45e4079874b1aa62bfc3b58e7681f7246c5d882471a8e09b40e481b123ba064c1c781690f221c9c4f780fb0da6185c19e9261013600b4123826d039206c49ac8d9708de527c07e94f9243103ee48d8bb1048e351c8ee838f29fa026c48d8bb10f22064c39382471a8e09b40e481b113de267c0e5838f02d24d64a3d868327a603f407d92dd29f308b4237949f296f42bc0759076a7a70e3c12394b703da54e42fc4d4782d22ec41c7891b048e4f4c369833d23be064c3c8809b0e4e54f430b861903ba55b49308169071e1b4c19e92b508de527ca7c8053009e003487e918f0de646a4249851b1a8d55b61c781e913de17e402386370b7e08e29e9c79103262ec41c7891b048e2894ab6956f1fea53f404d872327a555be04d891b17621e440c9838f144a55b44cf81cb2ade487cab8d1eb23e152de1c781691d2652dc19e556f923655c45d852dd8f221c8c96e823302bd4b7611e809508e253548bc91632232468c8d492dd21f955b61c781e90bf247a44f781c9239a3fd24f7c38f03d217e4ab6953883272ec41c781691236091c4f786d3067a477c0c991dd04da185c0e4956d2ade498690f9261051555be04d8169071e091c369833d005a186430b91df26b251ec2c281ed0b8e17e2ab6c38f048e07a478e82b52ada17e20c9c09b071e091cab78193243e0a2c0f695730c2e18daab9c247071e05a4369833d1fea072405c955f804a1bae32682ba832755bc0b4838f048e1b4c19e809b032617e48f5955f0575064e068809b02d20e3c12386d3067a00b48ef81ed2ae23fd430b861908de527c95a8585086253e40068053009e193cab986eb032555ce0d591a9231e43f42498d478596351aab7c169071e1b4c8ef8247067a07a478e82b50bf24f6cab6cbf526b127be3c889ef2ad953f6a7e921eaadb1c9448d8bb1048e09b40e591dd071e11bca4f861b215e17fc075956d0bf14dde2e3858493df246c5d8879113de55ba4cfc87112b2267c517897b06960dcc8f182ff26ed55c606881c9017155be514872517620e3c48d824701364f4c90f828b08de527c8f591e921c631040738ff52adb08b483b53d3871e05a495a846f293e005c0e4901727a6) (ReplayFast.packedGroup 6 0x3a42a5553d8946128433f9352aa7314142818c14981354e460384bf181154e626584c5184954d6a0b8d76aa4b13d427484a2aa47169c2144c4786c21bda5ebcc472a4614a45eb88449e433c842a55523988e546e2949404988f0a741518c46aa1f0ca418f82dea9fb009400b80baa94b06c4a52514b86ba09bc8a58272a9f3147c37b54e386e620aaa6ed0c509495336a6692b49837141c2828c1aa9ab0cc4157930e822b005c15881152655498e1af9262a78b02e40e993c52a0141f623e907ca09b05a482654d384d650ea46dd4dd044a08a47e048cf91b60a7446754b78e7e3ba2a53c34502ed52960da826ea39314142818db2962747241528b12a93f141c2818a0e8c4716a4311549ba99a4b12a3dc60b00654a662409298a8ef21842678878a8db2a442678a9a94db29b42678a76a157052ca6d4def84ba096c8554de988ce11946f484cd1bdd30162338c04a8d7167c2d182dea57b141c2818dcea0bf4af41794ba9959a02b46dd4ba18a1214142818ad6973b2e8426384cd17392e865d084bf17511ec61ae87b0a0af141428189ce9ce7232c15188d89ccf399c26384cd1cb9399e73984bf1ccd414e1b094510ded137626e90570422089c829505789ba415c106905e997706c465d5457815a29420c3c52b0e7e061a9ffc2a3053a23da97bc4c5098e4bda4cdd029133541f6158907ca7b716a49cc529985624a629e9d121051d4f3633f82de95bf141c284850515bd4f2e6658eab151d33be1ae8ceea77b141c284850315e94e366db8c7b1f322b229a8c5a707894a7e2d3929ea43714ac90d52e580ee012c04b51238ece062252ac0af01562952883c04b28c5412636a82af220d3b96772822b042a4122772cee52246081c10f9048a247455c104905e9dcb44bc8918213209d3b3e0c6815e9bab07542cf8ee49b8f3b3c6ea84cd1b8d4b767d2800ca5ab16a417152ab828a12f2950c07900f6536a589c2a316252f16283850517192efe5df8bc4987f141c2828db897af1f442a54bc597ae0a6c14c8bc497af30fc1508bd6a50f15d42b48680a50701e4038815e96332c6414e82a516292c665a0829b1631498675b834723a9492e2958371245b152c3b3818aa3932c641508b2c9b9b47246e684cb1b55479e59583071671472626784cd1b4d30162328c049c47141c28285031c453b3e26384bf1b99382e5c184cd1715376e17086451bb352149c64bbf85460a741528bbe8f2b545c99690288e0f007c009812885ef146caa042cf82d2382c0ca42b780fe12f2149c3530eba20bc7598ecf01523762134c659059d00b60168d9d1bb500b604d82691b3a03ec17b82930daa55741c8816729c60d8c123833d005a2ebc32686eb0202493c9ff87070f290a4e13486d5071a03ec0b391c929c60d8caae8247067a0adc0a886331e3a3d9c17b829303964ca2149c293256209b28e4c359073d42de08d81809f7f0e1c1cf4e7b90624a847d94e5f8b5a1a0a724c51d1f7d1dd60458775250d382e07e833c9b3b068407d47958dfa05f43ca4d9b8a3a12820f8c39302ce1b541b391df03e10bde0cb80fa81fb0bdc07e4375a94e434a07dc0fb04060dd46ed491b802a54fa1bac91b06ea09a20edc5a903b6366600a801301ad362615d833c9aaf186433686f08e9708dc3a5823481fb03f437542f186ee0bc20bcc34b0a1e05e26aac51b093d351e09e95349a0f19dc99742699cf2026c6a982691a0e376a092c51d06c602d40924d079a0e068457f4d079a0e38b41a58eab0eb646fc6a3824707062e1ca694d479a060df496a94d29a7f0df496a4d0784d25292660cc2f037632ba581c35b0702556a2f1c2a9059d0ece1ad81aa84d339e410182690766026c2f18cc11a0e354c73a8d970682555c3d3883b1605341e123837302a23c7406186271c5a391ca4f93cc96074ef472345e3a50a09a21d9ce7904d2026c5818d3f01f6351c66082691eee19843368367035650541ca8e5f29c6091c30b8d071c5a4ca42f181ed047a025470584730765351e5818269013634fc1348b03198203ec04d8d531b2e0d04a8887a70f5220ec417954f0136354c73b8f871cbe14741a0928506c638b428886e30dc2182c32891dd02f64712581ccc104d203ec1c481e9072a538c6ce8b029a7f4b946a94cc1a6e609a2581c19717592b161a386e2954b10d46f643b388c60ecc8b5464b8b9a192a3d5c24306921cc218ec5690b5251b2134c2691bad0b361bf8537158a3cfa134c1a101f703ec1668dda81f70b340d3831d1606246c07d82cd0f56026c6608dd7154a34fc1348aff1b2e484c85b95109a7f1c2c73b47ab863a0b3436d8d3f0e510bbe154836d2a221eac1774d3f923603ec1668b03063a1c04a918aff0d8e55949ff80d102a2375c237949f0172365c71682ff015a427a18ec2cd063a069a552c341068a2a9268bd49b251d34161b286610de52ebe013802126a12ace8e095108f2b072c136431d923603ec5818ab30daa0e440b48baf018218cc18e8a290f290c7604d891b01f62c0c55986d5072205a45d7831d06ca39da18ec1690722091c36a831c8f2b091c0f48f1d291e492c068832103961e525d7d1df06ca28b25b3c36506792acea918aff123603ec5818ab316ce0d1c73a91d7106e51ac7164b67818218cc7b3868d2652072c2f48237047e0a1ca3b4b59aa36)) (q (ReplayFast.packedGroup 6 0x1b1c200848d2b351b760de85e90b461b74552d4a9184d1b762d18089037a0a7c36e8305154a52a46c94aa58d8e0a7c34e821920b51b76a548dca853f1b7436386c50b42179c14f8dfd0faf52ac8c146dd8d8e179c2d09060853f168ca5481bd8d8e1b142f385a30b3a16842f4808902fe11840de8d2317de0a7c36e84a5020a0c1468c811b0d3a1a5c5538d4f1aba1ed62979405107e1d7418446dd8b42179c0de8d2d0d8e16742f4916f07f20fac200917f0fae34e214fc5e9037a2fbc0448d230d8e179c2d08d49053e52ac6a486dd1a590a7e2f381bd1a5a17a45f780891a460a7c36ec3051a321a742608d4e853f179c0de8d9d1a5906f636386c50bce168c2ce85a10bd202240bf8461053e302c6d4830b037a37f432d9182837b0c2c8c184870616428c66086dd154a44d40de93030f7248e43da8f36a123521ca024f378d725694ac184d08f6b129408287b50a4a046c568944723611ed635c87b499830c2c8bf429f8d8e1b142f385a30b3a16842f48089053e3cdc8488cc10d8e168c2d085e7214617046e486c701120c041638d6b0d3a416a851d16f058e44f2660c4a519820c046b5869d21460574acb50a3894a10040ae94c8998333046da50918d8e179c2d08f37061641862e090609e6f168436385e70bd202242e08bff1e6e42445fb82ff20c1424636385e70b42170434e905b058e41866e4916ea0b716842d1913d2b16100498690509e6f17a40448bff0b421b1425286c70bce168c2ce817f08c2367417f8bf70d3a1a5c08d8c2d186e29d429787af23c250126cec5a10d8a3cda14fc6c70d8a179c2d1859d0b4217a4044817f08c20a7c5ff8c270cb636745fb82ff1e6f45b41f584011e6d367634e84c118590a7e36386c50bce168c2ce85a10bd202240bf84610b820a7c82d8dcb0cb636741808d6b0d3a13046e94d9d87d610048b890ed1b39416e36386c50b3a168404485e70b4617a40bf8461053e17041858dc987d610046e44f378d8a179c2e0917121da41826e4d06321da45ca14fc29f1b960c2c8b747d7887a418c8bc91730fae4292660d17d22da0fe41f58401087a45dc8b890610fae428a14fc65b22da130418583011ba61a746b5417fa82a3bfc17b8d570de21bbc28c817f1bae36a40ddc4cb1b9505fe14f8c0b15a234b46fe8c851bda0c2c08481bb016243a40bf9090853f0a7cac78c26853f0a7c1858f371aa50a7e14f8dc919823cde2658d48853f44cc894848d053e3282660ccc11aa537260dd8cc1099632826ced05b091a4182230c5e90112377c1528c34811344dc362859d0d8e56242f38e0f0b4611840448dc91cde1a746d083011ab652a40d28e6309963672044d1370d8a167436385e708c2168c2d085e90111372626281a51ced0226ac48e0f011206846e48f3720b60fe4ac6905c9e6f50d46ad8b091e6e32cc0dd80ab2121566628b849eaad345841f5915eaabb14acaae5153a4be3d2a89bd1530d8e44dc26595a2a2a71b1c36285e70b461684230913722a655a4a1a865b1a5955a636386c50bce168c2d08461226e454ca1a8d2d034a367425f8e0523061a741808d70a2a7565c246907b22a6087c8c1513788c217a42d085a30bce1b143639569226d2a961fc8aa4ab2f565c8355137ab32129408294a9034206946ce8507226e34b4568834d02ea1d743fb959f0a9614a429295a59c221a547025137834a367404491372992414434e8479093e139425e84732b3e4d1cad251378e8e448489b905108e6567cad2d055040e417289bc40107ea45a410f9136a9935324828820720c55326a64906b07ca0fac83855999bfa06946ce84c51cb21a7434a9598ab4706946ce556988c217a42ce85a30bce1b143639435034255a46a48dc915e2328479b81bb01564262ad0c4ef0ab1567e23384651bd956666fe84670a0e3994acc8d92aad31684362815d09493cdeab48f36ab3b0b2c0ae90f0ab37057483d559986f23c862948f20ab2f44f410f916eab2b00348d482c722f1564e1f295918d3a4d1a3dac48d0f6956360d284709b930d5c6e444618bce17a4ac681a5182e14446058c2f08c21314616819b0d2a55cc590955d186d563e2658c2eab1b17a4362859d0d8e562461a558ba28a0fac89e558986b61bc2ac3c51723894bbea2e861b0db24bbaac2c309265a0622ac1c5292b03152cabfc7f52afb20eca02557b855e4cbaabcc671188d0ece38c83b2a87b0d04aaa4843819e210aa19c34b02e929ce2898a72987b1474a19492d80c630f2111c2231259201601b88049fbb08447ee4d5786ca355a0c2c37703094aee36192baa823044ca0853c786fa4f1a7a9c35f1ea50f2e02083ca866f0cdc019860b064a09ca791c37f1e453bb6a1e8eec889b15d422648578a0e215a725c3451c95331e1b9836f06da331aabbc2df0c7e0b72abac3510dc155ce294852b164d2d865b08f9516f13826ab98e09097e3802ab9c4c50996396aab8d56f136e12fc4d9556f898a132c5004e4b9c9605da94cc11125312eae294852b0a4a2eaaab6c5ab079947968f287f2a3773d1c759833123754a2e1b8928aa7b303249ec503781ce038c0749036aad71fdc2a5503581e203bc81a5569803a004c05b555d9ee24812891d1230a9533fe2e8858499f333e425f8cfeaaa33174a418c76aa9f14ac3ad875d237e55063fb953f8316) (q (ReplayFast.packedGroup 6 0x1cde2da85b71f3518e62e386388e571b6436b81b1075216bc9bb46dd9fee29c47f7465f8cbe3ee47fd86c124b5197e32f87871f8d197e2da925b26b617642c4865f0d823ed232fc65f0e5a1b047e28a711f79197e3608f928b333fcc7ed83ef1d61162e2c6858b1fc9019e033821104fa08022b2c075009608b404b45618d8a4b32100c5b704011356295850724591186295885687bf032c22f924a879736742fb439786c21464a0742f38eba20bc92187ae85570c1ca8841c18072164c1dc41bd84ba086c3ba417f807208ac4da4133840e13f2018c733095a158426b865f10421f82005c17f0d8a1b1c35c83e91b92080c0058031026606f4119823122c6457c8b39127091a55a40229331261a1de42559239072d06f6363800b037a1cdc3eb9070837b1b1c1f4800b02661ed499081c125f64162099c6b90d8e1b140bf8dc9001604cc018918f0556435c13e81bd01ce41aa0ded195046644f4163820305e606f48c442f38b7a49ec0ad911485574654101932123121cdc119958b058e056c15582ed222904ce363800b07d204cc3a3846d06e904ce35c86c702fe372400583eb0802080c1f482f3091a04cc11987b5208e41c499082ed00d6410c13e81e30f0648e41ef84ab072f135418ac54508d10bce35c86c70d8a05fc6e4800b00620fac200919f235206f483d41338d721b1c0bf8dc900160fac101848d05e6562c88b82c702650bce35c86c70d8a05fc6e4800b006212342cb840104060bcc02282c7266204cc3b98779223218f441193210cbe42ec2b0882485e71b1c1f485c121da41420e0c0e70f6d00c610183e908ae1ed41ba823304624c343a384ab00620fe48ca913d0dba44543cb82ed00d6042c9a0939480630fe48af400b9b921b1c005803103820fc41798d1904624582179c777080e492482c41c1a2c608c49248d188063002c6e4820307d205fc04486c50d8e00c468c804d04664c440e095952352121c35c813302b644620e0c00b0d8e00c468c80891b9208cc101817f0d8a1ae41f883e9228a467c163859903821dcc31e8d19009a4c4424387791046197c2b0922b02b6445a0e0c1c1272e0974854914d233900c636386c500160bcc01883e9062a101c862800c862b1ddc36386c500160bcc01883e9218a4142099c2ed06221e5c18a863d02650bce8d484070eee41ea018c17f0d8e002c1f4874705e60bb46e4820301121ae4163859900624c442438311062b1e643cb88210c7a1182179d119080e1ddc823403180624e52172c2ed128d002e1f482f300160fa42e082e485e702241e4400b89a61b1c36286b9011205fc6e4800b07d2431411a42aba4f2489a005d36b04060fa4118912d198237ec00580570791002e46c82ab208a40e401d83cb272a1de40058314855700dc79b933080170db43bc88230ea21dcc2cc81df1e6e3afc761904520720e5c24888f904b6197c00580f70556159482382f30e8a1e4c13c872b0e613cde3bd92e3100a03ac8544dfba0f60fd48cf4dc987d2367604493149a3334641fa84072331346683b83f120e1330682883f522890dd61ba919907f2462246cc2c5058e43fa468c49117d91f5e20091888f6f100486b47b58f6a41ac1fc90768f6b101c200918e8e6f0fac1fa906a86eb0f3c1f887b4853f235446c82ff11a105fe14f817f0d8e022439b8053009a418c1fa837522e51cde1f483c8853f1b1c39b90630f6e0a7a3dec2e90c7a489a3dbc6c702fe1cdc831877722e602243629183083a1edc2e086b90be608c48ac85bd0e651cde363873701d6429239bc6c70e6e05fa1bac087214a0dd4076932122f11ede24384912622015c8784737a6d603c48bc465d8406022a0bfc6c50d8e460c35c916f0fae33040bf90631bea1ee491c80eb01ce03c485290d322f2028499091730cba4c2c888465d895a135a0bfc6c71a3245e40bf80ef214918562de92a6853f056c888417f8d8e34648bc8cc10d8a460c8b785970fae02242e086b9008e05fc8bf855f226a011498187b30f721ef431e88230e6e185410185ed04623e748ac82510cba4604396930922e601ac3a3829e8cbb18f42ff91ef1bf61b6c8b9865d271e158441290d28c2b460c2af9135008a4c0c3de87370f721d442cb8615038a08148ac912102ba44449a190f08c2b460c2af959d2269157e11985de82ff1b1c68c917919821b148c1916f0b2e1f5c35c8435076a1edc3dc88131046367430a85650cbe0af40bf9135046654b20bfc6c70d8a1f5c8c1916f0b2e330468c9179086a0ed43db88131b3a18542af87b3251217047ce8203040a456489094b122221a747d0817e9b3b094412e8f732269346604485c1083e34642f94815887a00fc40a91489a33330436386c50fae45bc1018233226a3e74128825d04b645fc85286211eee02f2660c6c722de17041f48dc8954b45cc1f5916e8f6b463c1f591988dbb45bc8ca913d222a1b748af429fa236444414f910e8dbb0bb4163831088c3197c2b0922a853f011499841bd80ee48ea0bfd30d22e5022604485e90b4216742d185e70d8a1b1c0bf8461037a0b8c082829f0dba302c6d483051ae250ec34e869715a238143da8e108dbb1b1c36285a30b4217a42f381bd053e1b74a1a9597198230b42608aa499831a745fb906b07ea46243a39347222a0bb48af46dd8dba1b142d181bd05c6) (ReplayFast.packedGroup 6 0x3fcc7dc81dd03c6080c36b86d303a218bc7fc87c90bba2024406920b25c623e45eb84871ec21a240ab8ffd09263cf23e4c6d70da61ae435e8e5f1ff918be0bf808b062603ac771805101ce4b1478c41d182fe022c18980eb1dc601440738f1903964b120bfc1dd062601bc1178203066a13dc0d883ab010610ec2d681cb03a218bc0bf80eb01ce3bac66e8f1e82ff0eac07580e719fe1f240bf4cff866a13dc77b8f2719bb4b3c050817b21792f5e02f86468c5f2f5c07580e71dd618bc78f4bd781d6039c3ef87c91db618bc78847df9dee18bc79347c98d7a1774404920b1be907760ee8313011601bc0d88fd1010610ec0e581d107560cd427b80eb01ce3b7c78a92cf014205ec017930b020507760ee806e88771b6436b83ab19fd0c4e045806f045e078c36c86d703623ac475483ab0ba21e5c2c285870b5216b40e581d11d6a080c7508ebd0d7a177440592390f3620249058ea5010617443c9848d26060ed401f843b1d161f241898eb88f931b64320c6d50c6d0c4e10186d50c4e190491282e906262f5c26d464186720cbc9628290811701bc0f1808b0c820774752464180de078c0458641045e0f3c27584f7076210943e485ad1d7a127c2468dfc8f93078c037822f079e0ec421286410db21b5c0d889bf0e87173c2c2465d8a0e560a320c06f045e078c04583f31d61022e1fa806f03ba018c045806f045e3f6c01c865d0e86482c3208df520421b0c81146418e824a2436c86d70daa173c66086af095607a448785b90c82407a045c06f011607762e787968117080c045892d1f6905fe07580e71db64b14788408b81160fdc031817e811733747f283f70b6a018c101808b1ac2243a045c7c90f8e1d24406808b01d61f7c01a8edf1fbe3ce416d81dc9ac312ac03784ad1ebe34be36b86d50b9e0bec35b4cdd87ee16d403782030dae1b5466e8fb51e0e201c944890f095603ac76f80e71e2a01ec05080d903d207b435b4cdd840624b2660c6d70daa173c3564bd58dae1b549e049b5880a3ab24a3c6bb1fc923e62c68403267118563a092e32512203430a85dd09561ae435840799f46018480f93090f0a03ac77587c70b7616bc9b68ff3093601e47b248d98db20ce419786d50b924e3c145864080f33e8c19c832f051a407c6bc8f1f00f203ac9ab8eea8faf16bc0758eeb26da03c4803406f83c601bc11e46f98dae1b5435686af09560ba437c406f8b8201ba2dec6d50e3e069439041e59a5e358468d83031b5501be0d885a3104a01bc0f281e30db21b5c3cb85850b7a1b5c36a87d70d8e400a2dec5bd07de13ac27b88d90d8e1b142f6849f1366123481948d98dae1b543ebc6ad02961aba37cd2a90c2916f610186d70daa3e5c2de87d70d5a1abc25582e90eb2489c37c890e8faf1b1c7f5406f8fae078c0d88eb10b4617043cb88251d523a743ac85bd00de080c36b86d510ae1ab46f586ae90af1b1c76248258db21b5c1d5954490471b6427d833b09e213ac7e883ab0c9520862e1823c8fc317047e047d783c651c21dbc43d076d1ede36c87b58daa104a323c4030c8d1e661fb84031fa1175e2c485d683cb0cd419782fd03c606c411e85a303c91e0e7f583ef1d891d663ac8ea507ea3f423acc3eb08023aa20f2c6d90dae13c436a85c10d6e517c2c241e3845a078c1f481e502b64eac19a832f05fa0ce436b84f10daa13dc25e86b70b8e0a3432f83f31f363d847fd82ed17a9197e1f98fb88c730fcc1ff8fd08c6329c481541e582b608cc1168fa31f823d9410181e51fe616f40ae87591e890796119822d03c6080c0ad8fa31f823d941f481e5271e18c20f2cfa31f823d9419783e906720a2c0f28631a03e05747a285bb07c612ac90a41e58db21b543cc41e3846608b40f282030f0618f47e08fa303c6135e0ad8f6483c71b6436a806b24560bb498485b103c61e1c80f41e58f0618f411682030db20cbc36a83350cbe2024905815b05fa135c2db863103ca1b5c27886d509ee3c0431c8f61097a01bc35b93090b8e3daa31cc6d909f60cec27884eb03620eac2e6864b0f2e16a42d68f5f1ed23db43c98f63082a0b9a0f2c06b245607949848fc704f218e226bc22d02b61e0c9448f5909ae1cdc24d8f9a89af056c1168f93066a0cbc17e82030cbe202c91c85cd07561b6436b81b10f2e16147cb85ad1f5a1af436b86d50d6e12ac24684d68f673e7c0378fee8f3317243204783846608b410188070cbe3e8c3d987831fe616f4037879903ca1e143e3861509561edc2e387970f6a3f6a3dbcfa30b7a01bc0f287850f8e185419c832f051a407c6bc8f1f01b606342568f648f6b1ecc36b832f0daa0cd435686b705fa408c3619021008605647a24799846608b47d186d90daa09e413f8639203d1e5e36c86d703620ea42d785848f271644246843507691e0e119822d1f461b6419c84fb067613c419784eb09ee06c41d587831fb6192c2c385a90b5a072c24f901b2042123498183b5007e10d4775900725be10541458f1f04fa33723c3c2790c811e0e1d586d909f60cec27884eb03621e0a32fc6d909f60cec27884eb0362197c1d587750f0716bc32547758db21b543ba8fb526b6104c7e3477587561b6427d833b09e213ac0d887750c951dde813935b1fbd1dd62d485ad0eea16dc93a8fac8eeb1f7c783902a8cbf1b6436a95290cbd)))) (q (q (ReplayFast.packedGroup 6 0x22c803858d02fe01bc1938335036208bc77383d720160edc905880900d240442d6937f03ae10eca758f9f1dc23ab2034c65100d10f5e36c86d30c4508be0018fef0116401c037805103b216b42ef900b00d30f5c8088fd709d61b4c27b849f091a30545e586111851000e03480030bb608bc80383d7844e3ef2117c5a3045e168c03485db00061b6436b81b107ae16142e28f9f041a3ef21ebc06f00364a04034800307ae176c19c832704e63ef4037802306720cbc112820d1d5a3e7c2dc829103f90f5e36c85bf0c8101a636c86d507ae3bd41eb80690f8610d421b84d720361e643cd47c380060f3c0bf84211bd91e6e36c8339065e1b5431b80dd0b960a2a3ccc5db00060f3c037868b0f3201443e182290f363a723e1c2110bb51e6e0388ab08f33084476b46819e3e084478545b980e2111e02592b5032e4ac21ebc3d700d21b6436b81b109ae409c21a8447203e168c4ed87c8888f0f5c2ed82271f8d0f5e0018069079e0f5c222817f084237da1ebc4450db21b5c0d885a3088e168c22286d90da6171430d844f06720cbc14683d6889f10d470b43d79f4e01b613f8cf080d31b6436986811fb6168c3cc80031fae1e6c7f184450f363f8c2dc800300d21a047ed8fd702fe01bc70b844f0872206c76f87c7014247e41eb8f9700b601b42e292e71ebe050c06b479b80d201bc3458f970bb608347da444f8d023f6c2d181b1089e16c42df85c51fc63e5c2fd933c889f1b6436b844793e61612034c6811fb6000c7eb817f1e2a111c034844f0f8501a603486d90daa0f5c5ae85b10c6e3f8a227c6d90daa205c2278ef51fc51a065f985db8d02176a3ccc61b1fbd1a0603786d90dae06c42d185c111de16122edc003079e05fc03784211815165e572900a8b1701bc81585df1ded13f62468c26876f00fc1db44d78db21b4c572431180de10d421b80319e92177c766400380de000c26b85b506224dfc2ad86b9006207fc3618f5080630c442d686d700de000c1e7817f0db213c427b81b11f6a00c425e8f5f095a13f447287431f2d00c618885ad00de4dfc0d8817f0062000c79c815b079e10947528063242e1e643a0431189ae16d40018031079e05fc03786d709d61b4c36a84f70362127c2c58681128e3f942ed880710164a243cd849b1ebe165c2488f3902b21094752865b121e0af42558fb50f320c442b492708b2f3f9427b84eb093e05fc0378327066a301c21281591e72165c7da468189ae000c49685b502fe1a04246848f1f923af47a786c102b249f47b6938b100d1a0627b84eb093e000c0378c2689af000c01883cf02fe01bc27884eb09ee3f6c26b849f2042123460384250d02056425e8f65095a3092340cfc120420c9c19a8f450b2f0b841648bec89af00c47ed8003079e05fc037937f0ab63be47a2848f180e135c212455b8b5a1a02001c03111b600c40bf806f000616b49bf868109ae165c2ad82271e69165e037817f0062000c9bf85ad0d022fcc26b455b80de05fc018800326fe16b434084d70b6a1ae42c688190fd5135e35c8fdb1e8a123c0ad8f65095a1ccc2ad91fa800700c40bf80031fb6408426b8fc10d7e165c25691fb0f8305747a240038006089c7e4400380061f040bf85b50d7608447cb848d0e651f06001815b09a33d6410a8f5c800713dc275849f0b6a05fc03791210006126c4fe400380de173ca5882e909ee0f3c2789121097a1aec22b817f0da61b543e087c52416482491c8b4700da2fcc2469303000613425f9c2271f692d1e037912113fb089c7ae44d1895a39742688e5b0272141caae48df8da61b5438f4799a51218f436c86d70daa237c60885850b9e171c7cb8fe323f218b47c8465b981e301c32d8be887db3f141158eb480631e641f685a302fe01bc36c86d7036227f42f08585003654b40188b171f6900c615e86b90d8a00c489088ef162e083c7c9403180622c5e11288ee80633f247ae8597091a00c24fec5a300de4bf2340c06f0dae1b4c9bf8ef90d0123e6818937f1e99215e7a4937f205520967f5932320651fee6fb862d1c211f5e13f8bd887db0fb42d1806f0db21b5c025841f012e17043fd479980de0f2a1f6c5a300de215c97e422f8db21b4c30d417f845e05fc1f483ed26e21d621f6c79907da01bc02a81212a591e661f683e900de17dc117817f00de1e6492387588f3313ac27b8f2a87db0fb4117817f0c5f3ac41fa8ff287db08bc0bf840b07e63aa213ec7991d520fb4752422f845e008c0bf86d90dae06c413e862f1fe6168c3e4c5c10b0918be117807302fe3d8403a8f9b00e23c6403784f1065e0cd43178195042a0bb417e8b1701962fca13ec3f304f918be0bf865e84fb08bc038807300ea01bc31785c1065e0ce41458f1f1f4609f47b28fa3065e0cd45a38fc08c5f08bc01186d90dae06c43cb85850b460fac7ed422f80de012c1f4809683bb07741fc83eb1fdd07767e883f11fad05fe1f4817f03ba08ba189c06f01160ce419781b11fb616bc3cb843b0b923e8c80f828d04fe2f7c1068fc082ff05fc045840b1fb6022c3eb422f82fe3a940458eb1080a27f475641e3a6a609ca0bfc3ff02fd077603792e482ff01bc04584011d620fa4972408b8362168c412406f80de05fc1f492fb02fe022c037822f03c63aa42058ff283a3055c79e417f82fe022c0378313045e) (ReplayFast.packedGroup 6 0x5fc01f80f11d3a3ae4108872c80871d043de8614807f1cac001403989e20cbc36a833509ee056c17e8031897a1ac2002c42702fe01bc46d8c0a8007000c0788004800700140018339064e06c401885a301163f447548f7309ae3fdc139843500723fec70b85b9008500e636c86d70b7e276c2c24031800600c4754800500063f447f984d71fee10d4025817f00de0cd427b81b100723b8c01f8f9b04223f744708f1900e203e201fc00300de05fc0028fd11fe6135c7fb80391dc601d401f8ffb088e113c021c4491e3100fe001806f000a1a2c0748f188073163440a80e300723fec3458f1880733e6c39b8042806300e401f803109ae3ad2018c03109ae1b643da9026808708442ae4031800a01bc0188fdf0bbe03bc76f40318b6600140bf806f0b1a016c2ea880924163c0c3f580430b164dfc018404382fe16cc002858d00b61754404920b008612341da815d0621016e35c855b0d76135c815403f80720014037901b0bbe03bc7754039875600140bf86d90dae06c401c805b007e3f6c80f85c90b0a16b481087930f721d440ad815d1eca3d147e082c9268500fe01f8fe303621b5c36c83ab0b9216142d68fe502fe01bc27584f7093e019c7cb8fb5042a209c7af81591f6a0c9c19a8f39290a0b244684067800a01bc34580e91e2900fe0d8803f087616b4002806f00ce40c434580e91e4d019e0d8803f087616b427b84eb093e001421a8077091a01bc9a385d1243a1aec34e8e20807f001421a83ab02fe01bc36c86d709d613dc0d880670b9216142d68069007e3eb2034c2110b6e17242c486d90daa1764404920b223e00043c3820080cf3eac1088c1680b7016c0024039800a00e402dcea5086a01bc46d8c16807300141d5817f00de0cd427b81b1009601dc01c858900ce10d440a80f501f2016c2d680691ded03d660b862706720cbc1488ed119d20a0434040678b1201dc31383ab06720cbc19a84f701ea03e41488f151da2019c7cb40f981424ad4017810f02b6040a07ac60b06720c9c1398edf087224ca034c1c10f25016e27883ab036213ac36c84fb0676192a01cc0051fb610d47ed84eb09ee00e42d69021007f127c2468e1e807305fc00284571bda189c037832f036210ec80c8fa30bf209fc67440058006001402d8039007e3fcc0348eb0807f01bc2d1808b1d52107c98b810b1ff500e602d800300723fcc2e080031f72168c03786d90dae06c458b85848073022c02d87b7203e3f6c01c8005007e164c1d5817f00de0ce419781b1102a3bac02880f91da217449a3808308760a44776921d05d216b495880f50956053c81081831eca017c09c83d51be903e67e0901f1f4616ec13f909480b7000c07c805b1fa21edc7f1405b81f2001402d800302fe01bc27584f703a23ee436082270bba202490587eb1e7a4dfc7fe849f09f9074636c86d500d2104c75c405b80b6000c04385d302fe01bc7dc822b084a302a02dc3ab010e174c002817f0db21b5c0d888db03a216c42c285ad0506482c117805b0bb90a0e2e9808711b605fc40485dd045f1aec3608fc883a3174c04388db007e16240bf91f50ba6021c46d803f0b1205fc2ec805b901a4b8c0bf803f0b120edc01c8df50fd607445eb880301ce191c117805b0fbe3db2117c06f036216b49bf822e83a301bc7da8fc90fd64dfc79a41c1a4161aec4048fc28217012c313817f00de0ce4278832f0aca518c04b8f9b1e320a54039828319b606540658b4280d301bc03440f9800a01bc0e88069000a07441d585b3007e189c2c4817f00de0ce419781b103823a9411485d9100e202c406863d021648e497183ed1f2e3b442e89347010610ec174921d0b5a12ac7f28947264a3ce407592f300aa3b7c7af80f91dd90fb613f883083830fb40bf85d311b64d6c404920b000a16cc01f806f09d613dc0e092d91d224dfc24f8c2687db05fc2e988db26b62024905806f07da1fac2468e9126fe3af21f6c17f000a4d6c404920b03a2203497183ed082b155c23743ed807205fc03781b1104a3f2c2d6937f0fd6200c117c43b1e610746001817f1fa208bc9ad8809101a482c97183ed1d5205fc5eb8f61082a3ff402181d0882b01bc20a43ed80063f440bf806f07da10563f5937f1e790fb67e88ffd00860f5e0ae8f3c845f000c117403f800600fc26b8ff6845f089c7dc403f80de022c01f901b0bbe3bac07580691d6100fe36c86d5082600fa0ebd2fb11b100fe0d8803f03ae10ec2d492fb082a0fb20ebc06f042208a474e8069882a4b9201fc03f000606c47ef85a9104500fe0bf81b1007e1ddc2d4843b0ee900fe404920b02fe01bc03490270bbe3bcc01f87eb260623e2034c809241605fc03785b31816105426b806f1d6a1fac40f8856800b1b64369859700d209447eb80031fde022c803858d07420eac0bf806f0db213ec19d84f109d606c40eb90110d763ef4002900f0bf616cc7e18809100e2044309822711d620043298bef03aa192a002c06903621b5c36c80031fde0eac2e4858503aa022c8038fbd044e075c80886bb1fae05fc03785dd1012203490592e300863d0400285b71f3e44847b18bd702ba3ab2002d0111fae482c803858d074213ac36984f7093e4c0c2468005076a30a45f6860d2695075e0018fef07561b6427d833b09e213ac0d885ad0c9501a67eb80031fde)) (q (ReplayFast.packedGroup 6 0x43c223918907fe056c0ae919b222e43e41198231091e562cab48445058a23f417684cf0fc5111e10183ab07520fac1f9919102b60574118911521ee3a14ab4441387560ea455243ed898a132425580df07520ebc08783ed1456057420d84a1145e147409c8412888b0eac1d48a0300f2284a221c3ab0752110c8c384052309110e1f983f12315107636180c08217008c014934e81bf0fa406f810a883719bc20cc3a9075e35521f6d56f1426130450140df88e20ea41d587590216037c1f583f51d460eb206fc10b07520eac3ac80df1d4e0eb206fc10b07520eac3ac80df075b0eb41d783ec88270ea41d784c5098221c4875886a83bb14ac1bb9122821f043c1d583a903ba104c76c855707d63ffa0eec10f07560ea40ee855707d6400a209c3ab075a0ea41d7831106ea0fb62a9854f09fd043e1d583ad07520ebc087845706ea15542a881dd1db213fa1dbc3ab075246141ff919707d215dc2b7800b0bdd042e08583ab07520eda1eac40316090ede1db906507e2419a1dbc3f907d641b2085c40102150ed68f28f98840310dc0fc41bd89161e8209cc201027206f20e8c0cb1dd106f650481bd076e074410083b50fee1d744178eb3087a3b721dac3b50a2a152c291852b0a4a149c1d583af082507461da851503a20f541f641d184020ea43fb81d108310f562a585250a52274c34a89e484030f541da810f0a2a0ea420e82010fee106c1db4437815a4eca20ec41d1411106e20d854a886b0eac1d485ed012a109220ec3d5076a145420e841b0a961fdc3ae882f061212443d7441d876a043c1db441b8a4a149c29489ed0d2a27ea20cc201139d0f561ea83b5021e0edc28a83ab075e3acc3ae87f70a96148c29585250a4e104e45192ab13d90fb62a5852307da27721eac0ad076a043c1db83d509ca14540b786db075214844ee83ed04021fda1f6c3ab075e152c263852b13a64aac44f43d593ba0f5408294030612273c3b288390f5e1944a8143d587520ebc26684a1139d043e1ea85570aa6043a1eac3a9231e3f5c7e98310878b0dcc1cc43b9812a17c21dac3b513b50ede2be85770ade160499443b588b627ca189c09b12b10c462a8855523a10a5650b8283897e2822117ca01098e2832108c9f308b2276a100c75d105e431c18441e38a824aaa0e8c75d105e0c2424987ae837b0ea41d78517037a12840e0c651020a4f420dec3a9075e56620bfc6d50a7647420a7c60b015251ba09cc48d091e4f42087c3a91fce3fac2a791d082170eac1d4840707ea461207cc595037903d62ff86030521022e2b485730c3d01e623c8fb727b901ce33e957a80df1b0c2d286e72599016e35e9394808708648ba40398b4a0f1424c84950dce4bbc2a68468806b01141dc400580b2000c78d9382800706c40bf80030b5e1e5c00280350072010c80385cf07521b6427d833b09e213ac3258f9f0f661efc2e3900e8087000c2e087968073001401a80030f2e3ef436085c1200d00d600190c5000600e4037937f0f2e05fc20d8419081a010c001841900e61ae401a86d30daa1c7c02d407380e601e4045803500de000c9238039000a1e5c9bc8651064e1b4c36a83350cee03d46188c3b1872306c294854b0fee20bc7a3926514ee068460040f5845608542e78e9c80e701e4045806f0006491c02c817f09e20cbc275833509ee106c883856525ca025c9b88f0d00e630349ee82fd09a206547038d7302622d8a03cc06f000616bc7bf8339064e01e420d8a7103c501e604580030f2e05fc07a84191d62171c2e78fa3042601e207ad0c50005022e001879701ea022c3f040f580de000c3cb85b100b205fc20d92e5012e4dc47dc8073090e1ccc7ae408b80de000c92380390b5e05fc0d88ea101163ee421d840d1f264dc410b86771819022e750806300061e5c0bf85c70b9e3f1c3df8f92806b01bc001924700724dfc3cb817f26f219dc862841b0832103426b808b01ea3cd47e28fc11d423ee401a858911b6352a07ac4870a8a03d407c8eb509b61f942e3880d1f863ae207cc22b186503d67a28eb1006a136c3f385cf0e92200c7d1408b80de05fc001803926fe4314206841908361e5c021855700b5010e36a8f351f823a847dc85cf1f263ecc10b804280e33f2c02dc6c1204500e6001803926f100fe24d8f5c807301bc0019247064e0cd4997400580b6000c3cb85cf00ce00fc0378003248e1b5403880050d6213dc2758f0c800b000c3cb85cf0d36173401c800480e3000c3cb85cf0b8e173402d817f00e21b047c98fb90e5a3f1a038c0030f2e1a640378c2108b63062036c35323aa3b7201fc0030f2e173c01f4069853633c201fc0030b5e0014948805b0f2e01bc19c832f007e0a3403686d30daa30dc60f8bdf00d218b434c920f18661aec818406d80ce016a034c6cd0da61b546138c37186a307c5ef8c2d0a1a14cc316837d08ee3fec74386ff08864ee2033c211044e3e4a02dc005000601a420e805b1fe61e5c0bf806680d3016c001879700de491c0bf937100d217047f9406982420c9c19a82e10cee17dc033cfc100ce173c7d14067841a1cb42e3901e80b7000c1d88312800b001400185af07521b6427d833b09e213ac0d880f10c963aa2002c3cf08ae000c3cb805b0b8a001202dc0030f2e016c0788339065e3a7475885bf051a3ae4222806c80b7) (q (ReplayFast.packedGroup 6 0x10d601480bb1452113c52244198ce250ea1e2c3c5017628a21e2c197086a0f1420c8879052a106e20d887a88330f140cb83ab075e131c0f1886c878b10d42a283c502d200a41a281390b0215dc2c686d30a36106428691d10cfa04142a0895523621cec3d69557144115de09c85770b1b163450f45818272131c51f8577886a106c51c443580520674514858d2ae208bc21a82a511ca12fc4714499868a0aaa1f6c7270fe10f16514801b0c8e03042c982830a361ca2108c345078900a600d89a480471414925401b8342006c2bb802307da066c014922507022d2424c81a51452192c2cb82110b010fb60cd864700361aec49f81a5145221dc45c83ed0a1214ac1bd818b237e1fd43954623870e188a395c1a5145222e429586bd8422152a35dc3830bf100a600d8647004600a435e92c08b03152c3fa91bf1076006c32380230052035c960858113f625148a388c88b0316044518d3f126d16060e893c7111515f6294844a8adf1c3c89c454d8e323bfa175c5072ae9006e0d28a290342165c00d81a5145206840cd88871096512c451401b8342006c22b81a5145214ac2a587f70eba247ca228876840b0bac10c821d040a455a223c56f0b020ea42a6422f845e133425f8a1a87df2e1c90243b787de466200dc44707520eac210872b0772006c36383b680371cac1dc83a90756108c7b9800d0afa15bc30f871900360ea40149415234a02fc21e86bb215d0ede2be856f0c3e0edc8d24209a0ee08248b1472b834a084451446cd86fa18b406687d88d7b066c06b46bb84c6242a341c3390d051a2e12e909889331c3c24c4683800609ba1fec3fd08111a0608280a902e516661b0940c84fb09f42cc4499893228fa1a7c34f04c205da325c5290a562322323c0bb08de02ec5148bf5050619061dc84468c470d6c57743b987560ea421185770ade0eac1d483b90841185617f8341156640a2309c355073d0a0e34a8295142e28fc20d82828c1b42c43fb43f787ee419a2fdc7cf0ff1176e1b2920c8bb311642a5459382d2164a021c21d008516e62dc884a8bab46fc81445bb9e520bf22dcc1391185165e284850510c5165600192508b271b54741458b8236162a2c6c3ab075e078a2a9c3730aa5162e1d483af1b3516261b381808abb0d549fc455b8ce215561b082e08aa70d04aa995568aa31c9c01642f185520c0c178454d894a1a0c286c3a9075e13f628d84a089b71b4c0b3851f23a1135e3c48174887b463c21e90ae89a30e0417e44c9838e0b8a1d6c45324221d6a14ac295134a04e40d0887686270d547df42958626257414a83ad086a0d1c09c84c9109e0c2ca88839910b60dcc34b887e875b02ec06f83a9075e26e409c83ad10c230f4ab84295868e0c4c26484d1075a0ea41d78c3d0529134605d80df1372256421a88e9061654441cc897b06e61a5c51944c9862602ec1d483af0f5220bc24c84c912b230f47c38a02899312643d4882f075a0ebc28392650ca21a1414a4499827221da189c3ad027202ec1d4831310e221b428384990f5220bc9328651097e40944354499862604e406f8861086a213c1a38499060a5442189c3ad06260ebc79784c92ae212fc21a82a511c5132606f89b7086a0a944724313857a02ec189449982721264264843510ee0abc1ca801b02ce0d7c08c82dd2656000c41482a5119d13261d681390176037c1d789b910c23cbcab8449981be12621d6c0df0d3a0eb424cc96b086a0a9446b43ad8d3a1a541a3813901be126428383ad138e21fc21a88f5060a54443d687d1032e2324295844b13c912661a381390176037c1d483af137221c421a8c3d263a280ca8887a9105e3e1c18943ad81be0eb424c82ff060a253c21a88d2893314a41a38498875b14a41a383ad0933544424ad57d0f4d0eb6283834702720eb437192650ca20db406f8305092a10d4430943b038e241430889b0892b14a4427819711063ccc470848b8fea112e232854a875b1a7434a80df105a20e439e83ad08960c1422789c7086a23d2227c83b2a35112e41d869d0d2a546c4c643adaa220e641b9898c82ff26ac0bf8a0f075a21ec0cb88c30a060f7c4fb43ad899a292425f8a1f0d2a29341b985290da20eac34e898701be271421a88f3060a140c1d48163068a54443d387a910761d7437f91b10912123c3d09169089627da0bfc3a902fe2924188c677204905fe1d583a9098e287c724812100f205140a5887b0256230c4c38345235e4704155410b8eca3c5a05dc10b0176111c20f817f0216155c0118311075a47cc76043ad8da60eb2188c6d300364acc1d6410b82fe1b4c085844f0621042e06f89bf02fe11a405d85190ab214e42be856f0216187c1b285470de5042e1d583a9084605fc28c8559021615f42bb84690c6e3dec906831f06460d9404a8291177d11a628c853b0e1a15620bfca3f0272068c43b40bb87520eac22384210aa6037c2be85770ade006c014844f075a05fc36983270672000c31b861b04de02ec23483b7876e28fa234c0031f0a406c8138fa51ddd113e011801b1899111e06f89be888b271409c88608887478475b44138d121b2a1f6c8b9019224fa1dbc9db0c22247a087c3832529037e1f485770ade037c1db810f1d8e110a1dbc3eb07f20edc087c10f27dd037e06f83e90046006c04b83ed0826080c06f83ab0752) (ReplayFast.packedGroup 6 0x102c74e422380060cd4193865105be174c11d8067065e102c74c82c707e63aa43a382fd1d2a0bb45f3421f806e174c00180310476019c60541bf8e7a06a617f951080c716dc1f14031806e016c0d4804d065e0cd40ad82fd0006174c11b84f109ee00c403184bd00ee025a031c335009a0cbc17e86d709d61b5427b86b70ad2018a0d4c32f066a016c0ad82fd035200c627886d509ee1b0c5ea803083530cbc19a803702b60bf400185d3046e019c19384eb0da613dc16f849f03522fc432d8fc91f5a0bb47b641a9800600dc2e9823700ce18e403b81a90092025a0d4c003066a0c9c16f806117dd03e636186252596128204cc3f300d73ff41638fb880c74c649884037806e016c36386d30b7a016a030c00300c23dd47c482c91e59018694982c705963cd2020ce1315a634ccab38e02806f016c0018327066a3f0401b80612ac208dc03a806300d60b7400d80031f023d14020821906720c9c19a84f702b602447b2810301ee00bc04c8eeb04da096c0df8c4b0ef203bc3a89007021a155c2658c54813302647a280031f0206a40508f1f00ca43241118fda80d7057401b4063806e000c7c080f91f81018601b80031f023f0410c806b1fb6018403180f917d1018e031803680d7000c7c08fc104320c9c19a821f2aee01aa10fc0031f020b1c16290210c7e3d12030c06107d63fca030c03700063e047e0806300c203e616287c080c7000c19383351d3501860018f811f82086436b832f0daa0cd403592fb0e8e173417e86af0d863f6c27584f72042127c2468bec806f000c7c08fc104320c9c19a8eb1047e00dc03182df20420b1c9988be90ee618f4030806b25f609f2035c0031f02079c5e0825d04b60eba030ceb100063e047e082190db21b547d180612612407c10f85c71fe61e1c7c84063878a000c7c08eb1047e3f0410c8ff30c5e018c46e806b0036000c7c080370db21b5c2e785850b4a03e480d406b80063e047e0821906720cbc7d186c30df2171c035901e878b3ac497d821f9f46000c7c080371f82087c36b832f0daa0cd43a385cd1eca0bf417686af0d721b0c9ca9020877316ac3a143af9dd6453480d42fb881626d2174c5151c95088e27584f716f9070e001822303863e12111c25d04b63bba0f3c00306720c9c136914d0d05070e1308ed282671fec670406b851a1f5a02fc5ab0875016e0018f8f1f9601ac762821f00b601c409990230b1e070c8018bd50e8e3dbc205805f03ce3ec411f95928387000c1118f8e8267006c02d8fcb00063e3c36c86d7064e0cd42e0813301121b14005858520660b7c163894c80e31ae4099807080b701ac76283af2046070c0d982fb200610ec0018f8f1f9600dc10f82e900b640cc2d58feb0806169481783e502963dbc02f80f8875f070c0d982fb200610ec7e580031f1e01ac762821f006e167c2d090331fd64cc43bd87bb1be90bee00d81c3036601ac7e580031f1e1b6419c86d7064e0cd417d90230b8a16142cf85a10b3a51ac8198783205e09bc163825d18950bee1e781c300063e3c0358ec50dae13c436a84f7044608c635c91aa83870ba47e580031f1e01ac762821f065e0cd47d882fd0e8e400c913878525c62012099c6d70daa5342035c06b1f624bec00d81b300063e3c7e58219064e0cbc1cf86d906721b5c27886d509ee400c09981c30b9e44848d582fb0b0a08c435c86cb0b4a16ac811902f04de3fac12e8fed18be0bfc63741c3a0063f2c0018f8f064e13c419a84f71ede12f4256815d1ea20b741628d2a8267006c0d986d90dae0fcc1f590231fd617142d0858480d7000c7c78fcb0432056c7b7806b200617d40998781247e070a035c01b1ede01ac7e582ed065e0cd40ef82fd0db21b5c5ea85cd075e002c04489690b090ebe0ef80031f1e3f2c10c86d9204608dc365864311aa1ff47f541c380063e3c1f883f307d6405c8118feb26d629c477d81c3205d0eaea158d291a610ea622f91b2852b0dc41a285092a9e05da141c01b04e609bc0509222845f006c1c48247055e20a49eb816d066e540401792a12a5d05fe198832305b9058604485f28273006c2d48c4081bf006c0b0803c8177006c35086fc805304649fe401b817628a414a8283078a0eac1d483af003622f426384cd115e22a429f8e49097a16e40ab850c803702ec51482950506037c117801b0b160ee200dc0bb14520a5414180df045e14ac01485090272006c08291b10eba1fdc2a584570c81006e05d8a29052a0a0c00d84470a1a05fa1dcc0bb14520a54141886d098e21e206fc0bb145214ac14a828300520eac1d786a90a7e12f409591af237e1e9c3fa841b01be0ee422b85770a95037e06f80bb14520a541418029138225ac24c947688370a5429f80bb14520ea472484db293e1af214ac0bb14520f1401483a90c96291414a841b0b02037c4e084cd2afa26cc3ad8e49088a51dc2238105236111162c0841b0752392409080df0a1a11122c6d3c7237a451a2c0c58108360a5405d8a29098a131c4e04581817628a420d8295136e133c50d441b883615de05d8a2907520ebc82b8c3d0b2d106e01480bb145229141e2864b0836115cac04435889e1fd220dc3b9052b02ec51483c50c9610d43fa82950a121af214ac0bb145215dc2818a09052a0ea41d78c3d083515de21a87f5017628a41e2864b0d79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c2bf80270a9e4ea22f1c99b12cd172638b831f0356069434e85d70eb646fc2e445d78ba60bfc42c951712e5174e42e9517132d172634e81a506d616f417f928f132516f694789708b7319bc8e2405d8e2e146417b866f094a1b2c251805d2b4116de46291af146116d6393920c8b67219406588488b2f0a84152829b120223dc1c18bae866f232c055884c86670bfc2f142d18122072411a42318cfa4ada075d037206a40fc0759080845f117c64c41e7815e02b4545403185a20cdc018838327ae091c1aa83332a02079c1cf823105c20b740d8822f25750b4612380311052165c1c191cb05a23bf48dc8051034216ca168c38306aa0e7c118859704d60b8c12392d70b4a07142da82d103364ac22dac26b05c6169437391cc838b0a440e2828a8b674ad42d0c58b2945165e1c1803123960d54123839f25a2474c1c18c810d76173ca6a459388be2e5a2c7cafb066b131c58342d1a58201ec35d4231848e00c41aa838304624dec19b833c84630e0c123823123720d5401882d1067a05b40bd93c4846300c4305803310520e0c0bd8247046215a4978828b066a162c9a44335846216740ae8ff88433086419a8227044a413a19ac219225e08a482542198432541a118c3830062182c0198247009e4f5c0f385ff0b8e08c2018c355066a1b4c36c800305be00c434185a50c3500c60d28355066a000c16e82df0db20ce436b86d30daa0e0c1cf858f00620a44145805f0cea1c7a2c7c33506aa000c16f865105ba1b6436986d507060e7c38f8753295e19d40e185930342163a2c9c0030db21b5c11b956103da00da2c7c1050da6163c0ae88da8b1f2f449e88a668b17007400980b88b0f3b540c4458586224314a544581845a52c22bbc1212b0d155e28980ad1c950eb61d68eaa8a1b0d1441f88450eba1dbc0bb80e31dd113de27b81a31b2e13ee2828d7c89ef06846b5819716d2068c6cb83df1b1513ae216845b0e9a1f3c39c80f3087e114404383b1079e109226dc59f241d135e0e887670751126e352869f006d113629593d88273091c14591dd027209b2223c60b29dd11161a284d7042110ee28c85390ab20bdc337958727864f7402b8cde88371d744178309239e1b821f5c53b0a320ebc38443e59086451a1ecc5c10c9a00da1ebc5c11de10f4e049808f005d0f1637984ed23be075a1dcc3651a0a355c9068617006d0ebe2e3920d0bfe00e2193c5bf25e90bee2ff85c9006d004618480111d650be619a86d3064e000c16e868885971acc82486ac858f014c94f83cd0b561bda00dc01b19dd0ab600d905284fb006c9934277803609da13ac01b0df9093e00d86628477006c9ac423180364c6a111c01b049d087e00d9368843b006c9ea41ff80364bfa0f3c01b1dd9075e00d82f8838b006c620415980361a4207cc01b0899026600d922080ef006ca28406b80364faa033c01b23e1018600d92ae80bf006c951405b803649ba01fc01b0de900e600d872e806f006c2c2402f803600ba01ac077101d00c602793648003000401b8003044e08747ba400180624bec00d8035007200c40d9803700061b6427d86d709e213ac27b809900024be42da803f00b6173c2c287fd0b0e018496988072512126c4878f5502b23a6202dc01b0062000427b84fb000613c427592f9007e00dc2da83a3013200d401c81b303be1b6436b83270da61b5419a85cf235616143fe85870b4e0b7c96983d31f0a252c6988d331a56201c29984bd0d3a04ac3a28d111fea0de4625905f0c1e0ab4400403f800612ac2568d2f1ea9000600d8031006a06cc36c86d70772006c018803503661b6436b80010b4e1d0a000c0370b1e00c404c8039007e3f147fb902b0b6a4b4c1638809100e48fc94481c5093600047b483d9095634ba01fc0370b1e00c404c8039007e01ac03085b525a6201c406928925c6126c02d81571eb9016e16388051eda056475e403f80060cd419382df007209743418c4a806b00e4018803700b6017c033858f013200d47da8fd1044216d49698809100e203491f928925c644fc24d88051e723d7c0ac8ea4806b026401a8fb9043a16d42c7892d25a607fc75088071e6a0564944803e81331b5c27886d509ee08c201ac6d709e21b5427b86c10442480404c8035125a075c7fe40358b1e1b4c7548ebd1fda4b4c15e8809241600d424386c30c490266110809901f1075e36191aa81f349b41eb4099844249b490086c109d61b4c27b8fed057a057407c8f4e80cf000c27d84f109d613dc7bc92f90b6a000c7ba86c1044e24b40ff8e9902ba3cb202fd2fb006100e6018803700be00dc01880390ca2000c19a832705be102c1f9840525f63df404c8ea91fde29c47fb80031efa079c12e8c56807306cc01c865f1f920ffc21d85ab1f6900e6205803903660fcc20283ff03ae019c10f822308761b7431c42238b5616947ef421fa02218c47f241d787fe0fcc0d9821f0876088c2d581d72061088e0eb8fe2843f006c36c86d70c723ff47fd85ab2545019e36083f3000616cc97d86391ffa3df431f82211e7a175c922913e80bf4bec31c403983663af41f983ff1d52017c7524031806e174c02d800306720cec193833500ce00c411d821f05f609f4165822308163a6475e83ff1d4a16ac31f803926a60b747488eb51d1609d4162826317810b2e2058ea084fb) (ReplayFast.packedGroup 6 0x3c1205fc651017d017602e8a3b10e60e5401582c1146a0a041b8848485030d1493080fb140a1944285812105010b0651a830f058109761ae825c858323b42bc8571036606c43a54281836e06c498f405d90e628ec02e825d06ba134212ec1b703620b7c0e082dc84b70bfc129c34721ce1b820e1c50724c903ee8e38398816f05a405b40d59dd2537ca1040bf820a561a05bc6d50726477a058c51f0b1100f6010802b89a22682010c1b70362008418f802b05ba00f40108383070a165c4668299119500f60ae8cba805700841c0897d00420e041c385790b061abc0588165005600f4010836b00ba02fc48e80b712b502fe0108383127902de154834d0d9e15fc2bc85710b06090c3d1883905d64ca2058c02107060e144428299111100ae010838500560e0c4448885111a090c1a4838111220dac1548387118a1b440d281a1116221240b18763289900ae0108383070e00ac4918299128500ae010816507020dac01581a5016202dc69f82a90da21da43b787ab108a505c48c40b7853223fa058c29911f500ae0108383004e1b441c0836b003200ac0d888f7128224944938349055202c41d981a1127204a442a80b71e7602ac084825281630e041c385790b061aba01ec02107060e041c3838506d602c401e89211496257c45f89830386250201ec03d00420e0c1c0838706d61b3c07d8165017e258c491898912860d3412182a90e621da422640bf81f600f4283802107060dac05f88f703422154aa7901c817f03ec05f802107060e140d9825b28420354140827f219d096e07d88450ede34fa07dc0bf007a141c367802107060e041c3838506d606cc0d88885111a2314448888906a214a4154824301f620b4371825b0dfe20fc3d5825d1f15096e31688a081f720ec3ce86ff04fe3eba05fc39b004100f6058803d00ba00841c18381070e0e141b58919146222c44bc893b12ae28b412182a9069a0594368879d0eb640740d0886e8163194401e87191eee00640138021017e00ac1d9812907060e041c3838506d603ec12d8963131223144a189e110fa28441a482a902ca090c9d880b102121d6c765879c84b700ac00c812904b60a64492425b8da20d2412d889b114a2244444884927620aa412190e484b70d24368816504b621a449c89731396090c7ad425b82ca0d2436881b104b6249c4b6885904864ec405881090eb60b04841425b82ca0d2436881b10552070c42a892f2a2e042405882538eb6094c84141c38552059436887ab0ed234fa07dc02107060e1c1c2892311f6221447b891110a23abca8b403d8b0600841c383810af21aba010c021123a06842b886d30afe006401380b70c3a070a010c1b5036e00841ad803c8043247407d839d06b2008412d81b104c21a2a12dc019004e02da07dc1b5036e00f601e833c804300cc8ef8021197603ec0cd859681f7232c14c88cd03362eba010c35906aa06cc0d880fb0042081447640218032008404b8027016e107c0ae815b034a066c1eb8597066e213447888d511ce22041628eb306ee14ac074931281f70b941ac8355067e06c41ce80fb01de003412d81a50336118207dc019004e02dc0d981b7036202542dd81a502b6057416280fb08ce26ea162c1b30362003484d909f211a0b1484342e586b2006401380b706aa0cfc0d981b70362115c172815b02ba16ec0d2819b0b66425c84e90a1211e0b1484445b3836606c4230825b01564494898910d05da2162230c9211232118444242e58afe15c430e42c5858a0b9201ec0190042009c0b380b70079153e0da81b706ae5294a3d833c8a17256c51a865714751346151891c80bb069402e8a3b1342068c4ad82a3053a0a94476834d036606dc0d88cbb02b6247449e8873259225f4260c2ff0526544a242c19d11691106064893c813f027c0af43d7836606dc268430186e20dcc46242fd855247b20b8c5170ab101760d1895b0e2e06740b881a5112a542402e88a11136212400c802b015a522c289842d08b61d843e784410c160bdc4528129021242120b8c021004e1c5c0ce80d712b601740b88019005602e4180812913ae0dc41a0816507ae142c17e88650b6614d4947842d1e1e424c85942fd86e20d0417e8d17054624321ebc8691a2e279a180c57f0ae206ac17b83650c3d0bf60da81b1053f0d941364171834a067442e80190042009c06b8993019602e44c780ad20fd01764ad8717036606c402e8171063e06ac45281a5112a0bfc185889111021a7445584c111320254a624171834a225417f830b112222040db81b305fa056c65d405d92b606940b886970d2a0c0414f805d0bc60bfc1b885bc80bb1c5c34b81a50ae206cc00c81b10ed21d742eb866f00ba550c99f815d07ad05c6242895b003206d40d8802702e20d9458f4171834a06cc0da854f0b9214dc1bf85d310ba24041a580ab02e21d6c8df883b1dd234fc06192bf1251174e2e4834105fe23fc42c80ab02e21d6c8df81d112e105c600c85d702e2041402e45c9935a0bfc4c4430186020c2c4b3454f834a1c5c0d981b705fa056c65d81b30362153c7728e728a9f14642bf85712216187c377448592b61c5c18f81ab06d6069424284690a9e174ca4b89928a9f008401380d7063e15fc2bc81b3003206d40d88637051e2c7c9ff44858e2e0c7c0d58583005617242428519065a)) (q (ReplayFast.packedGroup 6 0xbc20489e31316141423281dc881311e408d851d02ce1b5429f84ff014602c44ef898508b21022345c11b034214741d083a5113a230444b88c71176141411880b10d52223c054889308ca0d041559413087d16ae72493f10b56046c3a584cf0d16291a3a5ce4927e216ac08d89c30d174d4c05840cf8342033c303c9af13c6119434540cf9c920efc08d93f10b5611e40d081670daa14fc92b93dd09360f6c302842f0c0e3fc491b8103065218f414880cf132a0a7449a40cf819e1a0c495463f834218fc4d1852b0d9e141c0b285610ed20e941d387a10fea1d26295850706e254fa3a3c4cd11751d163a28a19099a27fa3a2c4c7097e282a3a1c3a7074a05949dc8f4a8e8322b425f88a68e6f267425f89988c7f065c45b405780ae18fc9fa83ea8e674a7c1f541278a3e11e433e812709451cbe29389f08e5b149c4f5472b868e0aaa381c393229d1bf629384508df3140c28289cc88b311644fa46f586e21a464fa845f0d211b8e21b8a268dbb117c4f846cd8e4a00b224ec3670a3e0b1c0588057093a0f342d383ea88bb26f422e89f0819f0dec067462d874e0e8c1d28643019614d418d862c84030e841d282008d5b22dc35689f08d7b0c2428a90ee8d5b0dfc32140bf905e1d7418480bf0f5d1a8639e8e9e8d23230432189f48d17231c4fc868386e2190a331c5cd05cd190e065868a826f1d5409b40cf819e1a2a320c32d064a0082317c3910041183e1df9452886f10dc0ce88b6886f059432084370c5e115c344803f1322265429a860f019624ac345839106360084331836710bd18be3208683086e11a432144378c821a2423484570c5e032c06489c9126a10dc1c8886706ce0082317c3710d162724317843787420e94a458513086d1a2e1d183a50a6a48bc0c5468994861a0ea3e89f08cc70e9c1d285130f421d6ca4589a28cbf4d9c21f465b9f32245a325c165074e0e9427187710311191e1a394788c8328f432081a30c8e21d41b886cf02ca0e9c1d285150f421e2c3ad8769294e038c0c546478a6a27c2321c1a5135d19060d289a28c7b27c422d89d88c730d1468b40e582ca0e9c1d284e30ee21d940c580e502ed18c63b8928e8c5f068c433462da73e1fa230ec53b0e221562307c535019e0e8c1d2845708a21f6c3b891468beb15049ee45f386aa4a922f1c5e3019a03245cb45e399e2032c5a545d78b9a00d22e9cc03053633522e4d3e3260d065611d81948b7b498c093835f27be099416e4213a2f641e410991648b770e240f4828d06620b322aac2af0aa916e62bc84df0d9916de2b885b3a40e00aa2cbc1c729691626288857c8ac30e941d3878a808b01142b045838a5214ac5d1457f8a9614a42958bbb099a2e8a2bcc37d08be18b441545718a0a15f2140c5c11d8d006600c828087a700641e942fb80320bea24dc01909350ebe00c83ae877300641dc402180320082141c019050502ee00c80ba855b00641564277803209da18ec019063909d600c8274849f0064127423b803208ea10ec01904390cde00c833683af00640eb41598032056204cc019013101de00c807680d7006403540678032019a02dc01900b500fe00c803e8073006401c4037803200da017c019005d15863ab859b24cd00f629c921c803300f41288018881314140ee4403865a13cc38443fd88120ff48d1840320ed153e1039164841745ec8ac820b2269142e38a83a889a3141c1d444c1871e027a242c1cb1fe9119e23c9591097901567bf80550949118671d8eab1621110603a804b0b5a165220fc08307ad0fee044951887d70d9ca7c404380860032177c34105dd0be636b82f887ab0fec1ea43d980063f821ebc00324b106de0db83d8873b146c2dc438786ae1d7a039c36100e50e162cf8560843f0cac10f435989ee2ad21a4c3532a610ce638186ae866f1b4ca4c431d8b9e4c120bec16702f90c0625592f685df0bfc17742eb86be53da172c6d529390b7e19494d4858b167418e429f8b3a375210fc339043d03e62c180f8850314fc1ad870f075e15ba12ec70b035506d62828c168367117c60f41b197fe0a8c5e640b7a9523dfc18840218e1a0faa00cc91d003200840d08a3b036a06c41ab826d01525294305946f10e5006600c80b6813f1b4c5b34023815a51ba00cc019134224740d986bb00461b5471740198032247202ec391067900661528281003228ec43981b104ba256c14f805d0af215c40d981b111da28944be809f0e950a7e1a284c085030d8ca52857f0ae2008430d40278a52511a011c3830a9d008601386d3007a0d9401091df0a9e3b22010c02300420684a84402380460e3c05b4023804e15fc2bc85710b0602dc99488b50502008c14f850513ad0a7e29581b30a961fd48df883b01aa2902011c03d0f1a008a05bc9a1053a24f2011c03d06ca02dc01381b50da606dc764833d072215fc2bc85710b064ca414089a113ae22d414f80228583140c2a5429f888222d2015c34b1d55009e0d180198032009c05c81b50362008414f802a804306d40d8835b04da0082140c46513ad027e34e8697050221cc284895b00ba0d141808bab0582231404f83990ed61da4aa0409f918a2eac1808509068a06c43d387a90f5a46fc3ae882f0fa216dc0c591b116b2152c09580c3020a115c04f42c192b621cc14083012ac6546a140c1b3036e) (q (ReplayFast.packedGroup 6 0x56c11e43a38a6a032c1d643a18192032c676434f9dd24e7407943258842173494b42cba5ae0b2a167d469059e267c15d420184022bf217bc4651c510b3622f85b8852b0a5407180ef2495098e3c88afa84031fb4551414f855e3d1a09bc4d11c8504361b2802081db053c7fa40e58f4e20b41cc86bf0385015e15782cc801f14543ad882d069e3b72003c6e3001e131c07689eb000e030c09b400781da1b8c00784c713d6015c072899d068a169c00385091d1a050c4bb810d075103b62d380ed000d04de371805707460e9409b400f801e28da0eac5cd07cd04de22f87d4821b1c54155400f8b4e001c00780ed87261b8c02b83a3074a453c06189f10dba1f52007c00f0dc6285425f8a06801f1a54007810d147a03b4072870b04ba1a5c3f8833f12de26440d48950821b1b8c09b80570dc614240b183a7074a04343d083190c1a015c37185090895043602b86e30a12122a007c00f13b103b63d687d10f521d743d387dd000e039402b86e30a12058c1d083a707460e940868201147a1c2c060869503aa149425887a10a961cdc09590011fd2529c0768e8d24e63b0a0eac0070e161a5406083930daa0394371805713fe2674a8b91b112a604143388eff06c20b8c2ff83c503aa1272100c7a700ae1b8c2848163074e0e94367872f0f4104363d4875d0f4e015c371850902c60e9c1d2869505ee043436787a1026f1494396410d8f521d74072805713520d1475589de800f001c45b40e5800e066c45b400f80ae1b8c28484650401001e371852b00ae14240b183a7074a003c00386cf06a6138c3cf8765106e1ebc9218a06801f003c3678007800e28f2007c0070dc614ac02b850902c60e9c1d2879f106e039400786510f5e28f2072c05702c61b8c2958509074a0e9c2718765000e0414224943302422582007c0570dc6142429583a5074e058c27187710d12001c252800f062e0d141a583530c9626a44b0812b0aba26148148a1d08f214fc0af85d70979003e02b8163074a0e9c37185090a561e7c41b8007001e182c76e89df00ae058c1d283a70dc61424295879f106e182c76e85610fee001c072400f80ae1b8c284852b074a0e9c0b185610fee1e7c41b8007001e3b744ef80e58bb227d2007c0570dc6142429583a5074e058c271876502ee02a42b087f70a96001c21c89df001e2644072837b126247fc80e890881cb015c37185090a56058c2b087f701ca152a007c05702c60e941d386e30a1214ac2b087f709c61dc43a4400788b2098c23c851b000e169c29f800928ba003c1d786a50605003e29f831f064a1c24a2d849a801314fc23c851b0da61bbc9068679063e0c9424d94590e11001e2a48a430c0e116413184370dc614ac02b85090c5a001c31e854a800f0dc4131848708b212ac02b86e30a12003c00480070fea1fdc3ff91bf0eba1cf48d781752aaa0aac09b810c8c5b1c2c51b460788b2098c28d85a70032268a2d3c549148510de28d854900ae0d141a584370e1e08c44b244378a3608c44a4426380ae098c0c1816f086e069c2a4870f0b4d098e371852b00ae14240b182630ac21fdc303854a84c71b8c29580570a120e841d183191fd24004303854b202a1fdc206875d26a24dc40bb902d1f1a098c31683651f9a1bc2316c6e31226132c48146078dc6181c23289c88b4f181c4fc44598dc6169c30384588aab19c42aa45a78c7e18b451b42f78cde146c02b86e30a121c2c12e82f7063e0cfc0ba8105094a128c2d384ef0e1217fc0eb463f83060ecc02b816f086e069a316c6e3098e27ac303c0570dc614240b1845f0c59152602b86e30a121b4429487430a92015c37183a7074a51543fb819b0ae222722d5c83f1e95152637180570a120e9c1d294550fee15241d489948a931b8c29480570a120e9c1d294550fee152c2a487650b4b03bca5345638cee15722a4c0570dc614240b183a7074a1b4429484e2893b015c32d89d087cf48741f3807d1d19117634c868f006d112602b8163074e0e9435e4403868a04c4298858686071b543848403063e0cdc27f82fb8c024832134c2a9060609a2176c6190ded07c6051802e819f1ca401640578dc621d402b81970dba1ab202bc0570342065c30340578c7e033c51e80570742127417687450e1607c47bb94150e82169433081650a560bec34b845908ba15247f4919312fe158422483771165117622e897506ee190a22ec1650a0618b222cc9eb097e27a2176c49d0d2a065c2d581650a5610dc1d086f908de18f47ea854b0ac21fda02bc0570e8a1c2c24e83a10746462202bc2ed08b2015c7e687330161116622c82ed07420e8c22e918488b30bb421b847085db1a541d183a1093a3f3c37c851f003212ac21b856308b2065c2d5852b06e2192c35486a50d160254a58815d22b645a487982ed07c60c3c4c0468b88de108a341c157016117ee38083ae8b571d1c4534459934e13344cc44098b3e16741f540cf8c7e033c2048459034226a40cb86f5118111661b3825d1485102631f85290b56046c05889d901521022067c63f019e11642d5c1a113520dcc0cb869088b318fc06785290342046c0cb80b1015211642d58529081116ae4c889c908be1a0a22cc4091139033e0678a37098e2852204c3a1074a1414232843f0bf6152a067c5ab032e39241df868b019e04ac0a4813f0296) (ReplayFast.packedGroup 6 0x46fc39a8137086a1be40cb86910a5636ec232854b0fea46fc2268cd70fee20bc6e88de5029a379c9df8317251e37120a6c1670da620a40a646f9832e04dc21a86910df20f7c14e8cf28df304dc94c8495032e10d434883df054a308a348cb790d222de494c8495054a2c9a21ac137032e10d428385050e661d0437c91c88e83049ca3e8e1a8df310d428285030df204dc21a9299092a0a94a9c47338a0a141c36b8127171910d609b9299023210d438ac4790a3a0494931953d01660f4c344815e886b10d439b8732886b04dc38a874b09ae4a6424a84350ae20a946094715826e065c15e87410c961d543a98715169e0b345cd4755a5321254396c2a51641125612391d3092a33443964741832e10d42b88e0a892b071c0469438826f065c09b84950a0e141435e811b1b762e3c69e8e3b06e20e7471c943d0f4e523470e4495826e12546f047359b8a536434e8d6e8afb0a746864495892a04dc1ef8e50892b04dc1a7c197176d05366b794d91b8904de0cb83630e6a0d3c2be85010a0a1d0408d8181026e053469c8529092a3a7a0a6d47d1c3104de2948b8b16a62e041a0830d1d3e0b340a687a7168a189c41d8247282e04dc5b247418afa0d3c39a85050a0615147108d371c463a7c14e87a719ce20ec3a095348ea715c41d48b808d5b0dcca1e94171a2906a61a081a8869f065c1b186ad0a3a046c092839d030202a405986890afa141c2828b8d1c36117c065834f010e057a344c1490d111d46a93882c8d5b15f428285031c3d15f635684d71c2e454c2be474b89ae1d0e14e8cf08d5b1cd40cb87430d5a2e5a3a1cb4b059a2e5a356c45f07521ffc39e86ac8e6b1cd43a187370e9314146da4747830202d605980b48e8b37042668dbc8e87065c1b187431c92147408d83b116d60604282857d01521fdc3e687ef16d91d0e0cb86dc8e830d8c0b38247071210dc3938f77282a1cfe30c86868e6b1ccc39f811b27e20e7432886e3187e14a426b854b1a3e1cd46e1473f8e66472439bc4d71b7d1cd63fb834d27cd1cce0cb8b728d7b140c35e472f856a027a396c0b3005d1c563fb882f158a070c14e860b0ca22c6475d8b3e8df3339c1668e148deb091c13646ef9b6215e466546e388be11946d846dd96de13345ba46d78a0614145c146bd8a0a3892356cb5b06e620ac313834107320a9417f8b2102a213da348c29d16a11a2e14e8b4a8d1304fc017402986c600a217bc5cf075e0e1c17b43a18696345a17bc6730a8a173c17b846f074119ce0cd83ae8b9f03bc1d7871b1cd2173c07783af0c7e1c3c57d8509033632a47388ba7288a0dfcaa745cf81de0ebc387871b0c7e0e6c2e782470062066c3398d4d174a39ac57c8b870eb600ac713467380621c3c38d8afb0a122eac17b854b0fea1fdc3ae86731ee22d5c2db8b848ce738ac0158d508b9f0ebc077870f0e3618fc0cd85ce8cdb133472c45cf9cd22eac17b85cf174e152c3fa91bf089a3dc4680464382fe4f84171463f83420eba1d0c3a101b6438a306c51f0c850bde17b8e68892742b48538493210d0ebe31f80ef1ba638a40d18afb29161d6c8df829d19fa18347388373075d183631783650c19088e0fa822283570d940d541d79aae075a32dd2070ae118fe31f8e68816b02d4017464b8a3e0464338957929a602c231fc63f1ba62bec2848e4307521fdc3ae948b1c51190e316839106ce059c36994930e163ddca0a86610cda022c1118697107a0aeca7e80b08c7f374c0cb8ba71c8638a431ec50507bd18b63858693077118361518ca88c0f1a3413a45cf8a12141456c44d58c32185c01b40ef81de39ba245d4ff093106fe3ff8341037d04b62e786b681df03bc0d2812c84c747ac15d41378712241a097c515025d04b6077819d1ba60d1c5d38371034604b457d412f8a1a3d2a096cba71c86345c71440ef9cd204dc07782630c0e068409681a115f61834283862d1a420bdc721832128962cd424584d5030e0ddc0958f3f025d18b65d3862d1ce1183661682a11951181e0cd813684c733f4100c299195103be7348607026e18340cd803106ae098c10080ef15f6353c73686731d65183630381370336141c1ab82f715f62e9c306862d0a5639c42a58d210fea1fdc73691bf105e0a4c9ec87ed038e32f2316c52b0a0e0dfcaa78eb301de038ca5b460d99fa0a6c6164607834204da2d3c3470ed651e209bc1371ba639a45d3850707be390a2c4c1f9240e162209bc5a70c0e32a40cb8dd3054a39a457d8c2d026e0d1c3fb87ff23c61cf4190835d291e353c6ca876b2a21181e1518dd28b4f33f414e8dd28acf0d2c0bb4561889a46fc3fa852b0a93141422544e38b164ac2245cb350196325a1d7c19d075d0c263e883a8825f361ca258c64825b0bdc0cd848b0a0e2e9c2a58afb0fee0d4c73694490eba20bc37084cd0fda2454184865118a604142ae8c6506ee0774096812f000e1352245c52b09150806283820123c61fdc268854b0a562e4a100c50714b6486c1004263870e066c0d08713174e098c73844b187521d9ca6c44a78a0e152c90187f2893b1d748dd448b8a4e2e4a1d0c3a1094d1166996944c845708aca7444499d5e07e221cc52b0e7e113221bc6d724990f9e3ad948a875f390c9478ba6875b204c1d6401186ba09ca003c00700210eb60038566874f001c39a43a59e7e)))) (q (q (ReplayFast.packedGroup 6 0x96c6c7836d0aae386a12dd1d70cae20dc12d8d7509bf1cec01544559b1a0db417f85571c31114619b85090422350c2288d450a52538c2a5829d054a189c3fa87ff19722fac41d873d02a21ab2228c2111a860cdc3548d1506da0c1c2ab8d34866f15040b48211003a15143b586630f1211e422a845105f71b4c1b2851b09fe078c2e6872705f60cda228c4790a4e078c1e7873927c6030c3c684df0a0e11445868b110d421f6a3c6c3a90fea1fdc41d882f2a362c443f68b0e8e732b7c1d487f50ffe20ec39e951b03522aea22ac78908f2198c3b585270a8205a400e86d50e061aa406184550a3613fc21581e3079e11443ed87390e7a1fe40d483a90a0a2ab222ac545003a1e2435484790cc61dac29382110f1a1ca438180c3018211540f1478d8fb61ce439e87f90352134455c4789842200745788781899a2c1a3b5c01d15cd08463ab82108ecf559c72746bd88be3502108c7670f02142410886bd0ed60ea43fb87ff0eba1cf434e948b2a2e06a46bb476b8a121dac29485b70a961fdc3ae95171c291dae34a8e412a2e1d743d481a90d3a3642108c5090f120ea43fb87ff0eba1cf4a4581a90d3a36043b586950422360a3c4c5092b061a7434a8d9106da0bfc2ab8e1c8f0300743c087878a0a2b6a3c0c01d0ece2b9c1d487ff0e7a06a434e83588ecf3504331850907521fdc3a3c75d0e7f522c69c46f9aa3634f2331c01d154d115631383cf08a916e65aa8b5f0b722cfa14ac509052919661d487890a95002e00e85450016069a312c0c919990b1e72f82708083417407390d080171514238959f0016051402085f508f24eac2e685a30e061a0c8a787270ada0e3c83b85ef0266102c8d14041801637342a2801d0016010416387270c4a1e1c1c785a3229d18961b284e708fe1bcc39f920c8b4705142a0866309790b1e00e800b00820b1c38144c18bde168c11a42c786ca05142a081690d3e1a9435482e709aa12f427384810dee1bac34385ad00ba246c95c4041ab3e151423887290c4a46a432c84cf09963982005d59f0a8a11c402087470d2a05142fa869900160b9ca40813280830074acf804109821a5437c81bb8376369416385b9199113063c086950ece132c3c64435848e1302020c0410d2a567c00e84350df305142a08169048e0e3c8a7809f0df21a745d884bc8df31a64173443597421e7c21a82c6808300749de854508e2150434a8725028a1eac1c7914f01a61ecc25e8481032a1ed402085292afe1be23dacd19009a0dd23d9c69924691eae2a287250eae04cc3cfc4cb053a33d23cdcdb7015a2b223ccc051256904260159433021236ca3cbcdbb1a4e00ac5664787974237a43c382c70a52152c3fb875d053a3364a36802b196d1e4e23284388f1b36cc6e7858915851e066d38abd1a36559c6d647679ba2349c56695671bcd002e00591a307fe102c8c785d720ed1d1e34a87250d7b0d9435e47058a8a00740d346599c1a34b432c8dfc8d071c0c9f186ae8bf70c7c920440f863e09b2181c3412a2e0bfca8a42fd85fe0bf2163cdaf053a3392129c4d50ded06462eb815e80730eec99b8038830346b42a5405d8daa091c02e411786e250f205ac363005e02d408b8180826f0c1c1294127a0ba083c8aa41258a5648b200ec1270d2a007201cc24b04e50076093853f06c6064428f81970d06007423c81251c92046c35486a50bf612f43b38411081e1034058830307b602cc382875701ae487c88485e321be42d4866903f21ba09fc73d401d83220074093874702ce1b5429f851f0ad602cc21881370a8a11bc1b182c70d521a9424d86eb103a00e420484210e0a373404f82470f011e2e26a91dc8d07052409f80b50d051d1e2b5869f0d4a126c26a83eb0b5a1e2a00ec191024e147c3a38149003a4a6408c853f06c61a7c35285fb09aa0ab4125860909ea057c25e83d327551e2e34f86a509aa09c22b5c6170ad60faa302c60514b91d6634f86a509aa0ab43ac94688323049c29f8363032214740928e4902364fc43b383bd030202cc34493dd259a0f6c3a347898a5646d42668b908f0f133c265829d19ed1e0614e8783099a33d20c8c127032e151439486a90a7e1b541b18167032211bc3c08247072250bc3198635067a126c3c480fd0dd6007c24084bd246a1e1c24285eb012a548a3c4c1270a7e1aa40cb878103224a6424a8787854a30cc2668c268f03151423781910e52036c3c087858bc6438a0c8c6dd0e8a032c22f852b0a8a1ca4711846f0752438c3fa8191237e484438494d90c4e114c6b14783853a34223c0c4650ef11dee83b80db01ce438a3bcc29d19d11dde0e580368eeb1944129414d8a3e1a640a683b88ee70aec2ba93488ecf1d9c724474786c6046494c87468ee3182401b4767a7da4fc23acc331201108ae11582128eaf117c2328e168eab438c8d391991af2458a3a9ccf5099a3422099c0dd0266469a3a5c6c305c10fde053842f08b90f56a1f83d507ee46123a0c061014d053634786c3029906561c781948e6b117c72846bd8d7a49aa399c68f09a91c561d48dc48df315c41d48e168d7b186430b845c8d231a7437545f9a5f64e3c2fc44358266538a0a6c4d507d504de01284812751049e09b8435029a141c28286bd024e38ea0a6c1372532046438a8197026e10d4348852b0df236ec232854b0fea) (ReplayFast.packedGroup 6 0xa4e0058039000203d412d83570706119c00f80c3033600c412387190d2a301460d95730a961fdc92785f905261bac19e429382da13e42798135097a306c0958689030e01445928293149d119e1238b95012e012ca61401f8d3a043c1c18031048e1a54a51814902be1c1c00f84f308cd096e2a2847100161a5401c871901ea066c12d441398362c8421c8bde84b71b1cacf82dd0d3a50a426e80430096431497280970b1605240ae825b0d8601e420942dd95be2c8421c8a6917c62f942c48bda81eb0004005803905ba03d409fc3830062091c38c8357027e162c95a80172aca0b4414185e903d2182c30d80330af60aec749413f8706091c1ab91ff026a1bd4134861b067a15ec2ff81510d760aec9c8822d027e057a07ac2471e3a043c1c1803100021c641ab85790b0617a489680f51fe9160eab292b30172557c19e45798706091c1ab91ff04d203d607a861a87c7178c86890b507c64332249d0b901c64232226d3a704e10ff60e3936123a50b76363800b298e151401c847307fa0b740ae869d0d865374a5a42dd80160e6c2a2800b007211cc1fe808d06ae057422681c728020b7415792c2889b002c01c854508e60ff41ab815d2aca0f1c0cd959f00021c6434a844d2566556401282490d220cf2226c6c304b6104e67a84cb092633640568a9087fb08f4075858b0d3a4b0a131d27708250836106905480bf16b422e401f87060d5c960810f003e47ac8f48e9300bd007e1c1824729464b0400f8262879f083482c426984e616a4136425b8eae082421c82118a0e14147194209972e0b345db41bb88fe2ec4a3480368323119467440398342002a00ec5830a961fd48df844d173d004620583ff20cd002e00e8545034e096c3718011001608443f885450a8211bc0c8814504124f7401c82691da203748b181bb234d084612d821104fd0ede1fe9077231e17bc2e183b684ff37742668dca842309fc108800a85e70d4c179427f80161a3c008827f06231a641e7427f803a096c34a827f1bc1084600e85450422069a008c3110021137e2a08145032900462a2872700161c9433886d300221c142a0838f27ae05149d0819486231a5400885450e52007400582470a8a069c38184df22950bce179883e84ff1b8c9de85290dde152c3fa87f70eba1f3413f8579158207e46e1427f999a333c54780271995094628d8230837709fc669401b803618945b6401b819603345a040118a8a004400e800b0036151400e800b0e4e069c38187290e4e168c34f86a509ce0c4426a824b05590046005801d0a8a4a640d381450a820d74347869503221c9433881bb08de1a6436384d504a2453ca6680108377096c0058545003a1a5437181a7032206ea26fc61708ab186424d4451885e2072215c24b006d0f3e26a8efe807300742a2800b034e1c0c0a2854108f212f42e6819106ba0f3c48d801b256a00e406043cf85ce1c0a1b7c5cd0b82109a19bc09302bd0c462d184e709ea1c0435284d50c120ab200dc1a7028a4a642a08ec906ba1ad4394872728821c0c34f86a509aa246c95a80110dd219ec3ac801b05a64032008c91b188e139c25e83db00c20042128c6c30652543c3a593792a5508261c7846f1d2e4f5c2a0816908f2121c1288729028a453c2fa819501a6168c2e6826903a60efc049938107d200348c782091f390c0e14e82a517bd09a6a308095275506460908311028a06442fa425b803a15140d3826904b50beea458ce884b7096c28482fb07521fdc3ae948b0ef10bee3a182698422002a12dc01d0a8a069c005801d037a08461c78247253205148a7823b023a2ff40af41e383c6133452c844d1529078e54d844d14c106f614e8a988213119456d40d995c61334574400b803a002c06c81091b7e06f428483a90fea1fdc8df875d00562dac26b94d91b761aa46b141bd88be294c06582110a0a2afa084c10908f20364005801d02d2150412d845f0a4e06f4284834b07521fd43fb883b0eba20bc015943302ee04140f183cf0b9a09a43cd91d71b721b4c28d84ff094610ac33387d501861a0a134c69d0d2a358c9da879684b7002c6df421189ae049456683770d522aaa084c00b01b236fc0de850907521fdc3ae8108837b00740058ac681b3002c69140278a12058c2938eab015a10b45398319037a1fba005c757003a15140d38211066e142400583a90fea1fdc3ff883b0eba1cf4a45825b004e09a406c8e3484d3546c71c4027866e142400583a90ffe1cf410887f510761fdc3ae948b004e096c0d48479294e02a441786a91afe475ca1e81e31b020dbc2e6869f06ca1e2c674425b9a76126468986a90df1009e19b850900160ea43fb875d29161ffc39e8211004e545c12d8e251d3e388212dc50907521ffc39e81a90fee1d74a8b86a91b25009e19b850900160ea43fb875d291608446ac84cd1a6d002e19b854102d208442a284510016009c23c82fb0a12096c06c8e5723ae20dc26f8e1c84b7394c72a85891c31009e284802701b2133472040d98a523c2474f40278a1238fc72a80272a2d002e2a081690016007436a870304b60d9413484790a3613fc05281e30b9a0f6c34f80d901321354a2983bf01724772134c451066e0844354830304d213346c24269861a0db413485571c290c0e71f83031b19096e22883370a1208443548455061a)) (q (ReplayFast.packedGroup 6 0x7c0d9804901ba056c0ae804f011e024c1cd83e906ae049caac92b3004a0924051833d008a17042f886a9053e1baa022c53f0daa06cc25591a10d52450c37582bd05a61ec4266800d0102011492b915d21ea444c8b58063231501860d98060824f13340ad815d011e024c29f870f184e4f7420b84110d3e4684a2984e9024e4a64094c74107a5049e9d282c681bb007400f80dd01d615143ab8041024e089c02981fd0b8a4d342c581fb081203f6354871e81bb002c00e801f036601040cd81b500921b0435f805325fa167c83a80e721c102e69bc83c122064ae2027c00b298e0c54027800b003a066c00f81a1017217dcacf808681733014536850900c3018421c8b20809f002cacf801d003e17dc387819b009e021e2f190dd044e4342027cc1b009e133c024406197ba2f9426b8b1480a741cc07390dc809f2f6421c8b1a80932f8421c8b22803b002ca63801c806711fc357401d803a013c28d803308f2012404a815d0942128c33c83c88093013402484a0809f00cc00e801f0a8a1c7c29f809502b64eac9ee403997360b345de4033803a002c00f854500720e6c1ab80530d521c7c237851b0d520d5c075814b009e4acc06e80330342057c08980b900c2028c21b836f0a36135437b860900b5014e000847301d61aa438f851b009e4acc28d86a30d56135409f86f705ea092c02d404f88f2014c02784a080730074005801f0a8a021c09a839b06ae11bc07592b300721b4c387851b01fa05ec9aa858b0252009412481c704d60cf49c286f681fb146c23c84a3094203f421385e52a9903f6884933b047900e623c871f0daa14fc01c823d046a17ac0e38265067a35a407e93dd2676507425240878016007c2a28473010e03aa09ac013039204a200ec01d026715142374129847e08d42f292248207071c32140878342162c00082150aea17040d0839b06ae559411f8ff9256602e413280251b1100ce1ed81ef0109007600e80950eae0074005801f0a8a03ac05480330342066c5d086590fea1fdc8df875d03c605dc0b98317069604140af812b096a12e40a59109046a4fec168800302661c3c2dc852b031100ce211842700a617ac1e6401d8016007c1ab854500660074043804725660e6c1ab81610166092405184370d521aac38f80dd09aa4ae43048776810f151435486a30d561c7c26a827104e6072c215401d80660234019800100160e6c00f8357003a011c0b092b3004a09240ae833d25861bac0e3864328020a7c90782e2803b002c019959f095600740cd815b02ba124c96185b104060f8a00ec00b026a007c10680332b3e0e6c1ab9225010e0f1c0d0819b02b605745d0810301020b141fe85ef0376468425e820b0a7e007467b410384e209cc0e381cb066201840dd8102810f0724043929d04e100ce000800b003e0d5c0758213042e04a4305826b04ce00cc17a8234842f085496185c104790856912813e842706842c5420d803e4bec9d58821027d05860d09558827f130411e412986ae06840a5815f009e4d5495c8025038e04a2099c52101724acc9af40398a7e4b0c88482b6803f002c1ab801f0ebe00e202fd1ff0f3209ba01cc00b0072007c1ab839f06561a5406e86991aae0ee427482170cc21bb43b84039803e002c1ab9547007215141cf819b0652017c683813f026650a412d81610eae11bc109812682c31b2c26e820501264b82099c3570336036caa385ed012a11bc099413f803e002c1ab839f0652151401c805f1a0e066caa384712b3e04fca14825b024e058436592e9040904fe23880db027e0834046815b02ba134c3be8078841b11c43bd413faaca0fec1e4813302b605749d58078826703ac11e858b2585017e005801f06ae00e40cd80db0d2a03741cf832f065a0cac194954702660884a14825b07d215143ab846f0a42049c0ad815d0126023ca12802f00be179c20b845d07ee10bc304855f027d017e021821508a2017a099c00b003e00e40cd86952b3e15142388293099604ca093c127044a083210ac2150d9508862f685970d96098c2d694b4842f1ccc37842158842081c213421389a6056c0ae8079082e058202fc05f0d95082e105848d091e057487d420ba31a057424890f482c31a640b04207809a55b2079c20b01e60854110912683b7084c1159063042e456209fc00d22f2458c103875481e7153c8a84087839208da00fc00b0072007c04380f307ae00c41238357027e138c8ff81db04d904fe1eb85ed027e0254001823e87af043c96085cb070600c412387190d2a0d5c2bc858b23d647a431b81c50db23ea4137805107ae165478e858285bb03cc06d40f5976a3b7452f40f38336002a043c44d01ea007c005871900721a542a28adf0eae066c16e84130a961fe43a686c708de1a74a14819b010e1c641ab8205086605740ad84b308ce02a42f180f28967108492393791e264f72233c411096e000c36184b3094a148427f8467049618041394467886211741248268889b002c07a871903361a7412d94290d8e1372104c20916950f0602983c10899104e294852b176d0b760d982dc85272b7c00e8cf484b706cc20940f5803e15142f68095047a01ec34e910880f711bc213401f8d3a002c01c800101ea096c1ab838308ce007c0cd8031048e1a54149924f09f201ec3b991f3067913e635d93af09b9) (q (ReplayFast.packedGroup 6 0x21c5a58cd3021e12fc67a81210cee132434b8cc3068e14ac09883f90171102608e815e88072a7ca418a8c87f30c145ef43b580c6151404383b5034e088433b81210992192c66a82a517c50ed60319253010e002c110864b19f10b3e33b92c7056651cc7a9835f04ba53bc04586b6844308841678063076a2d341aa81a11536100c622810f0a56141c1fc854b08ca33aa201c52b041633aa1fec4bf021d0fe63fa87f7237e3d1c81482af19890ed61cd82cf044206846218a99076a33a2032c06324a5001e032800702e90f8e0878086859f342c68484c70ea609442e787f083e314fc36a84792532059c28e9263187a002ca1184ff077e07c2110c3f91a12131c67e40c78ca20882031c0c700c6066c66940c7818e018c0cd8d228577193c15d424b8daa05a493f824b059d0eeea258d44818f066c2018063018e0f8a081c7f102420d7408140c787fa0ebc26383bb018e37721ddc409032e0ff41d785250a8a0eec3718ac70a12152c20887f687770d7439483ba8823048433b93c90992174a204c3fd075e131c6ee83fd075e065c06392bd0a4a12fc5618dbd1b9e117c9e4956a8807066c04343fd83360fe6005808687ef073c9e643bb872605a406083bb0b8e092c16543e59f2a35aa1f1c06303360b346f043db899a35b21ebc4bf1c790f3e25f84c715e50f1e0c6907c859b0b346df43c58a52149c5764069814e09da031c29d00c601a408783c1898e34221d3d44729150e6e263810e870b141c2848aa8870314242828adc86df0a8c65041e38a52078a19dc5090a062bca031c06900c60a7465f864b043a031c0c8809f198e3c846864063853a018c65f42f38eba1692031c063043a065c005810f05e64dd41528bdf280213142f68ce085e70d741ca85451a162a64686872519860cbc7ca82f319e90cbe33b8d072af61b2c159950c865b117c72740c78726031a00bc69f070a397c1024013802e004c0aa426f81821b1c3944011865a0044137432d87f210142039068865741cc1f9906c86471ac4aa685cd0be90ad615a811327d10c561578311a8d64bf217bc3612af216d20b9c02f013205ca168c42d05a10bb638582ec85eb044408e802e82731c2c77f861702710bb631684e5285e18cc09c420d88f208320d7c68f062105861838160835b06b40d7879c83a7074c01742dd86e6110ca0342d18a5a50da010c36100410ade934842d0a6a0ada163cc510c8d0b161a9841a856f189c1f241c1838e474c1fe81c102fd0a7ea7f8e9e85270bfc0b042738f62542a137d18b080241ca135c3650c32121207bc24707121cba003c0f7000d09a632b830d0189099e0b3836300b909960558c6084c70934017425b98de3e6455e4253852e2cda124c3171d5508de8148c5c846b1e842168c72818f0d7436a870b0ce23bfc6ab8617018d07f612681fc843b0abc1c5816906ba51a410e423186620c8c170422d9a920ecc6ac422ba9661fd2110c1c707fa1a04171421da8ce056210dc5250a4e391210bc21d06765302072c34706e6113c07242158e321662109d4451919083e649944b1c39083628d945d0011082e23284a683fb0e2495241f3815e29e2051c0a3159907be31394ba83c7149c64f41d782c61d8ca2241cb9c02545c69841bb95be0ecc5d0408f8a0a023a0bdc0af28ad05de55d8f9918d905ce28d860e827f149c09f416186ee100a09fc5050bb1021e034808682731c2c0eb4135866216f2099c3810be504a61168440824f1c5c21d410f80160bda07ec2471e3903ee36284da81bb3c6c20f40c78e160f12062c34501f502e61b8858681473e6463f409f8a121414549408f894e1fcc30884e11069021e669829918f1020656f854a80d30a74031c2a3188501463fb882f00a101860309159041e418a030c225079d017e02683cc80a34f9424e404fa18a3d5c137401d8452086c8a8400b809e002c00e8386809f002c0cd801d008b036c2a2846f008901268d390af25ba468a022c7570f09007e06380c5074d0076005801d0706091c00f83570a8a52fc02481a1086e1aac027804509aa03f2027c049003a002c08781f325820d5ca5f8247070610dc09c8f1d0d56007c2a2804f0c6e1c7c8f4861704de01442ca404f8d520126005801d03420184022805f297e00c40cd8383048e007c1ab85450e3e027c37384e308de1d5c6cc924f04da0aec8f586bb1f064684027804880c3007400592c100be0684a5f80310706091c00f83570a8a1c7c04f91eb057635ec09c405f8016068400e94bf0062066c12383570e1e017402f804509c6493c13493a30575017e005801d0e024b02027ce311cfe2ecc28284d68093386472a8b990a0a3c8a022c24706ae017a00ec1330039010e23c84fc803b0b7400e40258b3a548200ec045003a117c034401d81ba056c00581a1009e024c0cd80450736007400f83570a8a0184aac92b30492009438f8049013e193402184e709ca12f2021c0430b824474129402581ba002c0d08545003e0074027804500c25564124802501264acc0ad819b07360d5c36a853f0e1e0cf402493dd0d521a9437580b908420a7c2f8406182b6066c1ab806100c61c7c02484bd09ca010c2e0911d05da17c2021c0430842491c118937880c714fc02484bc80c3023c04984f5090204a2024c417010d011600e800b033606840da80610daa) (ReplayFast.packedGroup 6 0x19ec171405f8a8a066c02480852536034417a805f028a1aa425683370d4a0244026804b275652c40f380790ca203ec9de846b040a1ca43da80f280bf0124042929b01a20bd402f825701224ab413b823b0952120c90786b30462524202fc049010a4a6c06882f500d24ab49cc82e302fe191402f4069833601242a282af00d102160cb804901fe023404280a31d1a04ec0a0811d1d1a055c1b092ad29ae04a4096940b08a201da096c14102760e3c0b48277063a0934165412986c217040db847e823b3a341b0838f04c619ec334827527a5044625f8dfe81ff15140cd8049011a021495680a31d1a055c07f81110e52030413a866b281608c4a928277017a029a088c20301463a340ab81410a8a023404292ad071e05a4907940b05c608c439480c1220204441ec828a8223151408893112b3e11c48d1918f233224b483b4111a6f2109207fc04901463a340ab8085011a4ab41c791210d4e08c43228275051d03ce5f88c0f181a04dc5fd40a381a2034c17a8ece811b0abc0a186df1d1a3b3c06882f480d3050c96482870e52030202fd4910d65015615782e48093065c02a806903361514079815d0092132c0348055055e523c0cd80f3009202dc34e94ed067e19441d784bf277a13043fb882f0dc2398a024c2af291e05740a192c903ea1514391804905c6012c9cc84ad0e9d01260ae82af02864b240fa81690a8a04a432292ed0b9212b419b82e7050e011c026807901f611c4acf87b50091015602a806903361514079815d012212b435884cb033601a40798055012a024425686b1011a0f841d7854508d6194433a867700be12dc1ba84bf097102160a284090959015602a80a3010a1104079c0bd01fe133a042c0550146066c05b80690cea19940428207273203fc0888547075e04b40798c050789044656f854704360ebc096832501e6115c0f9854a81ff066c03484b6810b02f426780550cca19d4051821b03360ebc0348adf071e05a436480ff022204740ab82d905aa0b6c11d81951d2613c401b833d049a0bd404281f707ba54140f98c050a9503fe02a86750a8a01a405b80a30a420e3c0b48ecf02be0be40c780ff096a0e3c0b482d705a60764749936e81471ae41c78545095605148a78433095a034c08e8ecf066e0134025846b0d86567c8c7800d21fa166c8fd87b507fe1df48d140558336028c02a84ad04bd015608e82e3009601540af81450451028e2598069071e04743588541028a453c19b85a308f24a1c05144cf8a8a27ba265c2e31ee61c94365444182ba0b8c025844103b107ce3fb875d0fea20ec0f98bd31f2a2f0a260c3a91b7a0a8c64a44b99c122b3c89d8c82896f151439244b582fe1a9a259c6b1095b4a6426f44a9a8fe09dc017808d28c10f1e28385091619097e1148121270d079e08e815f066e441c17140a3866e0b9c01940698da60d8403482af02861b7c82692c9049a07d417a847e80d31d5c05e81e70ce212a4a05819b08660ebc1b084bf014651fc78981211a0e0f1c0ca9525066201a2051c5251742152c3fa87f710761d7412f8f9501463894a458af68953066c2548227844e1b8a254c1e7016e066c3388433075e0f1625f85251742152c3fa87f710761d7412f8f95078a30aa219c541028a4a640ca811d2a3e0b8a1e2c2a50147028c6dd425f9aee2abca458d6684530ebc6e384c7097e0a8c651422788ca117c1518c86844b089482e822922e90896113822520e5095663a84cd18f507cea2682a314d5079e0f386b0810b057404282f483cf15040a29299032a04740f3809102bd079e0cd8541253205140ca811d071e151439387f106c21b4c0b4875708de02f45d09015202642bc25492d7067a0a9c25683c50866152c0f381f30fea10ec1bc825504be1e72256d39324320992254c33129d6057a132c0ad04c9129e634944b1b19127653294451679105e1aa8416810b07dc042421f8d4a0e44380869f043d0c4638082df0621086e294821a878f0f1c11d44918cea1242249c70b1dfd1246361827501811236389844c890b44642569198843f087c987401d803a18ea131d4a304c60cc4a7d426384c6528a1fbc33107ee087a240c331056609d4146447f871e05a4749807705c111ce0f685e50479119e89584a9051d11460f691c2806700cc25e444d86aa1d7a221cb0b196a512c72844418ada15a435b43e38e1e1fc2100c10f04420f8c100443b950e133454043e3844210ec2b083e288770884031800b05322cda219cad7099a2b72210cb0b0b1a2b9a1f1c42107c608840d0843315be09445d04433801610ae29593d908721da4084875d0425108e73e84cd1cc51086110806300160a64597441f9676298ca258b9a88372ecc2668b9e88274f2441f44119936133464a405186ba0142201c5070a12298a1fccb39099a2cca1dacb07099a0944578425b84b6368a129c25316e5088665f81af8442018c1da8411169634340d7841306aa043c1fc8403082f053c2d54403a906330a1fcc10f06aa12fc0d08403152a0abc68341af87f214240d78b4b032255720d7c4131a1e1c641d981af19f612fc68043f988260ff40d083f888272d2c2098c430a560644a24441383422a62208c3b504420c4e389831287f32a741d98a94876b0ed4110808707f20ff41ae86db00161514392832f19e90fe60318221076a))))) (q (q (q (ReplayFast.packedGroup 6 0x106c079c12d15e204b4079811d8a060472096c0f30a1214aca2294490eb611947b88e3480ff0e2403f40f3806601242a280f3034d04461c8870b0ce23f6424984e50e124c0436540f38e1e113206fc23718ed03660e6802e81af46fc08883588067037c9de80f30066036409a80d701de0e0c03f812c81b3036407981258092151438f844d034d03660798125079e03bc35480df277a0364030837706b104960798125084505262668e7c824b512c89d8e4d0caa38f2079c0df277a03cc0928a81097e2a0c34a8a8b0277135c53f41258a560a54092869501de12fc63a8ca506aa08bc64a854b00c21fdc1bb814f18c5049665a84d7193103ce07981250d2a03bc094c4bf15e1049606f80f3277a047658580ff89ae2b9a07dc2a3159503cea2580f30d2a0f5c07740f381be4ef4a22875b10763d2c22140df8092297c0248125011b512c5cb407f83d242aa009c01300fe023409094ef0cfa4f6c171408d802601fc369836101f60124046801300fe1b4c1b080fb01fe037c19d81550259037e009807f0da60d8407d80ff01be0ed42668ca10a12052206fc0df01e604741e78afc823b51343ad91bf1cda40a46cf40f3826a32aa06fc4c70cd9035e12a82950875023608c80b127120ca419880d680ff004c024803301be01fa034cc7d0a0e01a203fc033024201fc08e852b011a03cc9c38651025214ac09d8adf15d612c455c413ba89651242328e1a8253141c1059575227620dc3e883a915a9047603f8033024201249c386510806107caba913b106e0c2452b407f806601fc04680f3025204849c38651023904a628385091511047608e8c9d096231aa08ec11d14fe1ebc41b8c870e7607e208ec06107520ddc09487f680ff01242018a51167601fc02ac7f707522cc2019c0330026012409d811d02ba068495e805506ee01843a2415d83421b7209dc0ff011a03cc09d93bd029213340aace4d00c2512c1bb8ab6829338f4030944b06ee2aba09dd3bd025b04b41bb813780c2104209ac4bf098e328a096cc63099a31a2079c35501e6004a07fc04907f20a8407f41298eba29e41328eb2824b012459b407f8eba01fc759411d82320d7c15794ea8223536457340fb855e0214a75401f803e0912079c2af29d9037e93182eb026a0abc19480d7a9722e54958403380660a9406b8c1b07bd035e15282a31791024615281b4811b01249294033872a00ca03fc17b14aa2cba03bcaab28963592034cc5d096231ca030c45f0196049202ac3db1acd00ce0248b12803b04c405c40138092151402a80130232069c1c1839f0a8a0124009808d0da60154042815700d201dc00e8033152e1372019d347218207dc01993932a9a13941599334803b15140248013023202343698055010a048403b80fb0b9d004e034808d00ee15140af8013034202c428f872705d60bdc03082af0bbe01fc00e40138a8a01240d3815f0092151402a808d00d20244009814900ee04b4a728467251a035a048c3830da60abc36f93f924520c54a42866909ba037c1114069811a1b4c2a2804900aa01dc0488121010a03fc0da81b30afe1fd48df883b1e9601a2048c08d00ee057c024809101e6094409580ff036a06cc2bf81dd0fea2fe48df94f081ff2c742668b2281e7151402480fe8123057c2a28055055e1b7c039922902963dfc18a80f30b9a4872046c5450092015403b80910706023207dce67173a0f3c2639483094d035e1c18d9901ae4cac0ec824d05be52f410c4091812203ea00ed3490b8a007207fc0550027004c9958329056204da048c5450092015404883890a8a01dc04640f3884a3022048c2af0a8a012402a81a702324f7c6ed4085855e1b7c03c82f480ef01242a280850c460e440d381190162147c1758331056601da042c04901fe06840428121022203cc2a2805507220e7c08e86a501224d1c18884dc812303fc02481a1010a04841c8854500aa0e7c08e86a502220c44048411d81de045625f84c71cc1024604892eb0431044653a81b3184e1334088408582be03fc0798545009201541c8811d010a045409b86a5029204a49a494e509b904de009815526564a0c03f923c810b03cc07f811d0a8a012402a8391010a04b626e821901224d1c975411d83421514024805514ea06cc08884cd184e131c077811d02530e4410f839e823b19fca72846f234104468da9449179d03fe07980fb8092151439481a70232057ca73812b01f644840ed40fb8366306c27b81dd162503ce2a2804900aa1b5415786df00f20bd49fc9485271203cc33480b104ea069c2b784f303fd03ce2a28049055e1b7c02a86d500f20bd4a42922927f203cc33580d704ea0e4436a80df04460a3a079c3150d520abc36f86d500f20bd49148f7f27f24a1c90e84250122302203bc9070c6a18cc13a807725aa0ab2051c1771b0502462a2959f08e20892046c71f073d0216a7285f1269a15d42408dd880f305b40fe4069964e2fe4a6c8c2280ab0d7c7924049871e012402a869700be01a406880d305ea0b8c11880791ee61b2c34987010b020a3203cc0550092028c034c05f0d2e0e3c746814102ae08c4a5194a10c0e0a4202fc665092101560cb8049010a4a6c0cd854528ea034402f82f506c201540348095012212b425483af098e1314088406986c2034494d838f183a53ac13e84810096) (ReplayFast.packedGroup 6 0x12fc1d74049802601243ae87f70a06066c38a407b806e01ec281801300921d743fb83a90546327a03dc07302ba545a039c0130546315a032c0130776316a024d5171e76316a01cc50b035100de0cd8033958e0a8c542402f9f2a46dc0d44013857a004c0318033006e00bc280850700723f6459d840303420a8c5bb4039805e140c28485070a0200dc01982bd0026018c0d78039042a019452f82cf0091019652882cf1665012614b8b6e805f0af4009802f006e018c032402f86aa00cc6908355057a004c0d7802f048600dc0198063009201cc0d08d07176a297c15386cf06a22edc1be81d680e70af40098201097e00dc0318b9e80cb094c0d7402f805e00de03d8073057a00dc032803300260804255807f057a08040d7829702ed01ee03982bd0026080401b8065006612ac0d7807b00ff3d4c06f407b853a04b2039c1a1006f00dc01980730d2e01cc03282bd002600cc100807b098a12fc2a28725194219dc05b933f190901ee1578065057a00cc009820109560d5468384bf029e329420b8a8080e701cc15e801300c615140d38313006501ce15e8013040232d4a418c6680cb00cc15e8013040212ac0d7806502320684a49855505320a74088406987ca2b32032c2bd00260194024c2bd0066004c10084ab042a13b427287190a9a19c436986cb01124c042b7808b0c3e15ec30181330d6d00ce15e801300c600cc0b6820080670af40098201098e00cc0d7829d1bb900ce01982bd002608040d781a1098e0f1c1bd8069009201845744069898e0f1c3c98c8e80670af400981af053200cc15e8013040212ac0d7829d00d100ce15e803300e619f400981af06f604841008525098e4e1c06a81890ed21d7415e81a1002608040d981b4809311649cd4033806600de15e8013053206ba019c2bd002604d4100402f857a004c0318b3680270124009802f02460552009c0490a8a05bc74480490066004c33b8121005e00dc2ae8b72806f05bc01b8545009200cc00980b1016e01ec07785250a1200bc5b9848d01b21fd43fb883b0eba05fc7ca849c806f15140248033002602c405b807b01de14940178121165a158c24680d9165608ac5db401380260a8c01b4013806e0e5400980a3075d004e0248033005e00dc0db81ad002601fc1518b3b14a2479c59585070eea4fc20dbc013006e00bc0198121009219f43f88f43283e08c40d681cf05660ca41ca85450e4e09d452f890724c506b601b83950092495201bc049005e00dc0aacb730342297a01bc037005e01240aa80ef02db131c5d940a3805e01240514155806e00bc01980490fe2173c29280a30b265122051c4c7167100de0198251002600bc024854516e6113401b871e800f1d748df86cf02ca062c0d6800680d331ec2638c76805f00cc051802f00d206847a9947301bf14ac3ab80df0a96141c6ef82a31965037e31f87f5237e063a034c545009200bc2958069034e03663ab81bb0a9501a602485451d1200cc01780b70cee0484034869700ae15746f0406981461514019802f016e01ec07787f5237e40a43fb812102fe037c246806918d901ee09085850bda02540af84bb00f5035609594f5060101a61c18355107646fc5c380d503da05b2017c0a30066036403482a30066028c06c8069005e20b40aa863f036b131c6584155a7e219440e18cb280d30684034863f024b131c6ee4069a4c6068428e812108f230fca9e81f102a900be8df80330242004c06c802f00d246bc09581250c7e063e81484f6824b498c28e812108f2057c04a953c80d300cc090801301b200bc0d080a300d100be1af802f000648a206cc013014600cc09080490a8a04940c788df0e3e1ca41aa803701de06d49148079055e351c36f80d8836b131c6cf90290ed21d740d9d44d160d063e024818e824b004c05180330092151465884c701de069c09280378c4200da0c7c44d24a505fe3ae944d06b10496051812482f731f453d81f918e100de09083550d4a05b401b941f05c254940e782b304ea1dc201bc3910cfe19ac13a8037051a4edc30481eb246d05b61fb866b0461028e0198f430cfa048411880a324c60ca4a7787f10092320448340a3806601242a280a301630ecc0d340a3806614ac024854502da3a2401982510fe2173c3fa91bf20521fdc3ae80b10cfa04841188f43065201cc05183e300ed028e5c380a2816300cc12887f10b9e14ac05887f502db09443f885cf026f1d5c26383810a9502c60198f43065219f4090823104a201cc8df80df20520f8c5c38c6c80670124058803302470a8c59b402f86be0abc6a380790dbe048c0174033816200cc02480f383422dca058c16d054600cc058863f097e3282058c16d054600cc09b80b10d2a14ac0798cb51ee21fd43ab854a82db00cc09b816d03421a5431f8177897e372a0b6c137006602c40d092bd02ab1cdc6f040b18232147c05886710832156cabc823106520acc2d4949b038904de0b683710546055409b416d8066068413f41558a06141464440f38a0e140c6524033809203cc59b80f300662a120a7cca7097e32b2096cc75097e31da019c033025a03cc0a7829518f104b60798cb1099a3282088d55118fd03ce02480f314be01240798033025a04440aa8bb717123e640aec44f0eb50556079804916e600cc096814f87061c64309412d8092)) (q (ReplayFast.packedGroup 6 0x68403e8b0b00aa141c573806106ee1a5c1ac407d80660684024807d0a0e03fa03ec033009601560d083b31611012e02580551941007e8df816506fe3ba400f879c80f71194a2340778b6e321a039ca8b0116022202ac05500961334658405580e6012c02a8695097e32a202ac04b00aa01ec65a80770a06135c29595170eba1fdc03e40778a0604ea02ac04b0066068400680131652140c52895170eba0152025c0330342012a039c1a10065012e0258af1289638f2025c033034201cc0258077010e559c0a4408780961e0203bc01300ed012e039804b0d2a12fc077404b80e6012c043944b0ecd021e08e80868097004c0254087802600340398b5b001a297cab38bb480e700cc0d08073099a2c1ca258e4c80ef13346ac40738a0600cc0d0804900e601dc232842b032101de295843928922a62039c0330e32552a025caa728963502024c033034200340468a5e8067012463c80770092012c043803300e614142958ddd098e0ebc72483b1015e11942a587f70f9a1fbc6df408780ee012413f40778092012c0068013010e31c45968c490a0a059429584650a961fd43fb882f00ee31f4367834d1f0e1b8463a86510d0a11d411a4087809201cc04386e3015e023a043c0770092377a03fc5250a562dc203bc00d009201cc025807f16e6510c28284650a9601dc3fa407f8c1a021a03bc049014500ce024803280e736d4024c0b7009201fc29582a30a0a01dc039844b068214141b8852b0fea1ffc8df873d235e062ca1e94790256030c634830b0f262f3ca998c4480ef141403f82a3016101ce282852b03521eb43e8844a80930a8c03f801300e60d0c03b80d106e214ac2a487f50ffe46fc39e91af031606a4a3c812b0186319c1858049010d034628280b1802602c203bcc910a0e0f7c6434073816e01cc03f852b0a921ffc39e81a90fea20ec03f82a30096021c3068076816f0a8c64640b187be313a055c36704b9028e8df8de103a236fa03fc2a3001a2cda03ec22f0582325203bc2a5010e2f3465a805b18cd01be26383ae80cb04f415a405ba842189c2dd404d88ca0192025c00d24a5010e3ad882d069100de0a3815e806700345b9401d8a121e1a00bc2ff003900360cd8087032e012c069803701a2026400680bd0066004c2a2846f0eae1884021869508f21ca42d1869f018242bc8d2828704ea0ef40c98261094a10f404a8017178d010e3ab854508de012c069803701a202640068033072619cc0ea8043009a024c04a83d304ee504415a82b9090a0cc43949491261e02ac13a83bd09490136069804c8087149456f80330a8a06342a584850fee1ffc394873d0d2e1314021404d81a20264767404b8066151438186730a4a3a340ea8157028651d40068adf00260da405e83930daa00dc0b4846f0eae152c3fb87ff0e7a1314021804b077e0ef4213827704de093413a80a7067a1924a9240438eba004c05b825b035205fc62f400d817a00cc2a186d5006e05a42a2851b08de03640068043077e028c02680d100de08ec0c680c128220ad423e82b909fe10c42b983390bae3b3a026c54301461c0ca3a8e8d03aa09dc213824d0b82029ca92842f00b5010e01b803301b2010c02684790b4501360198037001a036402180d301a2026403b804d28c608ec1e48d47255901de767804280df150c36a81690c0a13fc23e847b04760f0c13a40438eae151423780bd0066004c38194751d1a19cc0a180e1098a0792006c545006611bc01b851b001a012c06880d30132010c250807f289d012e381807d1d19003601b80330a8a11bc3ab80d90a3602f400980b101a2034c04c8043094a128433981d50cf2199c23e8275047603040378077009600346f781b480ef01dc2638e0c816300dc019854508de1d5c06c870328ea3a34339814303aa149409b87f70eba02c206cc70b01821a341fd827481ab0a9460540b79542513462540b1a55a01dc8ed825a8157093c20e40a38226055c0ca407f88fa0f4a03ec14102b6513a03bc3b705020f52019c19b00660ebc0cb807f00fa089c56f85290026152cac180770fee1a743ae882f271a05ec0519449284e03ea03bd5831e420de403b8c5c80fb00dc01983af00fa0e7408f811309be021a03fc19b00660ebc01b8735032e02c4055807f00fb15040a28479097a05a4369851b103a02dc9f182b50b4601f40528172816f15040a2816908f212f428d86d3103a17340cb80bd06461abc251849f0ada15ec08f83c90bae10c420680a501d502c60f18089151502ae39a8197016201fe03f944b0156083c0478e56816300cc1d78145006e15041ce811f0226065404340a38546347468f87a51a49022e2328c92811314240098c9318b601962d9854a8067065c3ab8525033600cc28494490a961fdc3ae80650112522c6464089802631c42db8c4880cb0194015820e80ff2a2c5768ae10f4a2c42024d533179900de0cb8037009201fc0cd8c7480ff00dc024819b01162b0a024c36f006f012403f8037011213340cd86951b82512c63d4089806e01fc02485030d2a01cca8b875d0fee0ea4151841080f7004c62b4049811201ec024819b18ea022ea258dbc811301241b7407b809201ec0cd8ac280f701241518a808093140c01b807b009214a404495170eba1fdc2a5819b0dc50226009819b1892512c68f407f8336) (q (ReplayFast.packedGroup 6 0xe60d08749006d007601b8505003900de06b8039290613dc01c805f004e0e2406b800d048e00dc0308465097e387a030c02729c648c4925405f81ae00e4a4184f70342035c01b8176807300e41ef801b1ca100e601c816501ae006c030845f01960ea418d81870fea017c21681a11b75017e90885250f4212bc37e4039803606846e24037801a0d8c05780b30236147401382470712019405a8b95006d009e013819b00be018c03b803880c701dc04f852900ee009c03181910a961fdc3ae80fb01ed01de0408077053a0b32068c01b0e690306284801b0ace1d743fb83a9098e3952058c01b161501de14e805f00ed02060cd802680ef00340878525004e018c0cd806f80362b345d48dbb0a1201ec2b3405f832e009e00d8209004e00e467491530ae100e600d8d0c804f03247dd8561003b38d400dc0b10daa151400d83910072004c9eb835d048e002c022801d00be007436a801b0072004c1c893d7008a02c40878525010a009c3ab82110a95009e1ae87f50fee02048df882f038e12547fa90290c1603d200ec6d5003600e4009839127ae0114058810f048e0d7409c807702d2065c96b801d00de1fd43fb87ff0eba1f3439e80ab004e0a94619849914e9009e6df8ac71b6a14240568027220a111c6e540ab86b235aca458d7c80ef00e400981390daa006c1c893d7008a02c40878077010a020406f84c70a0a38c200ec01d01bd02161ac8b69052a35aa040c7f5237e40a4033c72d16e5017e0b4854325ae019c02f93a1047606540a081570992098a03cc757010101de123835d0722071c8e9806f1fea241c07c92d680cf1ca406092ad00cd01be1ae81c71ece13547fa404586ba01e404282af24521b7c0e94039808a00e405880d9075e149469c850508ca152c3fb875d29162a9c0cb8b5b07be3502022c0b10072348a00dc03904420a7401c806301de040401c80630162151400d81a680730034087852500ee01bc15e80d1015601142848697007200643ab854b01160db46be40399c9e00e46d04045808a01bc069869715ce0d640df84d081a70af4037800d0156011458440d1816201dc02280d1001a043c292807e81a302c415e806f001a377c055c3930e161a5c1b282ed0d1a034203fc507158e00646da407781c201160cb800d00de011403f8341057a02c400583af0a4a1d5c05585070a961fdc41786e10ca201dc14e8b4b0d0a099c34b803280ef1d5c283854b0ffe1cf40d4834106e201dc925947901860c2c03084f719e203f460f40ab808a01bc055807f176a393c31e8e32808b036405883af0a4a01fc3ab80451c46152c3fa91bf097e2e7ca448e3c808b01bc385860d008901fe0cb80d9016201fc1d780d300de02ac61f86e30a961fd48df8697031e2dca077c0b1187e2dcc66986e30871034e06c80b10145006e058860d01b61c2c2a286e3003611bc871406f8222046407f800d016203bc02680d9075e0e04037851b057a037c3ff873d03521e0c0698d9e809b03641d7852507022b240268db6823302c406c8115075d044e1fe800c8223065c07f410181de040207fc0ef020238c45d9850501fd04060588ddc81ff0f7c72640fb85f62a62069c24729220d941c981691082012c21b80d309aa1bdc141950a81ef2a3c1a593ca81df0e6c00640e18162494a06cc00b001901be058800d00160ebc26384bf1cc20034037834d0162002c1d784c701b203840cb85070a8a046c39480df235a1fdc3ff846f105e1cf487e86e10592191c5d940e18162002c09283ae81b301bc058800d00160ebc2638525160e141c00c8e3080df003406c806f032e394c1e38b0d07521fdc3ae802b1c6d036606c806f177203842828e3681c30f7c729406f8162002c03740d98162002c1d784c71bc502c600680b10062188c00683571a42068405880d9001a1af400580ef0a4a0e142a587f701c20d5c8f18aa681c3003400580ef01b2131c6af40d9834202c406c870f070e003206cc0b1001a0d5c6908adf021e037c3fb80d90669037e29284c7030103663ae91e3005638ca058c19b0161035e087800c816302c4387804481a3150c12540b18336068400680b106ae348400583c101dd02c6058850701a2042421c8a5e81a30034058800b01de149428380191712141c3ab84388163342c5848bb50a120cb421c40af8a3a42da051cdcb097e374a047d4831ac502369e4876881170d2c3fb90cb0ffd001e00387a8811312645b4407d8a5214241f740778a0e1b3c1b8852b02ca0d04925854b04f61fdc3ff8731105e1cf493282bf28f101ce32582ce80ab0cc4139404b82d603da024c169086900ce08082ba80331194a2381f8801b00340248033034200640098b370a5601542a487f70eba012c0fc8a8480ab0124646404b951200ac62c40198096146c01981a10092004c039801900aa322c5418c53192e16cc09f407380fa00cc02481a10a5601cc1bf80890026315c030807714fd0226284850514f901f60068049166d0156024804b00660ecc0da404980920154284852b0eae152c3fb875d1f32084a02ac07d01121b6c02a8049006606840098aa7160e131ca1380ef105a1aa406b40898066068403e8b0900aa012c01981a10a3600642c7407d809200cc0d0807d010f51f4573407d8066068458540558092015429587572891015602480330096) (ReplayFast.packedGroup 6 0x391a03cc00b1c5901de0058d9680e7002c73a40438a2e3dc4021406f801606746a940658016068c6a94061a912350202ec50f0a1900e6090867d094500a60f4802902a2018419092c900ba00e491980250176052c8a0405d805211b40a8806500ba00942df85ef0d8e09c4119819280cb00a40a88061064207a41d240298052019419080fd291e138a034c37305d101960a880fd03d2091c050858b1af64ad4aac8283039247342ce823880c3091c58091dc80bb16748e640498a321c5c2ac403f8bc217b42f3804900ba00dc01f8bbe80bb01742f685e7009201840cf806399a60a6c5ff406180c201742f38049034a334a030c06100ba1a5c2f085ed0bce01240fd80630536305c60f8bff08b60ada031c0490e222c840f080db0bc6433a030c05d0d2e35ac6d083591afa49a41a98627033e362c1d18b6880bb179c02485ed060500de28c80368093181ca184013801601240094029802600a4158849480ab002c617400f9ee2003a028c00b15fd012e0058d52800f49841b88515068a4a2c05c80070f4d010600581a31bae004c0d1804c803b010407480f12075004e0d0800b002e18fc00981a30d2a053436640138346007400585510026005c31f80510ad6012c22a83ea8097059c1b1805d005a1b9c0254051802e18fc29f83910da6065c123836308f202bc0be890680971924343826b00a900b6005802c8027004c0059372802f002c00b80498346026a00ec00b019d005e0d1800b1aa60684024800d003a065c0058bad00160d3400b40498016012400e86db0d2e1b32024c01d00161b6c067401d8016065c5d6800d00960034026800b003a065c024800d175a002c0a9925c80930124028805f801639da028c01d0c1a006a024c1970091013600592848097002c1a080178a62005c6cb4049801a002c5d6800b1cea002c1a0830d28f21e9c8df94891c8d00de38b83b88063002c04d401d803a068c013c00b1a05007614e81a10025006e0058e788027002c0d18dd6801b375c005c00d0026009c123800b00920e3c02580d706ba00dc02f801b23c6014441f84d11f2a362a00dc05f009a00dc00680d70a8a006c009802700621b6c39280e500160d7400e8b07065e04a202fc037009a0dcc06b805f0a1201847ca883f05e63c82030c037001a004c0138247001601241c7804b006235f432d80aa80bf013401b800d0026002c06b802700620d7400e801b0a8a017c7ca88450fa212fc2b882a5098e01843928af5065e2c32030c00d0026007456b810314dd017e0068013004e091c0058049071e012c1ac404d809a142401b800d0026009c123800b00920e3c02580d70a4a00c437180770a9501360068013004e00c40324037809a00dc28480d70a4a006c71a8465074d01360068013004e00c400d8de080970d7410e904d02863304a6d4049801a004c013803100c100ce369804b00890036026800d006601242c48d38809b00346ad804d00be035c243800d098e08b202fc04901ae1494284800d0d7a152c3fb875d001a1cfc691404d801a044c6a44049801a00745534033801a006c6ae4019854a303a006c0190092142406b8525001a00cc013804d00be0d5c3c891e303361fdc2c9854a80bf00cc0248019009a035c292801d00be0dcc045807880bf007403f404d8b6e38ca00cc0490696142406b85250066006c02680191c69013600e801b1c7601ec2304049806600dc024805f0336141c06b8525003a0424026405f8092007403281090cb901362a587f51ee2297a024c01d161100ce019835b004e0e0caad803301ae131c024800d004e024c02f82470706066c026405f81ae007455b948303362982024c0d7098e00cc013800d048e0e0c581819b01260124026d1ad00fa16dc5c54049960601ca019c08500de00cc06b802f00c616dc6be4033809a01bc0428069069614242948027001a035c00580a30a3619bc02f80490066128c08281750eae511a02fc5b7011e017a034c01d0036035c03488450fa215c455f4085812201bc0068365013e021406b84bf0b6e387a04fc0d7098e0034048806f009a045428d8373004e091c1b285090712006c2a28727235a1bcc906882b0cce07bc26a404d81ae131c00e804c8123035c25f801d001a0244578836501090246263807280df035c01b806f097e131c2928091006e0d2c2848027001a024c05980490066027c28d866f094604140ba80d1288d027e00d8e648127006c73f406f8a4a01ba048c0d7013e149425f84c50162024428480b301a2152c3fb875d02861424a19810502be159c0548027001a012c123834b00363aac7128df10cde024c1e995250476029a059c01b176d02c62638091003603040568e38813f0244295806f852a00740374091803a006c00680d706ca131c25f8b0f15ee021693586190103185c0ac40778fea1fdc41d875d1f2a02aa039c01d160d019600e8ac680c700bc1ac4061803a494a01cc5ed246500de058801d803a00dc01c819700c22f141b985931e410186030803906e60e540cb801b0a8a164c79085050dae2d4c03983ec80c300e41ca80d7032e00bc0428039001a065c2c980610a0a2e22030c373004e20ac31382a502a22c8202fc01b16d62d8492f85708073065c079403780360d3c00ec03901ae0074a4184fb006d00e601c8037003a003401381530121)))) (q (q (ReplayFast.packedGroup 6 0x2dec14e803119c10086ab3801b001600bc0d480210f51006600d8019005a2dfa00cc01b053a338c0138d7102a60062013d4ff0351006e005802d00362dec013829d1ae233841518c850063054c06a402d833a002a013ce0d0016122c00640219c0a37f405f8e0e803f02b4003401b833a2dec003801f072e012c1a0837100362b4200fc3950346007a00dcd171bed00360d18ad08017002c018802100ee00341b6804b00820bfc0288557000d002e00581a100a2058c311805f0a2a0d4c367802100ee00b438980730062012c15491d70cae20cc41b88390f1e1ceca0c81b9033601fc1bb94451d661e8c03e80a904824d12005c02100ee006c00580851f2a211c39e8027004201dc00680310352012a013c01b001602140cd802100ee520c03f400b8036002c0138fbb00fd009e010807700360de40cd8197001a00c4028804b05fe155c01d400b8016009c061807b0196520403f400b80d2006c14e800d033601fc9e7827900150086021803300620082021c043009a01cc0168031009601ac00d870f00be475c41b873b005501ae019807f0062012c02acf710eb600ae0158006809b00b41ca803300fe00c4025808f0d721c4c049801b0a2a01340138f710f221d6ca22807c809b34fc064829908921da49e7882f0c5218ac76e87af0b224ccc32983ac806701bc026838b0d52050c34b8e8d005a00cc3bf941b033601ac006404d8336006c037807b0a6600341b9806d0eb620ec37f82a5009a189c0a8805480db0034018804b00da0144015803a80df009c0cd829d001901b60188199008101ae152805480d3033403d404383420142019c3310509008602081a6803f00c402040098012101c20283f120dd0026195840b07ea465a003c0af00d2012c6da80091c52001c00f80431af9007e03c80091c52001c6da80a100f201a402581a315b6007c1828c1706da0e5c7198515068a40a429881310ed256143ae882f020a51147598c8d0152071c26486e52019001e03c81a31b6a38c40198e3500d6024403c80690096068c56d819d071a2e2401083710a62001c719406b806638d403c806900960c1c1878d7d182e0e3401082a3053a32340148ce8806701e4034804b03462b6c1a2852f013e0c1c18782a3053a35f460b8c8d19d200cc014400980f236d40358e31001238d4050807900d2012c0d18adb068a122c29b8d7d053a052c1578ce91e7e305c187809e801338c403c80690096068c6da86a91afa00241b683071c3e498471983610c5e1de2035c0a700f201a402581a315b6007c34e8d7d060a305c1cb8e330a2a0d141518c8d033a2e247b894650eb6031c3704069857a00ec03780788077012c03c81a315b601b4714809b033a2e241b8806b1c62007c1858c170076387ca8b875b237e4e6c8618ce9018603f405b403b8ef201e401d806880d701b47148079013606745c4837103462b6c2a982691c6a38cc03580b6813701b47148079072a068c6be82ff003e38c4048c0090986387a036c06d1c6201e40d18adb05460a741528c8d19d2305c0488e35072206740868b891c660dc413440919c622b6c1ca80791d3e1e9c3d4883b0eba545c70f8009033a016c5c4406d803e0bfc34e8d7c80d30a8c00f8c8d061600a460b4043853a0a8c67482171919007e03c80910096007c71985190e2e02bc6da80430146068c70f8adb015601a46be4043808601b46be404380f2068c56d8e29015e06745c480910096010c3ca8e1e80db02bc6da8079003e38cc38b851900d30a8c04d8c8c80771c5c0d580b6803f01e40d28091009601e46da801f0d2e068c6be8adb008602ac70f401f80f2007c0d18ada803f36d471a809100960dcc1a683990f5220bc7c38e1f0f4e46fc36789d500f2058c28a8069088a031403680bf0076041c1618e290e620674297809d04b217f45c493d9003d024603c81a315b602bc0488db4815f069403c40ab80f20bf41998e330ca24fcc05b409180f20e5c71982a3053a3234674835d033a0b1c5c440439b6a2b6c05780ab009602445c48043052638a2055c07906da0d1433b85771c5202ac96d40af85fe0c140258c17024219dc26480b6815746fc03c90290141010e03c80a31c66010c053c6951c69028e0938157073902460ce8078801336d46be8adb1c62028c025836d00f209a400480911c6a0a7c050400986da09a47198079033a2e2424582f11c6a002471440a39afa36d4718830706da2b6c03c80a3033a1fc45c48e33018a05843288577075d028e7188079014236d41a283072a221ea403c848b02c238d41d780bf012102860ce8b88813f0dcc848409b8d360ee2049c093001a017c38c80728127024c6ee87171bbd024e38e871b1cf901be0d28db480cb50b4a44406180fa01840ce8b3680c3019463c8061150a32a4049806f18cd024e1a290290ed21d747558c8c80df31e41b8807d0d2e32d40378cb3072e012c1528bcd01261da43ae802b1919024e29890c31a7e06240619537188501be63c8515053a1434621805b054a2f32032c1a500f9018600b8ca88097012c0378b5a801311e428c86d30a721904004820d09fe180424d404b8096348c0328aa700c21d1c3b4406180960184691404b834a012a005c00b299502460059212811f002c511408b80161362042c00b1cd101fe0058bac80fb002c657407b8016) (q (ReplayFast.packedGroup 6 0x18c004806d002e297a015c00900da005c0318a5f001201b41d7806300d62edc5b9802b176a0a8c59b803116d200bc7ca8413009500c6031800916e601ac5db837300562ed41518b37053a2d2c29184f309e220a40259563006100ae036806300122dcc0358bb7075e0074025802f16d200ac004806316e601ac5db83730a461d6c41d80318dfe189c026402582c611dc085817880130094004806d075e018c2f18ee90ede2114018940919a500c60368063004a00242f18ee90ede2114a6783ae804b0024012806b0af900960358de0801301b400b806b001239446f08b0b00270dc41a28d17000d003e8df87a70ed2169c01c400980c600240118fba8013002403683af29060dfc00b806309ca13bc012947d15ce362c71e8e4f0026003c3b48c992186054c01d402580da0ebca41803128fa01b400b806b15ce39346c58e4f004a559c10b804a80633eec16e80cb1c9d00260368017075e0024a048fbb01960174573400980da005c043806d075e520c27984f109de015402580311b26015c004404d80ce048c0a8868a807b0d1401e4045996a0a8c6f0403d86a6377a011c00d0089005600682a5158d0026029882900a1000e02084570006003403d802d00de00140038b9715ce3944a45875b237e0052001c007001a116c03d800515ce000c6c5802d00122e5a00ac0e91dd1002603d845b00460a9414e801500fe00a4678400388ae001422d8ae729161d743d48e4f068e00f415282ab00fe013404a85ed23fa000c004407f800e116c60f401b8a6a006c917818480fb0084906404d800e116c726401980321f2c3e991bf0eca013203dc00708b636fa011c371068a345c0118e4e80cb0dc41a28d171c99007e016860b000a01ec032801f14bd019603d807d0c160194a328ac50a22001a00fc01f28dd019603e869500f6001458585150c16007c00380651ca101f6016800d16e60014305800d0d2a01ec6f08ac728de3b74071875080f701b4024800d1bbe01b40248005161200b45da86951d0201ec8df81d11c9d01ee1a2875b00f33aac0034003800608f2005c171001501de9fb800a807f00fc00540498092002a01bc037001501d6317800a80e71874005406f88d2002a036c539001501ae29d800a80d31c3400540638a7a002a02fc71700150166388800a809f3aec0004047a17e1172001c003047d010e75d804a807b010c00340259c9e0184573800f1ca100560038e4f0c223262008d3ad00310006000800b034600b427180148003002c0d1802d00020094054801100a6019c02c82a5007a36fc5638d6b000e0e4429a94d90a26011c3b68a9709d5011e016806700a6009400581a309c6004401e82a506d62b1c6df80070742345c0258353003a377a020c45b000d00f605e82470b4100e6046804a804b00b4005800d03460056028805300220a946df8b73158e35ac003837729b2345c3b4833f0f9a4774305801880232ffc0038bf714ea2c8460f836d0c7100062368001002a03ac00893472a3a0022008c00108da0034028801501d600940298247051a0c7c1e5804f002100969c78009004a4c5a00ac00d00a60144123846d000200b400a803d00820c7c14485fb04da0c9c9728059007101060288053048e4764a5c4015848e159403a949504da025c18f801510a500f6123828f051a441c20740018016068c01684e30016068c00080470b16025a01cc03921ba00f486d40398072010486c4001800200340168059807601166df80cb16e500ee1528c1f01962c82000c00b001a068c022805100a60164000803b07964352022c00b001a068c028805300b240f402283cb20810166123804f0b160c7ca514017802e18fa029c30300c501460d882a5054231e2026c249251d00062008000808b0ffc000404388c60002020c3f3000100f61f880008077102c0004039880a000201ac30729c100c628d8038803b0e5c00540138a2a0b12002c1a30015000e001805925f610342d785d1006a001407583cd1e36174404180310026057c04c80a5092e0074005401382ae063400980338a2e002a009c4a326fa004a018c47926b9004e91b9256800b016400292c500264ad200ec5d1010600f2002c00500b2174401a92fb081a00741f482030106037401880e701e200cc86e4031800a01642e8803525f6103400e82030106037401d80530d820fa4018403b800a01642e8803525f6103400e83e90406020c06e80e9208200ce36080318bba202c91c93630115009e54c842114bd004600884290001008628c800a80370f440004009884e0024000c00d000236a200cc0ad2a9100360d2800a800300041ca8e8e80030a8c642800b001a00b45bd800b00320e44086839506e200841d7800100361e9c8df90291ae21a5c7068e0f04d234b2000c00106ba4f5c013876923c6383a013c001205201146b8402180160e4408686951c1a009c01087a70f5200cc8df80bf291200c2010c00109320082019c00b0d2a38343d387a9237e20bca4480311d6e37ca018c391021a37e2013c6951c1a006c3d4875d105e009c1d587af0395009e013801b8036012a013c00b0f4e1ea48df80bf291237e200cc0191c210086a608d70803706a408b8e0d0d2e35c200cd1db0036383c005800d01aa00641ca804b06ba071c74780ed0381006600581a315a2006401680211ae2) (ReplayFast.packedGroup 5 0x1400580cb001e3eec585400f80020014005800d158e0a8c5429489237e1e9c08b804b0daa003c1ac94c10379003e00080050016003456382a3150a52248df87a7022e012c1ae872b053a2c2403a8a988017002c0028ae6801700340058c99054636fa005c01b0002002c006818306e2001ca45875b10761d0c00e82a50daa1b4c0388c1f00b6003a005c017001a002c00d8371000e007600085570e860c1c18694bf1b1620a4025401b801a36fa00bc6b9000300b4000401180223aaa00ac513015a058c36781f90eb61d843b287a10f9e20e423a843f0f5e0ec4328801680171b5436987208013002438440018036008c0008123072a0014005948905460a748df876f150a018462187a7108a4a2c34a8031008a016c633812f05fe010c659400b85463262000c395000a00740058415000e11b400a8001003e0e540158024802b007c2f6802124660052010c371004e178c1a2829d1a2e3eec6794015812a17b400f83712a7611cc7fc81df0042012c17780150742362a00fc3950d2a1a5c019803f075e14c400f8ae716120d6406594890a2218543b6829d09d6012c54c80350001002e0048049072a001c0058025802a522ca79800e802b0e545738b0b161200540de94890a2229d43b491bf02a620bc3d38359158a49940d4860b0ca2013c025400b8012000c0038165072a016434a869700e6002c80a83af0a0214c400f8ae715e2522421684772115007e1b883452916345c3ad85d51b1500760048395000a2e5c52f8163003a2edc02c8695075e00cc5da86cf0a2a007c0058b9f000e0b441f3401f803a2edc0028a5f0d2e2da41b68395000e11b42ab803f05fe019c802804a803b00240028a5f172e0e543688533003e00a45da801d00920d9403e803700ee012c0038b9f08da185c056802500760eba014cb9706e600a402584132959007e20a805f176a0a745a5801f0052012a01cc04d16d100a61b995632959007e5da8395042e2da42098f95075e007c01480068047006c0028039000d006e00680051bba2b1c0038513015a2dcc0018dbf0046006c6f0837f1a2e0e8401e8043803a012a00dc42d0a6a1a5434b83af1ad6061400d876d007e13aa01dc5e1008d003e7408de11ca22edc1b8928f0546003c65a4039960e01945d94029a9161d9441c875d0f52019c5da80290f5e2da432881a9008500d605491f6805700ac040802e806701a43498020802b001400a4031872a0142010c021077100be01085da8057017c6ab40178066127a004c00d002e00bc1a2802b001201b41d7806300d613c45cb8bb3176e154c01a804b16d2048ca60868a805f018c0048b72802f))) (q (ReplayFast.packedGroup 3 0x52007c009176900160028a5e801700240068b730026003c00280090032189c52f801b0f4e20ec005401b800200340048499007100660048013001e1bec41f875d000a297c00bc34500f1004e1b9800f80122eda005d4ad172d0026007800b00260034007800b0082001c00c80170c16189c004800f00160064305842d0a6a006c6e580151bbe53bc034804b1bc20dfc1d0401b801e02b4289800b085a14d40b2801b1d5629cc18c848f0912197a00dc001001e002c3ad8765237e20e40e893bb1bc201a46ef40098012345c19f807d007900261b5837f0012378200bc00f0016032c29a83a308a60c5c31887da801f) (q (ReplayFast.packedGroup 1 0x48a000c0090002003c0018b9f277620dc39d8016800700340048001001e002c003800329160ebc3ae86a90f520222001c00900062e5c003842d0a5a) (ReplayFast.packedGroup 0 0xb4006800916e600240028009001600040348345172e001c008860b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35216 : (runProg 6 (evenMask 217) (s35216,get4 s35216 0) p35216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h102 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s35216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z6599 u64 64),(R u1 Z3 1)⟩,⟨Z988,Z4652,Z988,Z988⟩,⟨(R u44 Z1833 44),Z5370,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z5772,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4190,Z6893,(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z5095,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),(R Z5464 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2993,(R (R Z5871 u56 56) u120 120),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z452 65),Z4326,Z7307,(R u65 Z452 65)⟩,⟨Z1415,Z5184,Z1415,Z1415⟩,⟨Z2329,Z5576,Z2329,Z2329⟩,⟨(R u123 Z3242 123),Z6108,(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨Z722,Z4503,(R (R Z7729 u64 64) u92 92),Z722⟩,⟨(R u93 Z1580 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z5678 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z6380,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3843,Z6664,(R u65 Z26 65)⟩,⟨Z1004,Z4692,Z1004,Z1004⟩,⟨(R Z1865 u108 108),(R Z5394 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z5799 u102 102),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4222 u103 103),(R Z6987 u92 92),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5117,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2184 u108 108),(R (R Z5490 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u123 Z3038 123),(R Z5988 u92 92),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R u76 Z501 76),Z4362,Z7493,(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u102 102),Z5603,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3312 u120 120),Z6150,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4538 u56 56) u120 120),Z7805,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z5703 u56 56) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,Z6426,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z6742,(R u1 Z43 1)⟩,⟨Z1042,(R (R Z4718 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1948,(R Z5422 u102 102),Z1948,Z1948⟩,⟨(R Z2839 u103 103),(R Z5822 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4247,Z7085,(R (R Z299 u72 72) u102 102)⟩,⟨Z1316,(R Z5140 u103 103),Z1316,Z1316⟩,⟨(R u44 Z2244 44),Z5527,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3072 44),(R Z6026 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z543 76),Z4414,Z7533,(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),Z5224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z6204,Z3351,Z3351⟩⟩,⟨⟨Z905,Z4580,Z905,Z905⟩,⟨Z1754,Z5314,Z1754,Z1754⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z5729 u103 103),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3644,(R Z6512 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R Z6836 u92 92),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z5070,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,(R Z5445 u102 102),Z2041,Z2041⟩,⟨Z2973,(R (R Z5847 u56 56) u120 120),Z2973,Z2973⟩⟩,⟨⟨(R u8 Z354 8),(R Z4280 u102 102),Z7149,(R u8 Z354 8)⟩,⟨(R Z1356 u92 92),(R Z5164 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z6066,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z618,Z4463,(R Z7604 u64 64),Z618⟩,⟨(R u93 Z1533 93),Z5247,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z5653,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3455,Z6260,Z3455,Z3455⟩⟩,⟨⟨Z941,(R Z4618 u102 102),Z941,Z941⟩,⟨(R Z1813 u103 103),Z5337,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R (R Z5749 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3726,Z6554,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,Z6610,(R u1 Z11 1)⟩,⟨Z992,(R (R Z4660 u56 56) u120 120),Z992,Z992⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨Z2731,Z5777,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z160 8),Z4198,Z6912,(R u8 Z160 8)⟩,⟨Z1194,Z5100,Z1194,Z1194⟩,⟨(R u44 Z2140 44),(R Z5474 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2997,Z5954,Z2997,Z2997⟩⟩,⟨⟨Z478,(R Z4335 u102 102),Z7312,Z478⟩,⟨Z1422,(R (R Z5188 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u45 Z2333 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z6118,Z3261,Z3261⟩⟩,⟨⟨(R Z747 u16 16),Z4510,(R Z7740 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z5682 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3517,Z6392,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z6678,(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R (R Z4696 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1870 u108 108),Z5401,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R (R (R Z5803 u56 56) u102 102) u120 120),Z2802,Z2802⟩⟩,⟨⟨Z247,Z4228,(R Z7008 u64 64),Z247⟩,⟨(R u29 Z1255 29),Z5125,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),(R (R Z5495 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u123 Z3044 123),Z5996,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z510,Z4378,(R Z7512 u92 92),Z510⟩,⟨(R u93 Z1489 93),Z5209,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5610,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3316 u120 120),(R Z6166 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,(R Z7816 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5300,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z5713 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z6434,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,Z6793,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4724,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z5432,Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R Z5829 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4252,Z7091,(R u8 Z308 8)⟩,⟨Z1323,Z5145,Z1323,Z1323⟩,⟨(R u44 Z2250 44),Z5532,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3089,Z6034,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z547 76),Z4427,Z7541,(R u76 Z547 76)⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2446 44),(R (R Z5634 u56 56) u120 120),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3359,Z6216,Z3359,Z3359⟩⟩,⟨⟨Z921,(R (R Z4591 u102 102) u103 103),Z921,Z921⟩,⟨(R Z1761 u102 102),(R Z5319 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2613 113),Z5733,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z6524 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4162,Z6842,(R u1 Z101 1)⟩,⟨Z1138,Z5074,Z1138,Z1138⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5451,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2979,(R (R Z5853 u56 56) u120 120),Z2979,Z2979⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4296,(R Z7204 u92 92),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1360,(R Z5169 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3196,Z6078,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4474,(R Z7688 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1552,(R (R Z5254 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z5658,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z6276,Z3462,Z3462⟩⟩,⟨⟨Z967,(R Z4623 u103 103),Z967,Z967⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨Z2669,(R Z5754 u102 102),Z2669,Z2669⟩,⟨Z3733,(R Z6567 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z6620,(R u1 Z18 1)⟩,⟨(R u24 Z996 24),Z4670,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1848,Z5381,Z1848,Z1848⟩,⟨Z2754,(R (R Z5785 u56 56) u120 120),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z181 76),Z4206,(R Z6948 u92 92),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),Z5105,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2152 44),(R Z5479 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u123 Z3029 123),Z5964,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u76 Z488 76),Z4342,(R (R Z7352 u64 64) u92 92),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5192,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2337 45),Z5588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3296,(R Z6128 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z758 80),(R Z4519 u102 102),(R Z7758 u64 64),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),(R Z5285 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z5686 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R Z6406 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z6692,Z35⟩,⟨Z1025,Z4706,Z1025,Z1025⟩,⟨(R (R Z1920 u102 102) u103 103),Z5409,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2810 u56 56),(R (R (R Z5811 u56 56) u102 102) u120 120),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z267,Z4234,Z7039,Z267⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2215 u59 59),(R (R Z5503 u56 56) u120 120),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u123 Z3048 123),Z6008,(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨Z531,(R Z4387 u102 102),(R Z7517 u92 92),Z531⟩,⟨(R u93 Z1493 93),(R Z5214 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z5615,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,Z6184,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4556 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨Z2575,(R (R Z5717 u102 102) u103 103),Z2575,Z2575⟩,⟨Z3620,(R Z6448 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R Z6805 u64 64),(R u65 Z67 65)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z1999,Z5436,Z1999,Z1999⟩,⟨Z2946,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2946,Z2946⟩⟩,⟨⟨Z340,Z4262,(R Z7120 u92 92),Z340⟩,⟨Z1341,(R (R Z5153 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2263 44),Z5537,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6046,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z555,(R Z4435 u102 102),(R Z7556 u64 64),Z555⟩,⟨(R u29 Z1509 29),Z5234,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),Z5642,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3417,(R Z6232 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z925,(R Z4599 u102 102),Z925,Z925⟩,⟨Z1770,Z5325,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z5737,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,Z6536,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R Z6855 u64 64),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5081,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5455 u102 102),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2985,(R (R Z5859 u56 56) u120 120),Z2985,Z2985⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4306,(R (R Z7247 u64 64) u92 92),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1383 u59 59),(R (R Z5174 u56 56) u120 120),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u109 Z2320 109),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,Z6086,Z3206,Z3206⟩⟩,⟨⟨(R Z692 u16 16),(R Z4482 u103 103),(R Z7702 u92 92),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R (R Z5668 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z6350,Z3467,Z3467⟩⟩,⟨⟨Z971,(R (R (R Z4635 u56 56) u103 103) u120 120),Z971,Z971⟩,⟨(R u44 Z1823 44),Z5353,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2676 u120 120),(R Z5760 u102 102),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3741,Z6578,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z6654,(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z4683,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1856,(R Z5387 u102 102),Z1856,Z1856⟩,⟨Z2778,(R (R Z5793 u102 102) u103 103),Z2778,Z2778⟩⟩,⟨⟨Z194,Z4214,(R Z6958 u64 64),Z194⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5111 u56 56) u120 120),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2179,(R (R (R Z5484 u56 56) u103 103) u120 120),Z2179,Z2179⟩,⟨(R u123 Z3033 123),Z5976,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R u76 Z497 76),Z4350,(R Z7376 u64 64),(R u76 Z497 76)⟩,⟨(R u29 Z1472 29),Z5197,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3303,Z6136,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z806 80),Z4527,(R Z7775 u64 64),(R u80 Z806 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5289 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z5699,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,Z6414,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z6730 u64 64),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R (R Z4712 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z5415,Z1940,Z1940⟩,⟨(R Z2835 u120 120),(R Z5815 u102 102),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4240 u56 56) u120 120),Z7060,(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1299 93),Z5136,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,(R Z5513 u103 103),Z2233,Z2233⟩,⟨Z3052,Z6016,Z3052,Z3052⟩⟩,⟨⟨Z538,Z4394,Z7523,Z538⟩,⟨(R u93 Z1497 93),Z5219,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,Z6196,Z3335,Z3335⟩⟩,⟨⟨Z883,Z4572,Z883,Z883⟩,⟨Z1736,Z5310,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z5723 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R Z6500 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R Z6817 u64 64),(R u65 Z71 65)⟩,⟨Z1105,Z5066,Z1105,Z1105⟩,⟨Z2032,Z5441,Z2032,Z2032⟩,⟨Z2962,(R (R Z5839 u56 56) u120 120),Z2962,Z2962⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4270,Z7137,(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,(R Z5159 u102 102),Z1352,Z1352⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5542 u102 102),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6058 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4452,(R (R Z7587 u64 64) u92 92),(R u76 Z593 76)⟩,⟨(R u93 Z1529 93),Z5242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),(R (R Z5647 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3430,Z6244,Z3430,Z3430⟩⟩,⟨⟨Z932,(R (R (R Z4607 u56 56) u102 102) u120 120),Z932,Z932⟩,⟨Z1789,Z5330,Z1789,Z1789⟩,⟨(R Z2651 u56 56),Z5744,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3684,Z6546,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4180,(R Z6873 u64 64),(R u65 Z125 65)⟩,⟨Z1148,Z5090,Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R (R Z5460 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,(R (R Z5865 u56 56) u120 120),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R Z7264 u64 64),(R u65 Z434 65)⟩,⟨(R u123 Z1404 123),Z5178,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u109 Z2324 109),Z5570,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z6098 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z696,Z4494,(R (R Z7711 u64 64) u92 92),Z696⟩,⟨(R u29 Z1566 29),Z5267,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z5674 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,Z6364,Z3493,Z3493⟩⟩,⟨⟨Z983,(R Z4647 u103 103),Z983,Z983⟩,⟨(R u44 Z1829 44),Z5362,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2680 u120 120),(R Z5766 u103 103),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3761,Z6586,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z6600 u64 64),(R u1 Z5 1)⟩,⟨Z989,Z4656,Z989,Z989⟩,⟨Z1834,Z5371,Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z5773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4192,Z6903,(R u65 Z130 65)⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z5466,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2994,Z5883,Z2994,Z2994⟩⟩,⟨⟨Z455,Z4331,(R Z7309 u92 92),Z455⟩,⟨Z1417,Z5185,Z1417,Z1417⟩,⟨(R u45 Z2330 45),(R (R Z5577 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3243 123),Z6113,(R u123 Z3243 123),(R u123 Z3243 123)⟩⟩,⟨⟨Z724,Z4506,(R (R Z7731 u64 64) u92 92),Z724⟩,⟨(R u93 Z1581 93),(R Z5278 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z5679 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,Z6382,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R Z6672 u64 64),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4693 u56 56) u120 120),Z1005,Z1005⟩,⟨(R Z1866 u108 108),(R Z5396 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2785 u102 102),(R Z5800 u102 102),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4224 u103 103),(R Z6989 u92 92),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5121,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2185 u108 108),Z5491,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u123 Z3041 123),Z5990,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z502,Z4366,Z7495,Z502⟩,⟨(R u93 Z1486 93),Z5205,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z5604 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3313,Z6154,Z3313,Z3313⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4539 u56 56) u120 120),(R Z7807 u64 64),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5708 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,Z6428,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z6747 u64 64),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z4719 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1978,(R (R Z5427 u56 56) u120 120),Z1978,Z1978⟩,⟨Z2893,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4248,Z7086,Z300⟩,⟨Z1317,Z5141,Z1317,Z1317⟩,⟨(R u44 Z2245 44),(R (R Z5528 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u123 Z3079 123),(R Z6027 u64 64),(R u123 Z3079 123),(R u123 Z3079 123)⟩⟩,⟨⟨(R u76 Z544 76),Z4418,Z7534,(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),Z5225,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z5629 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,Z6210,Z3352,Z3352⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨Z1758,Z5315,Z1758,Z1758⟩,⟨(R u113 Z2604 113),(R Z5730 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,(R Z6514 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u102 102),(R (R Z6838 u64 64) u92 92),(R u1 Z92 1)⟩,⟨Z1114,Z5071,Z1114,Z1114⟩,⟨(R u8 Z2043 8),Z5447,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2975,(R (R Z5848 u56 56) u120 120),Z2975,Z2975⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4288,(R Z7151 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1357 u92 92),(R Z5165 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2312 45),Z5549,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z6068,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4466,(R Z7611 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5248,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R Z5654 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3456,Z6264,Z3456,Z3456⟩⟩,⟨⟨Z957,(R Z4619 u102 102),Z957,Z957⟩,⟨(R Z1814 u103 103),Z5338,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2663,Z5750,Z2663,Z2663⟩,⟨Z3729,Z6556,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,Z6612,(R u1 Z12 1)⟩,⟨Z993,Z4663,Z993,Z993⟩,⟨(R u44 Z1838 44),(R (R Z5378 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2734,(R (R Z5779 u56 56) u120 120),Z2734,Z2734⟩⟩,⟨⟨(R Z165 u12 12),Z4200,Z6918,(R Z165 u12 12)⟩,⟨(R Z1195 u88 88),Z5101,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2145,(R Z5475 u102 102),Z2145,Z2145⟩,⟨Z2998,Z5956,Z2998,Z2998⟩⟩,⟨⟨(R Z481 u12 12),(R Z4336 u102 102),Z7314,(R Z481 u12 12)⟩,⟨Z1424,(R (R Z5189 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3291,Z6120,Z3291,Z3291⟩⟩,⟨⟨(R Z748 u16 16),Z4511,Z7742,(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5282 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z6397 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z6680,(R u65 Z31 65)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨Z2805,(R Z5806 u102 102),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z261 8),Z4230,Z7011,(R u8 Z261 8)⟩,⟨(R u29 Z1266 29),Z5127,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2189,Z5496,Z2189,Z2189⟩,⟨(R u123 Z3045 123),Z5998,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z512,Z4379,(R Z7513 u92 92),Z512⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z5611,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,Z6178,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5302,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z5714,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,Z6436,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R Z6795 u92 92),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1989,Z5433,Z1989,Z1989⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z5831 u103 103),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u8 Z309 8),Z4254,Z7092,(R u8 Z309 8)⟩,⟨Z1327,Z5146,Z1327,Z1327⟩,⟨(R u44 Z2253 44),(R Z5533 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6035,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z548 76),Z4429,Z7542,(R u76 Z548 76)⟩,⟨(R u29 Z1506 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5635,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3393,Z6218,Z3393,Z3393⟩⟩,⟨⟨Z922,(R Z4594 u102 102),Z922,Z922⟩,⟨Z1762,Z5320,Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,(R (R Z6532 u64 64) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R Z6847 u64 64),(R u1 Z102 1)⟩,⟨Z1140,Z5077,Z1140,Z1140⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5452,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2982,Z5856,Z2982,Z2982⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4297 u56 56) u120 120),Z7206,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1366,(R Z5170 u103 103),Z1366,Z1366⟩,⟨(R u109 Z2316 109),(R Z5556 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3198,Z6080,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4476,(R Z7689 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5259 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R Z5659 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z6280,Z3463,Z3463⟩⟩,⟨⟨Z968,(R Z4627 u103 103),Z968,Z968⟩,⟨(R u44 Z1820 44),(R Z5344 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2670,(R Z5755 u102 102),Z2670,Z2670⟩,⟨Z3735,(R Z6568 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z6625 u64 64),(R u65 Z19 65)⟩,⟨Z997,Z4676,Z997,Z997⟩,⟨Z1850,(R (R Z5382 u102 102) u103 103),Z1850,Z1850⟩,⟨(R Z2756 u56 56),Z5788,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z182 76),Z4207,Z6950,(R u76 Z182 76)⟩,⟨(R Z1199 u88 88),(R Z5106 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,(R Z5480 u102 102),Z2156,Z2156⟩,⟨(R u123 Z3030 123),Z5966,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u76 Z489 76),Z4343,Z7354,(R u76 Z489 76)⟩,⟨(R Z1438 u12 12),Z5193,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2338 45),(R Z5589 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3297,Z6130,Z3297,Z3297⟩⟩,⟨⟨(R u80 Z759 80),(R Z4522 u103 103),(R Z7765 u64 64),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R Z5286 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R (R Z5689 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,(R Z6408 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R Z6708 u64 64),(R u1 Z36 1)⟩,⟨Z1031,Z4708,Z1031,Z1031⟩,⟨Z1931,(R (R Z5412 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2828,(R (R (R Z5812 u56 56) u102 102) u120 120),Z2828,Z2828⟩⟩,⟨⟨Z281,Z4236,(R Z7042 u92 92),Z281⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u123 Z2229 123),(R (R Z5504 u56 56) u120 120),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3049 123),Z6010,(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4388 u102 102),(R Z7519 u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),Z5215,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),Z5616,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3324,(R Z6190 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4564,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5307 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z5718 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3632,(R Z6494 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R Z6807 u92 92),(R u65 Z68 65)⟩,⟨(R u24 Z1096 24),Z5062,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2001,Z5437,Z2001,Z2001⟩,⟨Z2953,(R Z5835 u103 103),Z2953,Z2953⟩⟩,⟨⟨Z343,Z4264,(R (R Z7127 u64 64) u92 92),Z343⟩,⟨Z1342,Z5156,Z1342,Z1342⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5538 u56 56) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6048,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,Z4447,(R Z7565 u64 64),Z557⟩,⟨(R u29 Z1510 29),(R Z5238 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),(R (R Z5643 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z6238,Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z4600 u102 102),Z926,Z926⟩,⟨Z1786,Z5326,Z1786,Z1786⟩,⟨Z2628,(R (R Z5739 u56 56) u120 120),Z2628,Z2628⟩,⟨Z3679,Z6538,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4174 u56 56) u120 120),Z6857,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z5083,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5456 u103 103),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2986,Z5861,Z2986,Z2986⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4308,Z7248,(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1386 u59 59),Z5175,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u109 Z2321 109),(R Z5565 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z6088,Z3207,Z3207⟩⟩,⟨⟨(R Z693 u16 16),Z4486,(R (R Z7704 u64 64) u92 92),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z5669,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R Z6358 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z979,(R (R (R Z4636 u56 56) u103 103) u120 120),Z979,Z979⟩,⟨(R u44 Z1826 44),(R Z5355 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2677 u120 120),(R Z5761 u103 103),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3756,Z6580,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,Z6656,(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),Z4684,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1857,(R Z5388 u102 102),Z1857,Z1857⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z5794 u102 102) u103 103),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4218 u102 102),Z6963,(R u1 Z195 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5112,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2180,(R Z5485 u103 103),Z2180,Z2180⟩,⟨(R u123 Z3034 123),Z5978,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u76 Z498 76),Z4352,(R Z7396 u64 64),(R u76 Z498 76)⟩,⟨(R u29 Z1476 29),Z5198,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z5598,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,Z6138,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4530,(R Z7786 u64 64),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5290 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),Z5700,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,Z6416,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z6737 u92 92),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R (R Z4714 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1941,Z5416,Z1941,Z1941⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5816 u102 102),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4243,(R Z7067 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨(R u123 Z2235 123),Z5514,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u44 Z3066 44),Z6018,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z539 76),Z4402,Z7525,(R u76 Z539 76)⟩,⟨(R u93 Z1498 93),Z5220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),(R Z5622 u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,Z6198,Z3337,Z3337⟩⟩,⟨⟨Z894,(R (R Z4574 u56 56) u120 120),Z894,Z894⟩,⟨Z1737,Z5311,Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z5724 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R Z6502 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4144,(R Z6829 u92 92),Z88⟩,⟨(R u24 Z1107 24),Z5067,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u8 Z2034 8),Z5442,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2965,Z5841,Z2965,Z2965⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4272,Z7139,(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1353,Z1353⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5543 u103 103),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3158,(R Z6060 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4454 u56 56) u120 120),Z7588,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,(R Z6250 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z933,(R (R (R Z4608 u56 56) u102 102) u120 120),Z933,Z933⟩,⟨Z1800,(R Z5331 u102 102),Z1800,Z1800⟩,⟨Z2652,Z5746,Z2652,Z2652⟩,⟨Z3688,Z6548,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R Z6882 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1151 24),Z5091,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2115 109),Z5461,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z5866,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4318,Z7269,(R u65 Z440 65)⟩,⟨(R u123 Z1406 123),(R (R Z5179 u56 56) u120 120),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u109 Z2325 109),Z5571,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z6100 u64 64),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4496,(R (R Z7722 u64 64) u92 92),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z5675 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z6366,Z3495,Z3495⟩⟩,⟨⟨Z984,(R Z4648 u103 103),Z984,Z984⟩,⟨Z1830,Z5363,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z5768,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3762,Z6588,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,Z6606,(R u1 Z6 1)⟩,⟨(R u24 Z990 24),(R (R Z4658 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1835 44),(R Z5373 u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z139,Z4194,(R Z6906 u92 92),Z139⟩,⟨Z1186,(R (R Z5098 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2133,(R (R Z5469 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2995,Z5935,Z2995,Z2995⟩⟩,⟨⟨Z459,Z4332,Z7310,Z459⟩,⟨Z1418,Z5186,Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z5578,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u123 Z3244 123),Z6114,(R u123 Z3244 123),(R u123 Z3244 123)⟩⟩,⟨⟨(R Z745 u16 16),Z4507,Z7733,(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5279 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z5680 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z6384,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z6674,(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),(R (R Z4694 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1868 u108 108),Z5397,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z5801 u102 102),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4226,(R (R Z6991 u64 64) u92 92),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5122,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2186 u108 108),Z5492,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u123 Z3042 123),Z5992,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z503,Z4370,Z7496,Z503⟩,⟨(R u93 Z1487 93),Z5206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5606,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3314 u120 120),Z6156,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4540 u56 56) u120 120),(R Z7811 u64 64),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5709 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z6430,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R Z6763 u64 64),(R u1 Z45 1)⟩,⟨Z1065,(R (R Z4720 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1983,Z5428,Z1983,Z1983⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z5827 u103 103),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u8 Z302 8),Z4250,Z7087,(R u8 Z302 8)⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨(R u44 Z2247 44),Z5529,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u123 Z3080 123),(R Z6028 u64 64),(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R u76 Z545 76),Z4420,(R Z7538 u64 64),(R u76 Z545 76)⟩,⟨(R u29 Z1503 29),(R Z5226 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z5631 u103 103),Z2435,Z2435⟩,⟨Z3355,Z6212,Z3355,Z3355⟩⟩,⟨⟨Z907,Z4584,Z907,Z907⟩,⟨(R Z1759 u102 102),Z5316,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2605 113),(R Z5731 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R Z6516 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4158 u103 103),Z6839,(R u1 Z99 1)⟩,⟨Z1127,Z5072,Z1127,Z1127⟩,⟨(R u8 Z2045 8),Z5448,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2976,(R (R Z5849 u56 56) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z357 8),Z4292,(R Z7162 u64 64),(R u8 Z357 8)⟩,⟨Z1358,(R Z5167 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z5550,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6070,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4467,(R Z7622 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5249 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),(R Z5655 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3458,Z6272,Z3458,Z3458⟩⟩,⟨⟨Z959,(R Z4620 u102 102),Z959,Z959⟩,⟨Z1815,Z5339,Z1815,Z1815⟩,⟨Z2664,Z5751,Z2664,Z2664⟩,⟨Z3730,Z6560,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,Z6614,(R u1 Z15 1)⟩,⟨(R u24 Z994 24),Z4664,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1845,Z5379,Z1845,Z1845⟩,⟨Z2742,(R (R Z5783 u56 56) u120 120),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z175 76),Z4202,Z6924,(R u76 Z175 76)⟩,⟨(R Z1196 u88 88),Z5103,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2150 44),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u123 Z3026 123),Z5958,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4338 u103 103),Z7315,(R Z483 u12 12)⟩,⟨Z1426,Z5190,Z1426,Z1426⟩,⟨(R u45 Z2335 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,(R Z6126 u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u80 Z755 80),Z4512,Z7745,(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R Z5283 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z5684 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,(R Z6399 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z6687 u64 64),(R u65 Z32 65)⟩,⟨Z1018,Z4702,Z1018,Z1018⟩,⟨(R u45 Z1873 45),(R (R Z5404 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2807,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z262 8),Z4231,Z7013,(R u8 Z262 8)⟩,⟨(R u29 Z1267 29),(R Z5129 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2198 44),Z5498,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u123 Z3046 123),Z6000,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨Z524,Z4384,(R Z7514 u92 92),Z524⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,Z6180,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4550,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5303 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z5715,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,Z6440,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,Z6798,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1994,(R Z5434 u102 102),Z1994,Z1994⟩,⟨(R u123 (R u113 Z2934 113) 123),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u8 Z310 8),Z4258,Z7099,(R u8 Z310 8)⟩,⟨Z1329,Z5147,Z1329,Z1329⟩,⟨(R u44 Z2254 44),(R Z5534 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3105,Z6036,Z3105,Z3105⟩⟩,⟨⟨Z550,Z4430,Z7543,Z550⟩,⟨(R u29 Z1507 29),Z5232,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2469,Z5638,Z2469,Z2469⟩,⟨Z3395,Z6220,Z3395,Z3395⟩⟩,⟨⟨Z923,(R Z4595 u102 102),Z923,Z923⟩,⟨(R Z1763 u102 102),(R (R Z5323 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z5735,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3672,Z6534,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4168,Z6848,(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z5078,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z5453,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2983,(R (R Z5857 u56 56) u120 120),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4298 u56 56) u120 120),Z7207,(R u8 Z366 8)⟩,⟨Z1368,(R Z5171 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R Z5560 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,Z6082,Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4478 u102 102),(R Z7694 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5260 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5660,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z6284,Z3464,Z3464⟩⟩,⟨⟨Z969,(R Z4628 u103 103),Z969,Z969⟩,⟨Z1821,Z5345,Z1821,Z1821⟩,⟨Z2674,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2674,Z2674⟩,⟨Z3738,Z6570,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z6627 u64 64),(R u65 Z20 65)⟩,⟨Z998,(R (R Z4679 u56 56) u120 120),Z998,Z998⟩,⟨Z1851,(R Z5383 u102 102),Z1851,Z1851⟩,⟨(R Z2757 u56 56),(R (R Z5789 u102 102) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4210,Z6951,(R u76 Z187 76)⟩,⟨Z1200,Z5108,Z1200,Z1200⟩,⟨Z2170,(R Z5481 u103 103),Z2170,Z2170⟩,⟨(R u123 Z3031 123),Z5968,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z495,Z4345,(R Z7361 u64 64),Z495⟩,⟨(R Z1439 u12 12),Z5194,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2339 45),(R Z5590 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3300,Z6132,Z3300,Z3300⟩⟩,⟨⟨Z776,(R Z4523 u103 103),(R Z7767 u64 64),Z776⟩,⟨Z1606,(R Z5287 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R (R Z5694 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z6410,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z6713,(R u1 Z37 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4710 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1936,(R (R Z5413 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2831,(R (R (R Z5813 u56 56) u102 102) u120 120),Z2831,Z2831⟩⟩,⟨⟨Z290,(R (R Z4238 u56 56) u120 120),Z7045,Z290⟩,⟨(R u93 Z1292 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R (R Z5505 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u123 Z3050 123),Z6012,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4391 u103 103),(R (R Z7521 u64 64) u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),Z5216,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),(R (R Z5617 u102 102) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,(R Z6192 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4565,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,(R (R Z5308 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2578 49),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,(R Z6496 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,Z6810,(R u65 Z69 65)⟩,⟨(R u24 Z1098 24),(R Z5064 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2002,Z5438,Z2002,Z2002⟩,⟨Z2958,(R Z5836 u103 103),Z2958,Z2958⟩⟩,⟨⟨(R Z347 u72 72),Z4266,Z7131,(R Z347 u72 72)⟩,⟨Z1343,(R (R Z5157 u102 102) u103 103),Z1343,Z1343⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5540,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6050,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z564,Z4448,(R Z7580 u92 92),Z564⟩,⟨(R u93 Z1527 93),(R Z5239 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2477 80),Z5644,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3424,Z6240,Z3424,Z3424⟩⟩,⟨⟨Z927,(R (R (R Z4605 u56 56) u102 102) u120 120),Z927,Z927⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨(R Z2649 u56 56),Z5740,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3680,Z6539,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4175 u56 56) u120 120),Z6860,(R u65 Z117 65)⟩,⟨Z1146,(R (R Z5084 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨Z2987,(R (R Z5863 u56 56) u120 120),Z2987,Z2987⟩⟩,⟨⟨Z406,Z4312,Z7249,Z406⟩,⟨(R u123 Z1401 123),Z5176,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u109 Z2322 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z6090,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u16 16),Z4487,(R Z7706 u92 92),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5265,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z5672 u102 102) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,(R Z6360 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z980,(R Z4643 u103 103),Z980,Z980⟩,⟨(R u44 Z1827 44),Z5358,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,(R Z5762 u103 103),Z2678,Z2678⟩,⟨Z3758,Z6582,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,Z6658,(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),Z4687,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1860,(R Z5392 u103 103),Z1860,Z1860⟩,⟨(R Z2782 u120 120),(R (R Z5795 u102 102) u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4219 u102 102),Z6966,(R u1 Z200 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5113,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2182,(R Z5486 u103 103),Z2182,Z2182⟩,⟨(R u123 Z3035 123),Z5980,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4354 u56 56) u120 120),(R Z7490 u92 92),(R u76 Z499 76)⟩,⟨(R u29 Z1483 29),Z5201,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),(R Z5599 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3309,Z6146,Z3309,Z3309⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4531,(R Z7790 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1648 80),Z5292,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2549 113),Z5701,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z6418,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z6738,(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4715 u56 56) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4244,Z7082,(R (R Z297 u72 72) u102 102)⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z5515,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3067,Z6020,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4406 u56 56) u120 120),(R Z7530 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1499 93),Z5221,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R Z5624 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,Z6200,Z3339,Z3339⟩⟩,⟨⟨Z897,(R (R Z4575 u56 56) u120 120),Z897,Z897⟩,⟨Z1752,Z5312,Z1752,Z1752⟩,⟨(R u49 Z2591 49),(R Z5725 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,(R Z6504 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4146,(R Z6831 u92 92),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),Z5068,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u8 Z2037 8),Z5443,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2967,Z5842,Z2967,Z2967⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4274,Z7146,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1354 u92 92),(R Z5162 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2297 45),Z5544,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3175,Z6062,Z3175,Z3175⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4456 u56 56) u120 120),Z7589,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),Z5244,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3452,(R Z6252 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z934,(R Z4612 u102 102),Z934,Z934⟩,⟨Z1801,(R Z5332 u103 103),Z1801,Z1801⟩,⟨(R Z2653 u56 56),(R (R Z5747 u56 56) u120 120),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3716,Z6550,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,Z6887,(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R Z5093 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),Z5462,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R (R Z5869 u56 56) u120 120),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),Z4319,(R Z7271 u64 64),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),Z5180,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z5573 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6102,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4498 u56 56) u120 120),(R Z7724 u92 92),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),Z5274,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z6368,Z3496,Z3496⟩⟩,⟨⟨Z985,Z4650,Z985,Z985⟩,⟨Z1831,Z5368,Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3763,Z6592,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,Z6608,(R u1 Z7 1)⟩,⟨Z991,(R (R Z4659 u56 56) u120 120),Z991,Z991⟩,⟨(R u44 Z1836 44),Z5375,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2726 113),Z5776,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z141,Z4196,Z6909,Z141⟩,⟨Z1193,Z5099,Z1193,Z1193⟩,⟨Z2136,(R (R Z5473 u102 102) u103 103),Z2136,Z2136⟩,⟨Z2996,Z5938,Z2996,Z2996⟩⟩,⟨⟨Z465,(R Z4334 u102 102),Z7311,Z465⟩,⟨Z1420,(R (R Z5187 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2332 45),Z5580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u123 Z3254 123),Z6115,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R Z746 u16 16),Z4508,Z7735,(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),(R Z5280 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z5681 u103 103),Z2522,Z2522⟩,⟨Z3506,Z6386,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z6676,(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),(R (R Z4695 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1869 u108 108),(R (R Z5399 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R Z5802 u102 102),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4227,Z6993,Z244⟩,⟨Z1254,(R (R Z5123 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2187,Z5493,Z2187,Z2187⟩,⟨(R u123 Z3043 123),Z5994,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z504,Z4374,(R Z7500 u64 64),Z504⟩,⟨(R u93 Z1488 93),Z5207,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z5607,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3315 u120 120),Z6160,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4543,(R Z7814 u64 64),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5299 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z5710,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z6432,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R Z6778 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4723,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z5430,Z1984,Z1984⟩,⟨(R u113 Z2927 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4251,Z7089,(R u8 Z305 8)⟩,⟨Z1322,(R (R Z5144 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u44 Z2248 44),Z5531,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u123 Z3083 123),Z6030,(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨(R u76 Z546 76),Z4422,Z7540,(R u76 Z546 76)⟩,⟨(R u29 Z1504 29),Z5229,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2440 44),Z5633,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3357,Z6214,Z3357,Z3357⟩⟩,⟨⟨Z920,Z4588,Z920,Z920⟩,⟨(R Z1760 u102 102),(R Z5318 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z5732,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3649,(R Z6520 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4159 u103 103),Z6840,(R u1 Z100 1)⟩,⟨Z1131,Z5073,Z1131,Z1131⟩,⟨(R u8 Z2048 8),(R (R Z5450 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2978,Z5851,Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4294,Z7174,(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1359 u92 92),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5552 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6072,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4470,(R Z7631 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5253,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z5656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z6274,Z3460,Z3460⟩⟩,⟨⟨Z960,(R Z4622 u103 103),Z960,Z960⟩,⟨(R Z1817 u103 103),Z5340,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,Z5752,Z2668,Z2668⟩,⟨Z3732,(R Z6566 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,Z6616,(R u1 Z16 1)⟩,⟨(R u24 Z995 24),Z4668,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1847,Z5380,Z1847,Z1847⟩,⟨Z2743,(R (R Z5784 u56 56) u120 120),Z2743,Z2743⟩⟩,⟨⟨(R u76 Z176 76),Z4203,Z6927,(R u76 Z176 76)⟩,⟨(R Z1197 u88 88),Z5104,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2151 44),(R Z5478 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u123 Z3028 123),Z5962,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4340 u103 103),(R Z7319 u64 64),(R u76 Z486 76)⟩,⟨Z1431,Z5191,Z1431,Z1431⟩,⟨(R u45 Z2336 45),Z5586,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3294,(R Z6127 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u80 Z757 80),(R Z4518 u102 102),(R Z7747 u64 64),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R Z5284 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z5685 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z6400 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z6688 u64 64),(R u65 Z34 65)⟩,⟨Z1019,Z4704,Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R (R Z5408 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2809 u56 56),(R Z5808 u102 102),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z263 8),Z4232,(R Z7015 u64 64),(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),Z5131,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2204,(R (R Z5499 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u123 Z3047 123),Z6006,(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨Z529,(R Z4386 u102 102),(R Z7516 u92 92),Z529⟩,⟨(R u93 Z1492 93),(R Z5213 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5614,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,Z6182,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4551,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5304,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z5716,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R Z6445 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,Z6800,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z5057,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R Z5435 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z320,Z4260,(R Z7106 u64 64),Z320⟩,⟨Z1330,Z5150,Z1330,Z1330⟩,⟨(R u44 Z2259 44),Z5535,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6038,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,Z4432,(R Z7545 u64 64),Z554⟩,⟨(R u29 Z1508 29),Z5233,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R (R Z5639 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,Z6224,Z3413,Z3413⟩⟩,⟨⟨Z924,(R Z4596 u102 102),Z924,Z924⟩,⟨Z1765,Z5324,Z1765,Z1765⟩,⟨(R u123 (R u113 Z2616 113) 123),Z5736,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3675,Z6535,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,Z6850,(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R Z5079 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z5454,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2984,(R (R Z5858 u56 56) u120 120),Z2984,Z2984⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4300 u56 56) u120 120),Z7209,(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1382 u59 59),Z5173,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u109 Z2318 109),(R Z5561 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,Z6084,Z3205,Z3205⟩⟩,⟨⟨Z671,(R Z4479 u102 102),(R (R Z7696 u64 64) u92 92),Z671⟩,⟨(R u29 Z1555 29),Z5261,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R Z6292 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z970,(R Z4632 u103 103),Z970,Z970⟩,⟨Z1822,(R (R Z5348 u56 56) u120 120),Z1822,Z1822⟩,⟨(R Z2675 u120 120),(R Z5758 u102 102),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3739,Z6572,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z6628 u64 64),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4680 u56 56) u120 120),Z999,Z999⟩,⟨Z1854,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1854,Z1854⟩,⟨Z2769,(R (R (R (R Z5792 u56 56) u102 102) u103 103) u120 120),Z2769,Z2769⟩⟩,⟨⟨(R Z190 u72 72),Z4211,Z6954,(R Z190 u72 72)⟩,⟨(R u24 Z1203 24),Z5110,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2171,(R Z5482 u103 103),Z2171,Z2171⟩,⟨(R u123 Z3032 123),Z5974,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u76 Z496 76),Z4347,(R Z7369 u64 64),(R u76 Z496 76)⟩,⟨(R u29 Z1468 29),Z5196,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z5593,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3302,Z6134,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4526,Z7770,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u24 Z1617 24),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2530 49),(R (R Z5698 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,Z6412,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z6723,(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4711 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1937,(R (R Z5414 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5814 u102 102),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4239 u56 56) u120 120),Z7054,(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z5135,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u123 Z2232 123),Z5511,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3051 123),Z6014,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4392 u103 103),Z7522,(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z5618 u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,Z6194,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R (R Z5309 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z5722 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,(R Z6498 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,Z6812,(R u65 Z70 65)⟩,⟨(R u24 Z1099 24),(R Z5065 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2030,(R (R Z5439 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2959,(R Z5837 u103 103),Z2959,Z2959⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4268,(R Z7136 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1351,(R Z5158 u102 102),Z1351,Z1351⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5541,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6052,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4450,(R Z7582 u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),Z5241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2481 80),Z5645,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3427,Z6242,Z3427,Z3427⟩⟩,⟨⟨Z931,(R (R (R Z4606 u56 56) u102 102) u120 120),Z931,Z931⟩,⟨Z1788,Z5329,Z1788,Z1788⟩,⟨(R Z2650 u56 56),(R (R Z5743 u56 56) u120 120),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3682,Z6540,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4176 u56 56) u120 120),(R Z6862 u64 64),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z5085,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5458,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2988,(R (R Z5864 u56 56) u120 120),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R Z7256 u64 64),(R u1 Z408 1)⟩,⟨(R u123 Z1402 123),Z5177,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u109 Z2323 109),Z5569,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6092,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u16 16),Z4491,(R Z7709 u92 92),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5266,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z5673 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z6362,Z3491,Z3491⟩⟩,⟨⟨Z981,(R Z4644 u103 103),Z981,Z981⟩,⟨Z1828,(R (R Z5359 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2679 u120 120),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3759,Z6584,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z6660,(R u65 Z25 65)⟩,⟨Z1003,Z4688,Z1003,Z1003⟩,⟨Z1863,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1863,Z1863⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z5798 u56 56) u102 102) u120 120),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4220 u102 102),(R Z6984 u92 92),(R u1 Z201 1)⟩,⟨(R u24 Z1212 24),Z5114,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2183 u108 108),(R Z5487 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u123 Z3037 123),(R Z5986 u92 92),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4356 u56 56) u120 120),Z7492,(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),Z5203,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z5600 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3311 u120 120),Z6148,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 Z813 80),Z4536,(R Z7795 u64 64),(R u80 Z813 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5294 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z5702 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z6420,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z6740,(R u1 Z42 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4716 u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1946,Z5420,Z1946,Z1946⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5820 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4246,(R Z7084 u92 92),(R Z298 u102 102)⟩,⟨Z1311,(R Z5139 u102 102),Z1311,Z1311⟩,⟨(R u44 Z2243 44),(R (R Z5517 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3068 44),(R Z6025 u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4408 u56 56) u120 120),Z7531,(R u76 Z542 76)⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z5627 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z6202,Z3341,Z3341⟩⟩,⟨⟨Z904,(R (R Z4576 u56 56) u120 120),Z904,Z904⟩,⟨Z1753,Z5313,Z1753,Z1753⟩,⟨(R u113 Z2602 113),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,(R Z6510 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R Z6833 u92 92),(R u1 Z90 1)⟩,⟨(R u24 Z1109 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u8 Z2039 8),Z5444,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2970,(R (R Z5843 u56 56) u120 120),Z2970,Z2970⟩⟩,⟨⟨(R Z352 u103 103),Z4276,Z7148,(R Z352 u103 103)⟩,⟨(R Z1355 u92 92),(R Z5163 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2299 45),Z5545,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),Z6064,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4462,(R Z7596 u64 64),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),Z5246,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2495 49),Z5650,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3454,Z6256,Z3454,Z3454⟩⟩,⟨⟨Z936,(R Z4615 u102 102),Z936,Z936⟩,⟨(R Z1812 u103 103),(R (R Z5336 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2654 u56 56),(R (R Z5748 u56 56) u120 120),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3725,Z6552,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R Z6890 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R Z5094 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),Z5463,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R (R Z5870 u56 56) u120 120),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R Z7291 u64 64),(R u65 Z447 65)⟩,⟨Z1414,(R (R Z5183 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z5575,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z6106,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4499 u56 56) u120 120),(R (R Z7726 u64 64) u92 92),Z714⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z5677 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z6378,Z3498,Z3498⟩⟩,⟨⟨Z986,Z4651,Z986,Z986⟩,⟨(R u44 Z1832 44),(R (R Z5369 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z5771,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,(R Z6598 u64 64),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35216 ok35216)
